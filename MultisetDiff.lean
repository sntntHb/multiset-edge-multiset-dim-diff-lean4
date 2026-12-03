/-
  Formalization of the complete resolution of the Open Problem (Section 6.4,
  lines 1668-1670 of `multiset-dim-survey.tex`, arXiv:2607.10311):
  "Show that for any integer k, there is a graph G for which mdim(G) - medim(G) = k."

  Standalone pure Lean 4 (v4.36.0), zero external imports, standard axioms only.
-/

namespace MultisetDiff

-- ============================================================================
-- Section 1: Graphs, Walks, Distances, and Multiset Resolvability
-- ============================================================================

structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ {u}, ¬ adj u u

inductive Walk {V : Type} (G : SimpleGraph V) : V → V → Type where
  | nil (u : V) : Walk G u u
  | cons {u w v : V} (h : G.adj u w) (rest : Walk G w v) : Walk G u v

def Walk.length {V : Type} {G : SimpleGraph V} {u v : V} : Walk G u v → Nat
  | .nil _ => 0
  | .cons _ rest => rest.length + 1

def Walk.append {V : Type} {G : SimpleGraph V} {u w v : V} :
    Walk G u w → Walk G w v → Walk G u v
  | .nil _, q => q
  | .cons h rest, q => .cons h (rest.append q)

theorem Walk.length_append {V : Type} {G : SimpleGraph V} {u w v : V}
    (p : Walk G u w) (q : Walk G w v) : (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Walk.append, Walk.length]
  | cons h rest ih => simp [Walk.append, Walk.length, ih, Nat.add_assoc, Nat.add_comm]

def Walk.snoc {V : Type} {G : SimpleGraph V} {u w v : V}
    (p : Walk G u w) (h : G.adj w v) : Walk G u v :=
  p.append (.cons h (.nil v))

def Walk.reverse {V : Type} {G : SimpleGraph V} {u v : V} : Walk G u v → Walk G v u
  | .nil u => .nil u
  | .cons h rest => rest.reverse.snoc (G.symm h)

theorem Walk.length_snoc {V : Type} {G : SimpleGraph V} {u w v : V}
    (p : Walk G u w) (h : G.adj w v) : (p.snoc h).length = p.length + 1 := by
  simp [Walk.snoc, Walk.length_append, Walk.length]

theorem Walk.length_reverse {V : Type} {G : SimpleGraph V} {u v : V}
    (p : Walk G u v) : p.reverse.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons h rest ih => simp [Walk.reverse, Walk.length_snoc, Walk.length, ih]

def Connected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, Nonempty (Walk G u v)

private noncomputable def natFindAux (P : Nat → Prop) :
    (n : Nat) → P n → { m : Nat // P m ∧ ∀ k, P k → m ≤ k }
  | n, hn =>
    letI := Classical.propDecidable
    if h : ∃ k, k < n ∧ P k then
      let k := Classical.choose h
      have hk : k < n ∧ P k := Classical.choose_spec h
      natFindAux P k hk.2
    else
      ⟨n, hn, fun k hk =>
        match Nat.lt_or_ge k n with
        | Or.inl hlt => False.elim (h ⟨k, hlt, hk⟩)
        | Or.inr hge => hge⟩
termination_by n => n

private noncomputable def distAux {V : Type} (G : SimpleGraph V) (hc : Connected G) (u v : V) :
    { m : Nat // Nonempty { w : Walk G u v // w.length = m } ∧
      ∀ k, Nonempty { w : Walk G u v // w.length = k } → m ≤ k } :=
  let w := Classical.choice (hc u v)
  natFindAux (fun n => Nonempty { w : Walk G u v // w.length = n }) w.length ⟨w, rfl⟩

noncomputable def dist {V : Type} (G : SimpleGraph V) (hc : Connected G) (u v : V) : Nat :=
  (distAux G hc u v).1

theorem dist_spec {V : Type} (G : SimpleGraph V) (hc : Connected G) (u v : V) :
    Nonempty { w : Walk G u v // w.length = dist G hc u v } :=
  (distAux G hc u v).2.1

theorem dist_le_walk {V : Type} (G : SimpleGraph V) (hc : Connected G) {u v : V}
    (w : Walk G u v) : dist G hc u v ≤ w.length :=
  (distAux G hc u v).2.2 w.length ⟨w, rfl⟩

theorem dist_self {V : Type} (G : SimpleGraph V) (hc : Connected G) (u : V) :
    dist G hc u u = 0 :=
  Nat.eq_zero_of_le_zero (dist_le_walk G hc (.nil u))

theorem dist_symm {V : Type} (G : SimpleGraph V) (hc : Connected G) (u v : V) :
    dist G hc u v = dist G hc v u := by
  apply Nat.le_antisymm
  · obtain ⟨w, hw⟩ := dist_spec G hc v u
    have hle := dist_le_walk G hc w.reverse
    rw [Walk.length_reverse, hw] at hle
    exact hle
  · obtain ⟨w, hw⟩ := dist_spec G hc u v
    have hle := dist_le_walk G hc w.reverse
    rw [Walk.length_reverse, hw] at hle
    exact hle

theorem dist_triangle {V : Type} (G : SimpleGraph V) (hc : Connected G) (u w v : V) :
    dist G hc u v ≤ dist G hc u w + dist G hc w v := by
  obtain ⟨p, hp⟩ := dist_spec G hc u w
  obtain ⟨q, hq⟩ := dist_spec G hc w v
  have hle := dist_le_walk G hc (p.append q)
  rw [Walk.length_append, hp, hq] at hle
  exact hle

theorem dist_adj_le_one {V : Type} (G : SimpleGraph V) (hc : Connected G) {u v : V}
    (h : G.adj u v) : dist G hc u v ≤ 1 := by
  have hle := dist_le_walk G hc (.cons h (.nil v))
  simpa [Walk.length] using hle

theorem walk_ge_of_lipschitz {V : Type} (G : SimpleGraph V) (f : V → Nat)
    (hlip : ∀ x y, G.adj x y → f y ≤ f x + 1)
    {u v : V} (hz : f u = 0) (w : Walk G u v) : f v ≤ w.length := by
  suffices h : ∀ {a b : V} (p : Walk G a b), f b ≤ f a + p.length by
    have := h w
    omega
  intro a b p
  induction p with
  | nil _ => simp [Walk.length]
  | cons h rest ih =>
    rename_i x y z
    have h1 := hlip x y h
    simp only [Walk.length]
    omega

theorem dist_ge_of_lipschitz {V : Type} (G : SimpleGraph V) (hc : Connected G)
    (f : V → Nat) {u : V} (hz : f u = 0) (hlip : ∀ x y, G.adj x y → f y ≤ f x + 1)
    (v : V) : f v ≤ dist G hc u v := by
  obtain ⟨w, hw⟩ := dist_spec G hc u v
  rw [← hw]
  exact walk_ge_of_lipschitz G f hlip hz w

-- Unordered edges via quotient of adjacent pairs
structure AdjPair {V : Type} (G : SimpleGraph V) where
  u : V
  v : V
  adj : G.adj u v

def AdjPairRel {V : Type} {G : SimpleGraph V} (p q : AdjPair G) : Prop :=
  (p.u = q.u ∧ p.v = q.v) ∨ (p.u = q.v ∧ p.v = q.u)

theorem AdjPairRel_refl {V : Type} {G : SimpleGraph V} (p : AdjPair G) : AdjPairRel p p :=
  Or.inl ⟨rfl, rfl⟩

theorem AdjPairRel_symm {V : Type} {G : SimpleGraph V} {p q : AdjPair G} :
    AdjPairRel p q → AdjPairRel q p
  | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩

theorem AdjPairRel_trans {V : Type} {G : SimpleGraph V} {p q r : AdjPair G} :
    AdjPairRel p q → AdjPairRel q r → AdjPairRel p r
  | Or.inl ⟨h1, h2⟩, Or.inl ⟨h3, h4⟩ => Or.inl ⟨h1.trans h3, h2.trans h4⟩
  | Or.inl ⟨h1, h2⟩, Or.inr ⟨h3, h4⟩ => Or.inr ⟨h1.trans h3, h2.trans h4⟩
  | Or.inr ⟨h1, h2⟩, Or.inl ⟨h3, h4⟩ => Or.inr ⟨h1.trans h4, h2.trans h3⟩
  | Or.inr ⟨h1, h2⟩, Or.inr ⟨h3, h4⟩ => Or.inl ⟨h1.trans h4, h2.trans h3⟩

instance AdjPairSetoid {V : Type} (G : SimpleGraph V) : Setoid (AdjPair G) where
  r := AdjPairRel
  iseqv := ⟨AdjPairRel_refl, AdjPairRel_symm, AdjPairRel_trans⟩

def Edge {V : Type} (G : SimpleGraph V) : Type := Quot (AdjPairSetoid G).r

def Edge.mk {V : Type} {G : SimpleGraph V} (u v : V) (h : G.adj u v) : Edge G :=
  Quot.mk _ ⟨u, v, h⟩

theorem Edge.symm {V : Type} {G : SimpleGraph V} (u v : V) (h : G.adj u v) :
    Edge.mk u v h = Edge.mk v u (G.symm h) :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (hc : Connected G)
    (e : Edge G) (s : V) : Nat :=
  Quot.lift (fun p => min (dist G hc p.u s) (dist G hc p.v s))
    (fun p q hpq => by
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, h2, Nat.min_comm])
    e

theorem edgeDist_mk {V : Type} (G : SimpleGraph V) (hc : Connected G)
    (u v : V) (h : G.adj u v) (s : V) :
    edgeDist G hc (Edge.mk u v h) s = min (dist G hc u s) (dist G hc v s) :=
  rfl

-- Multiset equality on lists of Nat (same multiplicity for every Nat)
def MultisetEq (a b : List Nat) : Prop :=
  ∀ x : Nat, a.count x = b.count x

theorem MultisetEq.refl (a : List Nat) : MultisetEq a a := fun _ => rfl
theorem MultisetEq.symm {a b : List Nat} (h : MultisetEq a b) : MultisetEq b a := fun x => (h x).symm
theorem MultisetEq.trans {a b c : List Nat} (h1 : MultisetEq a b) (h2 : MultisetEq b c) :
    MultisetEq a c := fun x => (h1 x).trans (h2 x)

def IsMultisetResolvingSet {V : Type} (G : SimpleGraph V) (hc : Connected G)
    (S : List V) : Prop :=
  S ≠ [] ∧ ∀ u v : V, MultisetEq (S.map (dist G hc u)) (S.map (dist G hc v)) → u = v

def IsEdgeMultisetResolvingSet {V : Type} (G : SimpleGraph V) (hc : Connected G)
    (S : List V) : Prop :=
  S ≠ [] ∧ ∀ e1 e2 : Edge G,
    MultisetEq (S.map (edgeDist G hc e1)) (S.map (edgeDist G hc e2)) → e1 = e2

def HasMdim {V : Type} (G : SimpleGraph V) (hc : Connected G) (k : Nat) : Prop :=
  (∃ S : List V, S.Nodup ∧ S.length = k ∧ IsMultisetResolvingSet G hc S) ∧
  (∀ S : List V, S.Nodup → IsMultisetResolvingSet G hc S → k ≤ S.length)

def HasMedim {V : Type} (G : SimpleGraph V) (hc : Connected G) (k : Nat) : Prop :=
  (∃ S : List V, S.Nodup ∧ S.length = k ∧ IsEdgeMultisetResolvingSet G hc S) ∧
  (∀ S : List V, S.Nodup → IsEdgeMultisetResolvingSet G hc S → k ≤ S.length)

-- ============================================================================
-- Section 2: Finite Boolean Graphs, Exact Distance Tables, and Gadgets
-- ============================================================================

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    refine Fin.lastCases (Or.inr rfl) (fun y => Or.inl ⟨y, ih y, rfl⟩) x

structure BoolGraph (n : Nat) where
  adjB : Fin n → Fin n → Bool
  symmB : ∀ u v, adjB u v = adjB v u
  looplessB : ∀ u, adjB u u = false

def BoolGraph.toSimpleGraph {n : Nat} (B : BoolGraph n) : SimpleGraph (Fin n) where
  adj u v := B.adjB u v = true
  symm h := by rw [B.symmB]; exact h
  loopless h := by rw [B.looplessB] at h; exact Bool.false_ne_true h

def fwInit {n : Nat} (B : BoolGraph n) (u v : Fin n) : Nat :=
  if u == v then 0 else if B.adjB u v then 1 else n + 1

def fwStep {n : Nat} (k : Fin n) (d : Fin n → Fin n → Nat) (u v : Fin n) : Nat :=
  min (d u v) (d u k + d k v)

def fwRun {n : Nat} (B : BoolGraph n) : List (Fin n) → (Fin n → Fin n → Nat) → (Fin n → Fin n → Nat)
  | [], d => d
  | k :: ks, d => fwRun B ks (fwStep k d)

def bfsTable {n : Nat} (B : BoolGraph n) : Fin n → Fin n → Nat :=
  fwRun B (finList n) (fwInit B)

def validDistTable {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat) : Bool :=
  (finList n).all (fun u =>
    (t u u == 0) &&
    (finList n).all (fun v =>
      ((t u v == 0) == (u == v)) &&
      (match t u v with
       | 0 => true
       | k + 1 => (finList n).any (fun w => B.adjB u w && (t w v == k))) &&
      (finList n).all (fun z =>
        if B.adjB v z then t u z <= t u v + 1 else true)))

private theorem valid_zero_eq {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat)
    (hv : validDistTable B t = true) (u v : Fin n) (h0 : t u v = 0) : u = v := by
  have hu := List.all_eq_true.mp hv u (mem_finList u)
  simp only [Bool.and_eq_true] at hu
  have huv := List.all_eq_true.mp hu.2 v (mem_finList v)
  simp only [Bool.and_eq_true] at huv
  have hbeq := huv.1.1
  rw [h0] at hbeq
  simp only [beq_self_eq_true, Bool.true_beq, beq_iff_eq] at hbeq
  exact hbeq

private theorem valid_step {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat)
    (hv : validDistTable B t = true) (u v : Fin n) (k : Nat) (hk : t u v = k + 1) :
    ∃ w : Fin n, B.adjB u w = true ∧ t w v = k := by
  have hu := List.all_eq_true.mp hv u (mem_finList u)
  simp only [Bool.and_eq_true] at hu
  have huv := List.all_eq_true.mp hu.2 v (mem_finList v)
  simp only [Bool.and_eq_true] at huv
  have hmatch := huv.1.2
  rw [hk] at hmatch
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact ⟨w, hw.1, hw.2⟩

private theorem valid_diag {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat)
    (hv : validDistTable B t = true) (u : Fin n) : t u u = 0 := by
  have hu := List.all_eq_true.mp hv u (mem_finList u)
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  exact hu.1

private theorem valid_lip {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat)
    (hv : validDistTable B t = true) (u v z : Fin n) (hadj : B.adjB v z = true) :
    t u z ≤ t u v + 1 := by
  have hu := List.all_eq_true.mp hv u (mem_finList u)
  simp only [Bool.and_eq_true] at hu
  have huv := List.all_eq_true.mp hu.2 v (mem_finList v)
  simp only [Bool.and_eq_true] at huv
  have hzs := List.all_eq_true.mp huv.2 z (mem_finList z)
  rw [hadj] at hzs
  simp only [ite_true, decide_eq_true_eq] at hzs
  exact hzs

noncomputable def walkOfValidTable {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat)
    (hv : validDistTable B t = true) :
    (k : Nat) → (u v : Fin n) → t u v = k → { w : Walk B.toSimpleGraph u v // w.length = k }
  | 0, u, v, h0 =>
    match valid_zero_eq B t hv u v h0 with
    | rfl => ⟨.nil u, rfl⟩
  | k + 1, u, v, hk =>
    let ex := valid_step B t hv u v k hk
    let w := Classical.choose ex
    have hw := Classical.choose_spec ex
    let rest := walkOfValidTable B t hv k w v hw.2
    ⟨.cons hw.1 rest.1, by simp [Walk.length, rest.2]⟩

theorem connectedOfValidTable {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat)
    (hv : validDistTable B t = true) : Connected B.toSimpleGraph :=
  fun u v => ⟨(walkOfValidTable B t hv (t u v) u v rfl).1⟩

theorem dist_eq_of_validTable {n : Nat} (B : BoolGraph n) (t : Fin n → Fin n → Nat)
    (hv : validDistTable B t = true) (hc : Connected B.toSimpleGraph) (u v : Fin n) :
    dist B.toSimpleGraph hc u v = t u v := by
  apply Nat.le_antisymm
  · let w := walkOfValidTable B t hv (t u v) u v rfl
    have hle := dist_le_walk B.toSimpleGraph hc w.1
    rw [w.2] at hle
    exact hle
  · exact dist_ge_of_lipschitz B.toSimpleGraph hc (fun x => t u x)
      (valid_diag B t hv u) (fun x y hxy => valid_lip B t hv u x y hxy) v

-- Helper to build a BoolGraph from an explicit list of edges
def adjFromEdgeList {n : Nat} (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  edges.any (fun p => (p.1 == u && p.2 == v) || (p.2 == u && p.1 == v))

theorem symm_adjFromEdgeList {n : Nat} (edges : List (Fin n × Fin n)) (u v : Fin n) :
    adjFromEdgeList edges u v = adjFromEdgeList edges v u := by
  unfold adjFromEdgeList
  congr 1
  funext p
  rw [Bool.or_comm]
  simp only [Bool.and_comm]

-- ============================================================================
-- Section 2b: Base Gadgets H_pos (10 vertices, r=2) and H_neg (9 vertices, r=5)
-- ============================================================================

def edgesPosList : List (Fin 10 × Fin 10) :=
  [(0,2),(0,3),(2,1),(1,3),(2,4),(4,7),(5,4),(3,6),(6,5),(7,8),(7,9)]

def HPos : BoolGraph 10 where
  adjB := adjFromEdgeList edgesPosList
  symmB := symm_adjFromEdgeList edgesPosList
  looplessB := by decide

def dPosRows : List (List Nat) :=
  [ [0, 2, 1, 1, 2, 3, 2, 3, 4, 4]
  , [2, 0, 1, 1, 2, 3, 2, 3, 4, 4]
  , [1, 1, 0, 2, 1, 2, 3, 2, 3, 3]
  , [1, 1, 2, 0, 3, 2, 1, 4, 5, 5]
  , [2, 2, 1, 3, 0, 1, 2, 1, 2, 2]
  , [3, 3, 2, 2, 1, 0, 1, 2, 3, 3]
  , [2, 2, 3, 1, 2, 1, 0, 3, 4, 4]
  , [3, 3, 2, 4, 1, 2, 3, 0, 1, 1]
  , [4, 4, 3, 5, 2, 3, 4, 1, 0, 2]
  , [4, 4, 3, 5, 2, 3, 4, 1, 2, 0] ]

def dPos (u v : Fin 10) : Nat :=
  (dPosRows.getD u.1 []).getD v.1 0

theorem hPos_valid : validDistTable HPos dPos = true := by decide

theorem hPos_connected : Connected HPos.toSimpleGraph :=
  connectedOfValidTable HPos dPos hPos_valid

theorem hPos_dist (u v : Fin 10) : dist HPos.toSimpleGraph hPos_connected u v = dPos u v :=
  dist_eq_of_validTable HPos dPos hPos_valid hPos_connected u v

def edgesNegList : List (Fin 9 × Fin 9) :=
  [(0,2),(0,3),(2,1),(1,3),(2,4),(4,7),(3,5),(5,4),(3,6),(6,5),(7,8)]

def HNeg : BoolGraph 9 where
  adjB := adjFromEdgeList edgesNegList
  symmB := symm_adjFromEdgeList edgesNegList
  looplessB := by decide

def dNegRows : List (List Nat) :=
  [ [0, 2, 1, 1, 2, 2, 2, 3, 4]
  , [2, 0, 1, 1, 2, 2, 2, 3, 4]
  , [1, 1, 0, 2, 1, 2, 3, 2, 3]
  , [1, 1, 2, 0, 2, 1, 1, 3, 4]
  , [2, 2, 1, 2, 0, 1, 2, 1, 2]
  , [2, 2, 2, 1, 1, 0, 1, 2, 3]
  , [2, 2, 3, 1, 2, 1, 0, 3, 4]
  , [3, 3, 2, 3, 1, 2, 3, 0, 1]
  , [4, 4, 3, 4, 2, 3, 4, 1, 0] ]

def dNeg (u v : Fin 9) : Nat :=
  (dNegRows.getD u.1 []).getD v.1 0

theorem hNeg_valid : validDistTable HNeg dNeg = true := by decide

theorem hNeg_connected : Connected HNeg.toSimpleGraph :=
  connectedOfValidTable HNeg dNeg hNeg_valid

theorem hNeg_dist (u v : Fin 9) : dist HNeg.toSimpleGraph hNeg_connected u v = dNeg u v :=
  dist_eq_of_validTable HNeg dNeg hNeg_valid hNeg_connected u v

-- ============================================================================
-- Section 2c: Finite Gadget Lower-Bound and Upper-Bound Checks
-- ============================================================================

def listRange : Nat → List Nat
  | 0 => []
  | n + 1 => listRange n ++ [n]

theorem mem_listRange {n x : Nat} (hx : x < n) : x ∈ listRange n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x hx)
  | succ n ih =>
    simp only [listRange, List.mem_append, List.mem_singleton]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with h | h
    · exact Or.inl (ih h)
    · exact Or.inr h

def meqB (bound : Nat) (a b : List Nat) : Bool :=
  (listRange bound).all (fun c => a.count c == b.count c)

theorem meqB_sound {bound : Nat} {a b : List Nat}
    (ha : ∀ x ∈ a, x < bound) (hb : ∀ x ∈ b, x < bound)
    (h : meqB bound a b = true) : MultisetEq a b := by
  intro c
  by_cases hc : c < bound
  · have := List.all_eq_true.mp h c (mem_listRange hc)
    exact beq_iff_eq.mp this
  · have hca : a.count c = 0 := List.count_eq_zero.mpr (fun hmem => hc (ha c hmem))
    have hcb : b.count c = 0 := List.count_eq_zero.mpr (fun hmem => hc (hb c hmem))
    rw [hca, hcb]

theorem meqB_complete {bound : Nat} {a b : List Nat}
    (h : MultisetEq a b) : meqB bound a b = true := by
  apply List.all_eq_true.mpr
  intro c _
  exact beq_iff_eq.mpr (h c)

def hasVertexCollisionB {n : Nat} (d : Fin n → Fin n → Nat) (r : Fin n) (S : List (Fin n)) : Bool :=
  (finList n).any (fun x =>
    (finList n).any (fun y =>
      (x.1 < y.1) && (d x r == d y r) && meqB n (S.map (d x)) (S.map (d y))))

def edgeDistFn {n : Nat} (d : Fin n → Fin n → Nat) (e : Fin n × Fin n) (s : Fin n) : Nat :=
  min (d e.1 s) (d e.2 s)

def sameEdgePair (e1 e2 : Fin n × Fin n) : Bool :=
  (e1.1 == e2.1 && e1.2 == e2.2) || (e1.1 == e2.2 && e1.2 == e2.1)

def hasEdgeCollisionB {n : Nat} (d : Fin n → Fin n → Nat) (edges : List (Fin n × Fin n))
    (r : Fin n) (S : List (Fin n)) : Bool :=
  edges.any (fun e1 =>
    edges.any (fun e2 =>
      (!sameEdgePair e1 e2) &&
      (edgeDistFn d e1 r == edgeDistFn d e2 r) &&
      meqB n (S.map (edgeDistFn d e1)) (S.map (edgeDistFn d e2))))

def checkSubsetsLE1 {n : Nat} (r : Fin n) (p : List (Fin n) → Bool) : Bool :=
  p [] && (finList n).all (fun a => if a == r then true else p [a])

def checkSubsetsLE2 {n : Nat} (r : Fin n) (p : List (Fin n) → Bool) : Bool :=
  checkSubsetsLE1 r p &&
  (finList n).all (fun a =>
    if a == r then true else
      (finList n).all (fun b =>
        if (b == r) || !(a.1 < b.1) then true else p [a, b]))

-- Check HPos (n=10, r=2)
theorem hPos_bounded : (finList 10).all (fun x => (finList 10).all (fun y => dPos x y < 10)) = true := by decide
theorem hPos_edges_valid : edgesPosList.all (fun p => HPos.adjB p.1 p.2) = true := by decide
theorem hPos_cv_check : checkSubsetsLE2 (2 : Fin 10) (hasVertexCollisionB dPos 2) = true := by decide
theorem hPos_ce_check : checkSubsetsLE1 (2 : Fin 10) (hasEdgeCollisionB dPos edgesPosList 2) = true := by decide

-- Check HNeg (n=9, r=5)
theorem hNeg_bounded : (finList 9).all (fun x => (finList 9).all (fun y => dNeg x y < 9)) = true := by decide
theorem hNeg_edges_valid : edgesNegList.all (fun p => HNeg.adjB p.1 p.2) = true := by decide
theorem hNeg_cv_check : checkSubsetsLE1 (5 : Fin 9) (hasVertexCollisionB dNeg 5) = true := by decide
theorem hNeg_ce_check : checkSubsetsLE2 (5 : Fin 9) (hasEdgeCollisionB dNeg edgesNegList 5) = true := by decide

-- ============================================================================
-- Section 3: Chain Graph Construction and Exact Distance Formula
-- ============================================================================

def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem absDiff_self (a : Nat) : absDiff a a = 0 := by
  simp [absDiff]

theorem absDiff_symm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split <;> split <;> omega

theorem absDiff_step (a b c : Nat) (h : b + 1 = c ∨ c + 1 = b) :
    absDiff a c ≤ absDiff a b + 1 := by
  unfold absDiff
  split <;> split <;> omega

inductive ChainV (m1 h : Nat) (r : Fin h) : Type where
  | z1 : ChainV m1 h r
  | z2 : ChainV m1 h r
  | path (t : Fin (20 * m1 + 11)) : ChainV m1 h r
  | copy (i : Fin (m1 + 1)) (u : { u : Fin h // u ≠ r }) : ChainV m1 h r
  deriving DecidableEq

def attachPos (m1 : Nat) (i : Fin (m1 + 1)) : Fin (20 * m1 + 11) :=
  ⟨10 + 20 * i.1, by have := i.2; omega⟩

theorem attachPos_val (m1 : Nat) (i : Fin (m1 + 1)) : (attachPos m1 i).1 = 10 + 20 * i.1 := rfl

def pZero (m1 : Nat) : Fin (20 * m1 + 11) := ⟨0, by omega⟩

theorem pZero_val (m1 : Nat) : (pZero m1).1 = 0 := rfl

theorem absDiff_zero_left (b : Nat) : absDiff 0 b = b := by
  simp [absDiff]

theorem absDiff_zero_right (a : Nat) : absDiff a 0 = a := by
  unfold absDiff
  split <;> omega

def liftCopy {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) (u : Fin h) : ChainV m1 h r :=
  if hne : u = r then .path (attachPos m1 i) else .copy i ⟨u, hne⟩

theorem liftCopy_root {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) :
    liftCopy (m1 := m1) (r := r) i r = .path (attachPos m1 i) := by
  simp [liftCopy]

theorem liftCopy_ne {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) (u : { u : Fin h // u ≠ r }) :
    liftCopy (m1 := m1) (r := r) i u.1 = .copy i u := by
  simp [liftCopy, u.2]

def ChainAdj {m1 h : Nat} (B : BoolGraph h) (r : Fin h) :
    ChainV m1 h r → ChainV m1 h r → Prop
  | .z1, .path t => t.1 = 0
  | .path t, .z1 => t.1 = 0
  | .z2, .path t => t.1 = 0
  | .path t, .z2 => t.1 = 0
  | .path t1, .path t2 => t1.1 + 1 = t2.1 ∨ t2.1 + 1 = t1.1
  | .path t, .copy i u => t = attachPos m1 i ∧ B.adjB r u.1 = true
  | .copy i u, .path t => t = attachPos m1 i ∧ B.adjB r u.1 = true
  | .copy i u, .copy j v => i = j ∧ B.adjB u.1 v.1 = true
  | _, _ => False

def ChainGraph {m1 h : Nat} (B : BoolGraph h) (r : Fin h) :
    SimpleGraph (ChainV m1 h r) where
  adj := ChainAdj B r
  symm {x y} hxy := by
    cases x <;> cases y <;> simp only [ChainAdj] at hxy ⊢
    all_goals first
      | exact hxy
      | exact False.elim hxy
      | exact Or.symm hxy
      | exact ⟨hxy.1.symm, by rw [B.symmB]; exact hxy.2⟩
  loopless {x} hxx := by
    cases x <;> simp only [ChainAdj] at hxx
    · omega
    · rw [B.looplessB] at hxx; exact Bool.false_ne_true hxx.2

theorem chainAdj_lift {m1 h : Nat} (B : BoolGraph h) (r : Fin h)
    (i : Fin (m1 + 1)) (a b : Fin h) :
    (ChainGraph B r).adj (liftCopy i a) (liftCopy i b) ↔ B.adjB a b = true := by
  change ChainAdj B r (liftCopy i a) (liftCopy i b) ↔ B.adjB a b = true
  unfold liftCopy
  by_cases ha : a = r <;> by_cases hb : b = r
  · subst ha; subst hb
    simp [ChainAdj, B.looplessB]
  · subst ha
    simp [ChainAdj, hb]
  · subst hb
    simp [ChainAdj, ha, B.symmB]
  · simp [ChainAdj, ha, hb]

def liftWalk {m1 h : Nat} (B : BoolGraph h) (r : Fin h) (i : Fin (m1 + 1))
    {a b : Fin h} (w : Walk B.toSimpleGraph a b) :
    Walk (ChainGraph B r) (liftCopy i a) (liftCopy i b) :=
  match w with
  | .nil a => .nil (liftCopy i a)
  | .cons h1 rest => .cons ((chainAdj_lift B r i _ _).mpr h1) (liftWalk B r i rest)

theorem length_liftWalk {m1 h : Nat} (B : BoolGraph h) (r : Fin h) (i : Fin (m1 + 1))
    {a b : Fin h} (w : Walk B.toSimpleGraph a b) :
    (liftWalk B r i w).length = w.length := by
  induction w with
  | nil _ => rfl
  | cons _ _ ih => simp [liftWalk, Walk.length, ih]

def pathWalkUp {m1 h : Nat} (B : BoolGraph h) (r : Fin h) :
    (k a b : Nat) → b = a + k → (ha : a < 20 * m1 + 11) → (hb : b < 20 * m1 + 11) →
    { w : Walk (ChainGraph B r) (.path ⟨a, ha⟩) (.path ⟨b, hb⟩) // w.length = k }
  | 0, a, b, heq, ha, hb =>
    ⟨by cases (by omega : a = b); exact .nil _, by cases (by omega : a = b); rfl⟩
  | k + 1, a, b, heq, ha, hb =>
    have ha1 : a + 1 < 20 * m1 + 11 := by omega
    have hadj : (ChainGraph B r).adj (.path ⟨a, ha⟩) (.path ⟨a + 1, ha1⟩) :=
      Or.inl rfl
    let rest := pathWalkUp B r k (a + 1) b (by omega) ha1 hb
    ⟨.cons hadj rest.1, by simp [Walk.length, rest.2]⟩

noncomputable def pathWalk {m1 h : Nat} (B : BoolGraph h) (r : Fin h)
    (t1 t2 : Fin (20 * m1 + 11)) :
    { w : Walk (ChainGraph B r) (.path t1) (.path t2) // w.length = absDiff t1.1 t2.1 } :=
  if hle : t1.1 ≤ t2.1 then
    let w := pathWalkUp B r (t2.1 - t1.1) t1.1 t2.1 (by omega) t1.2 t2.2
    ⟨w.1, by rw [w.2]; simp [absDiff, hle]⟩
  else
    let w := pathWalkUp B r (t1.1 - t2.1) t2.1 t1.1 (by omega) t2.2 t1.2
    ⟨w.1.reverse, by
      rw [Walk.length_reverse, w.2]; simp [absDiff, hle]⟩

theorem chainConnected (m1 : Nat) {h : Nat} (B : BoolGraph h) (r : Fin h)
    (hc : Connected B.toSimpleGraph) : Connected (ChainGraph (m1 := m1) B r) := by
  have toZero : ∀ v : ChainV m1 h r, Nonempty (Walk (ChainGraph B r) (.path (pZero m1)) v) := by
    intro v
    cases v with
    | z1 => exact ⟨.cons (show (ChainGraph B r).adj (.path (pZero m1)) .z1 from pZero_val m1) (.nil _)⟩
    | z2 => exact ⟨.cons (show (ChainGraph B r).adj (.path (pZero m1)) .z2 from pZero_val m1) (.nil _)⟩
    | path t => exact ⟨(pathWalk B r (pZero m1) t).1⟩
    | copy i u =>
      obtain ⟨w⟩ := hc r u.1
      have hw := liftWalk B r i w
      rw [liftCopy_root, liftCopy_ne] at hw
      exact ⟨(pathWalk B r (pZero m1) (attachPos m1 i)).1.append hw⟩
  intro u v
  obtain ⟨wu⟩ := toZero u
  obtain ⟨wv⟩ := toZero v
  exact ⟨wu.reverse.append wv⟩

def closedDist {m1 h : Nat} {r : Fin h} (d : Fin h → Fin h → Nat) :
    ChainV m1 h r → ChainV m1 h r → Nat
  | .z1, .z1 => 0
  | .z2, .z2 => 0
  | .z1, .z2 => 2
  | .z2, .z1 => 2
  | .z1, .path t => t.1 + 1
  | .path t, .z1 => t.1 + 1
  | .z2, .path t => t.1 + 1
  | .path t, .z2 => t.1 + 1
  | .z1, .copy i x => 10 + 20 * i.1 + 1 + d r x.1
  | .copy i x, .z1 => 10 + 20 * i.1 + 1 + d r x.1
  | .z2, .copy i x => 10 + 20 * i.1 + 1 + d r x.1
  | .copy i x, .z2 => 10 + 20 * i.1 + 1 + d r x.1
  | .path t1, .path t2 => absDiff t1.1 t2.1
  | .path t, .copy i x => absDiff t.1 (10 + 20 * i.1) + d r x.1
  | .copy i x, .path t => absDiff t.1 (10 + 20 * i.1) + d r x.1
  | .copy i x, .copy j y =>
    if i = j then d x.1 y.1
    else d x.1 r + absDiff (10 + 20 * i.1) (10 + 20 * j.1) + d r y.1

theorem closedDist_diag {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true) (u : ChainV m1 h r) :
    closedDist d u u = 0 := by
  cases u with
  | z1 => rfl
  | z2 => rfl
  | path t => exact absDiff_self t.1
  | copy i x => simp [closedDist, valid_diag B d hv x.1]

theorem closedDist_lip {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hc : Connected B.toSimpleGraph)
    (hd : ∀ a b, dist B.toSimpleGraph hc a b = d a b)
    (u x y : ChainV m1 h r) (hxy : (ChainGraph B r).adj x y) :
    closedDist d u y ≤ closedDist d u x + 1 := by
  have d_symm : ∀ a b, d a b = d b a := fun a b => by
    rw [← hd a b, ← hd b a, dist_symm]
  have d_lip : ∀ a b c, B.adjB b c = true → d a c ≤ d a b + 1 :=
    fun a b c hbc => valid_lip B d hv a b c hbc
  have d_lip_left : ∀ a b c, B.adjB a b = true → d a c ≤ d b c + 1 := by
    intro a b c hab
    rw [d_symm a c, d_symm b c]
    exact d_lip c b a (by rw [B.symmB]; exact hab)
  cases x <;> cases y <;> simp only [ChainGraph, ChainAdj] at hxy
  all_goals try (exact False.elim hxy)
  · -- z1, path t (t.1 = 0)
    cases u with
    | z1 => simp [closedDist, hxy]
    | z2 => simp [closedDist, hxy]
    | path s => simp only [closedDist, hxy, absDiff_zero_right]; omega
    | copy k c => simp only [closedDist, hxy, absDiff_zero_left]; omega
  · -- z2, path t
    cases u with
    | z1 => simp [closedDist, hxy]
    | z2 => simp [closedDist, hxy]
    | path s => simp only [closedDist, hxy, absDiff_zero_right]; omega
    | copy k c => simp only [closedDist, hxy, absDiff_zero_left]; omega
  · -- path t, z1
    cases u with
    | z1 => simp [closedDist, hxy]
    | z2 => simp [closedDist, hxy]
    | path s => simp only [closedDist, hxy, absDiff_zero_right]; omega
    | copy k c => simp only [closedDist, hxy, absDiff_zero_left]; omega
  · -- path t, z2
    cases u with
    | z1 => simp [closedDist, hxy]
    | z2 => simp [closedDist, hxy]
    | path s => simp only [closedDist, hxy, absDiff_zero_right]; omega
    | copy k c => simp only [closedDist, hxy, absDiff_zero_left]; omega
  · -- path t1, path t2
    rename_i t1 t2
    cases u with
    | z1 => simp [closedDist]; omega
    | z2 => simp [closedDist]; omega
    | path s => exact absDiff_step s.1 t1.1 t2.1 hxy
    | copy k c =>
      simp only [closedDist]
      have hs := absDiff_step (10 + 20 * k.1) t1.1 t2.1 hxy
      rw [absDiff_symm (10 + 20 * k.1) t2.1, absDiff_symm (10 + 20 * k.1) t1.1] at hs
      omega
  · -- path t, copy i v
    rename_i t i v
    rcases hxy with ⟨ht, hrv⟩
    subst ht
    cases u with
    | z1 =>
      simp only [closedDist, attachPos_val]
      have := d_lip r r v.1 hrv
      rw [valid_diag B d hv r] at this
      omega
    | z2 =>
      simp only [closedDist, attachPos_val]
      have := d_lip r r v.1 hrv
      rw [valid_diag B d hv r] at this
      omega
    | path s =>
      simp only [closedDist, attachPos_val]
      have := d_lip r r v.1 hrv
      rw [valid_diag B d hv r] at this
      omega
    | copy k c =>
      simp only [closedDist, attachPos_val]
      by_cases hki : k = i
      · subst hki
        simp only [ite_true]
        have h1 := d_lip c.1 r v.1 hrv
        have h2 := d_symm c.1 r
        rw [absDiff_self]
        omega
      · simp only [hki, ite_false]
        have h1 := d_lip r r v.1 hrv
        have h2 := valid_diag B d hv r
        have h3 := d_symm c.1 r
        have h4 := absDiff_symm (10 + 20 * k.1) (10 + 20 * i.1)
        omega
  · -- copy i u0, path t
    rename_i i u0 t
    rcases hxy with ⟨ht, hru⟩
    subst ht
    cases u with
    | z1 =>
      simp only [closedDist, attachPos_val]
      have := d_lip r r u0.1 hru
      rw [valid_diag B d hv r] at this
      omega
    | z2 =>
      simp only [closedDist, attachPos_val]
      have := d_lip r r u0.1 hru
      rw [valid_diag B d hv r] at this
      omega
    | path s =>
      simp only [closedDist, attachPos_val]
      have := d_lip r r u0.1 hru
      rw [valid_diag B d hv r] at this
      omega
    | copy k c =>
      simp only [closedDist, attachPos_val]
      by_cases hki : k = i
      · subst hki
        simp only [ite_true]
        have h1 := d_lip c.1 u0.1 r (by rw [B.symmB]; exact hru)
        have h2 := d_symm c.1 r
        rw [absDiff_self]
        omega
      · simp only [hki, ite_false]
        have h1 := d_lip r r u0.1 hru
        have h2 := valid_diag B d hv r
        have h3 := d_symm c.1 r
        have h4 := absDiff_symm (10 + 20 * k.1) (10 + 20 * i.1)
        omega
  · -- copy i u0, copy j v0
    rename_i i u0 j v0
    rcases hxy with ⟨hij, huv⟩
    subst hij
    cases u with
    | z1 =>
      simp only [closedDist]
      have := d_lip r u0.1 v0.1 huv
      omega
    | z2 =>
      simp only [closedDist]
      have := d_lip r u0.1 v0.1 huv
      omega
    | path s =>
      simp only [closedDist]
      have := d_lip r u0.1 v0.1 huv
      omega
    | copy k c =>
      simp only [closedDist]
      by_cases hki : k = i
      · subst hki
        simp only [ite_true]
        exact d_lip c.1 u0.1 v0.1 huv
      · simp only [hki, ite_false]
        have := d_lip r u0.1 v0.1 huv
        omega

theorem chainDist_eq {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph)
    (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph B r)) (u v : ChainV m1 h r) :
    dist (ChainGraph B r) hc u v = closedDist d u v := by
  apply Nat.le_antisymm
  · -- Upper bound: construct explicit walks / triangle inequality
    have d_lift : ∀ (i : Fin (m1 + 1)) (a b : Fin h),
        dist (ChainGraph B r) hc (liftCopy i a) (liftCopy i b) ≤ d a b := by
      intro i a b
      obtain ⟨w, hw⟩ := dist_spec B.toSimpleGraph hcH a b
      have hle := dist_le_walk (ChainGraph B r) hc (liftWalk B r i w)
      rw [length_liftWalk, hw, hd] at hle
      exact hle
    have d_path : ∀ t1 t2 : Fin (20 * m1 + 11),
        dist (ChainGraph B r) hc (.path t1) (.path t2) ≤ absDiff t1.1 t2.1 := by
      intro t1 t2
      have hle := dist_le_walk (ChainGraph B r) hc (pathWalk B r t1 t2).1
      rw [(pathWalk B r t1 t2).2] at hle
      exact hle
    have d_z1_0 : dist (ChainGraph B r) hc .z1 (.path (pZero m1)) ≤ 1 :=
      dist_adj_le_one (ChainGraph B r) hc (pZero_val m1)
    have d_z2_0 : dist (ChainGraph B r) hc .z2 (.path (pZero m1)) ≤ 1 :=
      dist_adj_le_one (ChainGraph B r) hc (pZero_val m1)
    have d_0_z1 : dist (ChainGraph B r) hc (.path (pZero m1)) .z1 ≤ 1 := by
      rw [dist_symm]; exact d_z1_0
    have d_0_z2 : dist (ChainGraph B r) hc (.path (pZero m1)) .z2 ≤ 1 := by
      rw [dist_symm]; exact d_z2_0
    have d_pi_copy : ∀ (i : Fin (m1 + 1)) (x : { u : Fin h // u ≠ r }),
        dist (ChainGraph B r) hc (.path (attachPos m1 i)) (.copy i x) ≤ d r x.1 := by
      intro i x
      have h1 := d_lift i r x.1
      rw [liftCopy_root, liftCopy_ne] at h1
      exact h1
    have d_copy_pi : ∀ (i : Fin (m1 + 1)) (x : { u : Fin h // u ≠ r }),
        dist (ChainGraph B r) hc (.copy i x) (.path (attachPos m1 i)) ≤ d r x.1 := by
      intro i x
      rw [dist_symm]; exact d_pi_copy i x
    cases u <;> cases v <;> simp only [closedDist]
    · rw [dist_self]; exact Nat.le_refl 0
    · have h1 := dist_triangle (ChainGraph B r) hc .z1 (.path (pZero m1)) .z2; omega
    · rename_i t
      have h1 := dist_triangle (ChainGraph B r) hc .z1 (.path (pZero m1)) (.path t)
      have h2 := d_path (pZero m1) t
      rw [pZero_val, absDiff_zero_left] at h2
      omega
    · rename_i i x
      have h1 := dist_triangle (ChainGraph B r) hc .z1 (.path (attachPos m1 i)) (.copy i x)
      have h2 := dist_triangle (ChainGraph B r) hc .z1 (.path (pZero m1)) (.path (attachPos m1 i))
      have h3 := d_path (pZero m1) (attachPos m1 i)
      rw [pZero_val, attachPos_val, absDiff_zero_left] at h3
      have h4 := d_pi_copy i x
      omega
    · have h1 := dist_triangle (ChainGraph B r) hc .z2 (.path (pZero m1)) .z1; omega
    · rw [dist_self]; exact Nat.le_refl 0
    · rename_i t
      have h1 := dist_triangle (ChainGraph B r) hc .z2 (.path (pZero m1)) (.path t)
      have h2 := d_path (pZero m1) t
      rw [pZero_val, absDiff_zero_left] at h2
      omega
    · rename_i i x
      have h1 := dist_triangle (ChainGraph B r) hc .z2 (.path (attachPos m1 i)) (.copy i x)
      have h2 := dist_triangle (ChainGraph B r) hc .z2 (.path (pZero m1)) (.path (attachPos m1 i))
      have h3 := d_path (pZero m1) (attachPos m1 i)
      rw [pZero_val, attachPos_val, absDiff_zero_left] at h3
      have h4 := d_pi_copy i x
      omega
    · rename_i t
      have h1 := dist_triangle (ChainGraph B r) hc (.path t) (.path (pZero m1)) .z1
      have h2 := d_path t (pZero m1)
      rw [pZero_val, absDiff_zero_right] at h2
      omega
    · rename_i t
      have h1 := dist_triangle (ChainGraph B r) hc (.path t) (.path (pZero m1)) .z2
      have h2 := d_path t (pZero m1)
      rw [pZero_val, absDiff_zero_right] at h2
      omega
    · rename_i t1 t2
      exact d_path t1 t2
    · rename_i t i x
      have h1 := dist_triangle (ChainGraph B r) hc (.path t) (.path (attachPos m1 i)) (.copy i x)
      have h2 := d_path t (attachPos m1 i)
      have h3 := d_pi_copy i x
      rw [attachPos_val] at h2
      omega
    · rename_i i x
      have h1 := dist_triangle (ChainGraph B r) hc (.copy i x) (.path (attachPos m1 i)) .z1
      have h2 := dist_triangle (ChainGraph B r) hc (.path (attachPos m1 i)) (.path (pZero m1)) .z1
      have h3 := d_path (attachPos m1 i) (pZero m1)
      rw [pZero_val, attachPos_val, absDiff_zero_right] at h3
      have h4 := d_copy_pi i x
      omega
    · rename_i i x
      have h1 := dist_triangle (ChainGraph B r) hc (.copy i x) (.path (attachPos m1 i)) .z2
      have h2 := dist_triangle (ChainGraph B r) hc (.path (attachPos m1 i)) (.path (pZero m1)) .z2
      have h3 := d_path (attachPos m1 i) (pZero m1)
      rw [pZero_val, attachPos_val, absDiff_zero_right] at h3
      have h4 := d_copy_pi i x
      omega
    · rename_i i x t
      have h1 := dist_triangle (ChainGraph B r) hc (.copy i x) (.path (attachPos m1 i)) (.path t)
      have h2 := d_path (attachPos m1 i) t
      have h3 := d_copy_pi i x
      rw [attachPos_val, absDiff_symm] at h2
      omega
    · rename_i i x j y
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have h1 := d_lift i x.1 y.1
        rw [liftCopy_ne, liftCopy_ne] at h1
        exact h1
      · simp only [hij, ite_false]
        have h1 := dist_triangle (ChainGraph B r) hc (.copy i x) (.path (attachPos m1 i)) (.copy j y)
        have h2 := dist_triangle (ChainGraph B r) hc (.path (attachPos m1 i)) (.path (attachPos m1 j)) (.copy j y)
        have h3 := d_path (attachPos m1 i) (attachPos m1 j)
        rw [attachPos_val, attachPos_val] at h3
        have h4 := d_copy_pi i x
        have h5 := d_pi_copy j y
        have hsym : d x.1 r = d r x.1 := by rw [← hd x.1 r, ← hd r x.1, dist_symm]
        omega
  · -- Lower bound: closedDist u is 0 at u and 1-Lipschitz on edges
    exact dist_ge_of_lipschitz (ChainGraph B r) hc (fun w => closedDist d u w)
      (closedDist_diag d hv u) (fun x y hxy => closedDist_lip d hv hcH hd u x y hxy) v

-- ============================================================================
-- Section 4: Generic Lower Bounds on ChainGraph
-- ============================================================================

-- Helper lemmas on List.count, List.filter, List.Perm / MultisetEq
theorem multisetEq_of_map_eq {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x = g x) : MultisetEq (L.map f) (L.map g) := by
  intro c
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons]
    have ha : f a = g a := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [ha, ht]

theorem count_append (a b : List Nat) (x : Nat) :
    (a ++ b).count x = a.count x + b.count x := by
  induction a with
  | nil => simp
  | cons h t ih =>
    simp only [List.cons_append, List.count_cons, ih]
    omega

theorem multisetEq_filter_split {α : Type} (L : List α) (p : α → Bool) (f g : α → Nat)
    (hp : MultisetEq ((L.filter p).map f) ((L.filter p).map g))
    (hnp : MultisetEq ((L.filter (fun x => !p x)).map f) ((L.filter (fun x => !p x)).map g)) :
    MultisetEq (L.map f) (L.map g) := by
  intro c
  have splitCount : ∀ (fn : α → Nat) (xs : List α),
      (xs.map fn).count c = ((xs.filter p).map fn).count c + ((xs.filter (fun x => !p x)).map fn).count c := by
    intro fn xs
    induction xs with
    | nil => rfl
    | cons a t ih =>
      by_cases hpa : p a = true
      · simp only [List.map_cons, List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
          List.count_cons, ih]
        omega
      · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
        simp only [List.map_cons, List.filter_cons, hpf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
          List.count_cons, ih]
        omega
  rw [splitCount f L, splitCount g L, hp c, hnp c]

theorem multisetEq_swap_pair {α : Type} (f : α → Nat) (a b : α) :
    MultisetEq ([a, b].map f) ([b, a].map f) := by
  intro c
  simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil]
  omega

-- Disjoint partition counting over List
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_const_le (n c : Nat) (f : Fin n → Nat) (hf : ∀ i, c ≤ f i) :
    n * c ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf ⟨n, Nat.lt_succ_self n⟩
    rw [Nat.succ_mul]
    omega

theorem sumFin_step_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_indicator (n : Nat) (j : Fin n) :
    sumFin n (fun i => if i == j then 1 else 0) = 1 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [sumFin]
    by_cases hjn : j.1 = n
    · have hj : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
      subst hj
      have hsub : ∀ i : Fin n, (i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))) = false := by
        intro i; apply beq_false_of_ne; intro h
        have hv : i.1 = n := congrArg Fin.val h
        have := i.2; omega
      have heq : (fun i : Fin n => if i.castSucc == (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) then 1 else 0) =
          (fun _ : Fin n => 0) := by
        funext i; rw [hsub i]; rfl
      rw [heq, sumFin_zero]
      simp
    · have hlt : j.1 < n := by have := j.2; omega
      let y : Fin n := ⟨j.1, hlt⟩
      have hj : j = y.castSucc := Fin.ext rfl
      rw [hj]
      have hlast : (⟨n, Nat.lt_succ_self n⟩ == y.castSucc) = false := by
        apply beq_false_of_ne; intro h
        have hv : n = y.1 := congrArg Fin.val h
        omega
      have hsub : ∀ i : Fin n, (i.castSucc == y.castSucc) = (i == y) := by
        intro i
        by_cases h : i = y
        · subst h; simp
        · have h1 : i.castSucc ≠ y.castSucc := fun hc =>
            h (Fin.ext (congrArg (Fin.val (n := n + 1)) hc))
          rw [beq_false_of_ne h1, beq_false_of_ne h]
      simp only [hlast, Bool.false_eq_true, ite_false]
      have heq : (fun i : Fin n => if i.castSucc == y.castSucc then 1 else 0) =
          (fun i : Fin n => if i == y then 1 else 0) := by
        funext i
        by_cases h : i = y
        · subst h; simp
        · have h1 : i.castSucc ≠ y.castSucc := fun hc =>
            h (Fin.ext (congrArg (Fin.val (n := n + 1)) hc))
          rw [beq_false_of_ne h1, beq_false_of_ne h]
      rw [heq, ih y]

def isZ {m1 h : Nat} {r : Fin h} : ChainV m1 h r → Bool
  | .z1 => true
  | .z2 => true
  | _ => false

def isInCopy {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) : ChainV m1 h r → Bool
  | .copy j _ => i == j
  | _ => false

theorem length_ge_z_plus_copies {m1 h : Nat} {r : Fin h} (S : List (ChainV m1 h r)) :
    (S.filter isZ).length + sumFin (m1 + 1) (fun i => (S.filter (isInCopy i)).length) ≤ S.length := by
  induction S with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    have hz : sumFin (m1 + 1) (fun _ => 0) = 0 := by
      generalize m1 + 1 = k
      induction k with
      | zero => rfl
      | succ k ihk => simp [sumFin, ihk]
    omega
  | cons a t ih =>
    simp only [List.length_cons, List.filter_cons]
    cases a with
    | z1 =>
      simp only [isZ, isInCopy, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
      omega
    | z2 =>
      simp only [isZ, isInCopy, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
      omega
    | path _ =>
      simp only [isZ, isInCopy, Bool.false_eq_true, ite_false]
      omega
    | copy j u =>
      simp only [isZ, isInCopy, Bool.false_eq_true, ite_false]
      have hmap : (fun i : Fin (m1 + 1) =>
          (if (i == j) = true then .copy j u :: t.filter (isInCopy i) else t.filter (isInCopy i)).length) =
          (fun i => (t.filter (isInCopy i)).length + (if i == j then 1 else 0)) := by
        funext i
        by_cases hij : (i == j) = true
        · simp [hij]
        · simp [hij]
      change (t.filter isZ).length +
          sumFin (m1 + 1) (fun i =>
            (if (i == j) = true then .copy j u :: t.filter (isInCopy i) else t.filter (isInCopy i)).length) ≤
          t.length + 1
      rw [hmap, sumFin_step_add, sumFin_indicator]
      omega

theorem twin_leaves_forced_v {m1 h : Nat} (B : BoolGraph h) (r : Fin h)
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (S : List (ChainV m1 h r)) (hres : IsMultisetResolvingSet (ChainGraph B r) hc S) :
    1 ≤ (S.filter isZ).length := by
  apply Classical.byContradiction
  intro hlt
  have h0 : S.filter isZ = [] := match hf : S.filter isZ with
    | [] => rfl
    | _ :: _ => False.elim (hlt (by rw [hf]; exact Nat.succ_le_succ (Nat.zero_le _)))
  have hno : ∀ s ∈ S, s ≠ .z1 ∧ s ≠ .z2 := by
    intro s hs
    have hns : isZ s = false := by
      cases hiz : isZ s with
      | false => rfl
      | true =>
        have hmem : s ∈ S.filter isZ := List.mem_filter.mpr ⟨hs, hiz⟩
        rw [h0] at hmem
        exact False.elim (List.not_mem_nil hmem)
    cases s with
    | z1 => simp [isZ] at hns
    | z2 => simp [isZ] at hns
    | path _ => exact And.intro (fun h => nomatch h) (fun h => nomatch h)
    | copy _ _ => exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  have heq : MultisetEq (S.map (dist (ChainGraph B r) hc .z1))
      (S.map (dist (ChainGraph B r) hc .z2)) := by
    apply multisetEq_of_map_eq
    intro s hs
    rw [chainDist_eq d hv hcH hd hc .z1 s, chainDist_eq d hv hcH hd hc .z2 s]
    obtain ⟨h1, h2⟩ := hno s hs
    cases s with
    | z1 => exact False.elim (h1 rfl)
    | z2 => exact False.elim (h2 rfl)
    | path t => rfl
    | copy i x => rfl
  have hz := hres.2 .z1 .z2 heq
  cases hz

theorem twin_leaves_forced_e {m1 h : Nat} (B : BoolGraph h) (r : Fin h)
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (S : List (ChainV m1 h r)) (hres : IsEdgeMultisetResolvingSet (ChainGraph B r) hc S) :
    1 ≤ (S.filter isZ).length := by
  apply Classical.byContradiction
  intro hlt
  have h0 : S.filter isZ = [] := match hf : S.filter isZ with
    | [] => rfl
    | _ :: _ => False.elim (hlt (by rw [hf]; exact Nat.succ_le_succ (Nat.zero_le _)))
  have hno : ∀ s ∈ S, s ≠ .z1 ∧ s ≠ .z2 := by
    intro s hs
    have hns : isZ s = false := by
      cases hiz : isZ s with
      | false => rfl
      | true =>
        have hmem : s ∈ S.filter isZ := List.mem_filter.mpr ⟨hs, hiz⟩
        rw [h0] at hmem
        exact False.elim (List.not_mem_nil hmem)
    cases s with
    | z1 => simp [isZ] at hns
    | z2 => simp [isZ] at hns
    | path _ => exact And.intro (fun h => nomatch h) (fun h => nomatch h)
    | copy _ _ => exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  let e1 : Edge (ChainGraph B r) := Edge.mk (V := ChainV m1 h r) (.path (pZero m1)) .z1 (pZero_val m1)
  let e2 : Edge (ChainGraph B r) := Edge.mk (V := ChainV m1 h r) (.path (pZero m1)) .z2 (pZero_val m1)
  have heq : MultisetEq (S.map (edgeDist (ChainGraph B r) hc e1))
      (S.map (edgeDist (ChainGraph B r) hc e2)) := by
    apply multisetEq_of_map_eq
    intro s hs
    change min (dist (ChainGraph B r) hc (.path (pZero m1)) s) (dist (ChainGraph B r) hc .z1 s) =
           min (dist (ChainGraph B r) hc (.path (pZero m1)) s) (dist (ChainGraph B r) hc .z2 s)
    rw [chainDist_eq d hv hcH hd hc (.path (pZero m1)) s,
        chainDist_eq d hv hcH hd hc .z1 s,
        chainDist_eq d hv hcH hd hc .z2 s]
    obtain ⟨h1, h2⟩ := hno s hs
    cases s with
    | z1 => exact False.elim (h1 rfl)
    | z2 => exact False.elim (h2 rfl)
    | path t => rfl
    | copy i x => rfl
  have hsame : e1 = e2 := hres.2 e1 e2 heq
  -- e1 and e2 are distinct edges
  have hne : e1 ≠ e2 := by
    intro heq_e
    let isZ1 : Edge (ChainGraph (m1 := m1) B r) → Prop :=
      Quot.lift (fun p => p.u = .z1 ∨ p.v = .z1) (fun p q hpq => propext (by
        rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact or_comm))
    have htrue : isZ1 e1 := Or.inr rfl
    rw [heq_e] at htrue
    rcases htrue with h | h <;> cases h
  exact hne hsame

-- Extract Fin h vertices inside copy i
def extractCopy {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) : ChainV m1 h r → Option (Fin h)
  | .copy j u => if i = j then some u.1 else none
  | _ => none

def copyVerts {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) (S : List (ChainV m1 h r)) : List (Fin h) :=
  (S.filter (isInCopy i)).filterMap (extractCopy i)

theorem copyVerts_length {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) (S : List (ChainV m1 h r)) :
    (copyVerts i S).length = (S.filter (isInCopy i)).length := by
  unfold copyVerts
  induction S with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : isInCopy i a = true
    · simp only [List.filter_cons, ha, ite_true, List.filterMap_cons]
      cases a with
      | copy j u =>
        simp only [isInCopy, beq_iff_eq] at ha
        subst ha
        simp only [extractCopy, ite_true, List.length_cons]
        rw [ih]
      | z1 => simp [isInCopy] at ha
      | z2 => simp [isInCopy] at ha
      | path _ => simp [isInCopy] at ha
    · have haf : isInCopy i a = false := Bool.eq_false_iff.mpr ha
      simp only [List.filter_cons, haf, Bool.false_eq_true, ite_false]
      exact ih

theorem copyVerts_nodup {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1)) (S : List (ChainV m1 h r))
    (hnd : S.Nodup) : (copyVerts i S).Nodup := by
  unfold copyVerts
  induction S with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    cases hnd with | cons hnt hnd_t =>
    have ih' := ih hnd_t
    by_cases ha : isInCopy i a = true
    · simp only [List.filter_cons, ha, ite_true, List.filterMap_cons]
      cases a with
      | copy j u =>
        simp only [isInCopy, beq_iff_eq] at ha
        subst ha
        simp only [extractCopy, ite_true, List.nodup_cons]
        refine ⟨?_, ih'⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        obtain ⟨s, hs_filt, hs_ex⟩ := hmem
        have hs_mem := (List.mem_filter.mp hs_filt).1
        cases s with
        | copy k w =>
          simp only [extractCopy] at hs_ex
          split at hs_ex
          · rename_i hik
            injection hs_ex with hwu
            have hku : w = u := Subtype.ext hwu
            subst hik; subst hku
            exact hnt _ hs_mem rfl
          · contradiction
        | z1 => simp [extractCopy] at hs_ex
        | z2 => simp [extractCopy] at hs_ex
        | path _ => simp [extractCopy] at hs_ex
      | z1 => simp [isInCopy] at ha
      | z2 => simp [isInCopy] at ha
      | path _ => simp [isInCopy] at ha
    · have haf : isInCopy i a = false := Bool.eq_false_iff.mpr ha
      simp only [List.filter_cons, haf, Bool.false_eq_true, ite_false]
      exact ih'

theorem copyVerts_ne_root {m1 h : Nat} {r : Fin h} (i : Fin (m1 + 1))
    (S : List (ChainV m1 h r)) (u : Fin h) (hu : u ∈ copyVerts i S) : u ≠ r := by
  unfold copyVerts at hu
  rw [List.mem_filterMap] at hu
  obtain ⟨s, _, hs⟩ := hu
  cases s with
  | copy j w =>
    simp only [extractCopy] at hs
    split at hs
    · injection hs with hwu; rw [← hwu]; exact w.2
    · contradiction
  | z1 => simp [extractCopy] at hs
  | z2 => simp [extractCopy] at hs
  | path _ => simp [extractCopy] at hs

theorem map_copyVerts_eq {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (i : Fin (m1 + 1)) (S : List (ChainV m1 h r)) (x : Fin h) :
    (S.filter (isInCopy i)).map (dist (ChainGraph B r) hc (liftCopy i x)) =
    (copyVerts i S).map (d x) := by
  unfold copyVerts
  induction S with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : isInCopy i a = true
    · simp only [List.filter_cons, ha, ite_true, List.map_cons, List.filterMap_cons]
      cases a with
      | copy j u =>
        simp only [isInCopy, beq_iff_eq] at ha
        subst ha
        simp only [extractCopy, ite_true, List.map_cons]
        rw [List.cons.injEq]
        refine ⟨?_, ih⟩
        rw [chainDist_eq d hv hcH hd hc]
        unfold liftCopy
        by_cases hxr : x = r
        · subst hxr
          simp [closedDist, attachPos_val, absDiff_self]
        · simp [hxr, closedDist]
      | z1 => simp [isInCopy] at ha
      | z2 => simp [isInCopy] at ha
      | path _ => simp [isInCopy] at ha
    · have haf : isInCopy i a = false := Bool.eq_false_iff.mpr ha
      simp only [List.filter_cons, haf, Bool.false_eq_true, ite_false]
      exact ih

theorem dist_liftCopy_outside {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (i : Fin (m1 + 1)) (x : Fin h) (s : ChainV m1 h r) (hns : isInCopy i s = false) :
    dist (ChainGraph B r) hc (liftCopy i x) s =
    d x r + dist (ChainGraph B r) hc (.path (attachPos m1 i)) s := by
  rw [chainDist_eq d hv hcH hd hc, chainDist_eq d hv hcH hd hc]
  have d_symm : ∀ a b, d a b = d b a := fun a b => by
    rw [← hd a b, ← hd b a, dist_symm]
  by_cases hxr : x = r
  · rw [hxr, liftCopy_root, valid_diag B d hv r, Nat.zero_add]
  · simp only [liftCopy, hxr, dite_false]
    cases s with
    | z1 => simp [closedDist, attachPos_val, d_symm x r]; omega
    | z2 => simp [closedDist, attachPos_val, d_symm x r]; omega
    | path t => simp [closedDist, attachPos_val, absDiff_symm, d_symm x r]; omega
    | copy j y =>
      simp only [isInCopy] at hns
      have hij : i ≠ j := fun h => by rw [h, beq_self_eq_true] at hns; cases hns
      simp [closedDist, attachPos_val, hij, Nat.add_assoc]

theorem copy_forced_v_of_check {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (hbound : ∀ x y : Fin h, d x y < h)
    (k : Nat) (hcheck : ∀ L : List (Fin h), L.Nodup → L.length ≤ k → (∀ u ∈ L, u ≠ r) →
      hasVertexCollisionB d r L = true)
    (S : List (ChainV m1 h r)) (hnd : S.Nodup)
    (hres : IsMultisetResolvingSet (ChainGraph B r) hc S)
    (i : Fin (m1 + 1)) : k + 1 ≤ (S.filter (isInCopy i)).length := by
  apply Classical.byContradiction
  intro hlt
  have hle : (copyVerts i S).length ≤ k := by
    rw [copyVerts_length]; omega
  have hcol := hcheck (copyVerts i S) (copyVerts_nodup i S hnd) hle (copyVerts_ne_root i S)
  unfold hasVertexCollisionB at hcol
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hcol
  obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy
  rcases hy with ⟨⟨hxy_lt, hdr⟩, hmeq⟩
  have hxy_ne : x ≠ y := fun h => by subst h; exact Nat.lt_irrefl _ hxy_lt
  have hmeq_d : MultisetEq ((copyVerts i S).map (d x)) ((copyVerts i S).map (d y)) := by
    apply meqB_sound _ _ hmeq
    · intro c hc_mem
      rw [List.mem_map] at hc_mem
      obtain ⟨w, _, hw⟩ := hc_mem; rw [← hw]; exact hbound x w
    · intro c hc_mem
      rw [List.mem_map] at hc_mem
      obtain ⟨w, _, hw⟩ := hc_mem; rw [← hw]; exact hbound y w
  have hm_in : MultisetEq ((S.filter (isInCopy i)).map (dist (ChainGraph B r) hc (liftCopy i x)))
      ((S.filter (isInCopy i)).map (dist (ChainGraph B r) hc (liftCopy i y))) := by
    rw [map_copyVerts_eq d hv hcH hd hc i S x, map_copyVerts_eq d hv hcH hd hc i S y]
    exact hmeq_d
  have hm_out : MultisetEq ((S.filter (fun s => !isInCopy i s)).map (dist (ChainGraph B r) hc (liftCopy i x)))
      ((S.filter (fun s => !isInCopy i s)).map (dist (ChainGraph B r) hc (liftCopy i y))) := by
    apply multisetEq_of_map_eq
    intro s hs
    have hns : isInCopy i s = false := by
      have := (List.mem_filter.mp hs).2
      simpa using this
    rw [dist_liftCopy_outside d hv hcH hd hc i x s hns,
        dist_liftCopy_outside d hv hcH hd hc i y s hns, hdr]
  have hm_all := multisetEq_filter_split S (isInCopy i)
    (dist (ChainGraph B r) hc (liftCopy i x)) (dist (ChainGraph B r) hc (liftCopy i y))
    hm_in hm_out
  have h_eq := hres.2 (liftCopy i x) (liftCopy i y) hm_all
  -- Contradicts x ≠ y since liftCopy i is injective
  have hinj : x = y := by
    by_cases hxr : x = r <;> by_cases hyr : y = r <;> simp [liftCopy, hxr, hyr] at h_eq
    · exact hxr.trans hyr.symm
    · exact h_eq
  exact hxy_ne hinj

-- Edge lower bound on copy i
def liftEdge {m1 h : Nat} (B : BoolGraph h) (r : Fin h) (i : Fin (m1 + 1))
    (e : Fin h × Fin h) (he : B.adjB e.1 e.2 = true) : Edge (ChainGraph (m1 := m1) B r) :=
  Edge.mk (liftCopy i e.1) (liftCopy i e.2) ((chainAdj_lift B r i e.1 e.2).mpr he)

theorem map_copyVerts_edge_eq {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (i : Fin (m1 + 1)) (S : List (ChainV m1 h r))
    (e : Fin h × Fin h) (he : B.adjB e.1 e.2 = true) :
    (S.filter (isInCopy i)).map (edgeDist (ChainGraph B r) hc (liftEdge B r i e he)) =
    (copyVerts i S).map (edgeDistFn d e) := by
  unfold copyVerts
  induction S with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : isInCopy i a = true
    · simp only [List.filter_cons, ha, ite_true, List.map_cons, List.filterMap_cons]
      cases a with
      | copy j u =>
        simp only [isInCopy, beq_iff_eq] at ha
        subst ha
        simp only [extractCopy, ite_true, List.map_cons]
        rw [List.cons.injEq]
        refine ⟨?_, ih⟩
        simp only [liftEdge, edgeDist_mk, edgeDistFn]
        rw [chainDist_eq d hv hcH hd hc, chainDist_eq d hv hcH hd hc]
        have hstep : ∀ x : Fin h,
            closedDist (m1 := m1) d (liftCopy i x) (.copy i u) = d x u.1 := by
          intro x
          unfold liftCopy
          by_cases hxr : x = r
          · subst hxr; simp [closedDist, attachPos_val, absDiff_self]
          · simp [hxr, closedDist]
        rw [hstep e.1, hstep e.2]
      | z1 => simp [isInCopy] at ha
      | z2 => simp [isInCopy] at ha
      | path _ => simp [isInCopy] at ha
    · have haf : isInCopy i a = false := Bool.eq_false_iff.mpr ha
      simp only [List.filter_cons, haf, Bool.false_eq_true, ite_false]
      exact ih

theorem edgeDist_liftEdge_outside {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (i : Fin (m1 + 1)) (e : Fin h × Fin h) (he : B.adjB e.1 e.2 = true)
    (s : ChainV m1 h r) (hns : isInCopy i s = false) :
    edgeDist (ChainGraph B r) hc (liftEdge B r i e he) s =
    edgeDistFn d e r + dist (ChainGraph B r) hc (.path (attachPos m1 i)) s := by
  simp only [liftEdge, edgeDist_mk, edgeDistFn]
  rw [dist_liftCopy_outside d hv hcH hd hc i e.1 s hns,
      dist_liftCopy_outside d hv hcH hd hc i e.2 s hns]
  omega

theorem liftEdge_ne_of_not_same {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (i : Fin (m1 + 1)) (e1 e2 : Fin h × Fin h)
    (he1 : B.adjB e1.1 e1.2 = true) (he2 : B.adjB e2.1 e2.2 = true)
    (hne : sameEdgePair e1 e2 = false) :
    liftEdge B r i e1 he1 ≠ liftEdge B r i e2 he2 := by
  intro heq
  let hasLift (a b : Fin h) : Edge (ChainGraph (m1 := m1) B r) → Prop :=
    Quot.lift (fun p => (p.u = liftCopy i a ∧ p.v = liftCopy i b) ∨
                        (p.u = liftCopy i b ∧ p.v = liftCopy i a))
      (fun p q hpq => propext (by
        rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]
          exact ⟨fun h => by rcases h with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩,
                 fun h => by rcases h with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩⟩))
  have h1 : hasLift e1.1 e1.2 (liftEdge B r i e1 he1) := Or.inl ⟨rfl, rfl⟩
  rw [heq] at h1
  have inj : ∀ x y : Fin h, liftCopy (m1 := m1) (r := r) i x = liftCopy i y → x = y := by
    intro x y hxy
    by_cases hxr : x = r <;> by_cases hyr : y = r <;> simp [liftCopy, hxr, hyr] at hxy
    · exact hxr.trans hyr.symm
    · exact hxy
  simp only [hasLift, liftEdge, Edge.mk] at h1
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' := inj _ _ ha
    have hb' := inj _ _ hb
    simp [sameEdgePair, ha', hb'] at hne
  · have ha' := inj _ _ ha
    have hb' := inj _ _ hb
    simp [sameEdgePair, ha', hb'] at hne

theorem copy_forced_e_of_check {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (hbound : ∀ x y : Fin h, d x y < h)
    (edges : List (Fin h × Fin h))
    (hedges : ∀ e ∈ edges, B.adjB e.1 e.2 = true)
    (k : Nat) (hcheck : ∀ L : List (Fin h), L.Nodup → L.length ≤ k → (∀ u ∈ L, u ≠ r) →
      hasEdgeCollisionB d edges r L = true)
    (S : List (ChainV m1 h r)) (hnd : S.Nodup)
    (hres : IsEdgeMultisetResolvingSet (ChainGraph B r) hc S)
    (i : Fin (m1 + 1)) : k + 1 ≤ (S.filter (isInCopy i)).length := by
  apply Classical.byContradiction
  intro hlt
  have hle : (copyVerts i S).length ≤ k := by
    rw [copyVerts_length]; omega
  have hcol := hcheck (copyVerts i S) (copyVerts_nodup i S hnd) hle (copyVerts_ne_root i S)
  unfold hasEdgeCollisionB at hcol
  obtain ⟨e1, he1_mem, he1⟩ := List.any_eq_true.mp hcol
  obtain ⟨e2, he2_mem, he2⟩ := List.any_eq_true.mp he1
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at he2
  rcases he2 with ⟨⟨hsame, hdr⟩, hmeq⟩
  have hbe1 := hedges e1 he1_mem
  have hbe2 := hedges e2 he2_mem
  have hmeq_d : MultisetEq ((copyVerts i S).map (edgeDistFn d e1))
      ((copyVerts i S).map (edgeDistFn d e2)) := by
    apply meqB_sound _ _ hmeq
    · intro c hc_mem
      rw [List.mem_map] at hc_mem
      obtain ⟨w, _, hw⟩ := hc_mem; rw [← hw]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hbound e1.1 w)
    · intro c hc_mem
      rw [List.mem_map] at hc_mem
      obtain ⟨w, _, hw⟩ := hc_mem; rw [← hw]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hbound e2.1 w)
  have hm_in : MultisetEq ((S.filter (isInCopy i)).map (edgeDist (ChainGraph B r) hc (liftEdge B r i e1 hbe1)))
      ((S.filter (isInCopy i)).map (edgeDist (ChainGraph B r) hc (liftEdge B r i e2 hbe2))) := by
    rw [map_copyVerts_edge_eq d hv hcH hd hc i S e1 hbe1,
        map_copyVerts_edge_eq d hv hcH hd hc i S e2 hbe2]
    exact hmeq_d
  have hm_out : MultisetEq ((S.filter (fun s => !isInCopy i s)).map (edgeDist (ChainGraph B r) hc (liftEdge B r i e1 hbe1)))
      ((S.filter (fun s => !isInCopy i s)).map (edgeDist (ChainGraph B r) hc (liftEdge B r i e2 hbe2))) := by
    apply multisetEq_of_map_eq
    intro s hs
    have hns : isInCopy i s = false := by
      have := (List.mem_filter.mp hs).2; simpa using this
    rw [edgeDist_liftEdge_outside d hv hcH hd hc i e1 hbe1 s hns,
        edgeDist_liftEdge_outside d hv hcH hd hc i e2 hbe2 s hns, hdr]
  have hm_all := multisetEq_filter_split S (isInCopy i)
    (edgeDist (ChainGraph B r) hc (liftEdge B r i e1 hbe1))
    (edgeDist (ChainGraph B r) hc (liftEdge B r i e2 hbe2))
    hm_in hm_out
  have h_eq := hres.2 (liftEdge B r i e1 hbe1) (liftEdge B r i e2 hbe2) hm_all
  exact liftEdge_ne_of_not_same i e1 e2 hbe1 hbe2 hsame h_eq

-- ============================================================================
-- Section 5: Upper-Bound Machinery, Path Invariants, and Resolving Sets
-- ============================================================================

-- Extra finite decide facts on HPos and HNeg needed for upper bounds
def bPos : List (Fin 10) := [0, 3, 8]
def aPos : List (Fin 10) := [0, 8]
def bNeg : List (Fin 9) := [4, 0]
def aNeg : List (Fin 9) := [0, 2, 7]

theorem hPos_b_resolves :
    (finList 10).all (fun x => (finList 10).all (fun y =>
      if (dPos x 2 == dPos y 2) && meqB 10 (bPos.map (dPos x)) (bPos.map (dPos y))
      then x == y else true)) = true := by decide

theorem hPos_u_props :
    (finList 10).all (fun x =>
      if x == 2 then true else
        (1 <= dPos x 2) && (dPos x 2 <= 3) &&
        (bPos.map (dPos x)).all (fun v => v <= 5) &&
        (listRange 6).all (fun c => !meqB 10 (bPos.map (dPos x)) [c + 1, c + 2, c + 3])) = true := by decide

theorem hPos_adj_in_list :
    (finList 10).all (fun a => (finList 10).all (fun b =>
      if HPos.adjB a b then
        edgesPosList.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))
      else true)) = true := by decide

theorem hPos_a_resolves :
    edgesPosList.all (fun e1 => edgesPosList.all (fun e2 =>
      if (edgeDistFn dPos e1 2 == edgeDistFn dPos e2 2) &&
         meqB 10 (aPos.map (edgeDistFn dPos e1)) (aPos.map (edgeDistFn dPos e2))
      then e1 == e2 else true)) = true := by decide

theorem hPos_e_props :
    edgesPosList.all (fun e =>
      (edgeDistFn dPos e 2 <= 3) &&
      (aPos.map (edgeDistFn dPos e)).all (fun v => v <= 4) &&
      (listRange 6).all (fun c =>
        if meqB 10 (aPos.map (edgeDistFn dPos e)) [c + 1, c + 3] then
          (c == 0) && ((e == (2, 1)) || (e == (7, 9)))
        else true)) = true := by decide

theorem hNeg_b_resolves :
    (finList 9).all (fun x => (finList 9).all (fun y =>
      if (dNeg x 5 == dNeg y 5) && meqB 9 (bNeg.map (dNeg x)) (bNeg.map (dNeg y))
      then x == y else true)) = true := by decide

theorem hNeg_u_props :
    (finList 9).all (fun x =>
      if x == 5 then true else
        (1 <= dNeg x 5) && (dNeg x 5 <= 3) &&
        (bNeg.map (dNeg x)).all (fun v => v <= 4) &&
        (listRange 6).all (fun c =>
          if meqB 9 (bNeg.map (dNeg x)) [c + 1, c + 2] then
            (c == 0) && (x == 3)
          else true)) = true := by decide

theorem hNeg_adj_in_list :
    (finList 9).all (fun a => (finList 9).all (fun b =>
      if HNeg.adjB a b then
        edgesNegList.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))
      else true)) = true := by decide

theorem hNeg_a_resolves :
    edgesNegList.all (fun e1 => edgesNegList.all (fun e2 =>
      if (edgeDistFn dNeg e1 5 == edgeDistFn dNeg e2 5) &&
         meqB 9 (aNeg.map (edgeDistFn dNeg e1)) (aNeg.map (edgeDistFn dNeg e2))
      then e1 == e2 else true)) = true := by decide

theorem hNeg_e_props :
    edgesNegList.all (fun e =>
      (edgeDistFn dNeg e 5 <= 2) &&
      (aNeg.map (edgeDistFn dNeg e)).all (fun v => v <= 3) &&
      (listRange 6).all (fun c =>
        if meqB 9 (aNeg.map (edgeDistFn dNeg e)) [c + 2, c + 2, c + 2] then
          (c == 0) && (e == (6, 5))
        else true)) = true := by decide

-- Construct S = [.z1] ++ flatMap (copy i) Sloc
def copyList {m1 h : Nat} {r : Fin h} (Sloc : List { u : Fin h // u ≠ r })
    (i : Fin (m1 + 1)) : List (ChainV m1 h r) :=
  Sloc.map (fun u => ChainV.copy i u)

def mkResSet {m1 h : Nat} {r : Fin h} (Sloc : List { u : Fin h // u ≠ r }) :
    List (ChainV m1 h r) :=
  .z1 :: (finList (m1 + 1)).flatMap (copyList Sloc)

theorem mkResSet_ne_nil {m1 h : Nat} {r : Fin h} (Sloc : List { u : Fin h // u ≠ r }) :
    mkResSet (m1 := m1) Sloc ≠ [] := by
  simp [mkResSet]

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ n ih =>
    simp only [finList]
    have hmap : ((finList n).map Fin.castSucc).Nodup := by
      suffices h : ∀ (L : List (Fin n)), L.Nodup → (L.map Fin.castSucc).Nodup from h (finList n) ih
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons a t iht =>
        cases hL with | cons hnt hnd =>
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, iht hnd⟩
        intro hb
        rw [List.mem_map] at hb
        obtain ⟨c, hc, hcb⟩ := hb
        have hca : c = a := Fin.ext (congrArg (Fin.val (n := n + 1)) hcb)
        subst hca
        exact hnt _ hc rfl
    rw [List.nodup_append]
    refine ⟨hmap, by simp, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton] at hb
    rw [List.mem_map] at ha
    obtain ⟨c, _, hca⟩ := ha
    have hv : c.1 = n := congrArg (Fin.val (n := n + 1)) (hca.trans (heq.trans hb))
    have := c.2; omega

theorem nodup_mkResSet {m1 h : Nat} {r : Fin h} (Sloc : List { u : Fin h // u ≠ r })
    (hnd : Sloc.Nodup) : (mkResSet (m1 := m1) Sloc).Nodup := by
  unfold mkResSet
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hb
    rw [List.mem_flatMap] at hb
    obtain ⟨i, _, hi⟩ := hb
    rw [copyList, List.mem_map] at hi
    obtain ⟨u, _, hu⟩ := hi
    cases hu
  · suffices h : ∀ (is : List (Fin (m1 + 1))), is.Nodup →
        (is.flatMap (copyList (m1 := m1) Sloc)).Nodup from h (finList (m1 + 1)) (nodup_finList _)
    intro is his
    induction is with
    | nil => exact List.nodup_nil
    | cons i t ih =>
      cases his with | cons hni hnt =>
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hnt, ?_⟩
      · clear ih hnt hni
        induction Sloc with
        | nil => exact List.nodup_nil
        | cons u us ihu =>
          cases hnd with | cons hnu hnus =>
          simp only [copyList, List.map_cons, List.nodup_cons]
          refine ⟨?_, ihu hnus⟩
          intro hb
          rw [List.mem_map] at hb
          obtain ⟨w, hw, hwb⟩ := hb
          injection hwb with _ hwu
          exact hnu _ hw hwu.symm
      · intro a ha b hb heq
        rw [copyList, List.mem_map] at ha
        rw [List.mem_flatMap] at hb
        obtain ⟨u, _, hu⟩ := ha
        obtain ⟨j, hj, hjb⟩ := hb
        rw [copyList, List.mem_map] at hjb
        obtain ⟨w, _, hw⟩ := hjb
        have : ChainV.copy i u = ChainV.copy j w := hu.trans (heq.trans hw.symm)
        injection this with hij _
        exact hni j hj hij

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem length_mkResSet {m1 h : Nat} {r : Fin h} (Sloc : List { u : Fin h // u ≠ r }) :
    (mkResSet (m1 := m1) Sloc).length = 1 + (m1 + 1) * Sloc.length := by
  unfold mkResSet
  simp only [List.length_cons]
  suffices h : ∀ (is : List (Fin (m1 + 1))),
      (is.flatMap (copyList (m1 := m1) Sloc)).length = is.length * Sloc.length by
    rw [h, length_finList]; omega
  intro is
  induction is with
  | nil => simp
  | cons i t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, copyList, List.length_map,
      ih, Nat.succ_mul]
    omega

-- Counting elements in mkResSet
def countWhere {α : Type} (L : List α) (p : α → Bool) : Nat :=
  (L.filter p).length

theorem count_map_eq_countWhere {α : Type} (L : List α) (f : α → Nat) (x : Nat) :
    (L.map f).count x = (L.filter (fun a => f a == x)).length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases hfx : f a = x
    · have hbeq : (f a == x) = true := beq_iff_eq.mpr hfx
      simp only [List.map_cons, List.filter_cons, hbeq, ite_true, List.count_cons, List.length_cons, ih]
    · have hbeq : (f a == x) = false := beq_false_of_ne hfx
      simp only [List.map_cons, List.filter_cons, hbeq, Bool.false_eq_true, ite_false, List.count_cons, ih]
      omega

theorem list_sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem count_flatMap_copyList {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (is : List (Fin (m1 + 1)))
    (f : ChainV m1 h r → Nat) (x : Nat) :
    ((is.flatMap (copyList Sloc)).map f).count x =
    (Sloc.map (fun s => (is.filter (fun i => f (.copy i s) == x)).length)).sum := by
  induction is with
  | nil =>
    simp only [List.flatMap_nil, List.map_nil, List.count_nil, List.filter_nil, List.length_nil]
    induction Sloc with | nil => rfl | cons _ _ ihL => simp only [List.map_cons, List.sum_cons, ← ihL]
  | cons i t ih =>
    simp only [List.flatMap_cons, List.map_append, count_append, ih, copyList, List.map_map]
    have hhead : (List.map (f ∘ fun u => ChainV.copy i u) Sloc).count x =
        (Sloc.map (fun s => if f (.copy i s) == x then 1 else 0)).sum := by
      clear ih t
      induction Sloc with
      | nil => simp
      | cons s ts ihs =>
        simp only [List.map_cons, Function.comp_apply, List.count_cons, List.sum_cons, ihs]
        by_cases hfx : f (.copy i s) = x
        · have hb : (f (.copy i s) == x) = true := beq_iff_eq.mpr hfx
          simp [hb]; omega
        · have hb : (f (.copy i s) == x) = false := beq_false_of_ne hfx
          simp [hb]
    have htail : (Sloc.map (fun s => ((i :: t).filter (fun j => f (.copy j s) == x)).length)).sum =
        (Sloc.map (fun s => (if f (.copy i s) == x then 1 else 0) +
          (t.filter (fun j => f (.copy j s) == x)).length)).sum := by
      congr 2; funext s
      by_cases hb : (f (.copy i s) == x) = true
      · simp [hb]; omega
      · have hbf : (f (.copy i s) == x) = false := Bool.eq_false_iff.mpr hb
        simp [hbf]
    rw [hhead, htail, list_sum_map_add]

theorem count_mkResSet_map {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) (x : Nat) :
    ((mkResSet (m1 := m1) Sloc).map f).count x =
    (if f .z1 = x then 1 else 0) +
    (Sloc.map (fun s => ((finList (m1 + 1)).filter (fun i => f (.copy i s) == x)).length)).sum := by
  unfold mkResSet
  simp only [List.map_cons, List.count_cons, count_flatMap_copyList]
  by_cases hfz : f .z1 = x
  · simp [hfz]; omega
  · simp [hfz]

-- Path vertex and path edge distance multiplicity formulas
def qCount (m1 t y : Nat) : Nat :=
  ((finList (m1 + 1)).filter (fun i => absDiff t (10 + 20 * i.1) == y)).length

def edgeBaseDist (t p : Nat) : Nat :=
  min (absDiff t p) (absDiff (t + 1) p)

def qEdgeCount (m1 t y : Nat) : Nat :=
  ((finList (m1 + 1)).filter (fun i => edgeBaseDist t (10 + 20 * i.1) == y)).length

theorem qCount_pos_parity {m1 t y : Nat} (hq : 1 ≤ qCount m1 t y) :
    t % 2 = y % 2 := by
  unfold qCount at hq
  cases hf : (finList (m1 + 1)).filter (fun i => absDiff t (10 + 20 * i.1) == y) with
  | nil => rw [hf] at hq; simp at hq
  | cons i _ =>
    have hmem : i ∈ (finList (m1 + 1)).filter (fun i => absDiff t (10 + 20 * i.1) == y) := by
      rw [hf]; exact List.mem_cons_self
    have hp := beq_iff_eq.mp (List.mem_filter.mp hmem).2
    unfold absDiff at hp
    split at hp <;> omega

theorem qEdgeCount_add_two_zero (m1 t : Nat) : qEdgeCount m1 t (t + 2) = 0 := by
  unfold qEdgeCount
  cases hf : (finList (m1 + 1)).filter (fun i => edgeBaseDist t (10 + 20 * i.1) == t + 2) with
  | nil => rfl
  | cons i _ =>
    have hmem : i ∈ (finList (m1 + 1)).filter (fun i => edgeBaseDist t (10 + 20 * i.1) == t + 2) := by
      rw [hf]; exact List.mem_cons_self
    have hp := beq_iff_eq.mp (List.mem_filter.mp hmem).2
    unfold edgeBaseDist absDiff at hp
    split at hp <;> split at hp <;> omega

theorem count_path_v {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (Sloc : List { u : Fin h // u ≠ r }) (t : Fin (20 * m1 + 11)) (x : Nat) :
    ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path t))).count x =
    (if t.1 + 1 = x then 1 else 0) +
    (Sloc.map (fun s => if d r s.1 ≤ x then qCount m1 t.1 (x - d r s.1) else 0)).sum := by
  rw [count_mkResSet_map]
  congr 1
  · rw [chainDist_eq d hv hcH hd hc]
    rfl
  · congr 2
    funext s
    have hfilt : (finList (m1 + 1)).filter (fun i => dist (ChainGraph B r) hc (.path t) (.copy i s) == x) =
        if d r s.1 ≤ x then (finList (m1 + 1)).filter (fun i => absDiff t.1 (10 + 20 * i.1) == x - d r s.1) else [] := by
      by_cases hle : d r s.1 ≤ x
      · simp only [hle, ite_true]
        congr 1; funext i
        rw [chainDist_eq d hv hcH hd hc]
        simp only [closedDist]
        exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; omega)
      · simp only [hle, ite_false]
        induction (finList (m1 + 1)) with
        | nil => rfl
        | cons j jt ihj =>
          have hne : (dist (ChainGraph B r) hc (.path t) (.copy j s) == x) = false := by
            apply beq_false_of_ne
            rw [chainDist_eq d hv hcH hd hc]
            simp only [closedDist]
            omega
          simp only [List.filter_cons, hne, Bool.false_eq_true, ite_false, ihj]
    rw [hfilt]
    by_cases hle : d r s.1 ≤ x <;> simp [hle, qCount]

theorem count_path_e {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (Sloc : List { u : Fin h // u ≠ r }) (t : Nat) (ht : t + 1 < 20 * m1 + 11)
    (x : Nat) :
    let e : Edge (ChainGraph (m1 := m1) B r) :=
      Edge.mk (.path ⟨t, by omega⟩) (.path ⟨t + 1, ht⟩) (Or.inl rfl)
    ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc e)).count x =
    (if t + 1 = x then 1 else 0) +
    (Sloc.map (fun s => if d r s.1 ≤ x then qEdgeCount m1 t (x - d r s.1) else 0)).sum := by
  intro e
  rw [count_mkResSet_map]
  congr 1
  · change (if min (dist (ChainGraph B r) hc (.path ⟨t, by omega⟩) .z1)
                   (dist (ChainGraph B r) hc (.path ⟨t + 1, ht⟩) .z1) = x then 1 else 0) =
           (if t + 1 = x then 1 else 0)
    rw [chainDist_eq d hv hcH hd hc, chainDist_eq d hv hcH hd hc]
    simp only [closedDist]
    have hm : min (t + 1) (t + 1 + 1) = t + 1 := by omega
    simp only [hm]
  · congr 2
    funext s
    have hdist : ∀ i : Fin (m1 + 1),
        edgeDist (ChainGraph B r) hc e (.copy i s) = edgeBaseDist t (10 + 20 * i.1) + d r s.1 := by
      intro i
      change min (dist (ChainGraph B r) hc (.path ⟨t, by omega⟩) (.copy i s))
                 (dist (ChainGraph B r) hc (.path ⟨t + 1, ht⟩) (.copy i s)) =
             min (absDiff t (10 + 20 * i.1)) (absDiff (t + 1) (10 + 20 * i.1)) + d r s.1
      rw [chainDist_eq d hv hcH hd hc, chainDist_eq d hv hcH hd hc]
      simp only [closedDist]
      omega
    by_cases hle : d r s.1 ≤ x
    · simp only [hle, ite_true, qEdgeCount]
      congr 2; funext i
      rw [hdist i]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; omega)
    · simp only [hle, ite_false]
      suffices hz : ∀ L : List (Fin (m1 + 1)),
          (L.filter (fun i => edgeDist (ChainGraph B r) hc e (.copy i s) == x)).length = 0 from
        hz _
      intro L
      induction L with
      | nil => rfl
      | cons j jt ihj =>
        have hne : (edgeDist (ChainGraph B r) hc e (.copy j s) == x) = false := by
          apply beq_false_of_ne; rw [hdist j]; omega
        simp only [List.filter_cons, hne, Bool.false_eq_true, ite_false, ihj]

-- ============================================================================
-- Section 5c: Path-vs-Path Injectivity and countLE Helpers
-- ============================================================================

-- Generic strong induction helper for qCount / qEdgeCount equality below t
theorem nat_lt_strong_ind (P : Nat → Prop)
    (hstep : ∀ y, (∀ z, z < y → P z) → P y) : ∀ y, P y := by
  intro y
  suffices hs : ∀ n z, z < n → P z from hs (y + 1) y (Nat.lt_succ_self y)
  intro n
  induction n with
  | zero => intro z hz; exact False.elim (Nat.not_lt_zero z hz)
  | succ n ih =>
    intro z hz
    apply hstep
    intro w hw
    exact ih w (Nat.lt_of_lt_of_le hw (Nat.lt_succ_iff.mp hz))

-- Case 1: Path vs Path (Vertices, dists = [1, 2, 3])
theorem path_v_inj_123 {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (Sloc : List { u : Fin h // u ≠ r })
    (hdists : Sloc.map (fun s => d r s.1) = [1, 2, 3])
    (t1 t2 : Fin (20 * m1 + 11))
    (hmeq : MultisetEq ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path t1)))
                       ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path t2)))) :
    t1 = t2 := by
  suffices hlt : ∀ a b : Fin (20 * m1 + 11), a.1 < b.1 →
      MultisetEq ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path a)))
                 ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path b))) → False by
    rcases Nat.lt_trichotomy t1.1 t2.1 with h1 | h1 | h1
    · exact False.elim (hlt t1 t2 h1 hmeq)
    · exact Fin.ext h1
    · exact False.elim (hlt t2 t1 h1 hmeq.symm)
  intro a b hab hm
  have hformula : ∀ (t : Fin (20 * m1 + 11)) (x : Nat),
      ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path t))).count x =
      (if t.1 + 1 = x then 1 else 0) +
      (if 1 ≤ x then qCount m1 t.1 (x - 1) else 0) +
      (if 2 ≤ x then qCount m1 t.1 (x - 2) else 0) +
      (if 3 ≤ x then qCount m1 t.1 (x - 3) else 0) := by
    intro t x
    rw [count_path_v d hv hcH hd hc]
    have hsum : (Sloc.map (fun s => if d r s.1 ≤ x then qCount m1 t.1 (x - d r s.1) else 0)).sum =
        (if 1 ≤ x then qCount m1 t.1 (x - 1) else 0) +
        (if 2 ≤ x then qCount m1 t.1 (x - 2) else 0) +
        (if 3 ≤ x then qCount m1 t.1 (x - 3) else 0) := by
      have hmap : Sloc.map (fun s => if d r s.1 ≤ x then qCount m1 t.1 (x - d r s.1) else 0) =
          (Sloc.map (fun s => d r s.1)).map (fun k => if k ≤ x then qCount m1 t.1 (x - k) else 0) := by
        rw [List.map_map]; rfl
      rw [hmap, hdists]
      simp (config := { decide := false })
      try omega
    rw [hsum]; omega
  have heq : ∀ x,
      (if a.1 + 1 = x then 1 else 0) +
      (if 1 ≤ x then qCount m1 a.1 (x - 1) else 0) +
      (if 2 ≤ x then qCount m1 a.1 (x - 2) else 0) +
      (if 3 ≤ x then qCount m1 a.1 (x - 3) else 0) =
      (if b.1 + 1 = x then 1 else 0) +
      (if 1 ≤ x then qCount m1 b.1 (x - 1) else 0) +
      (if 2 ≤ x then qCount m1 b.1 (x - 2) else 0) +
      (if 3 ≤ x then qCount m1 b.1 (x - 3) else 0) := by
    intro x; have := hm x; rw [hformula a x, hformula b x] at this; exact this
  have hbelow : ∀ y, y < a.1 → qCount m1 a.1 y = qCount m1 b.1 y := by
    apply nat_lt_strong_ind
    intro y ih hy
    have h1 := heq (y + 1)
    have h1a : a.1 + 1 ≠ y + 1 := by omega
    have h1b : b.1 + 1 ≠ y + 1 := by omega
    have hle1 : 1 ≤ y + 1 := by omega
    simp only [h1a, h1b, hle1, ite_true, ite_false, Nat.zero_add, Nat.add_sub_cancel] at h1
    have h2 : (if 2 ≤ y + 1 then qCount m1 a.1 (y + 1 - 2) else 0) =
              (if 2 ≤ y + 1 then qCount m1 b.1 (y + 1 - 2) else 0) := by
      by_cases h2c : 2 ≤ y + 1
      · simp only [h2c, ite_true]; exact ih (y + 1 - 2) (by omega) (by omega)
      · simp [h2c]
    have h3 : (if 3 ≤ y + 1 then qCount m1 a.1 (y + 1 - 3) else 0) =
              (if 3 ≤ y + 1 then qCount m1 b.1 (y + 1 - 3) else 0) := by
      by_cases h3c : 3 ≤ y + 1
      · simp only [h3c, ite_true]; exact ih (y + 1 - 3) (by omega) (by omega)
      · simp [h3c]
    omega
  have ha1 := heq (a.1 + 1)
  have hba1 : b.1 + 1 ≠ a.1 + 1 := by omega
  have hle1a : 1 ≤ a.1 + 1 := by omega
  simp only [ite_true, hba1, hle1a, ite_false, Nat.add_sub_cancel] at ha1
  have h2a : (if 2 ≤ a.1 + 1 then qCount m1 a.1 (a.1 + 1 - 2) else 0) =
             (if 2 ≤ a.1 + 1 then qCount m1 b.1 (a.1 + 1 - 2) else 0) := by
    by_cases h2c : 2 ≤ a.1 + 1
    · simp only [h2c, ite_true]; exact hbelow (a.1 + 1 - 2) (by omega)
    · simp [h2c]
  have h3a : (if 3 ≤ a.1 + 1 then qCount m1 a.1 (a.1 + 1 - 3) else 0) =
             (if 3 ≤ a.1 + 1 then qCount m1 b.1 (a.1 + 1 - 3) else 0) := by
    by_cases h3c : 3 ≤ a.1 + 1
    · simp only [h3c, ite_true]; exact hbelow (a.1 + 1 - 3) (by omega)
    · simp [h3c]
  have hq0 : 1 ≤ qCount m1 b.1 a.1 := by omega
  have hpar1 : b.1 % 2 = a.1 % 2 := qCount_pos_parity hq0
  have hab2 : a.1 + 2 < b.1 + 1 := by omega
  have ha2 := heq (a.1 + 2)
  have ha2n : a.1 + 1 ≠ a.1 + 2 := by omega
  have hb2n : b.1 + 1 ≠ a.1 + 2 := by omega
  have hle1a2 : 1 ≤ a.1 + 2 := by omega
  have hle2a2 : 2 ≤ a.1 + 2 := by omega
  simp only [ha2n, hb2n, hle1a2, hle2a2, ite_true, ite_false] at ha2
  have hs1 : a.1 + 2 - 1 = a.1 + 1 := by omega
  have hs2 : a.1 + 2 - 2 = a.1 := by omega
  rw [hs1, hs2] at ha2
  have h3a2 : (if 3 ≤ a.1 + 2 then qCount m1 a.1 (a.1 + 2 - 3) else 0) =
              (if 3 ≤ a.1 + 2 then qCount m1 b.1 (a.1 + 2 - 3) else 0) := by
    by_cases h3c : 3 ≤ a.1 + 2
    · simp only [h3c, ite_true]; exact hbelow (a.1 + 2 - 3) (by omega)
    · simp [h3c]
  have hq1 : 1 ≤ qCount m1 a.1 (a.1 + 1) := by omega
  have hpar2 : a.1 % 2 = (a.1 + 1) % 2 := qCount_pos_parity hq1
  omega

-- Case 2: Path vs Path (Vertices, dists = [1, 2])
theorem path_v_inj_12 {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (Sloc : List { u : Fin h // u ≠ r })
    (hdists : Sloc.map (fun s => d r s.1) = [1, 2])
    (t1 t2 : Fin (20 * m1 + 11))
    (hmeq : MultisetEq ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path t1)))
                       ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path t2)))) :
    t1 = t2 := by
  suffices hlt : ∀ a b : Fin (20 * m1 + 11), a.1 < b.1 →
      MultisetEq ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path a)))
                 ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path b))) → False by
    rcases Nat.lt_trichotomy t1.1 t2.1 with h1 | h1 | h1
    · exact False.elim (hlt t1 t2 h1 hmeq)
    · exact Fin.ext h1
    · exact False.elim (hlt t2 t1 h1 hmeq.symm)
  intro a b hab hm
  have hformula : ∀ (t : Fin (20 * m1 + 11)) (x : Nat),
      ((mkResSet (m1 := m1) Sloc).map (dist (ChainGraph B r) hc (.path t))).count x =
      (if t.1 + 1 = x then 1 else 0) +
      (if 1 ≤ x then qCount m1 t.1 (x - 1) else 0) +
      (if 2 ≤ x then qCount m1 t.1 (x - 2) else 0) := by
    intro t x
    rw [count_path_v d hv hcH hd hc]
    have hsum : (Sloc.map (fun s => if d r s.1 ≤ x then qCount m1 t.1 (x - d r s.1) else 0)).sum =
        (if 1 ≤ x then qCount m1 t.1 (x - 1) else 0) +
        (if 2 ≤ x then qCount m1 t.1 (x - 2) else 0) := by
      have hmap : Sloc.map (fun s => if d r s.1 ≤ x then qCount m1 t.1 (x - d r s.1) else 0) =
          (Sloc.map (fun s => d r s.1)).map (fun k => if k ≤ x then qCount m1 t.1 (x - k) else 0) := by
        rw [List.map_map]; rfl
      rw [hmap, hdists]
      simp (config := { decide := false })
      try omega
    rw [hsum]; omega
  have heq : ∀ x,
      (if a.1 + 1 = x then 1 else 0) +
      (if 1 ≤ x then qCount m1 a.1 (x - 1) else 0) +
      (if 2 ≤ x then qCount m1 a.1 (x - 2) else 0) =
      (if b.1 + 1 = x then 1 else 0) +
      (if 1 ≤ x then qCount m1 b.1 (x - 1) else 0) +
      (if 2 ≤ x then qCount m1 b.1 (x - 2) else 0) := by
    intro x; have := hm x; rw [hformula a x, hformula b x] at this; exact this
  have hbelow : ∀ y, y < a.1 → qCount m1 a.1 y = qCount m1 b.1 y := by
    apply nat_lt_strong_ind
    intro y ih hy
    have h1 := heq (y + 1)
    have h1a : a.1 + 1 ≠ y + 1 := by omega
    have h1b : b.1 + 1 ≠ y + 1 := by omega
    have hle1 : 1 ≤ y + 1 := by omega
    simp only [h1a, h1b, hle1, ite_true, ite_false, Nat.zero_add, Nat.add_sub_cancel] at h1
    have h2 : (if 2 ≤ y + 1 then qCount m1 a.1 (y + 1 - 2) else 0) =
              (if 2 ≤ y + 1 then qCount m1 b.1 (y + 1 - 2) else 0) := by
      by_cases h2c : 2 ≤ y + 1
      · simp only [h2c, ite_true]; exact ih (y + 1 - 2) (by omega) (by omega)
      · simp [h2c]
    omega
  have ha1 := heq (a.1 + 1)
  have hba1 : b.1 + 1 ≠ a.1 + 1 := by omega
  have hle1a : 1 ≤ a.1 + 1 := by omega
  simp only [ite_true, hba1, hle1a, ite_false, Nat.add_sub_cancel] at ha1
  have h2a : (if 2 ≤ a.1 + 1 then qCount m1 a.1 (a.1 + 1 - 2) else 0) =
             (if 2 ≤ a.1 + 1 then qCount m1 b.1 (a.1 + 1 - 2) else 0) := by
    by_cases h2c : 2 ≤ a.1 + 1
    · simp only [h2c, ite_true]; exact hbelow (a.1 + 1 - 2) (by omega)
    · simp [h2c]
  have hq0 : 1 ≤ qCount m1 b.1 a.1 := by omega
  have hpar1 : b.1 % 2 = a.1 % 2 := qCount_pos_parity hq0
  have hab2 : a.1 + 2 < b.1 + 1 := by omega
  have ha2 := heq (a.1 + 2)
  have ha2n : a.1 + 1 ≠ a.1 + 2 := by omega
  have hb2n : b.1 + 1 ≠ a.1 + 2 := by omega
  have hle1a2 : 1 ≤ a.1 + 2 := by omega
  have hle2a2 : 2 ≤ a.1 + 2 := by omega
  simp only [ha2n, hb2n, hle1a2, hle2a2, ite_true, ite_false] at ha2
  have hs1 : a.1 + 2 - 1 = a.1 + 1 := by omega
  have hs2 : a.1 + 2 - 2 = a.1 := by omega
  rw [hs1, hs2] at ha2
  have hq1 : 1 ≤ qCount m1 a.1 (a.1 + 1) := by omega
  have hpar2 : a.1 % 2 = (a.1 + 1) % 2 := qCount_pos_parity hq1
  omega

-- Case 3: Path vs Path (Edges, dists = [1, 3])
theorem path_e_inj_13 {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (Sloc : List { u : Fin h // u ≠ r })
    (hdists : Sloc.map (fun s => d r s.1) = [1, 3])
    (t1 t2 : Nat) (ht1 : t1 + 1 < 20 * m1 + 11) (ht2 : t2 + 1 < 20 * m1 + 11)
    (hmeq : MultisetEq
      ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨t1, by omega⟩) (.path ⟨t1 + 1, ht1⟩) (Or.inl rfl))))
      ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨t2, by omega⟩) (.path ⟨t2 + 1, ht2⟩) (Or.inl rfl))))) :
    t1 = t2 := by
  suffices hlt : ∀ a b : Nat, ∀ (ha : a + 1 < 20 * m1 + 11) (hb : b + 1 < 20 * m1 + 11), a < b →
      MultisetEq
        ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨a, by omega⟩) (.path ⟨a + 1, ha⟩) (Or.inl rfl))))
        ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨b, by omega⟩) (.path ⟨b + 1, hb⟩) (Or.inl rfl)))) → False by
    rcases Nat.lt_trichotomy t1 t2 with h1 | h1 | h1
    · exact False.elim (hlt t1 t2 ht1 ht2 h1 hmeq)
    · exact h1
    · exact False.elim (hlt t2 t1 ht2 ht1 h1 hmeq.symm)
  intro a b ha hb hab hm
  have hformula : ∀ (t : Nat) (ht : t + 1 < 20 * m1 + 11) (x : Nat),
      ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨t, by omega⟩) (.path ⟨t + 1, ht⟩) (Or.inl rfl)))).count x =
      (if t + 1 = x then 1 else 0) +
      (if 1 ≤ x then qEdgeCount m1 t (x - 1) else 0) +
      (if 3 ≤ x then qEdgeCount m1 t (x - 3) else 0) := by
    intro t ht x
    rw [count_path_e d hv hcH hd hc Sloc t ht x]
    have hsum : (Sloc.map (fun s => if d r s.1 ≤ x then qEdgeCount m1 t (x - d r s.1) else 0)).sum =
        (if 1 ≤ x then qEdgeCount m1 t (x - 1) else 0) +
        (if 3 ≤ x then qEdgeCount m1 t (x - 3) else 0) := by
      have hmap : Sloc.map (fun s => if d r s.1 ≤ x then qEdgeCount m1 t (x - d r s.1) else 0) =
          (Sloc.map (fun s => d r s.1)).map (fun k => if k ≤ x then qEdgeCount m1 t (x - k) else 0) := by
        rw [List.map_map]; rfl
      rw [hmap, hdists]
      simp (config := { decide := false })
      try omega
    rw [hsum]; omega
  have heq : ∀ x,
      (if a + 1 = x then 1 else 0) +
      (if 1 ≤ x then qEdgeCount m1 a (x - 1) else 0) +
      (if 3 ≤ x then qEdgeCount m1 a (x - 3) else 0) =
      (if b + 1 = x then 1 else 0) +
      (if 1 ≤ x then qEdgeCount m1 b (x - 1) else 0) +
      (if 3 ≤ x then qEdgeCount m1 b (x - 3) else 0) := by
    intro x; have := hm x; rw [hformula a ha x, hformula b hb x] at this; exact this
  have hbelow : ∀ y, y < a → qEdgeCount m1 a y = qEdgeCount m1 b y := by
    apply nat_lt_strong_ind
    intro y ih hy
    have h1 := heq (y + 1)
    have h1a : a + 1 ≠ y + 1 := by omega
    have h1b : b + 1 ≠ y + 1 := by omega
    have hle1 : 1 ≤ y + 1 := by omega
    simp only [h1a, h1b, hle1, ite_true, ite_false, Nat.zero_add, Nat.add_sub_cancel] at h1
    have h3 : (if 3 ≤ y + 1 then qEdgeCount m1 a (y + 1 - 3) else 0) =
              (if 3 ≤ y + 1 then qEdgeCount m1 b (y + 1 - 3) else 0) := by
      by_cases h3c : 3 ≤ y + 1
      · simp only [h3c, ite_true]; exact ih (y + 1 - 3) (by omega) (by omega)
      · simp [h3c]
    omega
  have ha1 := heq (a + 1)
  have hba1 : b + 1 ≠ a + 1 := by omega
  have hle1a : 1 ≤ a + 1 := by omega
  simp only [ite_true, hba1, hle1a, ite_false, Nat.add_sub_cancel] at ha1
  have h3a : (if 3 ≤ a + 1 then qEdgeCount m1 a (a + 1 - 3) else 0) =
             (if 3 ≤ a + 1 then qEdgeCount m1 b (a + 1 - 3) else 0) := by
    by_cases h3c : 3 ≤ a + 1
    · simp only [h3c, ite_true]; exact hbelow (a + 1 - 3) (by omega)
    · simp [h3c]
  have hq0 : qEdgeCount m1 b a = qEdgeCount m1 a a + 1 := by omega
  have ha3 := heq (a + 3)
  have ha3n : a + 1 ≠ a + 3 := by omega
  have hle1a3 : 1 ≤ a + 3 := by omega
  have hle3a3 : 3 ≤ a + 3 := by omega
  simp only [ha3n, hle1a3, hle3a3, ite_true, ite_false] at ha3
  have hs1 : a + 3 - 1 = a + 2 := by omega
  have hs3 : a + 3 - 3 = a := by omega
  rw [hs1, hs3] at ha3
  have hz := qEdgeCount_add_two_zero m1 a
  rw [hz] at ha3
  have hle1 : (if b + 1 = a + 3 then 1 else 0) ≤ 1 := by split <;> omega
  omega

-- Case 4: Path vs Path (Edges, dists = [2, 2, 2])
theorem path_e_inj_222 {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (Sloc : List { u : Fin h // u ≠ r })
    (hdists : Sloc.map (fun s => d r s.1) = [2, 2, 2])
    (t1 t2 : Nat) (ht1 : t1 + 1 < 20 * m1 + 11) (ht2 : t2 + 1 < 20 * m1 + 11)
    (hmeq : MultisetEq
      ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨t1, by omega⟩) (.path ⟨t1 + 1, ht1⟩) (Or.inl rfl))))
      ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨t2, by omega⟩) (.path ⟨t2 + 1, ht2⟩) (Or.inl rfl))))) :
    t1 = t2 := by
  by_cases heq : t1 = t2
  · exact heq
  · exfalso
    have hformula : ∀ (t : Nat) (ht : t + 1 < 20 * m1 + 11) (x : Nat),
        ((mkResSet (m1 := m1) Sloc).map (edgeDist (ChainGraph B r) hc (Edge.mk (.path ⟨t, by omega⟩) (.path ⟨t + 1, ht⟩) (Or.inl rfl)))).count x =
        (if t + 1 = x then 1 else 0) +
        3 * (if 2 ≤ x then qEdgeCount m1 t (x - 2) else 0) := by
      intro t ht x
      rw [count_path_e d hv hcH hd hc Sloc t ht x]
      have hsum : (Sloc.map (fun s => if d r s.1 ≤ x then qEdgeCount m1 t (x - d r s.1) else 0)).sum =
          3 * (if 2 ≤ x then qEdgeCount m1 t (x - 2) else 0) := by
        have hmap : Sloc.map (fun s => if d r s.1 ≤ x then qEdgeCount m1 t (x - d r s.1) else 0) =
            (Sloc.map (fun s => d r s.1)).map (fun k => if k ≤ x then qEdgeCount m1 t (x - k) else 0) := by
          rw [List.map_map]; rfl
        rw [hmap, hdists]
        simp; omega
      rw [hsum]
    have hx := hmeq (t1 + 1)
    rw [hformula t1 ht1 (t1 + 1), hformula t2 ht2 (t1 + 1)] at hx
    have hne : t2 + 1 ≠ t1 + 1 := by omega
    simp only [ite_true, hne, ite_false] at hx
    omega

-- ============================================================================
-- Section 6: countLE, Edge Classification, and Generic Copy-vs-Copy Lemmas
-- ============================================================================

def countLE (M : List Nat) (k : Nat) : Nat :=
  ((listRange (k + 1)).map (fun c => M.count c)).sum

theorem countLE_multisetEq {M1 M2 : List Nat} (k : Nat) (h : MultisetEq M1 M2) :
    countLE M1 k = countLE M2 k := by
  unfold countLE
  congr 2; funext c; exact h c

theorem lt_of_mem_listRange {n x : Nat} (hx : x ∈ listRange n) : x < n := by
  induction n with
  | zero => simp [listRange] at hx
  | succ n ih =>
    simp only [listRange, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · exact Nat.lt_trans (ih h) (Nat.lt_succ_self n)
    · omega

theorem nodup_listRange (n : Nat) : (listRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [listRange, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy heq
    rw [List.mem_singleton] at hy
    have := lt_of_mem_listRange hx
    omega

theorem countLE_eq_filter_length (M : List Nat) (k : Nat) :
    countLE M k = (M.filter (fun x => decide (x ≤ k))).length := by
  induction M with
  | nil =>
    unfold countLE
    suffices h : ∀ n, ((listRange n).map (fun _ => 0)).sum = 0 from h _
    intro n; induction n with | zero => rfl | succ n ihn => simp [listRange, List.map_append, List.sum_append, ihn]
  | cons a t ih =>
    unfold countLE at ih ⊢
    by_cases ha : a ≤ k
    · have hdec : decide (a ≤ k) = true := decide_eq_true ha
      simp only [List.filter_cons, hdec, ite_true, List.length_cons, ← ih]
      have hmem : a ∈ listRange (k + 1) := mem_listRange (Nat.lt_succ_of_le ha)
      suffices hs : ∀ (L : List Nat), L.Nodup →
          (L.map (fun c => (a :: t).count c)).sum =
          (if a ∈ L then 1 else 0) + (L.map (fun c => t.count c)).sum by
        have := hs (listRange (k + 1)) (nodup_listRange (k + 1))
        simp only [hmem, ite_true] at this
        omega
      intro L hnd
      induction L with
      | nil => simp
      | cons x xs ihxs =>
        cases hnd with | cons hnx hndxs =>
        have ih' := ihxs hndxs
        simp only [List.map_cons, List.sum_cons, List.count_cons] at ih' ⊢
        by_cases hax : a = x
        · subst hax
          have hnot : a ∉ xs := fun hm => hnx _ hm rfl
          simp only [beq_self_eq_true, ite_true, List.mem_cons, true_or, hnot, ite_false] at ih' ⊢
          omega
        · have hb : (a == x) = false := beq_false_of_ne hax
          have hmem_iff : (a ∈ x :: xs) ↔ (a ∈ xs) := by simp [hax]
          simp only [hb, Bool.false_eq_true, ite_false, hmem_iff] at ih' ⊢
          omega
    · have hdec : decide (a ≤ k) = false := decide_eq_false ha
      simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, ← ih]
      congr 1
      apply List.map_congr_left
      intro c hc
      have hclt := lt_of_mem_listRange hc
      have hne : a ≠ c := by omega
      simp [List.count_cons, beq_false_of_ne hne]

theorem filter_le_length_mkResSet_gt {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) (k : Nat)
    (hz : k < f .z1) (hc : ∀ i u, k < f (.copy i u)) :
    (((mkResSet (m1 := m1) Sloc).map f).filter (fun x => decide (x ≤ k))).length = 0 := by
  suffices h0 : ∀ L : List (ChainV m1 h r), (∀ s ∈ L, k < f s) →
      ((L.map f).filter (fun x => decide (x ≤ k))).length = 0 by
    apply h0
    intro s hs
    unfold mkResSet at hs
    rw [List.mem_cons] at hs
    rcases hs with h1 | h1
    · rw [h1]; exact hz
    · rw [List.mem_flatMap] at h1
      obtain ⟨i, _, hi⟩ := h1
      rw [copyList, List.mem_map] at hi
      obtain ⟨u, _, hu⟩ := hi
      rw [← hu]; exact hc i u
  intro L hL
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha := hL a List.mem_cons_self
    have hdec : decide (f a ≤ k) = false := decide_eq_false (by omega)
    simp only [List.map_cons, List.filter_cons, hdec, Bool.false_eq_true, ite_false]
    exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))

theorem filter_le_length_copy_split {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) (k : Nat)
    (i : Fin (m1 + 1)) (hz : k < f .z1)
    (h_in : ∀ u ∈ Sloc, f (.copy i u) ≤ k)
    (h_out : ∀ j u, j ≠ i → k < f (.copy j u)) :
    (((mkResSet (m1 := m1) Sloc).map f).filter (fun x => decide (x ≤ k))).length = Sloc.length := by
  have hz_dec : decide (f .z1 ≤ k) = false := decide_eq_false (by omega)
  unfold mkResSet
  simp only [List.map_cons, List.filter_cons, hz_dec, Bool.false_eq_true, ite_false]
  suffices hsum : ∀ (is : List (Fin (m1 + 1))), is.Nodup →
      (((is.flatMap (copyList Sloc)).map f).filter (fun x => decide (x ≤ k))).length =
      if i ∈ is then Sloc.length else 0 by
    have := hsum (finList (m1 + 1)) (nodup_finList _)
    simp only [mem_finList i, ite_true] at this
    exact this
  intro is his
  induction is with
  | nil => simp
  | cons j jt ih =>
    cases his with | cons hnj hnd =>
    simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append, ih hnd]
    have hhead : (((copyList Sloc j).map f).filter (fun x => decide (x ≤ k))).length =
        if j = i then Sloc.length else 0 := by
      by_cases hji : j = i
      · subst hji
        simp only [ite_true]
        clear ih hnd hnj jt
        induction Sloc with
        | nil => rfl
        | cons u us ihu =>
          have hu := h_in u List.mem_cons_self
          have hd : decide (f (.copy j u) ≤ k) = true := decide_eq_true hu
          simp only [copyList, List.map_cons, List.filter_cons, hd, ite_true, List.length_cons]
          exact congrArg Nat.succ (ihu (fun w hw => h_in w (List.mem_cons_of_mem _ hw)))
      · simp only [hji, ite_false]
        clear h_in ih hnd hnj jt
        induction Sloc with
        | nil => rfl
        | cons u us ihu =>
          have hu := h_out j u hji
          have hd : decide (f (.copy j u) ≤ k) = false := decide_eq_false (by omega)
          simp only [copyList, List.map_cons, List.filter_cons, hd, Bool.false_eq_true, ite_false]
          exact ihu
    rw [hhead]
    by_cases hij : i = j
    · subst hij
      have hni : i ∉ jt := fun hm => hnj _ hm rfl
      simp [hni]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hji, hij]

-- Canonical edge cases in ChainGraph
theorem chainEdge_cases {m1 h : Nat} (B : BoolGraph h) (r : Fin h)
    (edges : List (Fin h × Fin h))
    (hadj_in : ∀ a b : Fin h, B.adjB a b = true →
      (a, b) ∈ edges ∨ (b, a) ∈ edges)
    (hedges : ∀ p ∈ edges, B.adjB p.1 p.2 = true)
    (e : Edge (ChainGraph (m1 := m1) B r)) :
    e = Edge.mk (.path (pZero m1)) .z1 (pZero_val m1) ∨
    e = Edge.mk (.path (pZero m1)) .z2 (pZero_val m1) ∨
    (∃ (t : Nat) (ht : t + 1 < 20 * m1 + 11),
      e = Edge.mk (.path ⟨t, by omega⟩) (.path ⟨t + 1, ht⟩) (Or.inl rfl)) ∨
    (∃ (i : Fin (m1 + 1)) (p : Fin h × Fin h) (hp : p ∈ edges),
      e = liftEdge B r i p (hedges p hp)) := by
  induction e using Quot.ind with
  | _ p =>
  rcases p with ⟨u, v, huv⟩
  change ChainAdj B r u v at huv
  cases u <;> cases v <;> simp only [ChainAdj] at huv
  all_goals try (exact False.elim huv)
  · -- z1, path t
    rename_i t
    have ht : t = pZero m1 := Fin.ext huv
    subst ht
    exact Or.inl (Edge.symm _ _ _)
  · -- z2, path t
    rename_i t
    have ht : t = pZero m1 := Fin.ext huv
    subst ht
    exact Or.inr (Or.inl (Edge.symm _ _ _))
  · -- path t, z1
    rename_i t
    have ht : t = pZero m1 := Fin.ext huv
    subst ht
    exact Or.inl rfl
  · -- path t, z2
    rename_i t
    have ht : t = pZero m1 := Fin.ext huv
    subst ht
    exact Or.inr (Or.inl rfl)
  · -- path t1, path t2
    rename_i t1 t2
    right; right; left
    rcases huv with h12 | h21
    · refine ⟨t1.1, by have := t2.2; omega, ?_⟩
      have ht1 : t1 = ⟨t1.1, by omega⟩ := Fin.ext rfl
      have ht2 : t2 = ⟨t1.1 + 1, by have := t2.2; omega⟩ := Fin.ext h12.symm
      exact Quot.sound (Or.inl ⟨congrArg ChainV.path ht1, congrArg ChainV.path ht2⟩)
    · refine ⟨t2.1, by have := t1.2; omega, ?_⟩
      have ht1 : t1 = ⟨t2.1 + 1, by have := t1.2; omega⟩ := Fin.ext h21.symm
      have ht2 : t2 = ⟨t2.1, by omega⟩ := Fin.ext rfl
      exact Quot.sound (Or.inr ⟨congrArg ChainV.path ht1, congrArg ChainV.path ht2⟩)
  · -- path t, copy i v
    rename_i t i v
    right; right; right
    rcases huv with ⟨ht, hrv⟩
    subst ht
    rcases hadj_in r v.1 hrv with hmem | hmem
    · refine ⟨i, (r, v.1), hmem, ?_⟩
      simp only [liftEdge]
      have h1 : liftCopy (m1 := m1) i r = .path (attachPos m1 i) := liftCopy_root i
      have h2 : liftCopy (m1 := m1) i v.1 = .copy i v := liftCopy_ne i v
      exact Quot.sound (Or.inl ⟨h1.symm, h2.symm⟩)
    · refine ⟨i, (v.1, r), hmem, ?_⟩
      simp only [liftEdge]
      have h1 : liftCopy (m1 := m1) i r = .path (attachPos m1 i) := liftCopy_root i
      have h2 : liftCopy (m1 := m1) i v.1 = .copy i v := liftCopy_ne i v
      exact Quot.sound (Or.inr ⟨h1.symm, h2.symm⟩)
  · -- copy i u, path t
    rename_i i u t
    right; right; right
    rcases huv with ⟨ht, hru⟩
    subst ht
    rcases hadj_in u.1 r (by rw [B.symmB]; exact hru) with hmem | hmem
    · refine ⟨i, (u.1, r), hmem, ?_⟩
      simp only [liftEdge]
      have h1 : liftCopy (m1 := m1) i u.1 = .copy i u := liftCopy_ne i u
      have h2 : liftCopy (m1 := m1) i r = .path (attachPos m1 i) := liftCopy_root i
      exact Quot.sound (Or.inl ⟨h1.symm, h2.symm⟩)
    · refine ⟨i, (r, u.1), hmem, ?_⟩
      simp only [liftEdge]
      have h1 : liftCopy (m1 := m1) i u.1 = .copy i u := liftCopy_ne i u
      have h2 : liftCopy (m1 := m1) i r = .path (attachPos m1 i) := liftCopy_root i
      exact Quot.sound (Or.inr ⟨h1.symm, h2.symm⟩)
  · -- copy i u, copy j v
    rename_i i u j v
    right; right; right
    rcases huv with ⟨hij, huv⟩
    subst hij
    rcases hadj_in u.1 v.1 huv with hmem | hmem
    · refine ⟨i, (u.1, v.1), hmem, ?_⟩
      simp only [liftEdge]
      have h1 : liftCopy (m1 := m1) i u.1 = .copy i u := liftCopy_ne i u
      have h2 : liftCopy (m1 := m1) i v.1 = .copy i v := liftCopy_ne i v
      exact Quot.sound (Or.inl ⟨h1.symm, h2.symm⟩)
    · refine ⟨i, (v.1, u.1), hmem, ?_⟩
      simp only [liftEdge]
      have h1 : liftCopy (m1 := m1) i u.1 = .copy i u := liftCopy_ne i u
      have h2 : liftCopy (m1 := m1) i v.1 = .copy i v := liftCopy_ne i v
      exact Quot.sound (Or.inr ⟨h1.symm, h2.symm⟩)

-- Helper: prove hadj_in from the decide lemma
theorem adj_in_of_decide {h : Nat} (B : BoolGraph h) (edges : List (Fin h × Fin h))
    (hdec : (finList h).all (fun a => (finList h).all (fun b =>
      if B.adjB a b then
        edges.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))
      else true)) = true)
    (a b : Fin h) (hab : B.adjB a b = true) : (a, b) ∈ edges ∨ (b, a) ∈ edges := by
  have ha := List.all_eq_true.mp hdec a (mem_finList a)
  have hb := List.all_eq_true.mp ha b (mem_finList b)
  rw [hab] at hb
  simp only [ite_true] at hb
  obtain ⟨p, hp_mem, hp⟩ := List.any_eq_true.mp hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rcases p with ⟨p1, p2⟩; simp at h1 h2; subst h1; subst h2; exact hp_mem
  · right; rcases p with ⟨p1, p2⟩; simp at h1 h2; subst h1; subst h2; exact hp_mem

-- ============================================================================
-- Section 7: Generic Copy-vs-Copy / Membership Helpers and G^+_m Proof
-- ============================================================================

theorem sum_eq_count_map {α : Type} (L : List α) (g : α → Nat) (c : Nat) :
    (L.map (fun s => if g s == c then 1 else 0)).sum = (L.map g).count c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases hb : g a = c
    · simp [hb, Nat.add_comm]
    · simp [hb]

theorem filter_length_all_true {α : Type} (L : List α) (p : α → Bool)
    (hp : ∀ a ∈ L, p a = true) :
    (L.filter p).length = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha := hp a List.mem_cons_self
    simp only [List.filter_cons, ha, ite_true, List.length_cons]
    rw [ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))]

theorem filter_length_all_false {α : Type} (L : List α) (p : α → Bool)
    (hp : ∀ a ∈ L, p a = false) :
    (L.filter p).length = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha := hp a List.mem_cons_self
    simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false]
    exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))

theorem filter_map_length_all_false {α β : Type} (L : List α) (f : α → β) (p : β → Bool)
    (hp : ∀ a ∈ L, p (f a) = false) :
    ((L.map f).filter p).length = 0 := by
  apply filter_length_all_false
  intro b hb
  rw [List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact hp a ha

theorem filter_finList_eq_ite {m1 : Nat} (i : Fin (m1 + 1)) (p : Fin (m1 + 1) → Bool)
    (hout : ∀ j, j ≠ i → p j = false) :
    ((finList (m1 + 1)).filter p).length = if p i then 1 else 0 := by
  suffices hs : ∀ (L : List (Fin (m1 + 1))), L.Nodup →
      (L.filter p).length = if i ∈ L ∧ p i = true then 1 else 0 by
    have := hs (finList (m1 + 1)) (nodup_finList _)
    by_cases hpi : p i = true
    · simp [mem_finList i, hpi] at this ⊢; exact this
    · have hpf : p i = false := Bool.eq_false_iff.mpr hpi
      simp [mem_finList i, hpf] at this ⊢; exact this
  intro L hnd
  induction L with
  | nil => simp
  | cons j t ih =>
    cases hnd with | cons hnj hnd =>
    have ih' := ih hnd
    by_cases hji : j = i
    · subst hji
      have hni : j ∉ t := fun hm => hnj _ hm rfl
      by_cases hpi : p j = true
      · have hfilt : (t.filter p).length = 0 := by
          have hnot : ¬(j ∈ t ∧ p j = true) := fun h => hni h.1
          simp only [hnot, ite_false] at ih'
          exact ih'
        simp [hpi, hfilt]
      · have hpf : p j = false := Bool.eq_false_iff.mpr hpi
        simp only [hpf, Bool.false_eq_true, and_false, ite_false] at ih'
        simp [hpf, ih']
    · have hpj : p j = false := hout j hji
      simp [hpj, ih', List.mem_cons, Ne.symm hji]

theorem count_mkResSet_small {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) (i : Fin (m1 + 1)) (c : Nat)
    (hc : c ≤ 10) (hz : 10 < f .z1) (hout : ∀ j s, j ≠ i → 10 < f (.copy j s)) :
    ((mkResSet (m1 := m1) Sloc).map f).count c = (Sloc.map (fun s => f (.copy i s))).count c := by
  rw [count_mkResSet_map]
  have hfz : (if f .z1 = c then 1 else 0) = 0 := by
    have : f .z1 ≠ c := by omega
    simp [this]
  rw [hfz, Nat.zero_add, ← sum_eq_count_map]
  congr 1; congr 1; funext s
  apply filter_finList_eq_ite i
  intro j hji
  apply beq_false_of_ne
  have := hout j s hji
  omega

theorem count_mkResSet_eq_zero_of_ne_mem {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) (c : Nat)
    (hz : f .z1 ≠ c) (hcopy : ∀ j, ∀ s ∈ Sloc, f (.copy j s) ≠ c) :
    ((mkResSet (m1 := m1) Sloc).map f).count c = 0 := by
  rw [count_mkResSet_map]
  have h1 : (if f .z1 = c then 1 else 0) = 0 := by simp [hz]
  rw [h1, Nat.zero_add]
  suffices hs : ∀ L : List { u : Fin h // u ≠ r }, (∀ s ∈ L, ∀ j, f (.copy j s) ≠ c) →
      (L.map (fun s => ((finList (m1 + 1)).filter (fun i => f (.copy i s) == c)).length)).sum = 0 from
    hs Sloc (fun s hs j => hcopy j s hs)
  intro L hL
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)), Nat.add_zero]
    have ha := hL a List.mem_cons_self
    suffices hf : ∀ is : List (Fin (m1 + 1)), (is.filter (fun i => f (.copy i a) == c)).length = 0 from hf _
    intro is
    induction is with
    | nil => rfl
    | cons j jt ihj =>
      have hne : (f (.copy j a) == c) = false := beq_false_of_ne (ha j)
      simp only [List.filter_cons, hne, Bool.false_eq_true, ite_false, ihj]

theorem count_mkResSet_eq_zero_of_ne {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) (c : Nat)
    (hz : f .z1 ≠ c) (hcopy : ∀ j s, f (.copy j s) ≠ c) :
    ((mkResSet (m1 := m1) Sloc).map f).count c = 0 :=
  count_mkResSet_eq_zero_of_ne_mem Sloc f c hz (fun j s _ => hcopy j s)

theorem count_mkResSet_ge_one_z1 {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) :
    1 ≤ ((mkResSet (m1 := m1) Sloc).map f).count (f .z1) := by
  rw [count_mkResSet_map]
  simp

theorem count_mkResSet_ge_one_copy {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat)
    (i : Fin (m1 + 1)) (s : { u : Fin h // u ≠ r }) (hs : s ∈ Sloc) :
    1 ≤ ((mkResSet (m1 := m1) Sloc).map f).count (f (.copy i s)) := by
  unfold mkResSet
  apply List.count_pos_iff.mpr
  rw [List.mem_map]
  refine ⟨ChainV.copy i s, ?_, rfl⟩
  rw [List.mem_cons]
  right; rw [List.mem_flatMap]
  refine ⟨i, mem_finList i, ?_⟩
  rw [copyList, List.mem_map]
  exact ⟨s, hs, rfl⟩

theorem count_mkResSet_z1_mod20 {m1 h : Nat} {r : Fin h}
    (Sloc : List { u : Fin h // u ≠ r }) (f : ChainV m1 h r → Nat) (i : Fin (m1 + 1))
    (z : Nat) (hcnt : 1 ≤ ((mkResSet (m1 := m1) Sloc).map f).count z)
    (hmod : 10 ≤ z % 20)
    (hin : ∀ s ∈ Sloc, f (.copy i s) ≤ 5)
    (hout : ∀ j s, j ≠ i → ∃ a, 1 ≤ a ∧ a ≤ 6 ∧ f (.copy j s) = 20 * absDiff i.1 j.1 + a) :
    z = f .z1 := by
  have hmem := List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcnt)
  rw [List.mem_map] at hmem
  obtain ⟨s, hs, hfs⟩ := hmem
  unfold mkResSet at hs
  rw [List.mem_cons] at hs
  rcases hs with rfl | hs
  · exact hfs.symm
  · rw [List.mem_flatMap] at hs
    obtain ⟨j, _, hj⟩ := hs
    rw [copyList, List.mem_map] at hj
    obtain ⟨u, hu, rfl⟩ := hj
    by_cases hji : j = i
    · subst hji
      have := hin u hu
      omega
    · obtain ⟨a, ha1, ha6, hfa⟩ := hout j u hji
      omega

-- ============================================================================
-- Section 7b: Exact Dimensions of G^+_m (HPos, r = 2)
-- ============================================================================

def bPosSub : List { u : Fin 10 // u ≠ 2 } :=
  [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩]

def aPosSub : List { u : Fin 10 // u ≠ 2 } :=
  [⟨0, by decide⟩, ⟨8, by decide⟩]

theorem bPosSub_nodup : bPosSub.Nodup := by decide
theorem aPosSub_nodup : aPosSub.Nodup := by decide

theorem bPosSub_map_eq : bPosSub.map Subtype.val = bPos := rfl
theorem aPosSub_map_eq : aPosSub.map Subtype.val = aPos := rfl

theorem bPosSub_dists : bPosSub.map (fun s => dPos 2 s.1) = [1, 2, 3] := by decide
theorem aPosSub_dists : aPosSub.map (fun s => dPos 2 s.1) = [1, 3] := by decide

theorem hPos_symm (a b : Fin 10) : dPos a b = dPos b a := by
  rw [← hPos_dist a b, ← hPos_dist b a, dist_symm]

theorem hPos_u_bds (u : Fin 10) (hu : u ≠ 2) : 1 ≤ dPos 2 u ∧ dPos 2 u ≤ 3 := by
  have := List.all_eq_true.mp hPos_u_props u (mem_finList u)
  simp [beq_false_of_ne hu] at this
  rw [← hPos_symm u 2]
  exact this.1.1

theorem hPos_u_le5 (u : Fin 10) (hu : u ≠ 2) (s : Fin 10) (hs : s ∈ bPos) : dPos u s ≤ 5 := by
  have := List.all_eq_true.mp hPos_u_props u (mem_finList u)
  simp [beq_false_of_ne hu] at this
  exact this.1.2 s hs

theorem absDiff_step20 (a b : Nat) : absDiff (10 + 20 * a) (10 + 20 * b) = 20 * absDiff a b := by
  unfold absDiff
  split <;> split <;> omega

-- Lower bound helpers from decide
theorem hPos_cv_forall : ∀ L : List (Fin 10), L.Nodup → L.length ≤ 2 → (∀ u ∈ L, u ≠ 2) →
    hasVertexCollisionB dPos 2 L = true := by
  intro L hnd hlen hne
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
  · have hc := hPos_cv_check
    unfold checkSubsetsLE2 checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1
  · have ha : a ≠ 2 := hne a List.mem_cons_self
    have hc := hPos_cv_check
    unfold checkSubsetsLE2 checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    have h1 := List.all_eq_true.mp hc.1.2 a (mem_finList a)
    simp [beq_false_of_ne ha] at h1
    exact h1
  · have ha : a ≠ 2 := hne a List.mem_cons_self
    have hb : b ≠ 2 := hne b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : a ≠ b := by
      cases hnd with | cons hna _ => exact fun heq => hna b List.mem_cons_self heq
    have hc := hPos_cv_check
    unfold checkSubsetsLE2 at hc
    simp only [Bool.and_eq_true] at hc
    by_cases hlt : a.1 < b.1
    · have h1 := List.all_eq_true.mp hc.2 a (mem_finList a)
      simp only [beq_false_of_ne ha, Bool.false_eq_true, ite_false] at h1
      have h2 := List.all_eq_true.mp h1 b (mem_finList b)
      have hcond : ((b == (2 : Fin 10)) || !decide (a.1 < b.1)) = false := by
        simp [beq_false_of_ne hb, hlt]
      simp only [hcond, Bool.false_eq_true, ite_false] at h2
      exact h2
    · have hlt2 : b.1 < a.1 := by
        have hne_v : a.1 ≠ b.1 := fun heq => hab (Fin.ext heq)
        omega
      have h1 := List.all_eq_true.mp hc.2 b (mem_finList b)
      simp only [beq_false_of_ne hb, Bool.false_eq_true, ite_false] at h1
      have h2 := List.all_eq_true.mp h1 a (mem_finList a)
      have hcond : ((a == (2 : Fin 10)) || !decide (b.1 < a.1)) = false := by
        simp [beq_false_of_ne ha, hlt2]
      simp only [hcond, Bool.false_eq_true, ite_false] at h2
      unfold hasVertexCollisionB at h2 ⊢
      obtain ⟨x, hx_mem, hx⟩ := List.any_eq_true.mp h2
      obtain ⟨y, hy_mem, hy⟩ := List.any_eq_true.mp hx
      simp only [Bool.and_eq_true] at hy
      apply List.any_eq_true.mpr
      refine ⟨x, hx_mem, List.any_eq_true.mpr ⟨y, hy_mem, ?_⟩⟩
      simp only [Bool.and_eq_true]
      have hcol : MultisetEq ([b, a].map (dPos x)) ([b, a].map (dPos y)) := meqB_sound
        (fun c hc_m => by rw [List.mem_map] at hc_m; obtain ⟨w, _, hw⟩ := hc_m; rw [← hw]; exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hPos_bounded x (mem_finList x)) w (mem_finList w)))
        (fun c hc_m => by rw [List.mem_map] at hc_m; obtain ⟨w, _, hw⟩ := hc_m; rw [← hw]; exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hPos_bounded y (mem_finList y)) w (mem_finList w)))
        hy.2
      exact ⟨hy.1, meqB_complete ((multisetEq_swap_pair (dPos x) a b).trans (hcol.trans (multisetEq_swap_pair (dPos y) b a)))⟩
  · simp at hlen

theorem hPos_ce_forall : ∀ L : List (Fin 10), L.Nodup → L.length ≤ 1 → (∀ u ∈ L, u ≠ 2) →
    hasEdgeCollisionB dPos edgesPosList 2 L = true := by
  intro L hnd hlen hne
  rcases L with _ | ⟨a, _ | ⟨b, _⟩⟩
  · have hc := hPos_ce_check
    unfold checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1
  · have ha : a ≠ 2 := hne a List.mem_cons_self
    have hc := hPos_ce_check
    unfold checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    have h1 := List.all_eq_true.mp hc.2 a (mem_finList a)
    simp [beq_false_of_ne ha] at h1
    exact h1
  · simp at hlen

-- Resolving set proof for G^+_m vertices
theorem gPos_v_resolves (m1 : Nat) :
    IsMultisetResolvingSet (ChainGraph (m1 := m1) HPos 2)
      (chainConnected m1 HPos 2 hPos_connected) (mkResSet bPosSub) := by
  let hc := chainConnected m1 HPos 2 hPos_connected
  refine ⟨mkResSet_ne_nil bPosSub, ?_⟩
  have hdist : ∀ u v : ChainV m1 10 2,
      dist (ChainGraph HPos 2) hc u v = closedDist dPos u v :=
    chainDist_eq dPos hPos_valid hPos_connected hPos_dist hc
  -- Helper: countLE 10 for z1, z2, copy i x
  have hz1_le : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z1)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    -- Show z1 gives 0 (≤ 10) and all copies give ≥ 12 (> 10)
    have hfz1 : dist (ChainGraph HPos 2) hc .z1 .z1 = 0 := dist_self _ hc .z1
    have hcopy : ∀ j (u : { u : Fin 10 // u ≠ 2 }),
        10 < dist (ChainGraph HPos 2) hc .z1 (.copy j u) := by
      intro j u; rw [hdist]; simp only [closedDist]
      have := (hPos_u_bds u.1 u.2).1
      omega
    unfold mkResSet
    simp only [List.map_cons, List.filter_cons, hfz1, show decide (0 ≤ 10) = true from rfl, ite_true, List.length_cons]
    suffices hz : ∀ L : List (ChainV m1 10 2), (∀ s ∈ L, 10 < dist (ChainGraph HPos 2) hc .z1 s) →
        ((L.map (dist (ChainGraph HPos 2) hc .z1)).filter (fun x => decide (x ≤ 10))).length = 0 by
      rw [hz]
      intro s hs
      rw [List.mem_flatMap] at hs
      obtain ⟨j, _, hj⟩ := hs
      rw [copyList, List.mem_map] at hj
      obtain ⟨u, _, rfl⟩ := hj
      exact hcopy j u
    intro L hL
    induction L with
    | nil => rfl
    | cons a t ih =>
      have ha := hL a List.mem_cons_self
      have hd : decide (dist (ChainGraph HPos 2) hc .z1 a ≤ 10) = false := decide_eq_false (by omega)
      simp only [List.map_cons, List.filter_cons, hd, Bool.false_eq_true, ite_false]
      exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
  have hz2_le : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z2)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    have hfz2 : dist (ChainGraph HPos 2) hc .z2 .z1 = 2 := by rw [hdist]; rfl
    have hcopy : ∀ j (u : { u : Fin 10 // u ≠ 2 }),
        10 < dist (ChainGraph HPos 2) hc .z2 (.copy j u) := by
      intro j u; rw [hdist]; simp only [closedDist]
      have := (hPos_u_bds u.1 u.2).1
      omega
    unfold mkResSet
    simp only [List.map_cons, List.filter_cons, hfz2, show decide (2 ≤ 10) = true from rfl, ite_true, List.length_cons]
    suffices hz : ∀ L : List (ChainV m1 10 2), (∀ s ∈ L, 10 < dist (ChainGraph HPos 2) hc .z2 s) →
        ((L.map (dist (ChainGraph HPos 2) hc .z2)).filter (fun x => decide (x ≤ 10))).length = 0 by
      rw [hz]
      intro s hs
      rw [List.mem_flatMap] at hs
      obtain ⟨j, _, hj⟩ := hs
      rw [copyList, List.mem_map] at hj
      obtain ⟨u, _, rfl⟩ := hj
      exact hcopy j u
    intro L hL
    induction L with
    | nil => rfl
    | cons a t ih =>
      have ha := hL a List.mem_cons_self
      have hd : decide (dist (ChainGraph HPos 2) hc .z2 a ≤ 10) = false := decide_eq_false (by omega)
      simp only [List.map_cons, List.filter_cons, hd, Bool.false_eq_true, ite_false]
      exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
  -- Copy helpers
  have hcopy_le : ∀ i x, countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.copy i x))) 10 = 3 := by
    intro i x
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split bPosSub (dist (ChainGraph HPos 2) hc (.copy i x)) 10 i ?_ ?_ ?_
    · rw [hdist]; simp only [closedDist]
      have := (hPos_u_bds x.1 x.2).1
      omega
    · intro u hu
      rw [hdist]; simp only [closedDist, ite_true]
      have hmem : u.1 ∈ bPos := by rw [← bPosSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      have := hPos_u_le5 x.1 x.2 u.1 hmem
      omega
    · intro j u hji
      rw [hdist]; simp only [closedDist, hji.symm, ite_false]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      have h1 : 1 ≤ dPos x.1 2 := by rw [hPos_symm]; exact (hPos_u_bds x.1 x.2).1
      omega
  -- Also countLE 5 for copy i x is 3
  have hcopy_le5 : ∀ i x, countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.copy i x))) 5 = 3 := by
    intro i x
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split bPosSub (dist (ChainGraph HPos 2) hc (.copy i x)) 5 i ?_ ?_ ?_
    · rw [hdist]; simp only [closedDist]; omega
    · intro u hu
      rw [hdist]; simp only [closedDist, ite_true]
      have hmem : u.1 ∈ bPos := by rw [← bPosSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      exact hPos_u_le5 x.1 x.2 u.1 hmem
    · intro j u hji
      rw [hdist]; simp only [closedDist, hji.symm, ite_false]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      omega
  -- Now prove pairwise distinctness for u, v : ChainV
  -- First helper: z1 is never equal to z2, path t, or copy i x
  have hz1_ne : ∀ v : ChainV m1 10 2,
      MultisetEq ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z1))
                 ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc v)) → .z1 = v := by
    intro v hm
    have hc0 : 1 ≤ ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z1)).count 0 := by
      have := count_mkResSet_ge_one_z1 bPosSub (dist (ChainGraph HPos 2) hc .z1)
      rw [dist_self] at this; exact this
    rw [hm 0] at hc0
    have hle1 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc v)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz1_le]
    cases v with
    | z1 => rfl
    | z2 =>
      have h0 : ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z2)).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hdist]; simp [closedDist]
        · intro j s; rw [hdist]; simp [closedDist]
      omega
    | path t =>
      have h0 : ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hdist]; simp [closedDist]
        · intro j s; rw [hdist]; simp only [closedDist]
          have := (hPos_u_bds s.1 s.2).1
          omega
      omega
    | copy i x => rw [hcopy_le] at hle1; omega
  -- Helper: z2 is never equal to path t or copy i x
  have hz2_ne : ∀ v : ChainV m1 10 2,
      MultisetEq ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z2))
                 ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc v)) → .z2 = v := by
    intro v hm
    have hc2 : 1 ≤ ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z2)).count 2 := by
      have := count_mkResSet_ge_one_z1 bPosSub (dist (ChainGraph HPos 2) hc .z2)
      have hz21 : dist (ChainGraph HPos 2) hc .z2 .z1 = 2 := by rw [hdist]; rfl
      rw [hz21] at this; exact this
    rw [hm 2] at hc2
    have hle1 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc v)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz2_le]
    cases v with
    | z1 => exact (hz1_ne .z2 hm.symm).symm
    | z2 => rfl
    | path t =>
      -- Check t = 0 (dist to z1 is 1, not 2), t = 1 (dist to 0_0 is 10, so countLE 10 ≥ 2), t ≥ 2 (dist to S_j has all 3 in ≤ 10 if any ≤ 2)
      by_cases ht0 : t.1 = 0
      · have h0 : ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))).count 2 = 0 := by
          apply count_mkResSet_eq_zero_of_ne
          · rw [hdist]; simp [closedDist]; omega
          · intro j s; rw [hdist]; simp only [closedDist]
            have : absDiff t.1 (10 + 20 * j.1) ≥ 10 := by unfold absDiff; split <;> omega
            omega
        omega
      · by_cases ht1 : t.1 = 1
        · -- copy 0 ⟨0, _⟩ has dist 10 ≤ 10 AND z1 has dist 2 ≤ 10!
          have hmem_s : (⟨0, by decide⟩ : { u : Fin 10 // u ≠ 2 }) ∈ bPosSub := by decide
          have hc10 : 1 ≤ ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))).count 10 := by
            have := count_mkResSet_ge_one_copy bPosSub (dist (ChainGraph HPos 2) hc (.path t))
              ⟨0, Nat.zero_lt_succ m1⟩ ⟨0, by decide⟩ hmem_s
            have hd10 : dist (ChainGraph HPos 2) hc (.path t) (.copy ⟨0, Nat.zero_lt_succ m1⟩ ⟨0, by decide⟩) = 10 := by
              rw [hdist]; simp only [closedDist, ht1]; decide
            rw [hd10] at this; exact this
          have hc10_z2 : ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc .z2)).count 10 = 0 := by
            apply count_mkResSet_eq_zero_of_ne
            · rw [hdist]; simp [closedDist]
            · intro j s; rw [hdist]; simp only [closedDist]
              have := (hPos_u_bds s.1 s.2).1
              omega
          have := hm 10; omega
        · -- t ≥ 2: z1 gives t+1 ≥ 3 ≠ 2, so 2 must come from copy j s, meaning absDiff t (10+20j) + dPos 2 s = 2 -> absDiff ≤ 1 -> all 3 of S_j ≤ 4 ≤ 10, so countLE 10 ≥ 3!
          have hmem := List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc2)
          rw [List.mem_map] at hmem
          obtain ⟨s, hs, hfs⟩ := hmem
          unfold mkResSet at hs
          rw [List.mem_cons] at hs
          rcases hs with rfl | hs
          · rw [hdist] at hfs; simp [closedDist] at hfs; omega
          · rw [List.mem_flatMap] at hs
            obtain ⟨j, _, hj⟩ := hs
            rw [copyList, List.mem_map] at hj
            obtain ⟨u, _, rfl⟩ := hj
            rw [hdist] at hfs; simp only [closedDist] at hfs
            have hdu := (hPos_u_bds u.1 u.2).1
            have habs : absDiff t.1 (10 + 20 * j.1) ≤ 1 := by omega
            have hle3 : 3 ≤ countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 10 := by
              rw [countLE_eq_filter_length]
              have hsub : ∀ v_s ∈ bPosSub, dist (ChainGraph HPos 2) hc (.path t) (.copy j v_s) ≤ 10 := by
                intro v_s _; rw [hdist]; simp only [closedDist]
                have h3 := (hPos_u_bds v_s.1 v_s.2).2
                omega
              -- countLE on copyList j ≥ 3
              have hc_list : ((copyList (m1 := m1) bPosSub j).map (dist (ChainGraph HPos 2) hc (.path t))).length = 3 := by
                simp [copyList, bPosSub]
              have hfilt_eq : (((copyList (m1 := m1) bPosSub j).map (dist (ChainGraph HPos 2) hc (.path t))).filter (fun x => decide (x ≤ 10))).length = 3 := by
                rw [← hc_list]
                apply filter_length_all_true
                intro d hd
                rw [copyList, List.map_map, List.mem_map] at hd
                obtain ⟨v_s, hv_s, rfl⟩ := hd
                exact decide_eq_true (hsub v_s hv_s)
              -- Actually easier: just prove filter_length on flatMap ≥ filter_length on copyList j!
              -- Wait: even simpler! Count 0..4 gives distinct/sum ≥ 3? No, just count_mkResSet_map + sum or List.filter on flatMap!
              -- Wait: why not just notice that if a, b, c ∈ S_j have distances ≤ 4, maybe they're distinct? No, just prove filter_length_flatMap_ge!
              suffices hfl : (((copyList (m1 := m1) bPosSub j).map (dist (ChainGraph HPos 2) hc (.path t))).filter (fun x => decide (x ≤ 10))).length ≤
                  (((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))).filter (fun x => decide (x ≤ 10))).length by
                omega
              unfold mkResSet
              simp only [List.map_cons, List.filter_cons]
              have hsub_gen : ∀ (is : List (Fin (m1 + 1))), j ∈ is →
                  (((copyList (m1 := m1) bPosSub j).map (dist (ChainGraph HPos 2) hc (.path t))).filter (fun x => decide (x ≤ 10))).length ≤
                  (((is.flatMap (copyList bPosSub)).map (dist (ChainGraph HPos 2) hc (.path t))).filter (fun x => decide (x ≤ 10))).length := by
                intro is his
                induction is with
                | nil => simp at his
                | cons k kt ihk =>
                  simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append]
                  rcases List.mem_cons.mp his with rfl | hmem
                  · omega
                  · have := ihk hmem; omega
              have h1 := hsub_gen (finList (m1 + 1)) (mem_finList j)
              split <;> simp <;> omega
            omega
    | copy i x => rw [hcopy_le] at hle1; omega
  -- Helper: copy i x vs path t
  have hcopy_ne_path : ∀ i x t,
      MultisetEq ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.copy i x)))
                 ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) → False := by
    intro i x t hm
    have hle5 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 5 = 3 := by
      rw [← countLE_multisetEq 5 hm, hcopy_le5]
    have hle10 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 10 = 3 := by
      rw [← countLE_multisetEq 10 hm, hcopy_le]
    -- Since countLE 5 = countLE 10 = 3, t + 1 ≤ 5 or t + 1 ≥ 11!
    -- If t + 1 ≤ 5 (t ≤ 4), then for all j, absDiff t (10+20j) ≥ 6, so copies give ≥ 7, hence countLE 5 ≤ 1 < 3!
    have ht_ge10 : 10 ≤ t.1 := by
      by_cases ht5 : t.1 ≤ 4
      · have hle5_le1 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 5 ≤ 1 := by
          rw [countLE_eq_filter_length]
          unfold mkResSet
          simp only [List.map_cons, List.filter_cons]
          have hzero : ∀ (is : List (Fin (m1 + 1))),
              (((is.flatMap (copyList bPosSub)).map (dist (ChainGraph HPos 2) hc (.path t))).filter (fun x => decide (x ≤ 5))).length = 0 := by
            intro is
            induction is with
            | nil => rfl
            | cons j jt ihj =>
              simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append, ihj, Nat.add_zero]
              clear ihj
              have hgt5 : ∀ s ∈ bPosSub, 5 < dist (ChainGraph HPos 2) hc (.path t) (.copy j s) := by
                intro s _; rw [hdist]; simp only [closedDist]
                have h1 := (hPos_u_bds s.1 s.2).1
                have habs : 6 ≤ absDiff t.1 (10 + 20 * j.1) := by unfold absDiff; split <;> omega
                omega
              apply filter_length_all_false
              intro d hd
              rw [copyList, List.map_map, List.mem_map] at hd
              obtain ⟨s, hs, rfl⟩ := hd
              dsimp only [Function.comp_apply]
              exact decide_eq_false (by have := hgt5 s hs; omega)
          split <;> simp only [List.length_cons, hzero (finList (m1 + 1))] <;> omega
        omega
      · by_cases ht9 : t.1 ≤ 9
        · -- 5 ≤ t ≤ 9, so t + 1 ∈ [6..10] is ≤ 10 and > 5, making countLE 10 ≥ countLE 5 + 1 = 4!
          have hz1_in : dist (ChainGraph HPos 2) hc (.path t) .z1 ≤ 10 ∧ 5 < dist (ChainGraph HPos 2) hc (.path t) .z1 := by
            rw [hdist]; simp [closedDist]; omega
          -- Actually, count (t+1) is ≥ 1, and t+1 ∈ [6..10], so countLE 10 ≥ countLE 5 + count (t+1) ≥ 4!
          -- Wait: countLE 10 = countLE 5 + sum_{c=6}^{10} count c!
          have hc_t1 : 1 ≤ ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))).count (t.1 + 1) := by
            have := count_mkResSet_ge_one_z1 bPosSub (dist (ChainGraph HPos 2) hc (.path t))
            rw [hdist] at this; exact this
          -- Show filter_length (≤ 5) + count (t+1) ≤ filter_length (≤ 10)
          have hgap : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 5 +
              ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))).count (t.1 + 1) ≤
              countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 10 := by
            rw [countLE_eq_filter_length, countLE_eq_filter_length]
            generalize (mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t)) = M
            induction M with
            | nil => simp
            | cons a as iha =>
              simp only [List.filter_cons, List.count_cons]
              by_cases ha5 : a ≤ 5
              · have ha10 : a ≤ 10 := by omega
                have hne : (a == t.1 + 1) = false := beq_false_of_ne (by omega)
                simp [decide_eq_true ha5, decide_eq_true ha10, hne]; omega
              · by_cases ha10 : a ≤ 10
                · by_cases hae : a = t.1 + 1
                  · have heq : (a == t.1 + 1) = true := beq_iff_eq.mpr hae
                    simp only [decide_eq_false ha5, decide_eq_true ha10, heq, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons]
                    omega
                  · have hne : (a == t.1 + 1) = false := beq_false_of_ne hae
                    simp only [decide_eq_false ha5, decide_eq_true ha10, hne, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons, Nat.add_zero]
                    omega
                · have hne : (a == t.1 + 1) = false := beq_false_of_ne (by omega)
                  simp [decide_eq_false ha5, decide_eq_false ha10, hne]; omega
          omega
        · omega
    -- Now t ≥ 10! So count (t+1) is NOT in [0..5]. Thus the 3 elements in [0..5] come from some copy j!
    -- Actually, find the smallest element of M(path t): since countLE 5 = 3, there is SOME copy j with qCount > 0 at absDiff ≤ 4, OR count_path_v!
    -- Even simpler: since countLE 5 = 3 and d(path t, z1) = t + 1 ≥ 11 > 5,
    -- look at the copy j minimizing absDiff t (10 + 20*j): if some j has absDiff t (10 + 20*j) ≤ 4, it's unique!
    -- Wait: let's just check: EVERY element in M(copy i x) ≤ 5 matches M(path t) ≤ 5!
    -- Pick any c0 ∈ bPos.map (dPos x.1), wait: let j be the copy nearest to t? No, there exists j and s ∈ bPosSub with d(path t, copy j s) ≤ 5!
    have hex_j : ∃ j : Fin (m1 + 1), absDiff t.1 (10 + 20 * j.1) ≤ 4 := by
      apply Classical.byContradiction
      intro hno
      have hle0 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 5 = 0 := by
        rw [countLE_eq_filter_length]
        apply filter_le_length_mkResSet_gt
        · rw [hdist]; simp [closedDist]; omega
        · intro j s
          have hj : 5 ≤ absDiff t.1 (10 + 20 * j.1) := by
            apply Classical.byContradiction; intro hlt; exact hno ⟨j, by omega⟩
          rw [hdist]; simp only [closedDist]
          have h1 := (hPos_u_bds s.1 s.2).1
          omega
      omega
    obtain ⟨j, hj⟩ := hex_j
    -- For any j' ≠ j, absDiff t (10 + 20 * j') ≥ 16, so f (copy j' s) > 10!
    have hj_out : ∀ j' s', j' ≠ j → 10 < dist (ChainGraph HPos 2) hc (.path t) (.copy j' s') := by
      intro j' s' hne
      rw [hdist]; simp only [closedDist]
      have hdiff : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * j'.1) := by
        unfold absDiff; have : j.1 ≠ j'.1 := fun h => hne (Fin.ext h).symm; split <;> omega
      have h16 : 16 ≤ absDiff t.1 (10 + 20 * j'.1) := by
        unfold absDiff at hj hdiff ⊢; split at hj <;> split at hdiff <;> split <;> omega
      omega
    have hz_gt10 : 10 < dist (ChainGraph HPos 2) hc (.path t) .z1 := by
      rw [hdist]; simp [closedDist]; omega
    -- Therefore for ALL c ≤ 5, count c of M(copy i x) = count c of M(path t) gives:
    -- (bPosSub.map (dPos x.1)).count c = (bPosSub.map (fun s => absDiff t.1 (10 + 20*j.1) + dPos 2 s.1)).count c!
    have hmeq_c : MultisetEq (bPos.map (dPos x.1)) [absDiff t.1 (10 + 20 * j.1) + 1, absDiff t.1 (10 + 20 * j.1) + 2, absDiff t.1 (10 + 20 * j.1) + 3] := by
      intro c
      by_cases hc5 : c ≤ 5
      · have hc10 : c ≤ 10 := by omega
        have h1 := count_mkResSet_small bPosSub (dist (ChainGraph HPos 2) hc (.copy i x)) i c hc10
          (by rw [hdist]; simp only [closedDist]; omega)
          (fun k s hki => by
            rw [hdist]; simp only [closedDist, hki.symm, ite_false]
            have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
              unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
            omega)
        have h2 := count_mkResSet_small bPosSub (dist (ChainGraph HPos 2) hc (.path t)) j c hc10 hz_gt10 hj_out
        have hm_c := hm c
        rw [h1, h2] at hm_c
        have hL : (bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.copy i x) (.copy i s))) = bPos.map (dPos x.1) := by
          rw [← bPosSub_map_eq, List.map_map]; congr 1; funext s
          rw [hdist]; simp [closedDist]
        have hR : (bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.path t) (.copy j s))) =
            [absDiff t.1 (10 + 20 * j.1) + 1, absDiff t.1 (10 + 20 * j.1) + 2, absDiff t.1 (10 + 20 * j.1) + 3] := by
          have hmap1 : bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.path t) (.copy j s)) =
              (bPosSub.map (fun s => dPos 2 s.1)).map (fun k => absDiff t.1 (10 + 20 * j.1) + k) := by
            rw [List.map_map]; congr 1; funext s; rw [hdist]; simp [closedDist]
          rw [hmap1, bPosSub_dists]; rfl
        rw [hL, hR] at hm_c
        exact hm_c
      · -- Wait: for c > 5, bPos.map (dPos x.1) has count 0; what about [c0+1, c0+2, c0+3] when c0 ∈ [3, 4]?
        -- Ah! If c0 ∈ [3, 4], then c0 + 3 ≥ 6, so countLE 5 (path t) would be ≤ 2 < 3! Contradiction!
        have hc0_le2 : absDiff t.1 (10 + 20 * j.1) ≤ 2 := by
          by_cases hc0 : absDiff t.1 (10 + 20 * j.1) ≤ 2
          · exact hc0
          · -- If absDiff ≥ 3, then d(path t, copy j ⟨8, _⟩) = absDiff + 3 ≥ 6, so countLE 5 ≤ 2!
            have hle2 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 5 ≤ 2 := by
              rw [countLE_eq_filter_length]
              have h1 := count_mkResSet_small bPosSub (dist (ChainGraph HPos 2) hc (.path t)) j
              -- Even easier: countLE 5 = (M.filter (≤ 5)).length = (bPosSub.map ... .filter (≤ 5)).length ≤ 2!
              -- Wait: use countLE_eq_filter_length -> filter_length on copy j!
              -- Since countLE 5 ≤ sum_{c ≤ 5} count c, and for each c ≤ 5 count c = (bPosSub.map ...).count c,
              -- summing over c ≤ 5 gives countLE (bPosSub.map ...) 5!
              have hsum5 : countLE ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.path t))) 5 =
                  countLE (bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.path t) (.copy j s))) 5 := by
                unfold countLE
                congr 1
                apply List.map_congr_left
                intro c' hc'
                have hc'5 : c' ≤ 5 := Nat.le_of_lt_succ (lt_of_mem_listRange hc')
                exact count_mkResSet_small bPosSub (dist (ChainGraph HPos 2) hc (.path t)) j c' (by omega) hz_gt10 hj_out
              have hle_len : countLE (bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.path t) (.copy j s))) 5 ≤ 2 := by
                rw [countLE_eq_filter_length]
                have hgt5 : 5 < dist (ChainGraph HPos 2) hc (.path t) (.copy j ⟨8, by decide⟩) := by
                  rw [hdist]; simp only [closedDist]
                  have : dPos 2 8 = 3 := by decide
                  omega
                have hsub_len : ((bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.path t) (.copy j s))).filter (fun x => decide (x ≤ 5))).length ≤ 2 := by
                  simp only [bPosSub, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
                    decide_eq_false (by omega : ¬ dist (ChainGraph HPos 2) hc (.path t) (.copy j ⟨8, by decide⟩) ≤ 5),
                    Bool.false_eq_true, ite_false]
                  split <;> split <;> simp <;> omega
                exact hsub_len
              rw [← countLE_eq_filter_length, hsum5]
              exact hle_len
            omega
        have h1 : (bPos.map (dPos x.1)).count c = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨w, hw, rfl⟩ := hmem
          have := hPos_u_le5 x.1 x.2 w hw
          omega
        have h2 : ([absDiff t.1 (10 + 20 * j.1) + 1, absDiff t.1 (10 + 20 * j.1) + 2, absDiff t.1 (10 + 20 * j.1) + 3] : List Nat).count c = 0 := by
          apply List.count_eq_zero.mpr; intro hmem; simp at hmem; omega
        rw [h1, h2]
    -- Contradicts hPos_u_props (no x ≠ 2 has bPos.map (dPos x) = [c+1, c+2, c+3])!
    have hx_props := List.all_eq_true.mp hPos_u_props x.1 (mem_finList x.1)
    simp only [beq_false_of_ne x.2, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hx_props
    have hc_mem : absDiff t.1 (10 + 20 * j.1) ∈ listRange 6 := mem_listRange (by omega)
    have hno := List.all_eq_true.mp hx_props.2 (absDiff t.1 (10 + 20 * j.1)) hc_mem
    have hmeq_b := meqB_complete (bound := 10) hmeq_c
    rw [hmeq_b] at hno
    simp at hno
  -- Now finish gPos_v_resolves!
  intro u v hm
  cases u with
  | z1 => exact hz1_ne v hm
  | z2 => exact hz2_ne v hm
  | path t1 =>
    cases v with
    | z1 => exact (hz1_ne (.path t1) hm.symm).symm
    | z2 => exact (hz2_ne (.path t1) hm.symm).symm
    | path t2 =>
      rw [path_v_inj_123 dPos hPos_valid hPos_connected hPos_dist hc bPosSub bPosSub_dists t1 t2 hm]
    | copy j y => exact False.elim (hcopy_ne_path j y t1 hm.symm)
  | copy i x =>
    cases v with
    | z1 => exact (hz1_ne (.copy i x) hm.symm).symm
    | z2 => exact (hz2_ne (.copy i x) hm.symm).symm
    | path t2 => exact False.elim (hcopy_ne_path i x t2 hm)
    | copy j y =>
      -- 1. Small values (≤ 10) match -> bPos.map (dPos x) = bPos.map (dPos y)
      have hmeq_b : MultisetEq (bPos.map (dPos x.1)) (bPos.map (dPos y.1)) := by
        intro c
        by_cases hc10 : c ≤ 10
        · have h1 := count_mkResSet_small bPosSub (dist (ChainGraph HPos 2) hc (.copy i x)) i c hc10
            (by rw [hdist]; simp only [closedDist]; omega)
            (fun k s hki => by
              rw [hdist]; simp only [closedDist, hki.symm, ite_false]
              have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
                unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
              omega)
          have h2 := count_mkResSet_small bPosSub (dist (ChainGraph HPos 2) hc (.copy j y)) j c hc10
            (by rw [hdist]; simp only [closedDist]; omega)
            (fun k s hkj => by
              rw [hdist]; simp only [closedDist, hkj.symm, ite_false]
              have : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * k.1) := by
                unfold absDiff; have : j.1 ≠ k.1 := fun h => hkj (Fin.ext h).symm; split <;> omega
              omega)
          have hmc := hm c
          rw [h1, h2] at hmc
          have hL : (bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.copy i x) (.copy i s))) = bPos.map (dPos x.1) := by
            rw [← bPosSub_map_eq, List.map_map]; congr 1; funext s; rw [hdist]; simp [closedDist]
          have hR : (bPosSub.map (fun s => dist (ChainGraph HPos 2) hc (.copy j y) (.copy j s))) = bPos.map (dPos y.1) := by
            rw [← bPosSub_map_eq, List.map_map]; congr 1; funext s; rw [hdist]; simp [closedDist]
          rw [hL, hR] at hmc
          exact hmc
        · have h1 : (bPos.map (dPos x.1)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hPos_u_le5 x.1 x.2 w hw; omega)
          have h2 : (bPos.map (dPos y.1)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hPos_u_le5 y.1 y.2 w hw; omega)
          rw [h1, h2]
      -- 2. mod 20 ≥ 10 isolates z1 -> i = j and dPos 2 x = dPos 2 y
      have hx_bds := hPos_u_bds x.1 x.2
      have hy_bds := hPos_u_bds y.1 y.2
      have hz1_x : dist (ChainGraph HPos 2) hc (.copy i x) .z1 = 10 + 20 * i.1 + 1 + dPos 2 x.1 := by
        rw [hdist]; rfl
      have hcnt_x : 1 ≤ ((mkResSet (m1 := m1) bPosSub).map (dist (ChainGraph HPos 2) hc (.copy j y))).count
          (10 + 20 * i.1 + 1 + dPos 2 x.1) := by
        rw [← hm, ← hz1_x]
        exact count_mkResSet_ge_one_z1 bPosSub _
      have hz_eq := count_mkResSet_z1_mod20 bPosSub (dist (ChainGraph HPos 2) hc (.copy j y)) j
        (10 + 20 * i.1 + 1 + dPos 2 x.1) hcnt_x (by omega)
        (fun s hs => by
          rw [hdist]; simp only [closedDist, ite_true]
          have hmem : s.1 ∈ bPos := by rw [← bPosSub_map_eq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
          exact hPos_u_le5 y.1 y.2 s.1 hmem)
        (fun k s hkj => by
          rw [hdist]; simp only [closedDist, hkj.symm, ite_false]
          have hs_bds := hPos_u_bds s.1 s.2
          have hy_sym := hPos_symm y.1 2
          refine ⟨dPos y.1 2 + dPos 2 s.1, by omega, by omega, ?_⟩
          rw [absDiff_step20]; omega)
      rw [hdist] at hz_eq; simp only [closedDist] at hz_eq
      have hij : i = j := Fin.ext (by omega)
      have hdr : dPos 2 x.1 = dPos 2 y.1 := by omega
      have hres_xy := List.all_eq_true.mp (List.all_eq_true.mp hPos_b_resolves x.1 (mem_finList x.1)) y.1 (mem_finList y.1)
      have hdx_sym : dPos x.1 2 = dPos 2 x.1 := by rw [← hPos_dist, ← hPos_dist 2 x.1, dist_symm]
      have hdy_sym : dPos y.1 2 = dPos 2 y.1 := by rw [← hPos_dist, ← hPos_dist 2 y.1, dist_symm]
      have hdr' : dPos x.1 2 = dPos y.1 2 := by rw [hdx_sym, hdy_sym, hdr]
      simp [hdr', meqB_complete (bound := 10) hmeq_b] at hres_xy
      subst hij
      have hxy : x = y := Subtype.ext hres_xy
      subst hxy; rfl

-- Helper for edgeDist of liftEdge on copy i s
theorem edgeDist_liftEdge_inside {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (i : Fin (m1 + 1)) (e : Fin h × Fin h) (he : B.adjB e.1 e.2 = true)
    (s : { u : Fin h // u ≠ r }) :
    edgeDist (ChainGraph B r) hc (liftEdge B r i e he) (.copy i s) = edgeDistFn d e s.1 := by
  simp only [liftEdge, edgeDist_mk, edgeDistFn]
  rw [chainDist_eq d hv hcH hd hc, chainDist_eq d hv hcH hd hc]
  have hstep : ∀ x : Fin h, closedDist (m1 := m1) d (liftCopy i x) (.copy i s) = d x s.1 := by
    intro x; unfold liftCopy
    by_cases hxr : x = r
    · subst hxr; simp [closedDist, attachPos_val, absDiff_self]
    · simp [hxr, closedDist]
  rw [hstep e.1, hstep e.2]

theorem edgeDist_liftEdge_z1 {m1 h : Nat} {B : BoolGraph h} {r : Fin h}
    (d : Fin h → Fin h → Nat) (hv : validDistTable B d = true)
    (hcH : Connected B.toSimpleGraph) (hd : ∀ a b, dist B.toSimpleGraph hcH a b = d a b)
    (hc : Connected (ChainGraph (m1 := m1) B r))
    (i : Fin (m1 + 1)) (e : Fin h × Fin h) (he : B.adjB e.1 e.2 = true) :
    edgeDist (ChainGraph B r) hc (liftEdge B r i e he) .z1 =
    10 + 20 * i.1 + 1 + edgeDistFn d e r := by
  have hns : isInCopy (m1 := m1) (h := h) (r := r) i .z1 = false := rfl
  rw [edgeDist_liftEdge_outside d hv hcH hd hc i e he .z1 hns]
  rw [chainDist_eq d hv hcH hd hc]
  simp only [closedDist, attachPos_val]
  omega

theorem hPos_bounded_forall : ∀ x y : Fin 10, dPos x y < 10 := fun x y =>
  decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hPos_bounded x (mem_finList x)) y (mem_finList y))

theorem hPos_e_bds (p : Fin 10 × Fin 10) (hp : p ∈ edgesPosList) : edgeDistFn dPos p 2 ≤ 3 := by
  have := List.all_eq_true.mp hPos_e_props p hp
  simp only [Bool.and_eq_true] at this
  exact decide_eq_true_iff.mp this.1.1

theorem hPos_e_le4 (p : Fin 10 × Fin 10) (hp : p ∈ edgesPosList) (s : Fin 10) (hs : s ∈ aPos) :
    edgeDistFn dPos p s ≤ 4 := by
  have := List.all_eq_true.mp hPos_e_props p hp
  simp only [Bool.and_eq_true] at this
  exact decide_eq_true_iff.mp (List.all_eq_true.mp this.1.2 (edgeDistFn dPos p s) (List.mem_map.mpr ⟨s, hs, rfl⟩))

-- Edge resolving set proof for G^+_m
theorem gPos_e_resolves (m1 : Nat) :
    IsEdgeMultisetResolvingSet (ChainGraph (m1 := m1) HPos 2)
      (chainConnected m1 HPos 2 hPos_connected) (mkResSet aPosSub) := by
  let hc := chainConnected m1 HPos 2 hPos_connected
  refine ⟨mkResSet_ne_nil aPosSub, ?_⟩
  have hdist : ∀ u v : ChainV m1 10 2,
      dist (ChainGraph HPos 2) hc u v = closedDist dPos u v :=
    chainDist_eq dPos hPos_valid hPos_connected hPos_dist hc
  have hedges : ∀ p ∈ edgesPosList, HPos.adjB p.1 p.2 = true :=
    fun p hp => List.all_eq_true.mp hPos_edges_valid p hp
  -- Canonical edge constructors
  let eZ1 : Edge (ChainGraph (m1 := m1) HPos 2) := Edge.mk (.path (pZero m1)) .z1 (pZero_val m1)
  let eZ2 : Edge (ChainGraph (m1 := m1) HPos 2) := Edge.mk (.path (pZero m1)) .z2 (pZero_val m1)
  let ePath : ∀ (t : Nat) (ht : t + 1 < 20 * m1 + 11), Edge (ChainGraph (m1 := m1) HPos 2) :=
    fun t ht => Edge.mk (.path ⟨t, by omega⟩) (.path ⟨t + 1, ht⟩) (Or.inl rfl)
  -- Closed formulas for edgeDist
  have hed_z1_z1 : edgeDist (ChainGraph HPos 2) hc eZ1 .z1 = 0 := by
    change min (dist _ hc (.path (pZero m1)) .z1) (dist _ hc .z1 .z1) = 0
    rw [hdist, hdist]; simp [closedDist]
  have hed_z1_copy : ∀ j (s : { u : Fin 10 // u ≠ 2 }),
      edgeDist (ChainGraph HPos 2) hc eZ1 (.copy j s) = 10 + 20 * j.1 + dPos 2 s.1 := by
    intro j s
    change min (dist _ hc (.path (pZero m1)) (.copy j s)) (dist _ hc .z1 (.copy j s)) = _
    rw [hdist, hdist]; simp only [closedDist, pZero]
    have h0 : absDiff 0 (10 + 20 * j.1) = 10 + 20 * j.1 := by unfold absDiff; split <;> omega
    rw [h0]; omega
  have hed_z2_z1 : edgeDist (ChainGraph HPos 2) hc eZ2 .z1 = 1 := by
    change min (dist _ hc (.path (pZero m1)) .z1) (dist _ hc .z2 .z1) = 1
    rw [hdist, hdist]; simp only [closedDist, pZero]; decide
  have hed_z2_copy : ∀ j (s : { u : Fin 10 // u ≠ 2 }),
      edgeDist (ChainGraph HPos 2) hc eZ2 (.copy j s) = 10 + 20 * j.1 + dPos 2 s.1 := by
    intro j s
    change min (dist _ hc (.path (pZero m1)) (.copy j s)) (dist _ hc .z2 (.copy j s)) = _
    rw [hdist, hdist]; simp only [closedDist, pZero]
    have h0 : absDiff 0 (10 + 20 * j.1) = 10 + 20 * j.1 := by unfold absDiff; split <;> omega
    rw [h0]; omega
  have hed_path_z1 : ∀ t ht, edgeDist (ChainGraph HPos 2) hc (ePath t ht) .z1 = t + 1 := by
    intro t ht
    change min (dist _ hc (.path ⟨t, _⟩) .z1) (dist _ hc (.path ⟨t + 1, ht⟩) .z1) = t + 1
    rw [hdist, hdist]; simp only [closedDist]; omega
  have hed_path_copy : ∀ t ht j (s : { u : Fin 10 // u ≠ 2 }),
      edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j s) =
      min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) + dPos 2 s.1 := by
    intro t ht j s
    change min (dist _ hc (.path ⟨t, _⟩) (.copy j s)) (dist _ hc (.path ⟨t + 1, ht⟩) (.copy j s)) = _
    rw [hdist, hdist]; simp only [closedDist]; omega
  -- countLE 10 for eZ1, eZ2, liftEdge
  have hz1_le : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ1)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    unfold mkResSet
    simp only [List.map_cons, List.filter_cons, hed_z1_z1, decide_eq_true (by omega : 0 ≤ 10), ite_true, List.length_cons]
    have hz : (((finList (m1 + 1)).flatMap (copyList aPosSub)).map (edgeDist (ChainGraph HPos 2) hc eZ1)
        |>.filter (fun x => decide (x ≤ 10))).length = 0 := by
      apply filter_map_length_all_false
      intro v hv
      rw [List.mem_flatMap] at hv; obtain ⟨j, _, hj⟩ := hv
      rw [copyList, List.mem_map] at hj; obtain ⟨s, _, rfl⟩ := hj
      rw [hed_z1_copy]
      have := (hPos_u_bds s.1 s.2).1
      exact decide_eq_false (by omega)
    rw [hz]
  have hz2_le : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ2)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    unfold mkResSet
    simp only [List.map_cons, List.filter_cons, hed_z2_z1, decide_eq_true (by omega : 1 ≤ 10), ite_true, List.length_cons]
    have hz : (((finList (m1 + 1)).flatMap (copyList aPosSub)).map (edgeDist (ChainGraph HPos 2) hc eZ2)
        |>.filter (fun x => decide (x ≤ 10))).length = 0 := by
      apply filter_map_length_all_false
      intro v hv
      rw [List.mem_flatMap] at hv; obtain ⟨j, _, hj⟩ := hv
      rw [copyList, List.mem_map] at hj; obtain ⟨s, _, rfl⟩ := hj
      rw [hed_z2_copy]
      have := (hPos_u_bds s.1 s.2).1
      exact decide_eq_false (by omega)
    rw [hz]
  have hcopy_le : ∀ i p (hp : p ∈ edgesPosList),
      countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p (hedges p hp)))) 10 = 2 := by
    intro i p hp
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split aPosSub _ 10 i ?_ ?_ ?_
    · rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp)]; omega
    · intro u hu
      rw [edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) u]
      have hmem : u.1 ∈ aPos := by rw [← aPosSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      have := hPos_e_le4 p hp u.1 hmem
      omega
    · intro j u hji
      have hns : isInCopy (m1 := m1) (h := 10) (r := 2) i (.copy j u) = false := by
        simp [isInCopy, beq_false_of_ne hji.symm]
      rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) (.copy j u) hns, hdist]
      simp only [closedDist, attachPos_val]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      omega
  have hcopy_le4 : ∀ i p (hp : p ∈ edgesPosList),
      countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p (hedges p hp)))) 4 = 2 := by
    intro i p hp
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split aPosSub _ 4 i ?_ ?_ ?_
    · rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp)]; omega
    · intro u hu
      rw [edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) u]
      have hmem : u.1 ∈ aPos := by rw [← aPosSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      exact hPos_e_le4 p hp u.1 hmem
    · intro j u hji
      have hns : isInCopy (m1 := m1) (h := 10) (r := 2) i (.copy j u) = false := by
        simp [isInCopy, beq_false_of_ne hji.symm]
      rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) (.copy j u) hns, hdist]
      simp only [closedDist, attachPos_val]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      omega
  -- Helper: eZ1 vs any edge
  have hez1_ne : ∀ e : Edge (ChainGraph (m1 := m1) HPos 2),
      MultisetEq ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ1))
                 ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc e)) → eZ1 = e := by
    intro e hm
    have hc0 : 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc e)).count 0 := by
      have hz1 := count_mkResSet_ge_one_z1 aPosSub (edgeDist (ChainGraph HPos 2) hc eZ1)
      rw [hed_z1_z1] at hz1; rw [← hm 0]; exact hz1
    have hle1 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc e)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz1_le]
    rcases chainEdge_cases HPos 2 edgesPosList (adj_in_of_decide HPos edgesPosList hPos_adj_in_list) hedges e with
      rfl | rfl | ⟨t, ht, rfl⟩ | ⟨i, p, hp, rfl⟩
    · rfl
    · have h0 : ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ2)).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hed_z2_z1]; omega
        · intro j s; rw [hed_z2_copy]; have := (hPos_u_bds s.1 s.2).1; omega
      change 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ2)).count 0 at hc0
      omega
    · have h0 : ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hed_path_z1]; omega
        · intro j s; rw [hed_path_copy]; have := (hPos_u_bds s.1 s.2).1; omega
      change 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count 0 at hc0
      omega
    · rw [hcopy_le i p hp] at hle1; omega
  -- Helper: eZ2 vs ePath or liftEdge
  have hez2_ne : ∀ e : Edge (ChainGraph (m1 := m1) HPos 2),
      MultisetEq ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ2))
                 ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc e)) → eZ2 = e := by
    intro e hm
    have hc1 : 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc e)).count 1 := by
      have hz1 := count_mkResSet_ge_one_z1 aPosSub (edgeDist (ChainGraph HPos 2) hc eZ2)
      rw [hed_z2_z1] at hz1; rw [← hm 1]; exact hz1
    have hle1 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc e)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz2_le]
    rcases chainEdge_cases HPos 2 edgesPosList (adj_in_of_decide HPos edgesPosList hPos_adj_in_list) hedges e with
      rfl | rfl | ⟨t, ht, rfl⟩ | ⟨i, p, hp, rfl⟩
    · exact (hez1_ne eZ2 hm.symm).symm
    · rfl
    · by_cases ht0 : t = 0
      · -- At t = 0, copy 0 ⟨0,_⟩ has edgeDist = min 10 9 + 1 = 10, while eZ2 has count 10 = 0!
        have hc10 : 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count 10 := by
          have hmem : (⟨0, by decide⟩ : { u : Fin 10 // u ≠ 2 }) ∈ aPosSub := by decide
          have := count_mkResSet_ge_one_copy aPosSub (edgeDist (ChainGraph HPos 2) hc (ePath t ht))
            ⟨0, Nat.zero_lt_succ m1⟩ ⟨0, by decide⟩ hmem
          have hd10 : edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy ⟨0, Nat.zero_lt_succ m1⟩ ⟨0, by decide⟩) = 10 := by
            rw [hed_path_copy, ht0]
            have : dPos 2 0 = 1 := by decide
            simp only [absDiff, this]; decide
          rw [hd10] at this; exact this
        have hc10_z2 : ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ2)).count 10 = 0 := by
          apply count_mkResSet_eq_zero_of_ne
          · rw [hed_z2_z1]; omega
          · intro j s; rw [hed_z2_copy]; have := (hPos_u_bds s.1 s.2).1; omega
        have hm10 : ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc eZ2)).count 10 =
            ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count 10 := hm 10
        omega
      · -- For t ≥ 1, count 1 ≥ 1 must come from some copy j s, making countLE 10 ≥ 2!
        change 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count 1 at hc1
        change countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 10 = 1 at hle1
        have hmem := List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1)
        rw [List.mem_map] at hmem
        obtain ⟨s, hs, hfs⟩ := hmem
        unfold mkResSet at hs; rw [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rw [hed_path_z1] at hfs; omega
        · rw [List.mem_flatMap] at hs; obtain ⟨j, _, hj⟩ := hs
          rw [copyList, List.mem_map] at hj; obtain ⟨u, _, rfl⟩ := hj
          rw [hed_path_copy] at hfs
          have hdu := (hPos_u_bds u.1 u.2).1
          have hmin0 : min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) = 0 := by omega
          have hle2 : 2 ≤ countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 10 := by
            rw [countLE_eq_filter_length]
            have hsub : ∀ v_s ∈ aPosSub, edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j v_s) ≤ 10 := by
              intro v_s _; rw [hed_path_copy, hmin0]
              have := (hPos_u_bds v_s.1 v_s.2).2; omega
            have hfilt_eq : (((copyList (m1 := m1) aPosSub j).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).filter
                (fun x => decide (x ≤ 10))).length = 2 := by
              have hlen : ((copyList (m1 := m1) aPosSub j).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).length = 2 := by
                simp [copyList, aPosSub]
              rw [← hlen]
              apply filter_length_all_true
              intro d hd
              rw [copyList, List.map_map, List.mem_map] at hd
              obtain ⟨v_s, hv_s, rfl⟩ := hd
              exact decide_eq_true (hsub v_s hv_s)
            unfold mkResSet
            simp only [List.map_cons, List.filter_cons]
            have hsub_gen : ∀ (is : List (Fin (m1 + 1))), j ∈ is →
                (((copyList (m1 := m1) aPosSub j).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).filter (fun x => decide (x ≤ 10))).length ≤
                (((is.flatMap (copyList aPosSub)).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).filter (fun x => decide (x ≤ 10))).length := by
              intro is his
              induction is with
              | nil => simp at his
              | cons k kt ihk =>
                simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append]
                rcases List.mem_cons.mp his with rfl | hmem
                · omega
                · have := ihk hmem; omega
            have h1 := hsub_gen (finList (m1 + 1)) (mem_finList j)
            split <;> simp <;> omega
          omega
    · rw [hcopy_le i p hp] at hle1; omega
  -- Helper: liftEdge i p vs ePath t ht
  have hcopy_ne_path : ∀ i p (hp : p ∈ edgesPosList) t (ht : t + 1 < 20 * m1 + 11),
      MultisetEq ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p (hedges p hp))))
                 ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) → False := by
    intro i p hp t ht hm
    have hle4 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 4 = 2 := by
      rw [← countLE_multisetEq 4 hm, hcopy_le4 i p hp]
    have hle10 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 10 = 2 := by
      rw [← countLE_multisetEq 10 hm, hcopy_le i p hp]
    -- Show 10 ≤ t: if t ≤ 3 then copies give ≥ 7 so countLE 4 ≤ 1; if 4 ≤ t ≤ 9 then t+1 ∈ [5..10] so countLE 10 ≥ 3!
    have ht_ge10 : 10 ≤ t := by
      by_cases ht3 : t ≤ 3
      · have hle4_le1 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 4 ≤ 1 := by
          rw [countLE_eq_filter_length]
          unfold mkResSet; simp only [List.map_cons, List.filter_cons]
          have hzero : ∀ (is : List (Fin (m1 + 1))),
              (((is.flatMap (copyList aPosSub)).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).filter (fun x => decide (x ≤ 4))).length = 0 := by
            intro is
            induction is with
            | nil => rfl
            | cons j jt ihj =>
              simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append, ihj, Nat.add_zero]
              clear ihj
              change ((aPosSub.map (fun s => edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j s))).filter
                (fun x => decide (x ≤ 4))).length = 0
              apply filter_map_length_all_false
              intro s _
              rw [hed_path_copy]
              have h1 := (hPos_u_bds s.1 s.2).1
              have ha1 : 6 ≤ absDiff t (10 + 20 * j.1) := by unfold absDiff; split <;> omega
              have ha2 : 5 ≤ absDiff (t + 1) (10 + 20 * j.1) := by unfold absDiff; split <;> omega
              exact decide_eq_false (by omega)
          split <;> simp only [List.length_cons, hzero (finList (m1 + 1))] <;> omega
        omega
      · by_cases ht9 : t ≤ 9
        · have hc_t1 : 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count (t + 1) := by
            have := count_mkResSet_ge_one_z1 aPosSub (edgeDist (ChainGraph HPos 2) hc (ePath t ht))
            rw [hed_path_z1] at this; exact this
          have hgap : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 4 +
              ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count (t + 1) ≤
              countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 10 := by
            rw [countLE_eq_filter_length, countLE_eq_filter_length]
            generalize (mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht)) = M
            induction M with
            | nil => simp
            | cons a as iha =>
              simp only [List.filter_cons, List.count_cons]
              by_cases ha4 : a ≤ 4
              · have ha10 : a ≤ 10 := by omega
                have hne : (a == t + 1) = false := beq_false_of_ne (by omega)
                simp [decide_eq_true ha4, decide_eq_true ha10, hne]; omega
              · by_cases ha10 : a ≤ 10
                · by_cases hae : a = t + 1
                  · have heq : (a == t + 1) = true := beq_iff_eq.mpr hae
                    simp only [decide_eq_false ha4, decide_eq_true ha10, heq, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons]
                    omega
                  · have hne : (a == t + 1) = false := beq_false_of_ne hae
                    simp only [decide_eq_false ha4, decide_eq_true ha10, hne, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons, Nat.add_zero]
                    omega
                · have hne : (a == t + 1) = false := beq_false_of_ne (by omega)
                  simp [decide_eq_false ha4, decide_eq_false ha10, hne]; omega
          omega
        · omega
    -- Find copy j with min absDiff ≤ 3
    have hex_j : ∃ j : Fin (m1 + 1), min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) ≤ 3 := by
      apply Classical.byContradiction
      intro hno
      have hle0 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 4 = 0 := by
        rw [countLE_eq_filter_length]
        apply filter_le_length_mkResSet_gt
        · rw [hed_path_z1]; omega
        · intro j s
          have hj : 4 ≤ min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) := by
            apply Classical.byContradiction; intro hlt; exact hno ⟨j, by omega⟩
          rw [hed_path_copy]
          have h1 := (hPos_u_bds s.1 s.2).1
          omega
      omega
    obtain ⟨j, hj⟩ := hex_j
    let c0 := min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1))
    have hc0_def : c0 = min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) := rfl
    have hj_out : ∀ j' s', j' ≠ j → 10 < edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j' s') := by
      intro j' s' hne
      rw [hed_path_copy]
      have hdiff : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * j'.1) := by
        unfold absDiff; have : j.1 ≠ j'.1 := fun h => hne (Fin.ext h).symm; split <;> omega
      have hj_cases : absDiff t (10 + 20 * j.1) ≤ 3 ∨ absDiff (t + 1) (10 + 20 * j.1) ≤ 3 := by omega
      have hmin_ge : 16 ≤ min (absDiff t (10 + 20 * j'.1)) (absDiff (t + 1) (10 + 20 * j'.1)) := by
        rcases hj_cases with h | h <;> unfold absDiff at h hdiff ⊢ <;>
          split at h <;> split at hdiff <;> split <;> split <;> omega
      omega
    have hz_gt10 : 10 < edgeDist (ChainGraph HPos 2) hc (ePath t ht) .z1 := by
      rw [hed_path_z1]; omega
    have hc0_le1 : c0 ≤ 1 := by
      by_cases hc0 : c0 ≤ 1
      · exact hc0
      · have hle1 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 4 ≤ 1 := by
          have hsum4 : countLE ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))) 4 =
              countLE (aPosSub.map (fun s => edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j s))) 4 := by
            unfold countLE; congr 1; apply List.map_congr_left
            intro c' hc'
            have hc'4 : c' ≤ 4 := Nat.le_of_lt_succ (lt_of_mem_listRange hc')
            exact count_mkResSet_small aPosSub (edgeDist (ChainGraph HPos 2) hc (ePath t ht)) j c' (by omega) hz_gt10 hj_out
          rw [hsum4, countLE_eq_filter_length]
          have hgt4 : 4 < edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j ⟨8, by decide⟩) := by
            rw [hed_path_copy]
            have hd8 : dPos 2 (⟨8, by decide⟩ : { u : Fin 10 // u ≠ 2 }).1 = 3 := by decide
            rw [hd8]
            omega
          simp only [aPosSub, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
            decide_eq_false (by omega : ¬ edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j ⟨8, by decide⟩) ≤ 4),
            Bool.false_eq_true, ite_false]
          split <;> simp <;> omega
        omega
    have hmeq_c : MultisetEq (aPos.map (edgeDistFn dPos p)) [c0 + 1, c0 + 3] := by
      intro c
      by_cases hc4 : c ≤ 4
      · have hc10 : c ≤ 10 := by omega
        have h1 := count_mkResSet_small aPosSub (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p (hedges p hp))) i c hc10
          (by rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp)]; omega)
          (fun k s hki => by
            have hns : isInCopy (m1 := m1) (h := 10) (r := 2) i (.copy k s) = false := by
              simp [isInCopy, beq_false_of_ne hki.symm]
            rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) (.copy k s) hns, hdist]
            simp only [closedDist, attachPos_val]
            have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
              unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
            omega)
        have h2 := count_mkResSet_small aPosSub (edgeDist (ChainGraph HPos 2) hc (ePath t ht)) j c hc10 hz_gt10 hj_out
        have hm_c := hm c
        rw [h1, h2] at hm_c
        have hL : (aPosSub.map (fun s => edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p (hedges p hp)) (.copy i s))) =
            aPos.map (edgeDistFn dPos p) := by
          rw [← aPosSub_map_eq, List.map_map]; congr 1; funext s
          exact edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) s
        have hR : (aPosSub.map (fun s => edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j s))) =
            [c0 + 1, c0 + 3] := by
          have hmap1 : aPosSub.map (fun s => edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j s)) =
              (aPosSub.map (fun s => dPos 2 s.1)).map (fun k => c0 + k) := by
            rw [List.map_map]; congr 1; funext s; dsimp only [Function.comp_apply]; rw [hed_path_copy]
          rw [hmap1, aPosSub_dists]; rfl
        rw [hL, hR] at hm_c
        exact hm_c
      · have h1 : (aPos.map (edgeDistFn dPos p)).count c = 0 := by
          apply List.count_eq_zero.mpr; intro hmem
          rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
          have := hPos_e_le4 p hp w hw; omega
        have h2 : ([c0 + 1, c0 + 3] : List Nat).count c = 0 := by
          apply List.count_eq_zero.mpr; intro hmem; simp at hmem; omega
        rw [h1, h2]
    have hp_props := List.all_eq_true.mp hPos_e_props p hp
    simp only [Bool.and_eq_true] at hp_props
    have hc_mem : c0 ∈ listRange 6 := mem_listRange (by omega)
    have hmeq_b := meqB_complete (bound := 10) hmeq_c
    have hchk := List.all_eq_true.mp hp_props.2 c0 hc_mem
    rw [hmeq_b] at hchk
    simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hchk
    have hc0_zero : c0 = 0 := hchk.1
    -- Split t + 1 = 10 + 20 * j vs t = 10 + 20 * j
    have ht_cases : t = 10 + 20 * j.1 ∨ t + 1 = 10 + 20 * j.1 := by
      have hmin0 : absDiff t (10 + 20 * j.1) = 0 ∨ absDiff (t + 1) (10 + 20 * j.1) = 0 := by omega
      unfold absDiff at hmin0
      rcases hmin0 with h | h <;> split at h <;> omega
    rcases ht_cases with ht_eq | ht_eq
    · -- t = 10 + 20 * j.1 -> j < m1, so copy (j+1) ⟨0,_⟩ gives 20 in M(ePath t), impossible in M(liftEdge i p)!
      have hj_lt : j.1 < m1 := by omega
      let j1 : Fin (m1 + 1) := ⟨j.1 + 1, by omega⟩
      have hmem0 : (⟨0, by decide⟩ : { u : Fin 10 // u ≠ 2 }) ∈ aPosSub := by decide
      have hc20 : 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count 20 := by
        have := count_mkResSet_ge_one_copy aPosSub (edgeDist (ChainGraph HPos 2) hc (ePath t ht)) j1 ⟨0, by decide⟩ hmem0
        have hd20 : edgeDist (ChainGraph HPos 2) hc (ePath t ht) (.copy j1 ⟨0, by decide⟩) = 20 := by
          rw [hed_path_copy, ht_eq]
          have hd0 : dPos 2 0 = 1 := by decide
          have hj1v : j1.1 = j.1 + 1 := rfl
          rw [hj1v, hd0]
          have hmin19 : min (absDiff (10 + 20 * j.1) (10 + 20 * (j.1 + 1))) (absDiff (10 + 20 * j.1 + 1) (10 + 20 * (j.1 + 1))) = 19 := by
            unfold absDiff; split <;> split <;> omega
          rw [hmin19]
        rw [hd20] at this; exact this
      have hc20_zero : ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p (hedges p hp)))).count 20 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp)]
          have := hPos_e_bds p hp
          omega
        · intro k s
          by_cases hki : k = i
          · subst hki
            rw [edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc k p (hedges p hp) s]
            have : edgeDistFn dPos p s.1 < 10 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hPos_bounded_forall p.1 s.1)
            omega
          · have hns : isInCopy (m1 := m1) (h := 10) (r := 2) i (.copy k s) = false := by
              simp [isInCopy, Ne.symm hki]
            rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) (.copy k s) hns, hdist]
            simp only [closedDist, attachPos_val]
            have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
              unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
            have := (hPos_u_bds s.1 s.2).1
            omega
      have := hm 20; omega
    · -- t + 1 = 10 + 20 * j.1 -> z1 gives 10 + 20 * j.1 in M(ePath t), impossible in M(liftEdge i p)!
      have hc_z : 1 ≤ ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (ePath t ht))).count (10 + 20 * j.1) := by
        have := count_mkResSet_ge_one_z1 aPosSub (edgeDist (ChainGraph HPos 2) hc (ePath t ht))
        rw [hed_path_z1, ht_eq] at this; exact this
      have hc_zero : ((mkResSet (m1 := m1) aPosSub).map (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p (hedges p hp)))).count (10 + 20 * j.1) = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp)]
          have := hPos_e_bds p hp
          omega
        · intro k s
          by_cases hki : k = i
          · subst hki
            rw [edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc k p (hedges p hp) s]
            have : edgeDistFn dPos p s.1 < 10 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hPos_bounded_forall p.1 s.1)
            omega
          · have hns : isInCopy (m1 := m1) (h := 10) (r := 2) i (.copy k s) = false := by
              simp [isInCopy, Ne.symm hki]
            rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc i p (hedges p hp) (.copy k s) hns, hdist]
            simp only [closedDist, attachPos_val]
            rw [absDiff_step20]
            have h1 := (hPos_u_bds s.1 s.2).1
            have h2 := (hPos_u_bds s.1 s.2).2
            have h3 := hPos_e_bds p hp
            omega
      have := hm (10 + 20 * j.1); omega
  -- Finish gPos_e_resolves!
  intro e1 e2 hm
  rcases chainEdge_cases HPos 2 edgesPosList (adj_in_of_decide HPos edgesPosList hPos_adj_in_list) hedges e1 with
    rfl | rfl | ⟨t1, ht1, rfl⟩ | ⟨i, p1, hp1, rfl⟩
  · exact hez1_ne e2 hm
  · exact hez2_ne e2 hm
  · rcases chainEdge_cases HPos 2 edgesPosList (adj_in_of_decide HPos edgesPosList hPos_adj_in_list) hedges e2 with
      rfl | rfl | ⟨t2, ht2, rfl⟩ | ⟨j, p2, hp2, rfl⟩
    · exact (hez1_ne (ePath t1 ht1) hm.symm).symm
    · exact (hez2_ne (ePath t1 ht1) hm.symm).symm
    · have ht12 := path_e_inj_13 dPos hPos_valid hPos_connected hPos_dist hc aPosSub aPosSub_dists t1 t2 ht1 ht2 hm
      subst ht12; rfl
    · exact False.elim (hcopy_ne_path j p2 hp2 t1 ht1 hm.symm)
  · rcases chainEdge_cases HPos 2 edgesPosList (adj_in_of_decide HPos edgesPosList hPos_adj_in_list) hedges e2 with
      rfl | rfl | ⟨t2, ht2, rfl⟩ | ⟨j, p2, hp2, rfl⟩
    · exact (hez1_ne (liftEdge HPos 2 i p1 (hedges p1 hp1)) hm.symm).symm
    · exact (hez2_ne (liftEdge HPos 2 i p1 (hedges p1 hp1)) hm.symm).symm
    · exact False.elim (hcopy_ne_path i p1 hp1 t2 ht2 hm)
    · -- liftEdge i p1 vs liftEdge j p2
      have hmeq_a : MultisetEq (aPos.map (edgeDistFn dPos p1)) (aPos.map (edgeDistFn dPos p2)) := by
        intro c
        by_cases hc10 : c ≤ 10
        · have h1 := count_mkResSet_small aPosSub (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p1 (hedges p1 hp1))) i c hc10
            (by rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc i p1 (hedges p1 hp1)]; omega)
            (fun k s hki => by
              have hns : isInCopy (m1 := m1) (h := 10) (r := 2) i (.copy k s) = false := by
                simp [isInCopy, beq_false_of_ne hki.symm]
              rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc i p1 (hedges p1 hp1) (.copy k s) hns, hdist]
              simp only [closedDist, attachPos_val]
              have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
                unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
              omega)
          have h2 := count_mkResSet_small aPosSub (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 j p2 (hedges p2 hp2))) j c hc10
            (by rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc j p2 (hedges p2 hp2)]; omega)
            (fun k s hkj => by
              have hns : isInCopy (m1 := m1) (h := 10) (r := 2) j (.copy k s) = false := by
                simp [isInCopy, beq_false_of_ne hkj.symm]
              rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc j p2 (hedges p2 hp2) (.copy k s) hns, hdist]
              simp only [closedDist, attachPos_val]
              have : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * k.1) := by
                unfold absDiff; have : j.1 ≠ k.1 := fun h => hkj (Fin.ext h).symm; split <;> omega
              omega)
          have hmc := hm c
          rw [h1, h2] at hmc
          have hL : (aPosSub.map (fun s => edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p1 (hedges p1 hp1)) (.copy i s))) =
              aPos.map (edgeDistFn dPos p1) := by
            rw [← aPosSub_map_eq, List.map_map]; congr 1; funext s
            exact edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc i p1 (hedges p1 hp1) s
          have hR : (aPosSub.map (fun s => edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 j p2 (hedges p2 hp2)) (.copy j s))) =
              aPos.map (edgeDistFn dPos p2) := by
            rw [← aPosSub_map_eq, List.map_map]; congr 1; funext s
            exact edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc j p2 (hedges p2 hp2) s
          rw [hL, hR] at hmc
          exact hmc
        · have h1 : (aPos.map (edgeDistFn dPos p1)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hPos_e_le4 p1 hp1 w hw; omega)
          have h2 : (aPos.map (edgeDistFn dPos p2)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hPos_e_le4 p2 hp2 w hw; omega)
          rw [h1, h2]
      have hp1_bds := hPos_e_bds p1 hp1
      have hp2_bds := hPos_e_bds p2 hp2
      have hz1_e1 : edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 i p1 (hedges p1 hp1)) .z1 =
          10 + 20 * i.1 + 1 + edgeDistFn dPos p1 2 :=
        edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc i p1 (hedges p1 hp1)
      have hcnt_e1 : 1 ≤ ((mkResSet (m1 := m1) aPosSub).map
          (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 j p2 (hedges p2 hp2)))).count
          (10 + 20 * i.1 + 1 + edgeDistFn dPos p1 2) := by
        rw [← hm, ← hz1_e1]
        exact count_mkResSet_ge_one_z1 aPosSub _
      have hz_eq := count_mkResSet_z1_mod20 aPosSub
        (edgeDist (ChainGraph HPos 2) hc (liftEdge HPos 2 j p2 (hedges p2 hp2))) j
        (10 + 20 * i.1 + 1 + edgeDistFn dPos p1 2) hcnt_e1 (by omega)
        (fun s hs => by
          rw [edgeDist_liftEdge_inside dPos hPos_valid hPos_connected hPos_dist hc j p2 (hedges p2 hp2) s]
          have hmem : s.1 ∈ aPos := by rw [← aPosSub_map_eq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
          have := hPos_e_le4 p2 hp2 s.1 hmem
          omega)
        (fun k s hkj => by
          have hns : isInCopy (m1 := m1) (h := 10) (r := 2) j (.copy k s) = false := by
            simp [isInCopy, beq_false_of_ne hkj.symm]
          rw [edgeDist_liftEdge_outside dPos hPos_valid hPos_connected hPos_dist hc j p2 (hedges p2 hp2) (.copy k s) hns, hdist]
          simp only [closedDist, attachPos_val]
          have hs_bds := hPos_u_bds s.1 s.2
          refine ⟨edgeDistFn dPos p2 2 + dPos 2 s.1, by omega, by omega, ?_⟩
          rw [absDiff_step20]; omega)
      rw [edgeDist_liftEdge_z1 dPos hPos_valid hPos_connected hPos_dist hc j p2 (hedges p2 hp2)] at hz_eq
      have hij : i = j := Fin.ext (by omega)
      have hdr : edgeDistFn dPos p1 2 = edgeDistFn dPos p2 2 := by omega
      have hres_e := List.all_eq_true.mp (List.all_eq_true.mp hPos_a_resolves p1 hp1) p2 hp2
      simp [hdr, meqB_complete (bound := 10) hmeq_a] at hres_e
      subst hij
      subst hres_e
      rfl

theorem gPos_hasMdim (m1 : Nat) :
    HasMdim (ChainGraph (m1 := m1) HPos 2) (chainConnected m1 HPos 2 hPos_connected) (3 * (m1 + 1) + 1) := by
  let hc := chainConnected m1 HPos 2 hPos_connected
  refine ⟨⟨mkResSet bPosSub, nodup_mkResSet bPosSub bPosSub_nodup, ?_, gPos_v_resolves m1⟩, ?_⟩
  · rw [length_mkResSet]; simp [bPosSub]; omega
  · intro S hnd hres
    have hz := twin_leaves_forced_v HPos 2 dPos hPos_valid hPos_connected hPos_dist hc S hres
    have hcopy : ∀ i : Fin (m1 + 1), 3 ≤ (S.filter (isInCopy i)).length :=
      copy_forced_v_of_check dPos hPos_valid hPos_connected hPos_dist hc hPos_bounded_forall 2 hPos_cv_forall S hnd hres
    have hsum := sumFin_const_le (m1 + 1) 3 (fun i => (S.filter (isInCopy i)).length) hcopy
    have hsplit := length_ge_z_plus_copies (m1 := m1) (h := 10) (r := 2) S
    omega

theorem gPos_hasMedim (m1 : Nat) :
    HasMedim (ChainGraph (m1 := m1) HPos 2) (chainConnected m1 HPos 2 hPos_connected) (2 * (m1 + 1) + 1) := by
  let hc := chainConnected m1 HPos 2 hPos_connected
  refine ⟨⟨mkResSet aPosSub, nodup_mkResSet aPosSub aPosSub_nodup, ?_, gPos_e_resolves m1⟩, ?_⟩
  · rw [length_mkResSet]; simp [aPosSub]; omega
  · intro S hnd hres
    have hz := twin_leaves_forced_e HPos 2 dPos hPos_valid hPos_connected hPos_dist hc S hres
    have hcopy : ∀ i : Fin (m1 + 1), 2 ≤ (S.filter (isInCopy i)).length :=
      copy_forced_e_of_check dPos hPos_valid hPos_connected hPos_dist hc hPos_bounded_forall edgesPosList
        (fun p hp => List.all_eq_true.mp hPos_edges_valid p hp) 1 hPos_ce_forall S hnd hres
    have hsum := sumFin_const_le (m1 + 1) 2 (fun i => (S.filter (isInCopy i)).length) hcopy
    have hsplit := length_ge_z_plus_copies (m1 := m1) (h := 10) (r := 2) S
    omega

-- ============================================================================
-- Section 8: Exact Dimensions of G^-_m (HNeg, r = 5)
-- ============================================================================

def bNegSub : List { u : Fin 9 // u ≠ 5 } :=
  [⟨4, by decide⟩, ⟨0, by decide⟩]

def aNegSub : List { u : Fin 9 // u ≠ 5 } :=
  [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩]

theorem bNegSub_nodup : bNegSub.Nodup := by decide
theorem aNegSub_nodup : aNegSub.Nodup := by decide

theorem bNegSub_map_eq : bNegSub.map Subtype.val = bNeg := rfl
theorem aNegSub_map_eq : aNegSub.map Subtype.val = aNeg := rfl

theorem bNegSub_dists : bNegSub.map (fun s => dNeg 5 s.1) = [1, 2] := by decide
theorem aNegSub_dists : aNegSub.map (fun s => dNeg 5 s.1) = [2, 2, 2] := by decide

theorem hNeg_bounded_forall : ∀ x y : Fin 9, dNeg x y < 9 := fun x y =>
  decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hNeg_bounded x (mem_finList x)) y (mem_finList y))

theorem hNeg_symm (a b : Fin 9) : dNeg a b = dNeg b a := by
  rw [← hNeg_dist a b, ← hNeg_dist b a, dist_symm]

theorem hNeg_u_bds (u : Fin 9) (hu : u ≠ 5) : 1 ≤ dNeg 5 u ∧ dNeg 5 u ≤ 3 := by
  have := List.all_eq_true.mp hNeg_u_props u (mem_finList u)
  simp [beq_false_of_ne hu] at this
  rw [← hNeg_symm u 5]
  exact this.1.1

theorem hNeg_u_le4 (u : Fin 9) (hu : u ≠ 5) (s : Fin 9) (hs : s ∈ bNeg) : dNeg u s ≤ 4 := by
  have := List.all_eq_true.mp hNeg_u_props u (mem_finList u)
  simp [beq_false_of_ne hu] at this
  exact this.1.2 s hs

theorem hNeg_e_bds (p : Fin 9 × Fin 9) (hp : p ∈ edgesNegList) : edgeDistFn dNeg p 5 ≤ 2 := by
  have := List.all_eq_true.mp hNeg_e_props p hp
  simp only [Bool.and_eq_true] at this
  exact decide_eq_true_iff.mp this.1.1

theorem hNeg_e_le3 (p : Fin 9 × Fin 9) (hp : p ∈ edgesNegList) (s : Fin 9) (hs : s ∈ aNeg) :
    edgeDistFn dNeg p s ≤ 3 := by
  have := List.all_eq_true.mp hNeg_e_props p hp
  simp only [Bool.and_eq_true] at this
  exact decide_eq_true_iff.mp (List.all_eq_true.mp this.1.2 (edgeDistFn dNeg p s) (List.mem_map.mpr ⟨s, hs, rfl⟩))

-- Lower bound helpers from decide for HNeg
theorem hNeg_cv_forall : ∀ L : List (Fin 9), L.Nodup → L.length ≤ 1 → (∀ u ∈ L, u ≠ 5) →
    hasVertexCollisionB dNeg 5 L = true := by
  intro L hnd hlen hne
  rcases L with _ | ⟨a, _ | ⟨b, _⟩⟩
  · have hc := hNeg_cv_check
    unfold checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1
  · have ha : a ≠ 5 := hne a List.mem_cons_self
    have hc := hNeg_cv_check
    unfold checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    have h1 := List.all_eq_true.mp hc.2 a (mem_finList a)
    simp [beq_false_of_ne ha] at h1
    exact h1
  · simp at hlen

theorem hNeg_ce_forall : ∀ L : List (Fin 9), L.Nodup → L.length ≤ 2 → (∀ u ∈ L, u ≠ 5) →
    hasEdgeCollisionB dNeg edgesNegList 5 L = true := by
  intro L hnd hlen hne
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
  · have hc := hNeg_ce_check
    unfold checkSubsetsLE2 checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1
  · have ha : a ≠ 5 := hne a List.mem_cons_self
    have hc := hNeg_ce_check
    unfold checkSubsetsLE2 checkSubsetsLE1 at hc
    simp only [Bool.and_eq_true] at hc
    have h1 := List.all_eq_true.mp hc.1.2 a (mem_finList a)
    simp [beq_false_of_ne ha] at h1
    exact h1
  · have ha : a ≠ 5 := hne a List.mem_cons_self
    have hb : b ≠ 5 := hne b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : a ≠ b := by
      cases hnd with | cons hna _ => exact fun heq => hna b List.mem_cons_self heq
    have hc := hNeg_ce_check
    unfold checkSubsetsLE2 at hc
    simp only [Bool.and_eq_true] at hc
    by_cases hlt : a.1 < b.1
    · have h1 := List.all_eq_true.mp hc.2 a (mem_finList a)
      simp only [beq_false_of_ne ha, Bool.false_eq_true, ite_false] at h1
      have h2 := List.all_eq_true.mp h1 b (mem_finList b)
      have hcond : ((b == (5 : Fin 9)) || !decide (a.1 < b.1)) = false := by
        simp [beq_false_of_ne hb, hlt]
      simp only [hcond, Bool.false_eq_true, ite_false] at h2
      exact h2
    · have hlt2 : b.1 < a.1 := by
        have hne_v : a.1 ≠ b.1 := fun heq => hab (Fin.ext heq)
        omega
      have h1 := List.all_eq_true.mp hc.2 b (mem_finList b)
      simp only [beq_false_of_ne hb, Bool.false_eq_true, ite_false] at h1
      have h2 := List.all_eq_true.mp h1 a (mem_finList a)
      have hcond : ((a == (5 : Fin 9)) || !decide (b.1 < a.1)) = false := by
        simp [beq_false_of_ne ha, hlt2]
      simp only [hcond, Bool.false_eq_true, ite_false] at h2
      unfold hasEdgeCollisionB at h2 ⊢
      obtain ⟨e1, he1_mem, he1⟩ := List.any_eq_true.mp h2
      obtain ⟨e2, he2_mem, he2⟩ := List.any_eq_true.mp he1
      simp only [Bool.and_eq_true] at he2
      apply List.any_eq_true.mpr
      refine ⟨e1, he1_mem, List.any_eq_true.mpr ⟨e2, he2_mem, ?_⟩⟩
      simp only [Bool.and_eq_true]
      have hcol : MultisetEq ([b, a].map (edgeDistFn dNeg e1)) ([b, a].map (edgeDistFn dNeg e2)) := meqB_sound
        (fun c hc_m => by
          rw [List.mem_map] at hc_m; obtain ⟨w, _, hw⟩ := hc_m; rw [← hw]
          exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hNeg_bounded_forall e1.1 w))
        (fun c hc_m => by
          rw [List.mem_map] at hc_m; obtain ⟨w, _, hw⟩ := hc_m; rw [← hw]
          exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hNeg_bounded_forall e2.1 w))
        he2.2
      exact ⟨he2.1, meqB_complete ((multisetEq_swap_pair (edgeDistFn dNeg e1) a b).trans (hcol.trans (multisetEq_swap_pair (edgeDistFn dNeg e2) b a)))⟩
  · simp at hlen

-- Vertex resolving set proof for G^-_m
theorem gNeg_v_resolves (m1 : Nat) :
    IsMultisetResolvingSet (ChainGraph (m1 := m1) HNeg 5)
      (chainConnected m1 HNeg 5 hNeg_connected) (mkResSet bNegSub) := by
  let hc := chainConnected m1 HNeg 5 hNeg_connected
  refine ⟨mkResSet_ne_nil bNegSub, ?_⟩
  have hdist : ∀ u v : ChainV m1 9 5,
      dist (ChainGraph HNeg 5) hc u v = closedDist dNeg u v :=
    chainDist_eq dNeg hNeg_valid hNeg_connected hNeg_dist hc
  have hz1_le : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc .z1)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    unfold mkResSet
    simp only [List.map_cons, List.filter_cons, dist_self, decide_eq_true (by omega : 0 ≤ 10), ite_true, List.length_cons]
    have hz : (((finList (m1 + 1)).flatMap (copyList bNegSub)).map (dist (ChainGraph HNeg 5) hc .z1)
        |>.filter (fun x => decide (x ≤ 10))).length = 0 := by
      apply filter_map_length_all_false
      intro v hv
      rw [List.mem_flatMap] at hv; obtain ⟨j, _, hj⟩ := hv
      rw [copyList, List.mem_map] at hj; obtain ⟨s, _, rfl⟩ := hj
      rw [hdist]; simp only [closedDist]
      have := (hNeg_u_bds s.1 s.2).1
      exact decide_eq_false (by omega)
    rw [hz]
  have hz2_le : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc .z2)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    unfold mkResSet
    have hz21 : dist (ChainGraph HNeg 5) hc .z2 .z1 = 2 := by rw [hdist]; rfl
    simp only [List.map_cons, List.filter_cons, hz21, decide_eq_true (by omega : 2 ≤ 10), ite_true, List.length_cons]
    have hz : (((finList (m1 + 1)).flatMap (copyList bNegSub)).map (dist (ChainGraph HNeg 5) hc .z2)
        |>.filter (fun x => decide (x ≤ 10))).length = 0 := by
      apply filter_map_length_all_false
      intro v hv
      rw [List.mem_flatMap] at hv; obtain ⟨j, _, hj⟩ := hv
      rw [copyList, List.mem_map] at hj; obtain ⟨s, _, rfl⟩ := hj
      rw [hdist]; simp only [closedDist]
      have := (hNeg_u_bds s.1 s.2).1
      exact decide_eq_false (by omega)
    rw [hz]
  have hcopy_le : ∀ i x, countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.copy i x))) 10 = 2 := by
    intro i x
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split bNegSub (dist (ChainGraph HNeg 5) hc (.copy i x)) 10 i ?_ ?_ ?_
    · rw [hdist]; simp only [closedDist]
      have := (hNeg_u_bds x.1 x.2).1
      omega
    · intro u hu
      rw [hdist]; simp only [closedDist, ite_true]
      have hmem : u.1 ∈ bNeg := by rw [← bNegSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      have := hNeg_u_le4 x.1 x.2 u.1 hmem
      omega
    · intro j u hji
      rw [hdist]; simp only [closedDist, hji.symm, ite_false]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      have h1 : 1 ≤ dNeg x.1 5 := by rw [hNeg_symm]; exact (hNeg_u_bds x.1 x.2).1
      omega
  have hcopy_le4 : ∀ i x, countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.copy i x))) 4 = 2 := by
    intro i x
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split bNegSub (dist (ChainGraph HNeg 5) hc (.copy i x)) 4 i ?_ ?_ ?_
    · rw [hdist]; simp only [closedDist]; omega
    · intro u hu
      rw [hdist]; simp only [closedDist, ite_true]
      have hmem : u.1 ∈ bNeg := by rw [← bNegSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      exact hNeg_u_le4 x.1 x.2 u.1 hmem
    · intro j u hji
      rw [hdist]; simp only [closedDist, hji.symm, ite_false]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      omega
  have hz1_ne : ∀ v : ChainV m1 9 5,
      MultisetEq ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc .z1))
                 ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc v)) → .z1 = v := by
    intro v hm
    have hc0 : 1 ≤ ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc v)).count 0 := by
      have hz := count_mkResSet_ge_one_z1 bNegSub (dist (ChainGraph HNeg 5) hc .z1)
      rw [dist_self] at hz; rw [← hm 0]; exact hz
    have hle1 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc v)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz1_le]
    cases v with
    | z1 => rfl
    | z2 =>
      have h0 : ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc .z2)).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hdist]; simp [closedDist]
        · intro j s; rw [hdist]; simp [closedDist]
      omega
    | path t =>
      have h0 : ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hdist]; simp [closedDist]
        · intro j s; rw [hdist]; simp only [closedDist]
          have := (hNeg_u_bds s.1 s.2).1
          omega
      omega
    | copy i x => rw [hcopy_le] at hle1; omega
  have hz2_ne : ∀ v : ChainV m1 9 5,
      MultisetEq ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc .z2))
                 ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc v)) → .z2 = v := by
    intro v hm
    have hc2 : 1 ≤ ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc v)).count 2 := by
      have hz := count_mkResSet_ge_one_z1 bNegSub (dist (ChainGraph HNeg 5) hc .z2)
      have hz21 : dist (ChainGraph HNeg 5) hc .z2 .z1 = 2 := by rw [hdist]; rfl
      rw [hz21] at hz; rw [← hm 2]; exact hz
    have hle1 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc v)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz2_le]
    cases v with
    | z1 => exact (hz1_ne .z2 hm.symm).symm
    | z2 => rfl
    | path t =>
      by_cases ht0 : t.1 = 0
      · have h0 : ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))).count 2 = 0 := by
          apply count_mkResSet_eq_zero_of_ne
          · rw [hdist]; simp [closedDist]; omega
          · intro j s; rw [hdist]; simp only [closedDist]
            have : absDiff t.1 (10 + 20 * j.1) ≥ 10 := by unfold absDiff; split <;> omega
            omega
        omega
      · by_cases ht1 : t.1 = 1
        · have hmem_s : (⟨4, by decide⟩ : { u : Fin 9 // u ≠ 5 }) ∈ bNegSub := by decide
          have hc10 : 1 ≤ ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))).count 10 := by
            have := count_mkResSet_ge_one_copy bNegSub (dist (ChainGraph HNeg 5) hc (.path t))
              ⟨0, Nat.zero_lt_succ m1⟩ ⟨4, by decide⟩ hmem_s
            have hd10 : dist (ChainGraph HNeg 5) hc (.path t) (.copy ⟨0, Nat.zero_lt_succ m1⟩ ⟨4, by decide⟩) = 10 := by
              rw [hdist]; simp only [closedDist, ht1]; decide
            rw [hd10] at this; exact this
          have hc10_z2 : ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc .z2)).count 10 = 0 := by
            apply count_mkResSet_eq_zero_of_ne
            · rw [hdist]; simp [closedDist]
            · intro j s; rw [hdist]; simp only [closedDist]
              have := (hNeg_u_bds s.1 s.2).1
              omega
          have := hm 10; omega
        · have hmem := List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc2)
          rw [List.mem_map] at hmem
          obtain ⟨s, hs, hfs⟩ := hmem
          unfold mkResSet at hs; rw [List.mem_cons] at hs
          rcases hs with rfl | hs
          · rw [hdist] at hfs; simp [closedDist] at hfs; omega
          · rw [List.mem_flatMap] at hs; obtain ⟨j, _, hj⟩ := hs
            rw [copyList, List.mem_map] at hj; obtain ⟨u, _, rfl⟩ := hj
            rw [hdist] at hfs; simp only [closedDist] at hfs
            have hdu := (hNeg_u_bds u.1 u.2).1
            have habs : absDiff t.1 (10 + 20 * j.1) ≤ 1 := by omega
            have hle2 : 2 ≤ countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 10 := by
              rw [countLE_eq_filter_length]
              have hsub : ∀ v_s ∈ bNegSub, dist (ChainGraph HNeg 5) hc (.path t) (.copy j v_s) ≤ 10 := by
                intro v_s _; rw [hdist]; simp only [closedDist]
                have h3 := (hNeg_u_bds v_s.1 v_s.2).2
                omega
              have hc_list : ((copyList (m1 := m1) bNegSub j).map (dist (ChainGraph HNeg 5) hc (.path t))).length = 2 := by
                simp [copyList, bNegSub]
              have hfilt_eq : (((copyList (m1 := m1) bNegSub j).map (dist (ChainGraph HNeg 5) hc (.path t))).filter (fun x => decide (x ≤ 10))).length = 2 := by
                rw [← hc_list]
                apply filter_length_all_true
                intro d hd
                rw [copyList, List.map_map, List.mem_map] at hd
                obtain ⟨v_s, hv_s, rfl⟩ := hd
                exact decide_eq_true (hsub v_s hv_s)
              unfold mkResSet; simp only [List.map_cons, List.filter_cons]
              have hsub_gen : ∀ (is : List (Fin (m1 + 1))), j ∈ is →
                  (((copyList (m1 := m1) bNegSub j).map (dist (ChainGraph HNeg 5) hc (.path t))).filter (fun x => decide (x ≤ 10))).length ≤
                  (((is.flatMap (copyList bNegSub)).map (dist (ChainGraph HNeg 5) hc (.path t))).filter (fun x => decide (x ≤ 10))).length := by
                intro is his
                induction is with
                | nil => simp at his
                | cons k kt ihk =>
                  simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append]
                  rcases List.mem_cons.mp his with rfl | hmem
                  · omega
                  · have := ihk hmem; omega
              have h1 := hsub_gen (finList (m1 + 1)) (mem_finList j)
              split <;> simp <;> omega
            omega
    | copy i x => rw [hcopy_le] at hle1; omega
  have hcopy_ne_path : ∀ i x t,
      MultisetEq ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.copy i x)))
                 ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) → False := by
    intro i x t hm
    have hle4 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 4 = 2 := by
      rw [← countLE_multisetEq 4 hm, hcopy_le4]
    have hle10 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 10 = 2 := by
      rw [← countLE_multisetEq 10 hm, hcopy_le]
    have ht_ge10 : 10 ≤ t.1 := by
      by_cases ht4 : t.1 ≤ 4
      · have hle4_le1 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 4 ≤ 1 := by
          rw [countLE_eq_filter_length]
          unfold mkResSet; simp only [List.map_cons, List.filter_cons]
          have hzero : ∀ (is : List (Fin (m1 + 1))),
              (((is.flatMap (copyList bNegSub)).map (dist (ChainGraph HNeg 5) hc (.path t))).filter (fun x => decide (x ≤ 4))).length = 0 := by
            intro is
            induction is with
            | nil => rfl
            | cons j jt ihj =>
              simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append, ihj, Nat.add_zero]
              clear ihj
              change ((bNegSub.map (fun s => dist (ChainGraph HNeg 5) hc (.path t) (.copy j s))).filter
                (fun x => decide (x ≤ 4))).length = 0
              apply filter_map_length_all_false
              intro s _
              rw [hdist]; simp only [closedDist]
              have h1 := (hNeg_u_bds s.1 s.2).1
              have habs : 6 ≤ absDiff t.1 (10 + 20 * j.1) := by unfold absDiff; split <;> omega
              exact decide_eq_false (by omega)
          split <;> simp only [List.length_cons, hzero (finList (m1 + 1))] <;> omega
        omega
      · by_cases ht9 : t.1 ≤ 9
        · have hc_t1 : 1 ≤ ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))).count (t.1 + 1) := by
            have := count_mkResSet_ge_one_z1 bNegSub (dist (ChainGraph HNeg 5) hc (.path t))
            rw [hdist] at this; exact this
          have hgap : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 4 +
              ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))).count (t.1 + 1) ≤
              countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 10 := by
            rw [countLE_eq_filter_length, countLE_eq_filter_length]
            generalize (mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t)) = M
            induction M with
            | nil => simp
            | cons a as iha =>
              simp only [List.filter_cons, List.count_cons]
              by_cases ha4 : a ≤ 4
              · have ha10 : a ≤ 10 := by omega
                have hne : (a == t.1 + 1) = false := beq_false_of_ne (by omega)
                simp [decide_eq_true ha4, decide_eq_true ha10, hne]; omega
              · by_cases ha10 : a ≤ 10
                · by_cases hae : a = t.1 + 1
                  · have heq : (a == t.1 + 1) = true := beq_iff_eq.mpr hae
                    simp only [decide_eq_false ha4, decide_eq_true ha10, heq, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons]
                    omega
                  · have hne : (a == t.1 + 1) = false := beq_false_of_ne hae
                    simp only [decide_eq_false ha4, decide_eq_true ha10, hne, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons, Nat.add_zero]
                    omega
                · have hne : (a == t.1 + 1) = false := beq_false_of_ne (by omega)
                  simp [decide_eq_false ha4, decide_eq_false ha10, hne]; omega
          omega
        · omega
    have hex_j : ∃ j : Fin (m1 + 1), absDiff t.1 (10 + 20 * j.1) ≤ 3 := by
      apply Classical.byContradiction
      intro hno
      have hle0 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 4 = 0 := by
        rw [countLE_eq_filter_length]
        apply filter_le_length_mkResSet_gt
        · rw [hdist]; simp [closedDist]; omega
        · intro j s
          have hj : 4 ≤ absDiff t.1 (10 + 20 * j.1) := by
            apply Classical.byContradiction; intro hlt; exact hno ⟨j, by omega⟩
          rw [hdist]; simp only [closedDist]
          have h1 := (hNeg_u_bds s.1 s.2).1
          omega
      omega
    obtain ⟨j, hj⟩ := hex_j
    have hj_out : ∀ j' s', j' ≠ j → 10 < dist (ChainGraph HNeg 5) hc (.path t) (.copy j' s') := by
      intro j' s' hne
      rw [hdist]; simp only [closedDist]
      have hdiff : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * j'.1) := by
        unfold absDiff; have : j.1 ≠ j'.1 := fun h => hne (Fin.ext h).symm; split <;> omega
      have h17 : 17 ≤ absDiff t.1 (10 + 20 * j'.1) := by
        unfold absDiff at hj hdiff ⊢; split at hj <;> split at hdiff <;> split <;> omega
      omega
    have hz_gt10 : 10 < dist (ChainGraph HNeg 5) hc (.path t) .z1 := by
      rw [hdist]; simp [closedDist]; omega
    have hc0_le2 : absDiff t.1 (10 + 20 * j.1) ≤ 2 := by
      by_cases hc0 : absDiff t.1 (10 + 20 * j.1) ≤ 2
      · exact hc0
      · have hle1 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 4 ≤ 1 := by
          have hsum4 : countLE ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))) 4 =
              countLE (bNegSub.map (fun s => dist (ChainGraph HNeg 5) hc (.path t) (.copy j s))) 4 := by
            unfold countLE; congr 1; apply List.map_congr_left
            intro c' hc'
            have hc'4 : c' ≤ 4 := Nat.le_of_lt_succ (lt_of_mem_listRange hc')
            exact count_mkResSet_small bNegSub (dist (ChainGraph HNeg 5) hc (.path t)) j c' (by omega) hz_gt10 hj_out
          rw [hsum4, countLE_eq_filter_length]
          have hgt4 : 4 < dist (ChainGraph HNeg 5) hc (.path t) (.copy j ⟨0, by decide⟩) := by
            rw [hdist]; simp only [closedDist]
            have : dNeg 5 (⟨0, by decide⟩ : { u : Fin 9 // u ≠ 5 }).1 = 2 := by decide
            rw [this]; omega
          simp only [bNegSub, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
            decide_eq_false (by omega : ¬ dist (ChainGraph HNeg 5) hc (.path t) (.copy j ⟨0, by decide⟩) ≤ 4),
            Bool.false_eq_true, ite_false]
          split <;> simp <;> omega
        omega
    have hmeq_c : MultisetEq (bNeg.map (dNeg x.1)) [absDiff t.1 (10 + 20 * j.1) + 1, absDiff t.1 (10 + 20 * j.1) + 2] := by
      intro c
      by_cases hc4 : c ≤ 4
      · have hc10 : c ≤ 10 := by omega
        have h1 := count_mkResSet_small bNegSub (dist (ChainGraph HNeg 5) hc (.copy i x)) i c hc10
          (by rw [hdist]; simp only [closedDist]; omega)
          (fun k s hki => by
            rw [hdist]; simp only [closedDist, hki.symm, ite_false]
            have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
              unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
            omega)
        have h2 := count_mkResSet_small bNegSub (dist (ChainGraph HNeg 5) hc (.path t)) j c hc10 hz_gt10 hj_out
        have hm_c := hm c
        rw [h1, h2] at hm_c
        have hL : (bNegSub.map (fun s => dist (ChainGraph HNeg 5) hc (.copy i x) (.copy i s))) = bNeg.map (dNeg x.1) := by
          rw [← bNegSub_map_eq, List.map_map]; congr 1; funext s
          rw [hdist]; simp [closedDist]
        have hR : (bNegSub.map (fun s => dist (ChainGraph HNeg 5) hc (.path t) (.copy j s))) =
            [absDiff t.1 (10 + 20 * j.1) + 1, absDiff t.1 (10 + 20 * j.1) + 2] := by
          have hmap1 : bNegSub.map (fun s => dist (ChainGraph HNeg 5) hc (.path t) (.copy j s)) =
              (bNegSub.map (fun s => dNeg 5 s.1)).map (fun k => absDiff t.1 (10 + 20 * j.1) + k) := by
            rw [List.map_map]; congr 1; funext s; rw [hdist]; simp [closedDist]
          rw [hmap1, bNegSub_dists]; rfl
        rw [hL, hR] at hm_c
        exact hm_c
      · have h1 : (bNeg.map (dNeg x.1)).count c = 0 := by
          apply List.count_eq_zero.mpr; intro hmem
          rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
          have := hNeg_u_le4 x.1 x.2 w hw; omega
        have h2 : ([absDiff t.1 (10 + 20 * j.1) + 1, absDiff t.1 (10 + 20 * j.1) + 2] : List Nat).count c = 0 := by
          apply List.count_eq_zero.mpr; intro hmem; simp at hmem; omega
        rw [h1, h2]
    have hx_props := List.all_eq_true.mp hNeg_u_props x.1 (mem_finList x.1)
    simp only [beq_false_of_ne x.2, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hx_props
    have hc_mem : absDiff t.1 (10 + 20 * j.1) ∈ listRange 6 := mem_listRange (by omega)
    have hchk := List.all_eq_true.mp hx_props.2 (absDiff t.1 (10 + 20 * j.1)) hc_mem
    have hmeq_b := meqB_complete (bound := 9) hmeq_c
    rw [hmeq_b] at hchk
    simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hchk
    have hc0_zero : absDiff t.1 (10 + 20 * j.1) = 0 := hchk.1
    have hx3 : x.1 = 3 := hchk.2
    have ht_eq : t.1 = 10 + 20 * j.1 := by
      unfold absDiff at hc0_zero; split at hc0_zero <;> omega
    -- path t gives 11 + 20 * j.1 at z1, while copy i 3 gives 12 + 20i at z1, ≤ 4 inside i, and 20|i-k|+{2,3} outside!
    have hc_z : 1 ≤ ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.path t))).count (11 + 20 * j.1) := by
      have := count_mkResSet_ge_one_z1 bNegSub (dist (ChainGraph HNeg 5) hc (.path t))
      rw [hdist] at this
      have hzt : closedDist (r := 5) dNeg (.path t) .z1 = 11 + 20 * j.1 := by simp [closedDist, ht_eq]; omega
      rw [hzt] at this; exact this
    have hc_zero : ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.copy i x))).count (11 + 20 * j.1) = 0 := by
      apply count_mkResSet_eq_zero_of_ne_mem
      · rw [hdist]; simp only [closedDist]
        have hd35 : dNeg 5 x.1 = 1 := by rw [hx3]; decide
        rw [hd35]; omega
      · intro k s hs
        by_cases hki : k = i
        · subst hki
          rw [hdist]; simp only [closedDist, ite_true]
          have hmem : s.1 ∈ bNeg := by rw [← bNegSub_map_eq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
          have := hNeg_u_le4 x.1 x.2 s.1 hmem
          omega
        · rw [hdist]; simp only [closedDist, Ne.symm hki, ite_false]
          rw [hNeg_symm x.1 5]
          have hd35 : dNeg 5 x.1 = 1 := by rw [hx3]; decide
          have hs_bds := hNeg_u_bds s.1 s.2
          rw [hd35, absDiff_step20]
          omega
    have := hm (11 + 20 * j.1); omega
  -- Finish gNeg_v_resolves
  intro u v hm
  cases u with
  | z1 => exact hz1_ne v hm
  | z2 => exact hz2_ne v hm
  | path t1 =>
    cases v with
    | z1 => exact (hz1_ne (.path t1) hm.symm).symm
    | z2 => exact (hz2_ne (.path t1) hm.symm).symm
    | path t2 =>
      rw [path_v_inj_12 dNeg hNeg_valid hNeg_connected hNeg_dist hc bNegSub bNegSub_dists t1 t2 hm]
    | copy j y => exact False.elim (hcopy_ne_path j y t1 hm.symm)
  | copy i x =>
    cases v with
    | z1 => exact (hz1_ne (.copy i x) hm.symm).symm
    | z2 => exact (hz2_ne (.copy i x) hm.symm).symm
    | path t2 => exact False.elim (hcopy_ne_path i x t2 hm)
    | copy j y =>
      have hmeq_b : MultisetEq (bNeg.map (dNeg x.1)) (bNeg.map (dNeg y.1)) := by
        intro c
        by_cases hc10 : c ≤ 10
        · have h1 := count_mkResSet_small bNegSub (dist (ChainGraph HNeg 5) hc (.copy i x)) i c hc10
            (by rw [hdist]; simp only [closedDist]; omega)
            (fun k s hki => by
              rw [hdist]; simp only [closedDist, hki.symm, ite_false]
              have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
                unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
              omega)
          have h2 := count_mkResSet_small bNegSub (dist (ChainGraph HNeg 5) hc (.copy j y)) j c hc10
            (by rw [hdist]; simp only [closedDist]; omega)
            (fun k s hkj => by
              rw [hdist]; simp only [closedDist, hkj.symm, ite_false]
              have : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * k.1) := by
                unfold absDiff; have : j.1 ≠ k.1 := fun h => hkj (Fin.ext h).symm; split <;> omega
              omega)
          have hmc := hm c
          rw [h1, h2] at hmc
          have hL : (bNegSub.map (fun s => dist (ChainGraph HNeg 5) hc (.copy i x) (.copy i s))) = bNeg.map (dNeg x.1) := by
            rw [← bNegSub_map_eq, List.map_map]; congr 1; funext s; rw [hdist]; simp [closedDist]
          have hR : (bNegSub.map (fun s => dist (ChainGraph HNeg 5) hc (.copy j y) (.copy j s))) = bNeg.map (dNeg y.1) := by
            rw [← bNegSub_map_eq, List.map_map]; congr 1; funext s; rw [hdist]; simp [closedDist]
          rw [hL, hR] at hmc
          exact hmc
        · have h1 : (bNeg.map (dNeg x.1)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hNeg_u_le4 x.1 x.2 w hw; omega)
          have h2 : (bNeg.map (dNeg y.1)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hNeg_u_le4 y.1 y.2 w hw; omega)
          rw [h1, h2]
      have hx_bds := hNeg_u_bds x.1 x.2
      have hy_bds := hNeg_u_bds y.1 y.2
      have hz1_x : dist (ChainGraph HNeg 5) hc (.copy i x) .z1 = 10 + 20 * i.1 + 1 + dNeg 5 x.1 := by
        rw [hdist]; rfl
      have hcnt_x : 1 ≤ ((mkResSet (m1 := m1) bNegSub).map (dist (ChainGraph HNeg 5) hc (.copy j y))).count
          (10 + 20 * i.1 + 1 + dNeg 5 x.1) := by
        rw [← hm, ← hz1_x]
        exact count_mkResSet_ge_one_z1 bNegSub _
      have hz_eq := count_mkResSet_z1_mod20 bNegSub (dist (ChainGraph HNeg 5) hc (.copy j y)) j
        (10 + 20 * i.1 + 1 + dNeg 5 x.1) hcnt_x (by omega)
        (fun s hs => by
          rw [hdist]; simp only [closedDist, ite_true]
          have hmem : s.1 ∈ bNeg := by rw [← bNegSub_map_eq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
          have := hNeg_u_le4 y.1 y.2 s.1 hmem
          omega)
        (fun k s hkj => by
          rw [hdist]; simp only [closedDist, hkj.symm, ite_false]
          have hs_bds := hNeg_u_bds s.1 s.2
          have hy_sym := hNeg_symm y.1 5
          refine ⟨dNeg y.1 5 + dNeg 5 s.1, by omega, by omega, ?_⟩
          rw [absDiff_step20]; omega)
      rw [hdist] at hz_eq; simp only [closedDist] at hz_eq
      have hij : i = j := Fin.ext (by omega)
      have hdr : dNeg 5 x.1 = dNeg 5 y.1 := by omega
      have hres_xy := List.all_eq_true.mp (List.all_eq_true.mp hNeg_b_resolves x.1 (mem_finList x.1)) y.1 (mem_finList y.1)
      have hdx_sym : dNeg x.1 5 = dNeg 5 x.1 := by rw [← hNeg_dist, ← hNeg_dist 5 x.1, dist_symm]
      have hdy_sym : dNeg y.1 5 = dNeg 5 y.1 := by rw [← hNeg_dist, ← hNeg_dist 5 y.1, dist_symm]
      have hdr' : dNeg x.1 5 = dNeg y.1 5 := by rw [hdx_sym, hdy_sym, hdr]
      simp [hdr', meqB_complete (bound := 9) hmeq_b] at hres_xy
      subst hij
      have hxy : x = y := Subtype.ext hres_xy
      subst hxy; rfl

-- Edge resolving set proof for G^-_m
theorem gNeg_e_resolves (m1 : Nat) :
    IsEdgeMultisetResolvingSet (ChainGraph (m1 := m1) HNeg 5)
      (chainConnected m1 HNeg 5 hNeg_connected) (mkResSet aNegSub) := by
  let hc := chainConnected m1 HNeg 5 hNeg_connected
  refine ⟨mkResSet_ne_nil aNegSub, ?_⟩
  have hdist : ∀ u v : ChainV m1 9 5,
      dist (ChainGraph HNeg 5) hc u v = closedDist dNeg u v :=
    chainDist_eq dNeg hNeg_valid hNeg_connected hNeg_dist hc
  have hedges : ∀ p ∈ edgesNegList, HNeg.adjB p.1 p.2 = true :=
    fun p hp => List.all_eq_true.mp hNeg_edges_valid p hp
  let eZ1 : Edge (ChainGraph (m1 := m1) HNeg 5) := Edge.mk (.path (pZero m1)) .z1 (pZero_val m1)
  let eZ2 : Edge (ChainGraph (m1 := m1) HNeg 5) := Edge.mk (.path (pZero m1)) .z2 (pZero_val m1)
  let ePath : ∀ (t : Nat) (ht : t + 1 < 20 * m1 + 11), Edge (ChainGraph (m1 := m1) HNeg 5) :=
    fun t ht => Edge.mk (.path ⟨t, by omega⟩) (.path ⟨t + 1, ht⟩) (Or.inl rfl)
  have hed_z1_z1 : edgeDist (ChainGraph HNeg 5) hc eZ1 .z1 = 0 := by
    change min (dist _ hc (.path (pZero m1)) .z1) (dist _ hc .z1 .z1) = 0
    rw [hdist, hdist]; simp [closedDist]
  have hed_z1_copy : ∀ j (s : { u : Fin 9 // u ≠ 5 }),
      edgeDist (ChainGraph HNeg 5) hc eZ1 (.copy j s) = 10 + 20 * j.1 + dNeg 5 s.1 := by
    intro j s
    change min (dist _ hc (.path (pZero m1)) (.copy j s)) (dist _ hc .z1 (.copy j s)) = _
    rw [hdist, hdist]; simp only [closedDist, pZero]
    have h0 : absDiff 0 (10 + 20 * j.1) = 10 + 20 * j.1 := by unfold absDiff; split <;> omega
    rw [h0]; omega
  have hed_z2_z1 : edgeDist (ChainGraph HNeg 5) hc eZ2 .z1 = 1 := by
    change min (dist _ hc (.path (pZero m1)) .z1) (dist _ hc .z2 .z1) = 1
    rw [hdist, hdist]; simp only [closedDist, pZero]; decide
  have hed_z2_copy : ∀ j (s : { u : Fin 9 // u ≠ 5 }),
      edgeDist (ChainGraph HNeg 5) hc eZ2 (.copy j s) = 10 + 20 * j.1 + dNeg 5 s.1 := by
    intro j s
    change min (dist _ hc (.path (pZero m1)) (.copy j s)) (dist _ hc .z2 (.copy j s)) = _
    rw [hdist, hdist]; simp only [closedDist, pZero]
    have h0 : absDiff 0 (10 + 20 * j.1) = 10 + 20 * j.1 := by unfold absDiff; split <;> omega
    rw [h0]; omega
  have hed_path_z1 : ∀ t ht, edgeDist (ChainGraph HNeg 5) hc (ePath t ht) .z1 = t + 1 := by
    intro t ht
    change min (dist _ hc (.path ⟨t, _⟩) .z1) (dist _ hc (.path ⟨t + 1, ht⟩) .z1) = t + 1
    rw [hdist, hdist]; simp only [closedDist]; omega
  have hed_path_copy : ∀ t ht j (s : { u : Fin 9 // u ≠ 5 }),
      edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy j s) =
      min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) + dNeg 5 s.1 := by
    intro t ht j s
    change min (dist _ hc (.path ⟨t, _⟩) (.copy j s)) (dist _ hc (.path ⟨t + 1, ht⟩) (.copy j s)) = _
    rw [hdist, hdist]; simp only [closedDist]; omega
  have hz1_le : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ1)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    unfold mkResSet
    simp only [List.map_cons, List.filter_cons, hed_z1_z1, decide_eq_true (by omega : 0 ≤ 10), ite_true, List.length_cons]
    have hz : (((finList (m1 + 1)).flatMap (copyList aNegSub)).map (edgeDist (ChainGraph HNeg 5) hc eZ1)
        |>.filter (fun x => decide (x ≤ 10))).length = 0 := by
      apply filter_map_length_all_false
      intro v hv
      rw [List.mem_flatMap] at hv; obtain ⟨j, _, hj⟩ := hv
      rw [copyList, List.mem_map] at hj; obtain ⟨s, _, rfl⟩ := hj
      rw [hed_z1_copy]
      have := (hNeg_u_bds s.1 s.2).1
      exact decide_eq_false (by omega)
    rw [hz]
  have hz2_le : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ2)) 10 = 1 := by
    rw [countLE_eq_filter_length]
    unfold mkResSet
    simp only [List.map_cons, List.filter_cons, hed_z2_z1, decide_eq_true (by omega : 1 ≤ 10), ite_true, List.length_cons]
    have hz : (((finList (m1 + 1)).flatMap (copyList aNegSub)).map (edgeDist (ChainGraph HNeg 5) hc eZ2)
        |>.filter (fun x => decide (x ≤ 10))).length = 0 := by
      apply filter_map_length_all_false
      intro v hv
      rw [List.mem_flatMap] at hv; obtain ⟨j, _, hj⟩ := hv
      rw [copyList, List.mem_map] at hj; obtain ⟨s, _, rfl⟩ := hj
      rw [hed_z2_copy]
      have := (hNeg_u_bds s.1 s.2).1
      exact decide_eq_false (by omega)
    rw [hz]
  have hcopy_le : ∀ i p (hp : p ∈ edgesNegList),
      countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p (hedges p hp)))) 10 = 3 := by
    intro i p hp
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split aNegSub _ 10 i ?_ ?_ ?_
    · rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp)]; omega
    · intro u hu
      rw [edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) u]
      have hmem : u.1 ∈ aNeg := by rw [← aNegSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      have := hNeg_e_le3 p hp u.1 hmem
      omega
    · intro j u hji
      have hns : isInCopy (m1 := m1) (h := 9) (r := 5) i (.copy j u) = false := by
        simp [isInCopy, beq_false_of_ne hji.symm]
      rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) (.copy j u) hns, hdist]
      simp only [closedDist, attachPos_val]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      omega
  have hcopy_le3 : ∀ i p (hp : p ∈ edgesNegList),
      countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p (hedges p hp)))) 3 = 3 := by
    intro i p hp
    rw [countLE_eq_filter_length]
    refine filter_le_length_copy_split aNegSub _ 3 i ?_ ?_ ?_
    · rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp)]; omega
    · intro u hu
      rw [edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) u]
      have hmem : u.1 ∈ aNeg := by rw [← aNegSub_map_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      exact hNeg_e_le3 p hp u.1 hmem
    · intro j u hji
      have hns : isInCopy (m1 := m1) (h := 9) (r := 5) i (.copy j u) = false := by
        simp [isInCopy, beq_false_of_ne hji.symm]
      rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) (.copy j u) hns, hdist]
      simp only [closedDist, attachPos_val]
      have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * j.1) := by
        unfold absDiff; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm; split <;> omega
      omega
  -- Helper: eZ1 vs any edge
  have hez1_ne : ∀ e : Edge (ChainGraph (m1 := m1) HNeg 5),
      MultisetEq ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ1))
                 ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc e)) → eZ1 = e := by
    intro e hm
    have hc0 : 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc e)).count 0 := by
      have hz1 := count_mkResSet_ge_one_z1 aNegSub (edgeDist (ChainGraph HNeg 5) hc eZ1)
      rw [hed_z1_z1] at hz1; rw [← hm 0]; exact hz1
    have hle1 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc e)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz1_le]
    rcases chainEdge_cases HNeg 5 edgesNegList (adj_in_of_decide HNeg edgesNegList hNeg_adj_in_list) hedges e with
      rfl | rfl | ⟨t, ht, rfl⟩ | ⟨i, p, hp, rfl⟩
    · rfl
    · have h0 : ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ2)).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hed_z2_z1]; omega
        · intro j s; rw [hed_z2_copy]; have := (hNeg_u_bds s.1 s.2).1; omega
      change 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ2)).count 0 at hc0
      omega
    · have h0 : ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count 0 = 0 := by
        apply count_mkResSet_eq_zero_of_ne
        · rw [hed_path_z1]; omega
        · intro j s; rw [hed_path_copy]; have := (hNeg_u_bds s.1 s.2).1; omega
      change 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count 0 at hc0
      omega
    · rw [hcopy_le i p hp] at hle1; omega
  -- Helper: eZ2 vs ePath or liftEdge
  have hez2_ne : ∀ e : Edge (ChainGraph (m1 := m1) HNeg 5),
      MultisetEq ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ2))
                 ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc e)) → eZ2 = e := by
    intro e hm
    have hc1 : 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc e)).count 1 := by
      have hz1 := count_mkResSet_ge_one_z1 aNegSub (edgeDist (ChainGraph HNeg 5) hc eZ2)
      rw [hed_z2_z1] at hz1; rw [← hm 1]; exact hz1
    have hle1 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc e)) 10 = 1 := by
      rw [← countLE_multisetEq 10 hm, hz2_le]
    rcases chainEdge_cases HNeg 5 edgesNegList (adj_in_of_decide HNeg edgesNegList hNeg_adj_in_list) hedges e with
      rfl | rfl | ⟨t, ht, rfl⟩ | ⟨i, p, hp, rfl⟩
    · exact (hez1_ne eZ2 hm.symm).symm
    · rfl
    · by_cases ht0 : t = 0
      · -- At t = 0, copy 0 ⟨0,_⟩ gives min 10 9 + 2 = 11, while eZ2 has count 11 = 0!
        have hc11 : 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count 11 := by
          have hmem : (⟨0, by decide⟩ : { u : Fin 9 // u ≠ 5 }) ∈ aNegSub := by decide
          have := count_mkResSet_ge_one_copy aNegSub (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))
            ⟨0, Nat.zero_lt_succ m1⟩ ⟨0, by decide⟩ hmem
          have hd11 : edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy ⟨0, Nat.zero_lt_succ m1⟩ ⟨0, by decide⟩) = 11 := by
            rw [hed_path_copy, ht0]
            have : dNeg 5 0 = 2 := by decide
            simp only [absDiff, this]; decide
          rw [hd11] at this; exact this
        have hc11_z2 : ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ2)).count 11 = 0 := by
          apply count_mkResSet_eq_zero_of_ne_mem
          · rw [hed_z2_z1]; omega
          · intro j s hs; rw [hed_z2_copy]
            have hs2 : dNeg 5 s.1 = 2 := by
              have : dNeg 5 s.1 ∈ aNegSub.map (fun w => dNeg 5 w.1) := List.mem_map.mpr ⟨s, hs, rfl⟩
              rw [aNegSub_dists] at this; simp at this; exact this
            omega
        have hm11 : ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc eZ2)).count 11 =
            ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count 11 := hm 11
        omega
      · -- At t ≥ 1, count 1 (M (ePath t)) = 0 since z1 ≥ 2 and copies ≥ 2!
        have hc1_zero : ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count 1 = 0 := by
          apply count_mkResSet_eq_zero_of_ne_mem
          · rw [hed_path_z1]; omega
          · intro j s hs; rw [hed_path_copy]
            have hs2 : dNeg 5 s.1 = 2 := by
              have : dNeg 5 s.1 ∈ aNegSub.map (fun w => dNeg 5 w.1) := List.mem_map.mpr ⟨s, hs, rfl⟩
              rw [aNegSub_dists] at this; simp at this; exact this
            omega
        change 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count 1 at hc1
        omega
    · rw [hcopy_le i p hp] at hle1; omega
  -- Helper: liftEdge i p vs ePath t ht
  have hcopy_ne_path : ∀ i p (hp : p ∈ edgesNegList) t (ht : t + 1 < 20 * m1 + 11),
      MultisetEq ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p (hedges p hp))))
                 ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) → False := by
    intro i p hp t ht hm
    have hle3 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 3 = 3 := by
      rw [← countLE_multisetEq 3 hm, hcopy_le3 i p hp]
    have hle10 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 10 = 3 := by
      rw [← countLE_multisetEq 10 hm, hcopy_le i p hp]
    have ht_ge10 : 10 ≤ t := by
      by_cases ht3 : t ≤ 3
      · have hle3_le1 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 3 ≤ 1 := by
          rw [countLE_eq_filter_length]
          unfold mkResSet; simp only [List.map_cons, List.filter_cons]
          have hzero : ∀ (is : List (Fin (m1 + 1))),
              (((is.flatMap (copyList aNegSub)).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).filter (fun x => decide (x ≤ 3))).length = 0 := by
            intro is
            induction is with
            | nil => rfl
            | cons j jt ihj =>
              simp only [List.flatMap_cons, List.map_append, List.filter_append, List.length_append, ihj, Nat.add_zero]
              clear ihj
              change ((aNegSub.map (fun s => edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy j s))).filter
                (fun x => decide (x ≤ 3))).length = 0
              apply filter_map_length_all_false
              intro s _
              rw [hed_path_copy]
              have h1 := (hNeg_u_bds s.1 s.2).1
              have ha1 : 6 ≤ absDiff t (10 + 20 * j.1) := by unfold absDiff; split <;> omega
              have ha2 : 5 ≤ absDiff (t + 1) (10 + 20 * j.1) := by unfold absDiff; split <;> omega
              exact decide_eq_false (by omega)
          split <;> simp only [List.length_cons, hzero (finList (m1 + 1))] <;> omega
        omega
      · by_cases ht9 : t ≤ 9
        · have hc_t1 : 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count (t + 1) := by
            have := count_mkResSet_ge_one_z1 aNegSub (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))
            rw [hed_path_z1] at this; exact this
          have hgap : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 3 +
              ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count (t + 1) ≤
              countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 10 := by
            rw [countLE_eq_filter_length, countLE_eq_filter_length]
            generalize (mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht)) = M
            induction M with
            | nil => simp
            | cons a as iha =>
              simp only [List.filter_cons, List.count_cons]
              by_cases ha3 : a ≤ 3
              · have ha10 : a ≤ 10 := by omega
                have hne : (a == t + 1) = false := beq_false_of_ne (by omega)
                simp [decide_eq_true ha3, decide_eq_true ha10, hne]; omega
              · by_cases ha10 : a ≤ 10
                · by_cases hae : a = t + 1
                  · have heq : (a == t + 1) = true := beq_iff_eq.mpr hae
                    simp only [decide_eq_false ha3, decide_eq_true ha10, heq, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons]
                    omega
                  · have hne : (a == t + 1) = false := beq_false_of_ne hae
                    simp only [decide_eq_false ha3, decide_eq_true ha10, hne, ite_true, ite_false,
                      Bool.false_eq_true, List.length_cons, Nat.add_zero]
                    omega
                · have hne : (a == t + 1) = false := beq_false_of_ne (by omega)
                  simp [decide_eq_false ha3, decide_eq_false ha10, hne]; omega
          omega
        · omega
    have hex_j : ∃ j : Fin (m1 + 1), min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) ≤ 2 := by
      apply Classical.byContradiction
      intro hno
      have hle0 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 3 = 0 := by
        rw [countLE_eq_filter_length]
        apply filter_le_length_mkResSet_gt
        · rw [hed_path_z1]; omega
        · intro j s
          have hj : 3 ≤ min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) := by
            apply Classical.byContradiction; intro hlt; exact hno ⟨j, by omega⟩
          rw [hed_path_copy]
          have h1 := (hNeg_u_bds s.1 s.2).1
          omega
      omega
    obtain ⟨j, hj⟩ := hex_j
    let c0 := min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1))
    have hc0_def : c0 = min (absDiff t (10 + 20 * j.1)) (absDiff (t + 1) (10 + 20 * j.1)) := rfl
    have hj_out : ∀ j' s', j' ≠ j → 10 < edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy j' s') := by
      intro j' s' hne
      rw [hed_path_copy]
      have hdiff : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * j'.1) := by
        unfold absDiff; have : j.1 ≠ j'.1 := fun h => hne (Fin.ext h).symm; split <;> omega
      have hj_cases : absDiff t (10 + 20 * j.1) ≤ 2 ∨ absDiff (t + 1) (10 + 20 * j.1) ≤ 2 := by omega
      have hmin_ge : 17 ≤ min (absDiff t (10 + 20 * j'.1)) (absDiff (t + 1) (10 + 20 * j'.1)) := by
        rcases hj_cases with h | h <;> unfold absDiff at h hdiff ⊢ <;>
          split at h <;> split at hdiff <;> split <;> split <;> omega
      omega
    have hz_gt10 : 10 < edgeDist (ChainGraph HNeg 5) hc (ePath t ht) .z1 := by
      rw [hed_path_z1]; omega
    have hc0_le1 : c0 ≤ 1 := by
      by_cases hc0 : c0 ≤ 1
      · exact hc0
      · have hle0 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 3 = 0 := by
          have hsum3 : countLE ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))) 3 =
              countLE (aNegSub.map (fun s => edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy j s))) 3 := by
            unfold countLE; congr 1; apply List.map_congr_left
            intro c' hc'
            have hc'3 : c' ≤ 3 := Nat.le_of_lt_succ (lt_of_mem_listRange hc')
            exact count_mkResSet_small aNegSub (edgeDist (ChainGraph HNeg 5) hc (ePath t ht)) j c' (by omega) hz_gt10 hj_out
          rw [hsum3, countLE_eq_filter_length]
          apply filter_map_length_all_false
          intro s hs
          rw [hed_path_copy]
          have hs2 : dNeg 5 s.1 = 2 := by
            have : dNeg 5 s.1 ∈ aNegSub.map (fun w => dNeg 5 w.1) := List.mem_map.mpr ⟨s, hs, rfl⟩
            rw [aNegSub_dists] at this; simp at this; exact this
          exact decide_eq_false (by omega)
        omega
    have hmeq_c : MultisetEq (aNeg.map (edgeDistFn dNeg p)) [c0 + 2, c0 + 2, c0 + 2] := by
      intro c
      by_cases hc3 : c ≤ 3
      · have hc10 : c ≤ 10 := by omega
        have h1 := count_mkResSet_small aNegSub (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p (hedges p hp))) i c hc10
          (by rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp)]; omega)
          (fun k s hki => by
            have hns : isInCopy (m1 := m1) (h := 9) (r := 5) i (.copy k s) = false := by
              simp [isInCopy, beq_false_of_ne hki.symm]
            rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) (.copy k s) hns, hdist]
            simp only [closedDist, attachPos_val]
            have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
              unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
            omega)
        have h2 := count_mkResSet_small aNegSub (edgeDist (ChainGraph HNeg 5) hc (ePath t ht)) j c hc10 hz_gt10 hj_out
        have hm_c := hm c
        rw [h1, h2] at hm_c
        have hL : (aNegSub.map (fun s => edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p (hedges p hp)) (.copy i s))) =
            aNeg.map (edgeDistFn dNeg p) := by
          rw [← aNegSub_map_eq, List.map_map]; congr 1; funext s
          exact edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) s
        have hR : (aNegSub.map (fun s => edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy j s))) =
            [c0 + 2, c0 + 2, c0 + 2] := by
          have hmap1 : aNegSub.map (fun s => edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy j s)) =
              (aNegSub.map (fun s => dNeg 5 s.1)).map (fun k => c0 + k) := by
            rw [List.map_map]; congr 1; funext s; dsimp only [Function.comp_apply]; rw [hed_path_copy]
          rw [hmap1, aNegSub_dists]; rfl
        rw [hL, hR] at hm_c
        exact hm_c
      · have h1 : (aNeg.map (edgeDistFn dNeg p)).count c = 0 := by
          apply List.count_eq_zero.mpr; intro hmem
          rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
          have := hNeg_e_le3 p hp w hw; omega
        have h2 : ([c0 + 2, c0 + 2, c0 + 2] : List Nat).count c = 0 := by
          apply List.count_eq_zero.mpr; intro hmem; simp at hmem; omega
        rw [h1, h2]
    have hp_props := List.all_eq_true.mp hNeg_e_props p hp
    simp only [Bool.and_eq_true] at hp_props
    have hc_mem : c0 ∈ listRange 6 := mem_listRange (by omega)
    have hmeq_b := meqB_complete (bound := 9) hmeq_c
    have hchk := List.all_eq_true.mp hp_props.2 c0 hc_mem
    rw [hmeq_b] at hchk
    simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hchk
    have hc0_zero : c0 = 0 := hchk.1
    have ht_cases : t = 10 + 20 * j.1 ∨ t + 1 = 10 + 20 * j.1 := by
      have hmin0 : absDiff t (10 + 20 * j.1) = 0 ∨ absDiff (t + 1) (10 + 20 * j.1) = 0 := by omega
      unfold absDiff at hmin0
      rcases hmin0 with h | h <;> split at h <;> omega
    rcases ht_cases with ht_eq | ht_eq
    · -- t = 10 + 20 * j.1 -> j < m1, so copy (j+1) ⟨0,_⟩ gives 21 in M(ePath t), impossible in M(liftEdge i p)!
      have hj_lt : j.1 < m1 := by omega
      let j1 : Fin (m1 + 1) := ⟨j.1 + 1, by omega⟩
      have hmem0 : (⟨0, by decide⟩ : { u : Fin 9 // u ≠ 5 }) ∈ aNegSub := by decide
      have hc21 : 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count 21 := by
        have := count_mkResSet_ge_one_copy aNegSub (edgeDist (ChainGraph HNeg 5) hc (ePath t ht)) j1 ⟨0, by decide⟩ hmem0
        have hd21 : edgeDist (ChainGraph HNeg 5) hc (ePath t ht) (.copy j1 ⟨0, by decide⟩) = 21 := by
          rw [hed_path_copy, ht_eq]
          have hd0 : dNeg 5 (⟨0, by decide⟩ : { u : Fin 9 // u ≠ 5 }).1 = 2 := by decide
          have hj1v : j1.1 = j.1 + 1 := rfl
          rw [hj1v, hd0]
          have hmin19 : min (absDiff (10 + 20 * j.1) (10 + 20 * (j.1 + 1))) (absDiff (10 + 20 * j.1 + 1) (10 + 20 * (j.1 + 1))) = 19 := by
            unfold absDiff; split <;> split <;> omega
          rw [hmin19]
        rw [hd21] at this; exact this
      have hc21_zero : ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p (hedges p hp)))).count 21 = 0 := by
        apply count_mkResSet_eq_zero_of_ne_mem
        · rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp)]
          have := hNeg_e_bds p hp
          omega
        · intro k s hs
          by_cases hki : k = i
          · subst hki
            rw [edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc k p (hedges p hp) s]
            have : edgeDistFn dNeg p s.1 < 9 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hNeg_bounded_forall p.1 s.1)
            omega
          · have hns : isInCopy (m1 := m1) (h := 9) (r := 5) i (.copy k s) = false := by
              simp [isInCopy, Ne.symm hki]
            rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) (.copy k s) hns, hdist]
            simp only [closedDist, attachPos_val]
            have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
              unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
            have hs2 : dNeg 5 s.1 = 2 := by
              have : dNeg 5 s.1 ∈ aNegSub.map (fun w => dNeg 5 w.1) := List.mem_map.mpr ⟨s, hs, rfl⟩
              rw [aNegSub_dists] at this; simp at this; exact this
            omega
      have := hm 21; omega
    · -- t + 1 = 10 + 20 * j.1 -> z1 gives 10 + 20 * j.1 (% 20 = 10)
      have hc_z : 1 ≤ ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))).count (10 + 20 * j.1) := by
        have := count_mkResSet_ge_one_z1 aNegSub (edgeDist (ChainGraph HNeg 5) hc (ePath t ht))
        rw [hed_path_z1, ht_eq] at this; exact this
      have hc_zero : ((mkResSet (m1 := m1) aNegSub).map (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p (hedges p hp)))).count (10 + 20 * j.1) = 0 := by
        apply count_mkResSet_eq_zero_of_ne_mem
        · rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp)]
          have := hNeg_e_bds p hp
          omega
        · intro k s hs
          by_cases hki : k = i
          · subst hki
            rw [edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc k p (hedges p hp) s]
            have : edgeDistFn dNeg p s.1 < 9 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (hNeg_bounded_forall p.1 s.1)
            omega
          · have hns : isInCopy (m1 := m1) (h := 9) (r := 5) i (.copy k s) = false := by
              simp [isInCopy, Ne.symm hki]
            rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p (hedges p hp) (.copy k s) hns, hdist]
            simp only [closedDist, attachPos_val]
            rw [absDiff_step20]
            have hs2 : dNeg 5 s.1 = 2 := by
              have : dNeg 5 s.1 ∈ aNegSub.map (fun w => dNeg 5 w.1) := List.mem_map.mpr ⟨s, hs, rfl⟩
              rw [aNegSub_dists] at this; simp at this; exact this
            have h3 := hNeg_e_bds p hp
            omega
      have := hm (10 + 20 * j.1); omega
  -- Finish gNeg_e_resolves
  intro e1 e2 hm
  rcases chainEdge_cases HNeg 5 edgesNegList (adj_in_of_decide HNeg edgesNegList hNeg_adj_in_list) hedges e1 with
    rfl | rfl | ⟨t1, ht1, rfl⟩ | ⟨i, p1, hp1, rfl⟩
  · exact hez1_ne e2 hm
  · exact hez2_ne e2 hm
  · rcases chainEdge_cases HNeg 5 edgesNegList (adj_in_of_decide HNeg edgesNegList hNeg_adj_in_list) hedges e2 with
      rfl | rfl | ⟨t2, ht2, rfl⟩ | ⟨j, p2, hp2, rfl⟩
    · exact (hez1_ne (ePath t1 ht1) hm.symm).symm
    · exact (hez2_ne (ePath t1 ht1) hm.symm).symm
    · have ht12 := path_e_inj_222 dNeg hNeg_valid hNeg_connected hNeg_dist hc aNegSub aNegSub_dists t1 t2 ht1 ht2 hm
      subst ht12; rfl
    · exact False.elim (hcopy_ne_path j p2 hp2 t1 ht1 hm.symm)
  · rcases chainEdge_cases HNeg 5 edgesNegList (adj_in_of_decide HNeg edgesNegList hNeg_adj_in_list) hedges e2 with
      rfl | rfl | ⟨t2, ht2, rfl⟩ | ⟨j, p2, hp2, rfl⟩
    · exact (hez1_ne (liftEdge HNeg 5 i p1 (hedges p1 hp1)) hm.symm).symm
    · exact (hez2_ne (liftEdge HNeg 5 i p1 (hedges p1 hp1)) hm.symm).symm
    · exact False.elim (hcopy_ne_path i p1 hp1 t2 ht2 hm)
    · have hmeq_a : MultisetEq (aNeg.map (edgeDistFn dNeg p1)) (aNeg.map (edgeDistFn dNeg p2)) := by
        intro c
        by_cases hc10 : c ≤ 10
        · have h1 := count_mkResSet_small aNegSub (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p1 (hedges p1 hp1))) i c hc10
            (by rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc i p1 (hedges p1 hp1)]; omega)
            (fun k s hki => by
              have hns : isInCopy (m1 := m1) (h := 9) (r := 5) i (.copy k s) = false := by
                simp [isInCopy, beq_false_of_ne hki.symm]
              rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p1 (hedges p1 hp1) (.copy k s) hns, hdist]
              simp only [closedDist, attachPos_val]
              have : 20 ≤ absDiff (10 + 20 * i.1) (10 + 20 * k.1) := by
                unfold absDiff; have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm; split <;> omega
              omega)
          have h2 := count_mkResSet_small aNegSub (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 j p2 (hedges p2 hp2))) j c hc10
            (by rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc j p2 (hedges p2 hp2)]; omega)
            (fun k s hkj => by
              have hns : isInCopy (m1 := m1) (h := 9) (r := 5) j (.copy k s) = false := by
                simp [isInCopy, beq_false_of_ne hkj.symm]
              rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc j p2 (hedges p2 hp2) (.copy k s) hns, hdist]
              simp only [closedDist, attachPos_val]
              have : 20 ≤ absDiff (10 + 20 * j.1) (10 + 20 * k.1) := by
                unfold absDiff; have : j.1 ≠ k.1 := fun h => hkj (Fin.ext h).symm; split <;> omega
              omega)
          have hmc := hm c
          rw [h1, h2] at hmc
          have hL : (aNegSub.map (fun s => edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p1 (hedges p1 hp1)) (.copy i s))) =
              aNeg.map (edgeDistFn dNeg p1) := by
            rw [← aNegSub_map_eq, List.map_map]; congr 1; funext s
            exact edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc i p1 (hedges p1 hp1) s
          have hR : (aNegSub.map (fun s => edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 j p2 (hedges p2 hp2)) (.copy j s))) =
              aNeg.map (edgeDistFn dNeg p2) := by
            rw [← aNegSub_map_eq, List.map_map]; congr 1; funext s
            exact edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc j p2 (hedges p2 hp2) s
          rw [hL, hR] at hmc
          exact hmc
        · have h1 : (aNeg.map (edgeDistFn dNeg p1)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hNeg_e_le3 p1 hp1 w hw; omega)
          have h2 : (aNeg.map (edgeDistFn dNeg p2)).count c = 0 := List.count_eq_zero.mpr (fun hmem => by
            rw [List.mem_map] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
            have := hNeg_e_le3 p2 hp2 w hw; omega)
          rw [h1, h2]
      have hp1_bds := hNeg_e_bds p1 hp1
      have hp2_bds := hNeg_e_bds p2 hp2
      have hz1_e1 : edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 i p1 (hedges p1 hp1)) .z1 =
          10 + 20 * i.1 + 1 + edgeDistFn dNeg p1 5 :=
        edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc i p1 (hedges p1 hp1)
      have hcnt_e1 : 1 ≤ ((mkResSet (m1 := m1) aNegSub).map
          (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 j p2 (hedges p2 hp2)))).count
          (10 + 20 * i.1 + 1 + edgeDistFn dNeg p1 5) := by
        rw [← hm, ← hz1_e1]
        exact count_mkResSet_ge_one_z1 aNegSub _
      have hz_eq := count_mkResSet_z1_mod20 aNegSub
        (edgeDist (ChainGraph HNeg 5) hc (liftEdge HNeg 5 j p2 (hedges p2 hp2))) j
        (10 + 20 * i.1 + 1 + edgeDistFn dNeg p1 5) hcnt_e1 (by omega)
        (fun s hs => by
          rw [edgeDist_liftEdge_inside dNeg hNeg_valid hNeg_connected hNeg_dist hc j p2 (hedges p2 hp2) s]
          have hmem : s.1 ∈ aNeg := by rw [← aNegSub_map_eq]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
          have := hNeg_e_le3 p2 hp2 s.1 hmem
          omega)
        (fun k s hkj => by
          have hns : isInCopy (m1 := m1) (h := 9) (r := 5) j (.copy k s) = false := by
            simp [isInCopy, beq_false_of_ne hkj.symm]
          rw [edgeDist_liftEdge_outside dNeg hNeg_valid hNeg_connected hNeg_dist hc j p2 (hedges p2 hp2) (.copy k s) hns, hdist]
          simp only [closedDist, attachPos_val]
          have hs_bds := hNeg_u_bds s.1 s.2
          refine ⟨edgeDistFn dNeg p2 5 + dNeg 5 s.1, by omega, by omega, ?_⟩
          rw [absDiff_step20]; omega)
      rw [edgeDist_liftEdge_z1 dNeg hNeg_valid hNeg_connected hNeg_dist hc j p2 (hedges p2 hp2)] at hz_eq
      have hij : i = j := Fin.ext (by omega)
      have hdr : edgeDistFn dNeg p1 5 = edgeDistFn dNeg p2 5 := by omega
      have hres_e := List.all_eq_true.mp (List.all_eq_true.mp hNeg_a_resolves p1 hp1) p2 hp2
      simp [hdr, meqB_complete (bound := 9) hmeq_a] at hres_e
      subst hij
      subst hres_e
      rfl

theorem gNeg_hasMdim (m1 : Nat) :
    HasMdim (ChainGraph (m1 := m1) HNeg 5) (chainConnected m1 HNeg 5 hNeg_connected) (2 * (m1 + 1) + 1) := by
  let hc := chainConnected m1 HNeg 5 hNeg_connected
  refine ⟨⟨mkResSet bNegSub, nodup_mkResSet bNegSub bNegSub_nodup, ?_, gNeg_v_resolves m1⟩, ?_⟩
  · rw [length_mkResSet]; simp [bNegSub]; omega
  · intro S hnd hres
    have hz := twin_leaves_forced_v HNeg 5 dNeg hNeg_valid hNeg_connected hNeg_dist hc S hres
    have hcopy : ∀ i : Fin (m1 + 1), 2 ≤ (S.filter (isInCopy i)).length :=
      copy_forced_v_of_check dNeg hNeg_valid hNeg_connected hNeg_dist hc hNeg_bounded_forall 1 hNeg_cv_forall S hnd hres
    have hsum := sumFin_const_le (m1 + 1) 2 (fun i => (S.filter (isInCopy i)).length) hcopy
    have hsplit := length_ge_z_plus_copies (m1 := m1) (h := 9) (r := 5) S
    omega

theorem gNeg_hasMedim (m1 : Nat) :
    HasMedim (ChainGraph (m1 := m1) HNeg 5) (chainConnected m1 HNeg 5 hNeg_connected) (3 * (m1 + 1) + 1) := by
  let hc := chainConnected m1 HNeg 5 hNeg_connected
  refine ⟨⟨mkResSet aNegSub, nodup_mkResSet aNegSub aNegSub_nodup, ?_, gNeg_e_resolves m1⟩, ?_⟩
  · rw [length_mkResSet]; simp [aNegSub]; omega
  · intro S hnd hres
    have hz := twin_leaves_forced_e HNeg 5 dNeg hNeg_valid hNeg_connected hNeg_dist hc S hres
    have hcopy : ∀ i : Fin (m1 + 1), 3 ≤ (S.filter (isInCopy i)).length :=
      copy_forced_e_of_check dNeg hNeg_valid hNeg_connected hNeg_dist hc hNeg_bounded_forall edgesNegList
        (fun p hp => List.all_eq_true.mp hNeg_edges_valid p hp) 2 hNeg_ce_forall S hnd hres
    have hsum := sumFin_const_le (m1 + 1) 3 (fun i => (S.filter (isInCopy i)).length) hcopy
    have hsplit := length_ge_z_plus_copies (m1 := m1) (h := 9) (r := 5) S
    omega

-- ============================================================================
-- Section 9: Case k = 0 on P_3 and Main Theorem for All k : Int
-- ============================================================================

def P3 : BoolGraph 3 where
  adjB a b := (a.1 + 1 == b.1) || (b.1 + 1 == a.1)
  symmB a b := Bool.or_comm _ _
  looplessB a := by simp

def dP3 (a b : Fin 3) : Nat := absDiff a.1 b.1

theorem p3_valid : validDistTable P3 dP3 = true := by decide

theorem p3_connected : Connected P3.toSimpleGraph :=
  connectedOfValidTable P3 dP3 p3_valid

theorem p3_dist : ∀ a b : Fin 3, dist P3.toSimpleGraph p3_connected a b = dP3 a b :=
  dist_eq_of_validTable P3 dP3 p3_valid p3_connected

theorem p3_v_resolves : IsMultisetResolvingSet P3.toSimpleGraph p3_connected [(0 : Fin 3)] := by
  refine ⟨by decide, ?_⟩
  intro u v hm
  have h0 := hm (dP3 u 0)
  simp only [List.map_cons, List.map_nil, p3_dist u 0, p3_dist v 0, List.count_cons, List.count_nil] at h0
  have : dP3 u 0 = dP3 v 0 := by
    by_cases h : dP3 v 0 = dP3 u 0
    · exact h.symm
    · have hb : (dP3 v 0 == dP3 u 0) = false := beq_false_of_ne h
      simp [hb] at h0
  simp only [dP3, Fin.val_zero, absDiff_zero_right] at this
  exact Fin.ext this

theorem p3_hasMdim1 : HasMdim P3.toSimpleGraph p3_connected 1 := by
  refine ⟨⟨[(0 : Fin 3)], by simp, rfl, p3_v_resolves⟩, ?_⟩
  intro S _ hres
  cases S with
  | nil => exact absurd rfl hres.1
  | cons _ _ => simp

theorem p3_e_resolves : IsEdgeMultisetResolvingSet P3.toSimpleGraph p3_connected [(0 : Fin 3)] := by
  refine ⟨by decide, ?_⟩
  intro e1 e2 hm
  have hadj01 : P3.toSimpleGraph.adj 0 1 := (by decide : P3.adjB 0 1 = true)
  have hadj12 : P3.toSimpleGraph.adj 1 2 := (by decide : P3.adjB 1 2 = true)
  have eClass : ∀ e : Edge P3.toSimpleGraph,
      e = Edge.mk 0 1 hadj01 ∨ e = Edge.mk 1 2 hadj12 := by
    intro e
    induction e using Quot.ind with
    | _ p =>
      rcases p with ⟨u, v, huv⟩
      change P3.adjB u v = true at huv
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      have hsub : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
        simp only [P3, Bool.or_eq_true, beq_iff_eq] at huv
        omega
      rcases hsub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rfl
      · left; exact Edge.symm _ _ _
      · right; rfl
      · right; exact Edge.symm _ _ _
  have ed01 : edgeDist P3.toSimpleGraph p3_connected (Edge.mk 0 1 hadj01) 0 = 0 := by
    change min (dist _ p3_connected 0 0) (dist _ p3_connected 1 0) = 0
    rw [p3_dist, p3_dist]; decide
  have ed12 : edgeDist P3.toSimpleGraph p3_connected (Edge.mk 1 2 hadj12) 0 = 1 := by
    change min (dist _ p3_connected 1 0) (dist _ p3_connected 2 0) = 1
    rw [p3_dist, p3_dist]; decide
  rcases eClass e1 with rfl | rfl <;> rcases eClass e2 with rfl | rfl
  · rfl
  · have h0 := hm 0
    simp only [List.map_cons, List.map_nil, ed01, ed12, List.count_cons, List.count_nil] at h0
    simp at h0
  · have h0 := hm 0
    simp only [List.map_cons, List.map_nil, ed01, ed12, List.count_cons, List.count_nil] at h0
    simp at h0
  · rfl

theorem p3_hasMedim1 : HasMedim P3.toSimpleGraph p3_connected 1 := by
  refine ⟨⟨[(0 : Fin 3)], by simp, rfl, p3_e_resolves⟩, ?_⟩
  intro S _ hres
  cases S with
  | nil => exact absurd rfl hres.1
  | cons _ _ => simp

theorem main_mdim_sub_medim (k : Int) :
    ∃ (V : Type) (G : SimpleGraph V) (hc : Connected G) (a b : Nat),
      HasMdim G hc a ∧ HasMedim G hc b ∧ (a : Int) - (b : Int) = k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      exact ⟨Fin 3, P3.toSimpleGraph, p3_connected, 1, 1, p3_hasMdim1, p3_hasMedim1, by decide⟩
    | succ m1 =>
      exact ⟨ChainV m1 10 2, ChainGraph HPos 2, chainConnected m1 HPos 2 hPos_connected,
        3 * (m1 + 1) + 1, 2 * (m1 + 1) + 1, gPos_hasMdim m1, gPos_hasMedim m1,
        by simp only [Int.ofNat_eq_natCast]; omega⟩
  | negSucc m1 =>
    exact ⟨ChainV m1 9 5, ChainGraph HNeg 5, chainConnected m1 HNeg 5 hNeg_connected,
      2 * (m1 + 1) + 1, 3 * (m1 + 1) + 1, gNeg_hasMdim m1, gNeg_hasMedim m1,
      by simp only [Int.negSucc_eq]; omega⟩

end MultisetDiff

#print axioms MultisetDiff.main_mdim_sub_medim
