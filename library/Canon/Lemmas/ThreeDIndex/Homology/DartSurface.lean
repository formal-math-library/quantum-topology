/-
Complementary regions of normal curves on a triangulated surface given by darts.
-/
import Canon.Lemmas.ThreeDIndex.Homology.RegionGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Ring

/-!
# Regions of normal curves on dart surfaces

A dart is a corner of a triangle; `next` turns around the triangle and the side of a dart `s`
runs from the corner `next s` to the corner `next (next s)`.  Sides are glued reversed.  A normal
curve system gives every corner a number of arcs.  The pieces of the complement are the gaps at
the corners and one centre in each triangle, and they meet along the intervals of the sides.

A region with a cycle of intervals whose class is not a combination of the links of its vertices
has twice as many vertices as centres at most; on a flat surface equality then holds for every
union of regions.
-/

noncomputable section

open Finset

namespace TuraevViro

/-- A surface glued from triangles: darts are corners, `next` turns around a triangle, `glue`
pairs the sides opposite to the darts and `vert` gives the vertices. -/
structure DartSurface (D Δ V : Type*) where
  /-- The next corner of the same triangle. -/
  next : Equiv.Perm D
  /-- The dart whose side is glued to the side of a dart. -/
  glue : D → D
  /-- The triangle of a dart. -/
  tri : D → Δ
  /-- The vertex at a dart. -/
  vert : D → V
  next_three : ∀ s, next (next (next s)) = s
  next_ne : ∀ s, next s ≠ s
  glue_glue : ∀ s, glue (glue s) = s
  glue_ne : ∀ s, glue s ≠ s
  tri_next : ∀ s, tri (next s) = tri s
  tri_surjective : Function.Surjective tri
  eq_of_tri_eq : ∀ a b, tri a = tri b → b = a ∨ b = next a ∨ b = next (next a)
  vert_glue : ∀ s, vert (next (next (glue s))) = vert (next s)
  vert_surjective : Function.Surjective vert
  vert_connected : ∀ a b, vert a = vert b →
    Relation.EqvGen (fun x y => y = next (next (glue (next (next x))))) a b

namespace DartSurface

variable {D Δ V : Type*} (K : DartSurface D Δ V)

/-- Twice as many vertices as triangles on every closed union of triangles. -/
def IsFlat [Fintype D] [DecidableEq Δ] [DecidableEq V] : Prop :=
  ∀ Z : Finset Δ, (∀ s, K.tri s ∈ Z → K.tri (K.glue s) ∈ Z) →
    2 * ((univ.filter fun s => K.tri s ∈ Z).image K.vert).card = Z.card

/-- Numbers of arcs at the corners that fit along the glued sides. -/
structure ArcCounts where
  /-- The number of arcs at a corner. -/
  len : D → ℕ
  /-- Glued sides are crossed equally often. -/
  len_glue : ∀ s, len (K.next (K.glue s)) + len (K.next (K.next (K.glue s))) =
    len (K.next s) + len (K.next (K.next s))

variable {K} (A : K.ArcCounts)

namespace ArcCounts

/-- The number of crossings with a side. -/
def sideLen (s : D) : ℕ :=
  A.len (K.next s) + A.len (K.next (K.next s))

/-- The number of crossings of a side is that of the glued side. -/
theorem sideLen_glue (s : D) : A.sideLen (K.glue s) = A.sideLen s :=
  A.len_glue s

/-- The gaps of the corners and the centres of the triangles. -/
abbrev Piece : Type _ :=
  (Σ s : D, Fin (A.len s)) ⊕ Δ

/-- The gap after `k` arcs at a corner, the centre when there are no more. -/
def gap (s : D) (k : ℕ) : A.Piece :=
  if h : k < A.len s then Sum.inl ⟨s, ⟨k, h⟩⟩ else Sum.inr (K.tri s)

/-- The intervals of the sides between crossings. -/
abbrev Interval : Type _ :=
  Σ s : D, Fin (A.sideLen s + 1)

/-- Intervals agree when their sides and positions do. -/
theorem interval_ext {x y : A.Interval} (h : x.1 = y.1) (h' : x.2.val = y.2.val) : x = y := by
  obtain ⟨s, k, hk⟩ := x
  obtain ⟨t, l, hl⟩ := y
  cases h; cases h'; rfl

/-- The piece at the interval `k` of a side. -/
def pieceAt (s : D) (k : ℕ) : A.Piece :=
  if k < A.len (K.next s) then A.gap (K.next s) k
  else A.gap (K.next (K.next s)) (A.sideLen s - k)

/-- The piece of an interval. -/
def node (x : A.Interval) : A.Piece :=
  A.pieceAt x.1 x.2

/-- The same interval on the glued side. -/
def mate (x : A.Interval) : A.Interval :=
  ⟨K.glue x.1, ⟨A.sideLen x.1 - x.2, by have := A.sideLen_glue x.1; omega⟩⟩

/-- The pieces with an interval in common. -/
def Adj (p q : A.Piece) : Prop :=
  ∃ x, A.node x = p ∧ A.node (A.mate x) = q

/-- The mate of the mate of an interval is the interval. -/
theorem mate_mate : Function.Involutive A.mate := fun x =>
  A.interval_ext (K.glue_glue _) (by
    have := x.2.isLt
    have := A.sideLen_glue x.1
    simp only [mate]
    omega)

/-- No interval is its own mate. -/
theorem mate_ne (x : A.Interval) : A.mate x ≠ x :=
  fun h => K.glue_ne _ (congrArg Sigma.fst h)

/-- The gap beyond the last arc is the centre. -/
theorem gap_of_le {s : D} {k : ℕ} (h : A.len s ≤ k) : A.gap s k = Sum.inr (K.tri s) :=
  dif_neg (by omega)

/-- Up to the centre a piece at a side is a gap at its first corner. -/
theorem pieceAt_of_le {s : D} {k : ℕ} (h : k ≤ A.len (K.next s)) :
    A.pieceAt s k = A.gap (K.next s) k := by
  rcases h.lt_or_eq with h | h
  · exact if_pos h
  · rw [pieceAt, if_neg (by omega), A.gap_of_le h.ge, A.gap_of_le (by simp [sideLen, h]),
      K.tri_next (K.next s)]

/-- From the centre on a piece at a side is a gap at its second corner. -/
theorem pieceAt_of_ge {s : D} {k : ℕ} (h : A.len (K.next s) ≤ k) :
    A.pieceAt s k = A.gap (K.next (K.next s)) (A.sideLen s - k) :=
  if_neg (by omega)

/-- A set of pieces closed under adjacency. -/
def IsClosed (R : Finset A.Piece) : Prop :=
  ∀ p q, A.Adj p q → p ∈ R → q ∈ R

variable {A} in
/-- A closed set is closed in both directions. -/
theorem IsClosed.mem_iff {R : Finset A.Piece} (hR : A.IsClosed R) {p q : A.Piece}
    (h : A.Adj p q) : p ∈ R ↔ q ∈ R := by
  refine ⟨hR p q h, hR q p ?_⟩
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨A.mate x, rfl, by rw [A.mate_mate x]⟩

/-- The innermost gaps around a vertex meet. -/
theorem adj_gap_zero (a : D) :
    A.Adj (A.gap a 0) (A.gap (K.next (K.next (K.glue (K.next (K.next a))))) 0) := by
  set s := K.next (K.next a) with hs
  have hP : K.next s = a := K.next_three a
  refine ⟨⟨s, 0⟩, ?_, ?_⟩
  · show A.pieceAt s 0 = _
    rw [A.pieceAt_of_le (Nat.zero_le _), hP]
  · show A.pieceAt (K.glue s) (A.sideLen s - 0) = _
    rw [A.pieceAt_of_ge (by have := A.sideLen_glue s; simp only [sideLen] at *; omega),
      A.sideLen_glue, Nat.sub_zero, Nat.sub_self]

variable {A} in
/-- A closed set has the innermost gaps at all corners or at no corner of a vertex. -/
theorem IsClosed.gap_zero_mem_iff {R : Finset A.Piece} (hR : A.IsClosed R) {a b : D}
    (h : K.vert a = K.vert b) : A.gap a 0 ∈ R ↔ A.gap b 0 ∈ R := by
  have key : ∀ a b,
      Relation.EqvGen (fun x y => y = K.next (K.next (K.glue (K.next (K.next x))))) a b →
      (A.gap a 0 ∈ R ↔ A.gap b 0 ∈ R) := by
    intro a b hab
    induction hab with
    | rel x y hxy => subst hxy; exact hR.mem_iff (A.adj_gap_zero x)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key a b (K.vert_connected a b h)

/-- The intervals as gaps seen from one of their two sides and centres seen from three. -/
def intervalEquiv : ((Σ c : D, Fin (A.len c)) ⊕ (Σ c : D, Fin (A.len c))) ⊕ D ≃ A.Interval where
  toFun
    | Sum.inl (Sum.inl c) => ⟨K.next (K.next c.1), ⟨c.2, by
        simp only [sideLen, K.next_three]; omega⟩⟩
    | Sum.inl (Sum.inr c) => ⟨K.next c.1, ⟨A.sideLen (K.next c.1) - c.2, by omega⟩⟩
    | Sum.inr s => ⟨s, ⟨A.len (K.next s), by simp only [sideLen]; omega⟩⟩
  invFun x :=
    if h : x.2.val < A.len (K.next x.1) then Sum.inl (Sum.inl ⟨K.next x.1, ⟨x.2, h⟩⟩)
    else if h' : x.2.val = A.len (K.next x.1) then Sum.inr x.1
    else Sum.inl (Sum.inr ⟨K.next (K.next x.1), ⟨A.sideLen x.1 - x.2, by
      have := x.2.isLt; simp only [sideLen] at *; omega⟩⟩)
  left_inv := by
    have cext : ∀ {x y : Σ c : D, Fin (A.len c)}, x.1 = y.1 → x.2.val = y.2.val → x = y := by
      rintro ⟨s, k, hk⟩ ⟨t, l, hl⟩ rfl h; cases h; rfl
    rintro ((⟨c, k, hk⟩ | ⟨c, k, hk⟩) | s)
    · simp only
      rw [dif_pos (by simpa only [K.next_three] using hk)]
      exact congrArg (Sum.inl ∘ Sum.inl) (cext (K.next_three c) rfl)
    · simp only
      have e : A.sideLen (K.next c) = A.len (K.next (K.next c)) + A.len c := by
        simp only [sideLen, K.next_three]
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact congrArg (Sum.inl ∘ Sum.inr) (cext (K.next_three c) (by simp only; omega))
    · simp
  right_inv x := by
    have := x.2.isLt
    simp only
    by_cases h : x.2.val < A.len (K.next x.1)
    · simp only [dif_pos h]
      exact A.interval_ext (K.next_three _) rfl
    · by_cases h' : x.2.val = A.len (K.next x.1)
      · simp only [dif_neg h, dif_pos h']
        exact A.interval_ext rfl h'.symm
      · simp only [dif_neg h, dif_neg h']
        refine A.interval_ext (K.next_three _) ?_
        simp only [K.next_three]
        omega

/-- The pieces of the intervals. -/
theorem node_intervalEquiv (y : ((Σ c : D, Fin (A.len c)) ⊕ (Σ c : D, Fin (A.len c))) ⊕ D) :
    A.node (A.intervalEquiv y) =
      Sum.elim (Sum.elim Sum.inl Sum.inl) (fun s => Sum.inr (K.tri s)) y := by
  rcases y with (⟨c, k, hk⟩ | ⟨c, k, hk⟩) | s
  · show A.pieceAt (K.next (K.next c)) k = Sum.inl ⟨c, k, hk⟩
    rw [A.pieceAt_of_le (by rw [K.next_three]; omega), K.next_three]
    exact dif_pos hk
  · show A.pieceAt (K.next c) (A.sideLen (K.next c) - k) = Sum.inl ⟨c, k, hk⟩
    have e : A.sideLen (K.next c) = A.len (K.next (K.next c)) + A.len c := by
      simp only [sideLen, K.next_three]
    rw [A.pieceAt_of_ge (by omega), K.next_three,
      show A.sideLen (K.next c) - (A.sideLen (K.next c) - k) = k by omega]
    exact dif_pos hk
  · show A.pieceAt s (A.len (K.next s)) = Sum.inr (K.tri s)
    rw [A.pieceAt_of_le le_rfl, A.gap_of_le le_rfl, K.tri_next]

/-- The value at the crossing `k` of a side of values at the arcs, counted out of the triangle. -/
def sideValue (e : D → ℕ → ℤ) (s : D) (k : ℕ) : ℤ :=
  if k < A.len (K.next s) then e (K.next s) k
  else if k < A.sideLen s then -e (K.next (K.next s)) (A.sideLen s - 1 - k) else 0

/-- Values at the arcs that fit along the glued sides. -/
def IsFitting (e : D → ℕ → ℤ) : Prop :=
  ∀ s k, k < A.sideLen s → A.sideValue e (K.glue s) (A.sideLen s - 1 - k) = -A.sideValue e s k

/-- The cycle running beside weighted arcs on their positive sides. -/
def besideCycle (e : D → ℕ → ℤ) (x : A.Interval) : ℚ :=
  ((max (A.sideValue e x.1 x.2) 0 : ℤ) : ℚ) -
    (if x.2.val = 0 then 0 else max (-A.sideValue e x.1 (x.2.val - 1)) 0 : ℤ)

/-- The cycle linking a vertex. -/
def linkCycle [DecidableEq V] (v : V) (x : A.Interval) : ℚ :=
  (if x.2.val = 0 ∧ K.vert (K.next x.1) = v then 1 else 0) -
    if x.2.val = A.sideLen x.1 ∧ K.vert (K.next (K.next x.1)) = v then 1 else 0

variable [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ]

omit [Fintype Δ] in
/-- The sum of a function on intervals at a gap and at a centre. -/
theorem nodeSum_eq (g : A.Interval → ℚ) (p : A.Piece) :
    RegionGraph.nodeSum A.node g p = Sum.elim
      (fun c => g (A.intervalEquiv (Sum.inl (Sum.inl c))) +
        g (A.intervalEquiv (Sum.inl (Sum.inr c))))
      (fun t => ∑ s with K.tri s = t, g (A.intervalEquiv (Sum.inr s))) p := by
  simp only [RegionGraph.nodeSum, LinearMap.coe_mk, AddHom.coe_mk, sum_filter]
  rw [← A.intervalEquiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [node_intervalEquiv]
  cases p <;> simp

omit [Fintype Δ] in
/-- The three darts of a triangle. -/
theorem sum_tri {R : Type*} [AddCommMonoid R] (g : D → R) (s : D) :
    ∑ a with K.tri a = K.tri s, g a = g s + (g (K.next s) + g (K.next (K.next s))) := by
  have h : ({a | K.tri a = K.tri s} : Finset D) = {s, K.next s, K.next (K.next s)} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun h => K.eq_of_tri_eq s a h.symm, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp [K.tri_next]
  rw [h, sum_insert, sum_pair (K.next_ne _).symm]
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨(K.next_ne s).symm, fun h' => K.next_ne s ?_⟩
  have := congrArg K.next h'
  rwa [K.next_three] at this

omit [Fintype Δ] in
/-- The cycle beside fitting values is a cycle. -/
theorem nodeSum_besideCycle (e : D → ℕ → ℤ) :
    RegionGraph.nodeSum A.node (A.besideCycle e) = 0 := by
  funext p
  rw [nodeSum_eq]
  rcases p with ⟨c, k, hk⟩ | t
  · have e1 : A.sideLen (K.next (K.next c)) = A.len c + A.len (K.next c) := by
      simp only [sideLen, K.next_three]
    have e2 : A.sideLen (K.next c) = A.len (K.next (K.next c)) + A.len c := by
      simp only [sideLen, K.next_three]
    have v1 : ∀ j, j < A.len c → A.sideValue e (K.next (K.next c)) j = e c j := fun j hj => by
      rw [sideValue, K.next_three, if_pos hj]
    have v2 : ∀ j, j < A.len c →
        A.sideValue e (K.next c) (A.sideLen (K.next c) - 1 - j) = -e c j := fun j hj => by
      rw [sideValue, if_neg (by omega), if_pos (by omega), K.next_three,
        show A.sideLen (K.next c) - 1 - (A.sideLen (K.next c) - 1 - j) = j by omega]
    simp only [Sum.elim_inl, Pi.zero_apply]
    show A.besideCycle e ⟨K.next (K.next c), ⟨k, _⟩⟩ +
      A.besideCycle e ⟨K.next c, ⟨A.sideLen (K.next c) - k, _⟩⟩ = 0
    simp only [besideCycle]
    rw [v1 k hk, if_neg (show A.sideLen (K.next c) - k ≠ 0 by omega),
      show A.sideLen (K.next c) - k - 1 = A.sideLen (K.next c) - 1 - k by omega, v2 k hk, neg_neg]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : A.sideValue e (K.next c) (A.sideLen (K.next c)) = 0 := by
        rw [sideValue, if_neg (by omega), if_neg (by omega)]
      simp [this]
    · rw [if_neg hk0.ne', v1 (k - 1) (by omega),
        show A.sideLen (K.next c) - k = A.sideLen (K.next c) - 1 - (k - 1) by omega,
        v2 (k - 1) (by omega)]
      push_cast
      ring
  · obtain ⟨s, rfl⟩ := K.tri_surjective t
    let last : D → ℚ := fun c =>
      if A.len c = 0 then 0 else ((max (-e c (A.len c - 1)) 0 : ℤ) : ℚ)
    have hval : ∀ a, A.besideCycle e (A.intervalEquiv (Sum.inr a)) =
        last (K.next (K.next a)) - last (K.next a) := fun a => by
      show A.besideCycle e ⟨a, ⟨A.len (K.next a), _⟩⟩ = _
      simp only [besideCycle, last]
      congr 1
      · rw [sideValue, if_neg (lt_irrefl _)]
        by_cases h : A.len (K.next (K.next a)) = 0
        · rw [if_neg (by simp [sideLen, h]), if_pos h]; simp
        · rw [if_pos (by simp only [sideLen]; omega), if_neg h,
            show A.sideLen a - 1 - A.len (K.next a) = A.len (K.next (K.next a)) - 1 by
              simp only [sideLen]; omega]
      · by_cases h : A.len (K.next a) = 0
        · simp [h]
        · rw [if_neg h, if_neg h, sideValue, if_pos (by omega)]
    simp only [Sum.elim_inr, hval, Pi.zero_apply, sum_tri, K.next_three]
    ring

omit [Fintype Δ] in
/-- The link of a vertex is a cycle. -/
theorem nodeSum_linkCycle [DecidableEq V] (v : V) :
    RegionGraph.nodeSum A.node (A.linkCycle v) = 0 := by
  funext p
  rw [nodeSum_eq]
  rcases p with ⟨c, k, hk⟩ | t
  · have e1 : A.sideLen (K.next (K.next c)) = A.len c + A.len (K.next c) := by
      simp only [sideLen, K.next_three]
    have e2 : A.sideLen (K.next c) = A.len (K.next (K.next c)) + A.len c := by
      simp only [sideLen, K.next_three]
    simp only [Sum.elim_inl, Pi.zero_apply]
    show A.linkCycle v ⟨K.next (K.next c), ⟨k, _⟩⟩ +
      A.linkCycle v ⟨K.next c, ⟨A.sideLen (K.next c) - k, _⟩⟩ = 0
    simp only [linkCycle, K.next_three]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h1 : ¬0 = A.sideLen (K.next (K.next c)) := by omega
      have h2 : ¬A.sideLen (K.next c) = 0 := by omega
      simp [h1, h2]
    · rw [if_neg (fun h => absurd h.1 (by omega : ¬(k = 0))),
        if_neg (fun h => absurd h.1 (by omega : ¬(k = A.sideLen (K.next (K.next c))))),
        if_neg (fun h => absurd h.1 (by omega : ¬(A.sideLen (K.next c) - k = 0))),
        if_neg (fun h => absurd h.1
          (by omega : ¬(A.sideLen (K.next c) - k = A.sideLen (K.next c))))]
      simp
  · obtain ⟨s, rfl⟩ := K.tri_surjective t
    let empty : D → ℚ := fun c => if A.len c = 0 ∧ K.vert c = v then 1 else 0
    have hval : ∀ a, A.linkCycle v (A.intervalEquiv (Sum.inr a)) =
        empty (K.next a) - empty (K.next (K.next a)) := fun a => by
      show A.linkCycle v ⟨a, ⟨A.len (K.next a), _⟩⟩ = _
      simp [linkCycle, empty, sideLen, eq_comm]
    simp only [Sum.elim_inr, hval, Pi.zero_apply, sum_tri, K.next_three]
    ring

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] in
/-- The link of a vertex changes sign at the mate. -/
theorem linkCycle_mate [DecidableEq V] (v : V) (x : A.Interval) :
    A.linkCycle v (A.mate x) = -A.linkCycle v x := by
  have h1 := K.vert_glue x.1
  have h2 := K.vert_glue (K.glue x.1)
  rw [K.glue_glue] at h2
  have := x.2.isLt
  simp only [linkCycle, mate, h1, ← h2, A.sideLen_glue, neg_sub]
  congr 1 <;> refine if_congr (and_congr_left fun _ => ?_) rfl rfl <;> omega

omit [Fintype D] [Fintype Δ] [DecidableEq D] [DecidableEq Δ] in
/-- The cycle beside fitting values changes sign at the mate. -/
theorem besideCycle_mate {e : D → ℕ → ℤ} (he : A.IsFitting e) (x : A.Interval) :
    A.besideCycle e (A.mate x) = -A.besideCycle e x := by
  obtain ⟨s, k, hk⟩ := x
  have hout : ∀ r, A.sideValue e r (A.sideLen r) = 0 := fun r => by
    rw [sideValue, if_neg (by simp [sideLen]), if_neg (lt_irrefl _)]
  simp only [besideCycle, mate, neg_sub]
  congr 2 <;> try norm_cast
  · by_cases h : k = 0
    · rw [if_pos h, h, Nat.sub_zero, ← A.sideLen_glue, hout]; simp
    · rw [if_neg h, show A.sideLen s - k = A.sideLen s - 1 - (k - 1) by omega,
        he s (k - 1) (by omega)]
  · by_cases h : k = A.sideLen s
    · rw [if_pos (by omega), h, hout]; simp
    · rw [if_neg (by omega), show A.sideLen s - k - 1 = A.sideLen s - 1 - k by omega,
        he s k (by omega), neg_neg]

variable [DecidableEq V]

/-- The vertices in a closed set of pieces. -/
def verticesIn [Fintype V] (R : Finset A.Piece) : Finset V :=
  univ.filter fun v => ∀ c, K.vert c = v → A.gap c 0 ∈ R

/-- The centres in a set of pieces. -/
def centresIn (R : Finset A.Piece) : Finset Δ :=
  univ.filter fun t => Sum.inr t ∈ R

variable [Fintype V]

omit [Fintype Δ] in
/-- The links of the vertices of a closed set live on its intervals. -/
theorem node_mem_of_linkCycle_ne_zero {R : Finset A.Piece} {v : V} (hv : v ∈ A.verticesIn R)
    {x : A.Interval} (h : A.linkCycle v x ≠ 0) : A.node x ∈ R := by
  simp only [verticesIn, mem_filter, mem_univ, true_and] at hv
  by_cases h0 : x.2.val = 0 ∧ K.vert (K.next x.1) = v
  · rw [node, h0.1, A.pieceAt_of_le (Nat.zero_le _)]
    exact hv _ h0.2
  · have h1 : x.2.val = A.sideLen x.1 ∧ K.vert (K.next (K.next x.1)) = v := by
      by_contra h1
      exact h (by rw [linkCycle, if_neg h0, if_neg h1, sub_zero])
    rw [node, h1.1, A.pieceAt_of_ge (by simp [sideLen]), Nat.sub_self]
    exact hv _ h1.2

omit [Fintype Δ] in
/-- A triangle with a vertex whose weight is not zero has no arcs, in a combination of links
that vanishes. -/
theorem eq_of_sum_linkCycle_eq_zero {R : Finset A.Piece} {a : V → ℚ}
    (ha : ∀ v, a v ≠ 0 → v ∈ A.verticesIn R)
    (h : ∀ x, A.node x ∈ R → ∑ v, a v * A.linkCycle v x = 0) {c : D} (hc : a (K.vert c) ≠ 0) :
    A.len c = 0 ∧ A.len (K.next c) = 0 ∧ a (K.vert (K.next c)) = a (K.vert c) := by
  have hmem : A.gap c 0 ∈ R := (mem_filter.1 (ha _ hc)).2 c rfl
  have h' := h ⟨K.next (K.next c), 0⟩ (by
    show A.pieceAt _ 0 ∈ R
    rw [A.pieceAt_of_le (Nat.zero_le _), K.next_three]
    exact hmem)
  simp only [linkCycle, K.next_three, mul_sub, sum_sub_distrib, Fin.val_zero, true_and, mul_ite,
    mul_one, mul_zero, sum_ite_eq, mem_univ, if_true] at h'
  by_cases hn : (0 : ℕ) = A.sideLen (K.next (K.next c))
  · simp only [← hn, true_and, sum_ite_eq, mem_univ, if_true] at h'
    simp only [sideLen, K.next_three] at hn
    exact ⟨by omega, by omega, by linarith⟩
  · simp only [hn, false_and, if_false, sum_const_zero, sub_zero] at h'
    exact absurd h' hc

omit [Fintype Δ] in
/-- The links of the vertices of a connected closed set with a crossed side are independent. -/
theorem linearIndependent_linkCycle {R : Finset A.Piece}
    (hconn : ∀ p ∈ R, ∀ q ∈ R, Relation.EqvGen A.Adj p q)
    (x₀ : A.Interval) (hx₀ : A.node x₀ ∈ R) (hn : 0 < A.sideLen x₀.1) :
    LinearIndependent ℚ fun (v : {v // v ∈ A.verticesIn R}) (x : {x // A.node x ∈ R}) =>
      A.linkCycle v.1 x.1 := by
  rw [Fintype.linearIndependent_iff]
  intro a ha v₀
  by_contra hv₀
  let b : V → ℚ := fun v => if hv : v ∈ A.verticesIn R then a ⟨v, hv⟩ else 0
  have hb : ∀ v, b v ≠ 0 → v ∈ A.verticesIn R := fun v hv => by
    by_contra h; exact hv (dif_neg h)
  have hsum : ∀ x, A.node x ∈ R → ∑ v, b v * A.linkCycle v x = 0 := fun x hx => by
    rw [← sum_subset (subset_univ (A.verticesIn R)) fun v _ hv => by simp [b, hv],
      ← sum_coe_sort]
    have := congrFun ha ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    exact sum_congr rfl fun v _ => by simp [b]
  -- the triangles with a weighted vertex
  let Z : Δ → Prop := fun t => ∀ c, K.tri c = t → A.len c = 0 ∧ b (K.vert c) ≠ 0
  have hZ : ∀ c, b (K.vert c) ≠ 0 → Z (K.tri c) := fun c hc c' hc' => by
    obtain ⟨l0, l1, e1⟩ := A.eq_of_sum_linkCycle_eq_zero hb hsum hc
    obtain ⟨-, l2, e2⟩ := A.eq_of_sum_linkCycle_eq_zero hb hsum (e1 ▸ hc)
    rcases K.eq_of_tri_eq c c' hc'.symm with rfl | rfl | rfl
    · exact ⟨l0, hc⟩
    · exact ⟨l1, e1 ▸ hc⟩
    · exact ⟨l2, (e2.trans e1) ▸ hc⟩
  let Q : A.Piece → Prop := Sum.elim (fun _ => False) Z
  have hQ : ∀ p q, A.Adj p q → Q p → Q q := by
    rintro p q ⟨x, rfl, rfl⟩ hx
    cases hp : A.node x with
    | inl c => simp [Q, hp] at hx
    | inr t =>
      simp only [Q, hp, Sum.elim_inr] at hx
      have ht : K.tri x.1 = t := by
        have hp' : A.pieceAt x.1 x.2 = Sum.inr t := hp
        rw [pieceAt] at hp'
        split_ifs at hp' with h
        · rw [gap, dif_pos h] at hp'
          cases hp'
        · unfold gap at hp'
          split_ifs at hp'
          rw [← K.tri_next, ← K.tri_next]
          exact Sum.inr.inj hp'
      have hP := (hx (K.next x.1) ((K.tri_next _).trans ht))
      have hQ' := (hx (K.next (K.next x.1)) (((K.tri_next _).trans (K.tri_next _)).trans ht))
      have hn0 : A.sideLen x.1 = 0 := by simp [sideLen, hP.1, hQ'.1]
      have hZ' : Z (K.tri (K.glue x.1)) := by
        rw [← K.tri_next, ← K.tri_next]
        exact hZ _ ((K.vert_glue x.1).symm ▸ hP.2)
      have h0 : A.sideLen (K.glue x.1) = 0 := (A.sideLen_glue _).trans hn0
      show Q (A.pieceAt (K.glue x.1) _)
      rw [A.pieceAt_of_ge (by simp only [sideLen] at h0; omega),
        A.gap_of_le (by simp only [sideLen] at h0; omega), K.tri_next, K.tri_next]
      exact hZ'
  have hQ' : ∀ p q, Relation.EqvGen A.Adj p q → (Q p ↔ Q q) := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨x, rfl, rfl⟩ := h
      exact ⟨hQ _ _ ⟨x, rfl, rfl⟩, hQ _ _ ⟨A.mate x, rfl, by rw [A.mate_mate x]⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨c, hc⟩ := K.vert_surjective v₀.1
  have hbc : b (K.vert c) ≠ 0 := by simpa [hc, b, v₀.2] using hv₀
  have hz := hZ c hbc c rfl
  have h1 : Q (A.gap c 0) := by
    rw [A.gap_of_le hz.1.le]
    exact hZ c hbc
  have h2 := (hQ' _ _ (hconn _ ((mem_filter.1 v₀.2).2 c hc) _ hx₀)).1 h1
  cases hp : A.node x₀ with
  | inl d => simp [Q, hp] at h2
  | inr t =>
    simp only [Q, hp, Sum.elim_inr] at h2
    have ht : K.tri x₀.1 = t := by
      have hp' : A.pieceAt x₀.1 x₀.2 = Sum.inr t := hp
      rw [pieceAt] at hp'
      split_ifs at hp' with h
      · rw [gap, dif_pos h] at hp'; cases hp'
      · unfold gap at hp'
        split_ifs at hp'
        rw [← K.tri_next, ← K.tri_next]
        exact Sum.inr.inj hp'
    have hP := (h2 (K.next x₀.1) ((K.tri_next _).trans ht)).1
    have hP' := (h2 (K.next (K.next x₀.1)) (((K.tri_next _).trans (K.tri_next _)).trans ht)).1
    simp only [sideLen, hP, hP'] at hn
    omega

/-- A connected region with a crossed side has at most half as many vertices as centres when
some fitting values run beside it with a class outside that of the vertices. -/
theorem two_mul_card_verticesIn_le {E : Type*} [AddCommGroup E] [Module ℚ E]
    (φ : (A.Interval → ℚ) →ₗ[ℚ] E) (W : Submodule ℚ E) (hW : ∀ v, φ (A.linkCycle v) ∈ W)
    {R : Finset A.Piece} (hR : A.IsClosed R)
    (hconn : ∀ p ∈ R, ∀ q ∈ R, Relation.EqvGen A.Adj p q)
    (x₀ : A.Interval) (hx₀ : A.node x₀ ∈ R) (hn : 0 < A.sideLen x₀.1)
    {e : D → ℕ → ℤ} (he : A.IsFitting e)
    (hpos : ∀ s k, k < A.sideLen s → 0 < A.sideValue e s k → A.pieceAt s k ∈ R)
    (hneg : ∀ s k, k < A.sideLen s → A.sideValue e s k < 0 → A.pieceAt s (k + 1) ∈ R)
    (hclass : φ (A.besideCycle e) ∉ W) :
    2 * (A.verticesIn R).card ≤ (A.centresIn R).card := by
  have hsupp : ∀ x, A.node x ∉ R → A.besideCycle e x = 0 := fun x hx => by
    obtain ⟨s, k, hk⟩ := x
    have h1 : max (A.sideValue e s k) 0 = 0 := max_eq_right <| by
      by_contra hpos'
      by_cases hks : k < A.sideLen s
      · exact hx (hpos s k hks (not_le.1 hpos'))
      · simp [sideValue, show ¬k < A.len (K.next s) by simp only [sideLen] at hks; omega,
          hks] at hpos'
    have h2 : (if k = 0 then 0 else max (-A.sideValue e s (k - 1)) 0) = 0 := by
      split_ifs with hk0
      · rfl
      refine max_eq_right ?_
      by_contra hneg'
      have := hneg s (k - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)] at this
      exact hx this
    simp only [besideCycle, h1, h2, Int.cast_zero, sub_zero]
  let H := {x // A.node x ∈ R}
  let node' : H → {p // p ∈ R} := fun x => ⟨A.node x.1, x.2⟩
  let mate' : H → H := fun x => ⟨A.mate x.1, (hR.mem_iff ⟨x.1, rfl, rfl⟩).1 x.2⟩
  have hsum : ∀ (g : A.Interval → ℚ), RegionGraph.nodeSum A.node g = 0 →
      RegionGraph.nodeSum node' (fun x : H => g x.1) = 0 := fun g hg => funext fun p => by
    refine Eq.trans ?_ (congrFun hg p.1)
    refine sum_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
      (fun x hx => ?_) fun x _ => rfl
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact congrArg Subtype.val hx
    · simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨⟨x, hx ▸ p.2⟩, by simpa [node'] using Subtype.ext hx, rfl⟩
  have hconn' : ∀ p q : {p // p ∈ R},
      Relation.EqvGen (fun a b => ∃ x, node' x = a ∧ node' (mate' x) = b) p q := by
    have key : ∀ p q, Relation.EqvGen A.Adj p q → (p ∈ R ↔ q ∈ R) ∧ ∀ (hp : p ∈ R) (hq : q ∈ R),
        Relation.EqvGen (fun a b => ∃ x, node' x = a ∧ node' (mate' x) = b) ⟨p, hp⟩ ⟨q, hq⟩ := by
      intro p q h
      induction h with
      | rel p q h =>
        refine ⟨hR.mem_iff h, fun hp hq => ?_⟩
        obtain ⟨x, rfl, rfl⟩ := h
        exact .rel _ _ ⟨⟨x, hp⟩, rfl, rfl⟩
      | refl p => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
      | symm p q _ ih => exact ⟨ih.1.symm, fun hp hq => .symm _ _ (ih.2 hq hp)⟩
      | trans p q r _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun hp hr => .trans _ _ _ (ih.2 hp (ih.1.1 hp)) (ih'.2 _ hr)⟩
    exact fun p q => (key _ _ (hconn _ p.2 _ q.2)).2 p.2 q.2
  have hcount := RegionGraph.two_mul_card_add_le node' mate'
    (fun x => Subtype.ext (A.mate_mate x.1)) (fun x h => A.mate_ne x.1 (congrArg Subtype.val h))
    hconn' (fun (v : {v // v ∈ A.verticesIn R}) (x : H) => A.linkCycle v.1 x.1)
    (fun x => A.besideCycle e x.1) (fun v x => A.linkCycle_mate v.1 x.1)
    (fun v => hsum _ (A.nodeSum_linkCycle v.1)) (A.linearIndependent_linkCycle hconn x₀ hx₀ hn)
    (fun x => A.besideCycle_mate he x.1) (hsum _ (A.nodeSum_besideCycle e)) ?_
  swap
  · intro hspan
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hspan
    refine hclass ?_
    have : A.besideCycle e = ∑ v, a v • A.linkCycle v.1 := funext fun x => by
      rw [Finset.sum_apply]
      by_cases hx : A.node x ∈ R
      · have := congrFun ha ⟨x, hx⟩
        simp only [Finset.sum_apply, Pi.smul_apply] at this ⊢
        exact this.symm
      · rw [hsupp x hx, eq_comm]
        refine sum_eq_zero fun v _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero]
        exact Or.inr (by_contra fun h => hx (A.node_mem_of_linkCycle_ne_zero v.2 h))
    rw [this, map_sum]
    exact sum_mem fun v _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hW _)
  -- half-edges and nodes
  have hH : Fintype.card H =
      2 * (univ.filter fun c : Σ c : D, Fin (A.len c) => Sum.inl c ∈ R).card +
        3 * (A.centresIn R).card := by
    rw [Fintype.card_subtype, card_filter, ← A.intervalEquiv.sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [node_intervalEquiv, Sum.elim_inl, Sum.elim_inr, ← card_filter]
    have : (univ.filter fun s : D => Sum.inr (K.tri s) ∈ R).card = 3 * (A.centresIn R).card := by
      rw [card_eq_sum_card_fiberwise (f := K.tri) (t := A.centresIn R)
        (fun s hs => by simpa [centresIn] using hs), mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨s, rfl⟩ := K.tri_surjective t
      rw [filter_filter]
      have := sum_tri (fun _ => (1 : ℕ)) s (K := K)
      rw [← card_eq_sum_ones] at this
      refine Eq.trans (congrArg card (filter_congr fun a _ => ?_)) this
      simp only [centresIn, mem_filter, mem_univ, true_and] at ht
      exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
    omega
  have hP : Fintype.card {p // p ∈ R} =
      (univ.filter fun c : Σ c : D, Fin (A.len c) => Sum.inl c ∈ R).card +
        (A.centresIn R).card := by
    rw [Fintype.card_coe, ← Finset.card_toLeft_add_card_toRight (u := R)]
    congr 2 <;> ext y <;> simp [centresIn]
  simp only [Fintype.card_coe] at hcount hP
  omega

/-- A fitting class outside that of the vertices beside the region of every piece at a crossed
side gives, on a flat surface, equality for every closed set of pieces. -/
theorem two_mul_card_verticesIn_eq {E : Type*} [AddCommGroup E] [Module ℚ E]
    (φ : (A.Interval → ℚ) →ₗ[ℚ] E) (W : Submodule ℚ E) (hW : ∀ v, φ (A.linkCycle v) ∈ W)
    (hflat : K.IsFlat)
    (hwitness : ∀ x : A.Interval, 0 < A.sideLen x.1 → ∃ e, A.IsFitting e ∧
      (∀ s k, k < A.sideLen s → 0 < A.sideValue e s k →
        Relation.EqvGen A.Adj (A.node x) (A.pieceAt s k)) ∧
      (∀ s k, k < A.sideLen s → A.sideValue e s k < 0 →
        Relation.EqvGen A.Adj (A.node x) (A.pieceAt s (k + 1))) ∧
      φ (A.besideCycle e) ∉ W)
    {S : Finset A.Piece} (hS : A.IsClosed S) :
    2 * (A.verticesIn S).card = (A.centresIn S).card := by
  classical
  let reg : A.Piece → Quot A.Adj := Quot.mk _
  have : Fintype (Quot A.Adj) := Fintype.ofFinite _
  let fib : Quot A.Adj → Finset A.Piece := fun q => univ.filter fun p => reg p = q
  have hclosed : ∀ q, A.IsClosed (fib q) := fun q p p' h hp => by
    simp only [fib, mem_filter, mem_univ, true_and] at hp ⊢
    exact (Quot.sound h).symm.trans hp
  have hfconn : ∀ q, ∀ p ∈ fib q, ∀ p' ∈ fib q, Relation.EqvGen A.Adj p p' :=
      fun q p hp p' hp' => by
    simp only [fib, mem_filter, mem_univ, true_and] at hp hp'
    exact Quot.eqvGen_exact (hp.trans hp'.symm)
  let rv : V → Quot A.Adj := fun v => reg (A.gap (Function.surjInv K.vert_surjective v) 0)
  have hrv : ∀ c, rv (K.vert c) = reg (A.gap c 0) := fun c => by
    have hv := Function.surjInv_eq K.vert_surjective (K.vert c)
    have : A.gap c 0 ∈ fib (rv (K.vert c)) :=
      ((hclosed _).gap_zero_mem_iff hv).1 (by simp [fib, rv])
    simp only [fib, mem_filter, mem_univ, true_and] at this
    exact this.symm
  have hV : ∀ q, A.verticesIn (fib q) = univ.filter fun v => rv v = q := fun q => by
    ext v
    obtain ⟨c, rfl⟩ := K.vert_surjective v
    simp only [verticesIn, fib, mem_filter, mem_univ, true_and]
    refine ⟨fun h => (hrv c).trans (h c rfl), fun h d hd => ?_⟩
    rw [← hrv d, hd, h]
  have hT : ∀ q, A.centresIn (fib q) = univ.filter fun t => reg (Sum.inr t) = q := fun q => by
    ext t; simp [centresIn, fib]
  have hle : ∀ q, 2 * (A.verticesIn (fib q)).card ≤ (A.centresIn (fib q)).card := by
    intro q
    by_cases hx : ∃ x : A.Interval, A.node x ∈ fib q ∧ 0 < A.sideLen x.1
    · obtain ⟨x, hxq, hn⟩ := hx
      obtain ⟨e, he, hpos, hneg, hclass⟩ := hwitness x hn
      have hmem : ∀ p, Relation.EqvGen A.Adj (A.node x) p → p ∈ fib q := fun p hp => by
        simp only [fib, mem_filter, mem_univ, true_and] at hxq ⊢
        exact (Quot.eqvGen_sound hp).symm.trans hxq
      exact A.two_mul_card_verticesIn_le φ W hW (hclosed q) (hfconn q) x hxq hn he
        (fun s k hk h => hmem _ (hpos s k hk h)) (fun s k hk h => hmem _ (hneg s k hk h)) hclass
    -- without crossed sides the region is a closed union of empty triangles
    push Not at hx
    have hnode : ∀ s k, A.pieceAt s k ∈ fib q → k ≤ A.sideLen s → A.sideLen s = 0 :=
      fun s k hmem hk => Nat.le_zero.1 (hx ⟨s, ⟨k, by omega⟩⟩ hmem)
    have hempty : ∀ c, Sum.inr (K.tri c) ∈ fib q → A.len c = 0 := fun c hc => by
      have := hnode (K.next (K.next c)) (A.len c) (by
        rw [A.pieceAt_of_le (by rw [K.next_three]), K.next_three, A.gap_of_le le_rfl]
        exact hc) (by simp [sideLen, K.next_three])
      simp only [sideLen, K.next_three] at this
      omega
    have hgap : ∀ c, A.gap c 0 ∈ fib q → Sum.inr (K.tri c) ∈ fib q := fun c hc => by
      have := hnode (K.next (K.next c)) 0 (by
        rwa [A.pieceAt_of_le (Nat.zero_le _), K.next_three]) (Nat.zero_le _)
      simp only [sideLen, K.next_three] at this
      rwa [A.gap_of_le (by omega : A.len c ≤ 0)] at hc
    have hglue : ∀ s, K.tri s ∈ A.centresIn (fib q) → K.tri (K.glue s) ∈ A.centresIn (fib q) := by
      intro s hs
      simp only [centresIn, mem_filter, mem_univ, true_and] at hs ⊢
      have h1 : A.sideLen s = 0 := by
        have a := hempty (K.next s) (by rwa [K.tri_next])
        have b := hempty (K.next (K.next s)) (by rwa [K.tri_next, K.tri_next])
        simp [sideLen, a, b]
      have h2 := A.sideLen_glue s
      simp only [sideLen] at h1 h2
      refine ((hclosed q).mem_iff ⟨⟨s, 0⟩, ?_, ?_⟩).1 hs
      · show A.pieceAt s 0 = _
        rw [A.pieceAt_of_le (Nat.zero_le _), A.gap_of_le (by omega), K.tri_next]
      · show A.pieceAt (K.glue s) _ = _
        rw [A.pieceAt_of_ge (by omega), A.gap_of_le (by omega), K.tri_next, K.tri_next]
    refine le_of_eq ?_
    rw [← hflat (A.centresIn (fib q)) hglue]
    refine congrArg (2 * ·) (congrArg card ?_)
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and, verticesIn, centresIn]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := K.vert_surjective v
      exact ⟨c, hgap c (h c rfl), rfl⟩
    · rintro ⟨c, hc, rfl⟩ d hd
      refine ((hclosed q).gap_zero_mem_iff hd.symm).1 ?_
      rwa [A.gap_of_le (hempty c hc).le]
  have hall := hflat univ fun s _ => mem_univ _
  simp only [mem_univ, filter_true, image_univ_of_surjective K.vert_surjective] at hall
  rw [card_eq_sum_card_fiberwise (f := rv) (t := univ) (fun _ _ => mem_univ _), mul_sum,
    card_eq_sum_card_fiberwise (f := fun t => reg (Sum.inr t)) (t := univ)
      (fun _ _ => mem_univ _)] at hall
  simp only [← hV, ← hT] at hall
  have heach := (sum_eq_sum_iff_of_le fun q _ => hle q).1 hall
  have hSreg : ∀ p, p ∈ S ↔ reg p ∈ S.image reg := fun p => by
    refine ⟨fun hp => mem_image_of_mem _ hp, fun h => ?_⟩
    obtain ⟨p', hp', he⟩ := mem_image.1 h
    have key : ∀ a b, Relation.EqvGen A.Adj a b → (a ∈ S ↔ b ∈ S) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact hS.mem_iff hab
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ (Quot.eqvGen_exact he)).1 hp'
  have hVS : A.verticesIn S = univ.filter fun v => rv v ∈ S.image reg := by
    ext v
    obtain ⟨c, rfl⟩ := K.vert_surjective v
    simp only [verticesIn, mem_filter, mem_univ, true_and]
    refine ⟨fun h => by rw [hrv, ← hSreg]; exact h c rfl, fun h d hd => ?_⟩
    rw [hSreg, ← hrv d, hd]
    exact h
  have hTS : A.centresIn S = univ.filter fun t => reg (Sum.inr t) ∈ S.image reg := by
    ext t
    simp only [centresIn, mem_filter, mem_univ, true_and]
    exact hSreg _
  rw [hVS, hTS, card_eq_sum_card_fiberwise (s := univ.filter fun v => rv v ∈ S.image reg)
      (f := rv) (t := S.image reg) (fun v hv => (mem_filter.1 hv).2), mul_sum,
    card_eq_sum_card_fiberwise (s := univ.filter fun t => reg (Sum.inr t) ∈ S.image reg)
      (f := fun t => reg (Sum.inr t)) (t := S.image reg) (fun t ht => (mem_filter.1 ht).2)]
  refine sum_congr rfl fun q hq => ?_
  have hq' := heach q (mem_univ _)
  rw [hV, hT] at hq'
  simp only [filter_filter]
  refine Eq.trans ?_ (hq'.trans ?_)
  · refine congrArg (2 * ·) (congrArg card (filter_congr fun v _ => ?_))
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  · refine congrArg card (filter_congr fun t _ => ?_)
    exact ⟨fun h => ⟨h ▸ hq, h⟩, fun h => h.2⟩

end ArcCounts

end DartSurface

end TuraevViro

end
