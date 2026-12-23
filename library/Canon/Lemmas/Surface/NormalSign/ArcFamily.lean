/-
The sign function of a finite family of disjoint crosscuts of the triangle.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.NormalSign.CrosscutSign

/-!
# The sign of a family of disjoint crosscuts of the triangle

Finitely many pairwise disjoint arcs of the triangle, each joining two different sides, cut the
triangle into regions which can be coloured with two colours: the product of the sign functions
of the arcs (`Surface.exists_sign_of_crosscut`) is continuous off the arcs, has the values `1`
and `-1`, and takes both values near every point of every arc.  Near a vertex, on a side of
the triangle, it is `-1` to the power of the number of arcs which go round this vertex, and the
number of ends of the arcs on a side is the sum of the numbers of arcs which go round its two
ends.

## Main definitions

* `Surface.commonVertex a b`: the vertex common to two different sides `a`, `b` of the triangle.

## Main results

* `Surface.exists_sign_of_crosscuts`: the sign function of a finite family of disjoint
  crosscuts.
* `Surface.ncard_setOf_sideAt_mem_iUnion`: the number of ends of the arcs on a side.
-/

open scoped Topology
open Set

namespace Surface

/-- The vertex of the triangle round which an arc from the side `a` to the side `b` goes: the
common vertex of the two sides, the side `k` running from the vertex `k` to the vertex
`k + 1`. -/
def commonVertex (a b : Fin 3) : Fin 3 :=
  if b = a + 1 then b else a

/-- The common vertex of the sides `a` and `b` is not opposite to the side `a`. -/
theorem commonVertex_ne_left {a b : Fin 3} (hab : a ≠ b) : commonVertex a b ≠ a + 2 := by
  unfold commonVertex
  revert hab
  fin_cases a <;> fin_cases b <;> decide

/-- The common vertex of the sides `a` and `b` is not opposite to the side `b`. -/
theorem commonVertex_ne_right {a b : Fin 3} (hab : a ≠ b) : commonVertex a b ≠ b + 2 := by
  unfold commonVertex
  revert hab
  fin_cases a <;> fin_cases b <;> decide

/-- An arc goes round the vertex `k` or the vertex `k + 1` exactly when one of its ends lies on
the side `k`. -/
theorem commonVertex_eq_or_iff {a b : Fin 3} (hab : a ≠ b) (k : Fin 3) :
    commonVertex a b = k ∨ commonVertex a b = k + 1 ↔ a = k ∨ b = k := by
  unfold commonVertex
  revert hab
  fin_cases a <;> fin_cases b <;> fin_cases k <;> decide

/-- A function with the values `1` and `-1` which is continuous at a point within a set is
constant near this point on the set. -/
theorem eventually_eq_of_continuousWithinAt_of_eq_or {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} {A : Set X} {z : X} (hz : z ∈ A) (hs : ContinuousWithinAt s A z)
    (h1 : ∀ x ∈ A, s x = 1 ∨ s x = -1) : ∃ W ∈ 𝓝 z, ∀ x ∈ W ∩ A, s x = s z := by
  have hball : Metric.ball (s z) 1 ∈ 𝓝 (s z) := Metric.ball_mem_nhds _ one_pos
  obtain ⟨W, hW, hWA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hs hball)
  refine ⟨W, hW, fun x hx => ?_⟩
  have hx1 : dist (s x) (s z) < 1 := hWA hx
  rw [Real.dist_eq] at hx1
  rcases h1 x hx.2 with h | h <;> rcases h1 z hz with h' | h' <;> rw [h, h'] at hx1 ⊢ <;>
    norm_num at hx1

/-- A product of numbers which are `1` or `-1` is `1` or `-1`. -/
theorem prod_eq_one_or_neg_one {ι : Type*} (t : Finset ι) {g : ι → ℝ}
    (h : ∀ p ∈ t, g p = 1 ∨ g p = -1) : ∏ p ∈ t, g p = 1 ∨ ∏ p ∈ t, g p = -1 := by
  refine Finset.prod_induction g (fun r => r = 1 ∨ r = -1) ?_ (Or.inl rfl) h
  rintro r r' (rfl | rfl) (rfl | rfl) <;> norm_num

section Family

variable {ι : Type*} [Fintype ι] {Y : ι → ℝ → Fin 3 → ℝ} {a b : ι → Fin 3}

/-- A point of a side of the triangle which lies on an arc running through the open triangle
between its ends is an end of the arc: its starting point if the arc starts on that side, its
end point if the arc ends on that side. -/
theorem eq_zero_or_eq_one_of_sideAt_eq {y : ℝ → Fin 3 → ℝ} {a b : Fin 3}
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ idealTriangle)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y u i) (h0 : y 0 (a + 2) = 0)
    (h1 : y 1 (b + 2) = 0) {k : Fin 3} {τ w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (h : y w = sideAt k τ) : (w = 0 ∧ a = k) ∨ (w = 1 ∧ b = k) := by
  have hk : y w (k + 2) = 0 := by rw [h, sideAt_add_two]
  rcases eq_or_lt_of_le hw.1 with h0' | h0'
  · subst h0'
    exact Or.inl ⟨rfl, side_unique (hmem 0 hw) h0 hk⟩
  · rcases eq_or_lt_of_le hw.2 with h1' | h1'
    · subst h1'
      exact Or.inr ⟨rfl, side_unique (hmem 1 hw) h1 hk⟩
    · exact absurd hk (hpos w ⟨h0', h1'⟩ _).ne'

/-- A point of a side of the triangle, other than its ends, has only one vanishing barycentric
coordinate. -/
theorem eq_add_two_of_sideAt_eq_zero {k j : Fin 3} {u : ℝ} (h0 : 0 < u) (h1 : u < 1)
    (h : sideAt k u j = 0) : j = k + 2 := by
  by_contra hj
  unfold sideAt at h
  rw [if_neg hj] at h
  split_ifs at h <;> linarith

/-- The sign of a crosscut near the first end of a side: on the side `k`, near the vertex `k`,
the sign function of an arc is `-1` if the arc goes round the vertex `k` and `1` otherwise. -/
theorem exists_forall_sign_sideAt_of_lt {y : ℝ → Fin 3 → ℝ} {a b : Fin 3} (hab : a ≠ b)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ idealTriangle)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y u i) (h0 : y 0 (a + 2) = 0)
    (h1 : y 1 (b + 2) = 0) {s : (Fin 3 → ℝ) → ℝ}
    (hpm : ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, s x = 1 ∨ s x = -1)
    (hbd : ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, (∃ i, x i = 0) →
      (s x = -1 ↔ (x (a + 2) = 0 ∧ y 0 (commonVertex a b) < x (commonVertex a b)) ∨
        (x (b + 2) = 0 ∧ y 1 (commonVertex a b) < x (commonVertex a b)))) (k : Fin 3) :
    ∃ δ > 0, ∀ u ∈ Ioo 0 δ, sideAt k u ∉ y '' Icc 0 1 ∧
      s (sideAt k u) = if commonVertex a b = k then -1 else 1 := by
  have hm0 := hmem 0 (left_mem_Icc.2 zero_le_one)
  have hm1 := hmem 1 (right_mem_Icc.2 zero_le_one)
  have hp0 := idealTriangle_pos_of_side hm0 h0
  have hp1 := idealTriangle_pos_of_side hm1 h1
  have hs0 := idealTriangle_sum hm0 a
  have hs1 := idealTriangle_sum hm1 b
  set v := commonVertex a b with hv
  have hva : v ≠ a + 2 := commonVertex_ne_left hab
  have hvb : v ≠ b + 2 := commonVertex_ne_right hab
  have hvk : ∀ j : Fin 3, j ≠ k + 2 → j = k ∨ j = k + 1 := by
    intro j
    fin_cases j <;> fin_cases k <;> decide
  refine ⟨min 1 (min (if a = k then y 0 (k + 1) else 1) (if b = k then y 1 (k + 1) else 1)),
    lt_min one_pos (lt_min ?_ ?_), fun u hu => ?_⟩
  · split_ifs with h
    · subst h; exact hp0.2
    · exact one_pos
  · split_ifs with h
    · subst h; exact hp1.2
    · exact one_pos
  have hu1 : u < 1 := hu.2.trans_le (min_le_left _ _)
  have hua : a = k → u < y 0 (k + 1) := fun h => by
    have := hu.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rwa [if_pos h] at this
  have hub : b = k → u < y 1 (k + 1) := fun h => by
    have := hu.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rwa [if_pos h] at this
  have hxm : sideAt k u ∈ idealTriangle := sideAt_mem k hu.1 hu1
  have hxn : sideAt k u ∉ y '' Icc 0 1 := by
    rintro ⟨w, hw, hwe⟩
    rcases eq_zero_or_eq_one_of_sideAt_eq hmem hpos h0 h1 hw hwe with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · have := congrFun hwe (k + 1)
      rw [sideAt_add_one] at this
      exact absurd this (hua hk).ne'
    · have := congrFun hwe (k + 1)
      rw [sideAt_add_one] at this
      exact absurd this (hub hk).ne'
  refine ⟨hxn, ?_⟩
  have hiff := hbd (sideAt k u) ⟨hxm.1, hxn⟩ ⟨k + 2, sideAt_add_two k u⟩
  have key : ((sideAt k u (a + 2) = 0 ∧ y 0 v < sideAt k u v) ∨
      (sideAt k u (b + 2) = 0 ∧ y 1 v < sideAt k u v)) ↔ v = k := by
    constructor
    · rintro (⟨hz, hlt⟩ | ⟨hz, hlt⟩)
      · have hak : a = k := add_right_cancel (eq_add_two_of_sideAt_eq_zero hu.1 hu1 hz)
        rcases hvk v (hak ▸ hva) with h | h
        · exact h
        · rw [h, sideAt_add_one] at hlt
          exact absurd (hua hak) (not_lt.2 hlt.le)
      · have hbk : b = k := add_right_cancel (eq_add_two_of_sideAt_eq_zero hu.1 hu1 hz)
        rcases hvk v (hbk ▸ hvb) with h | h
        · exact h
        · rw [h, sideAt_add_one] at hlt
          exact absurd (hub hbk) (not_lt.2 hlt.le)
    · intro h
      rcases (commonVertex_eq_or_iff hab k).1 (Or.inl h) with hak | hbk
      · refine Or.inl ⟨by rw [hak, sideAt_add_two], ?_⟩
        rw [h, sideAt_self]
        have := hua hak
        subst hak
        rw [h0] at hs0
        linarith
      · refine Or.inr ⟨by rw [hbk, sideAt_add_two], ?_⟩
        rw [h, sideAt_self]
        have := hub hbk
        subst hbk
        rw [h1] at hs1
        linarith
  by_cases hvk' : v = k
  · rw [if_pos hvk']
    exact hiff.2 (key.2 hvk')
  · rw [if_neg hvk']
    rcases hpm (sideAt k u) ⟨hxm.1, hxn⟩ with h | h
    · exact h
    · exact absurd (key.1 (hiff.1 h)) hvk'

/-- The sign of a crosscut near the second end of a side: on the side `k`, near the vertex
`k + 1`, the sign function of an arc is `-1` if the arc goes round the vertex `k + 1` and `1`
otherwise. -/
theorem exists_forall_sign_sideAt_of_gt {y : ℝ → Fin 3 → ℝ} {a b : Fin 3} (hab : a ≠ b)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ idealTriangle)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y u i) (h0 : y 0 (a + 2) = 0)
    (h1 : y 1 (b + 2) = 0) {s : (Fin 3 → ℝ) → ℝ}
    (hpm : ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, s x = 1 ∨ s x = -1)
    (hbd : ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, (∃ i, x i = 0) →
      (s x = -1 ↔ (x (a + 2) = 0 ∧ y 0 (commonVertex a b) < x (commonVertex a b)) ∨
        (x (b + 2) = 0 ∧ y 1 (commonVertex a b) < x (commonVertex a b)))) (k : Fin 3) :
    ∃ δ > 0, ∀ u ∈ Ioo (1 - δ) 1, sideAt k u ∉ y '' Icc 0 1 ∧
      s (sideAt k u) = if commonVertex a b = k + 1 then -1 else 1 := by
  have hm0 := hmem 0 (left_mem_Icc.2 zero_le_one)
  have hm1 := hmem 1 (right_mem_Icc.2 zero_le_one)
  have hp0 := idealTriangle_pos_of_side hm0 h0
  have hp1 := idealTriangle_pos_of_side hm1 h1
  have hs0 := idealTriangle_sum hm0 a
  have hs1 := idealTriangle_sum hm1 b
  set v := commonVertex a b with hv
  have hva : v ≠ a + 2 := commonVertex_ne_left hab
  have hvb : v ≠ b + 2 := commonVertex_ne_right hab
  have hvk : ∀ j : Fin 3, j ≠ k + 2 → j = k ∨ j = k + 1 := by
    intro j
    fin_cases j <;> fin_cases k <;> decide
  obtain ⟨δ, hδ0, hδ1, hδa, hδb⟩ : ∃ δ > 0, δ ≤ 1 ∧ (a = k → δ ≤ 1 - y 0 (k + 1)) ∧
      (b = k → δ ≤ 1 - y 1 (k + 1)) := by
    refine ⟨min 1 (min (if a = k then 1 - y 0 (k + 1) else 1)
      (if b = k then 1 - y 1 (k + 1) else 1)), lt_min one_pos (lt_min ?_ ?_), min_le_left _ _,
      fun h => ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (if_pos h),
      fun h => ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (if_pos h)⟩
    · split_ifs with h
      · subst h; rw [h0] at hs0; linarith [hp0.1]
      · exact one_pos
    · split_ifs with h
      · subst h; rw [h1] at hs1; linarith [hp1.1]
      · exact one_pos
  refine ⟨δ, hδ0, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith [hu.1]
  have hua : a = k → y 0 (k + 1) < u := fun h => by linarith [hu.1, hδa h]
  have hub : b = k → y 1 (k + 1) < u := fun h => by linarith [hu.1, hδb h]
  have hxm : sideAt k u ∈ idealTriangle := sideAt_mem k hu0 hu.2
  have hxn : sideAt k u ∉ y '' Icc 0 1 := by
    rintro ⟨w, hw, hwe⟩
    rcases eq_zero_or_eq_one_of_sideAt_eq hmem hpos h0 h1 hw hwe with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · have := congrFun hwe (k + 1)
      rw [sideAt_add_one] at this
      exact absurd this (hua hk).ne
    · have := congrFun hwe (k + 1)
      rw [sideAt_add_one] at this
      exact absurd this (hub hk).ne
  refine ⟨hxn, ?_⟩
  have hiff := hbd (sideAt k u) ⟨hxm.1, hxn⟩ ⟨k + 2, sideAt_add_two k u⟩
  have key : ((sideAt k u (a + 2) = 0 ∧ y 0 v < sideAt k u v) ∨
      (sideAt k u (b + 2) = 0 ∧ y 1 v < sideAt k u v)) ↔ v = k + 1 := by
    constructor
    · rintro (⟨hz, hlt⟩ | ⟨hz, hlt⟩)
      · have hak : a = k := add_right_cancel (eq_add_two_of_sideAt_eq_zero hu0 hu.2 hz)
        rcases hvk v (hak ▸ hva) with h | h
        · rw [h, sideAt_self] at hlt
          have := hua hak
          subst hak
          rw [h0] at hs0
          linarith
        · exact h
      · have hbk : b = k := add_right_cancel (eq_add_two_of_sideAt_eq_zero hu0 hu.2 hz)
        rcases hvk v (hbk ▸ hvb) with h | h
        · rw [h, sideAt_self] at hlt
          have := hub hbk
          subst hbk
          rw [h1] at hs1
          linarith
        · exact h
    · intro h
      rcases (commonVertex_eq_or_iff hab k).1 (Or.inr h) with hak | hbk
      · refine Or.inl ⟨by rw [hak, sideAt_add_two], ?_⟩
        rw [h, sideAt_add_one]
        exact hua hak
      · refine Or.inr ⟨by rw [hbk, sideAt_add_two], ?_⟩
        rw [h, sideAt_add_one]
        exact hub hbk
  by_cases hvk' : v = k + 1
  · rw [if_pos hvk']
    exact hiff.2 (key.2 hvk')
  · rw [if_neg hvk']
    rcases hpm (sideAt k u) ⟨hxm.1, hxn⟩ with h | h
    · exact h
    · exact absurd (key.1 (hiff.1 h)) hvk'

/-- The sign of a crosscut along a side on which it has an end: on the side `k`, at a parameter
other than that of the end of the arc, the sign function of the arc is `-1` exactly on the part
of the side between the end and the vertex round which the arc goes. -/
theorem sign_sideAt_eq_neg_one_iff {y : ℝ → Fin 3 → ℝ} {a b : Fin 3} (hab : a ≠ b)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ idealTriangle)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y u i) (h0 : y 0 (a + 2) = 0)
    (h1 : y 1 (b + 2) = 0) {s : (Fin 3 → ℝ) → ℝ}
    (hbd : ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, (∃ i, x i = 0) →
      (s x = -1 ↔ (x (a + 2) = 0 ∧ y 0 (commonVertex a b) < x (commonVertex a b)) ∨
        (x (b + 2) = 0 ∧ y 1 (commonVertex a b) < x (commonVertex a b)))) {k : Fin 3} {τ₀ : ℝ}
    (hτ₀ : sideAt k τ₀ ∈ y '' Icc 0 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hne : u ≠ τ₀) :
    sideAt k u ∉ y '' Icc 0 1 ∧
      (s (sideAt k u) = -1 ↔ (u < τ₀ ↔ commonVertex a b = k)) := by
  have hm0 := hmem 0 (left_mem_Icc.2 zero_le_one)
  have hm1 := hmem 1 (right_mem_Icc.2 zero_le_one)
  have hs0 := idealTriangle_sum hm0 a
  have hs1 := idealTriangle_sum hm1 b
  set v := commonVertex a b with hv
  have hva : v ≠ a + 2 := commonVertex_ne_left hab
  have hvb : v ≠ b + 2 := commonVertex_ne_right hab
  have hvk : ∀ j : Fin 3, j ≠ k + 2 → j = k ∨ j = k + 1 := by
    intro j
    fin_cases j <;> fin_cases k <;> decide
  have hk1 : k + 1 ≠ k := by fin_cases k <;> decide
  have hxm : sideAt k u ∈ idealTriangle := sideAt_mem k hu.1 hu.2
  obtain ⟨w₀, hw₀, hwe₀⟩ := hτ₀
  -- the end of the arc on the side `k`
  have hend : (a = k ∧ b ≠ k ∧ y 0 (k + 1) = τ₀) ∨ (b = k ∧ a ≠ k ∧ y 1 (k + 1) = τ₀) := by
    rcases eq_zero_or_eq_one_of_sideAt_eq hmem hpos h0 h1 hw₀ hwe₀ with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · exact Or.inl ⟨hk, fun h => hab (hk.trans h.symm), by rw [hwe₀, sideAt_add_one]⟩
    · exact Or.inr ⟨hk, fun h => hab (h.trans hk.symm), by rw [hwe₀, sideAt_add_one]⟩
  have hxn : sideAt k u ∉ y '' Icc 0 1 := by
    rintro ⟨w, hw, hwe⟩
    have h2 := congrFun hwe (k + 1)
    rw [sideAt_add_one] at h2
    rcases eq_zero_or_eq_one_of_sideAt_eq hmem hpos h0 h1 hw hwe with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · rcases hend with ⟨-, -, h3⟩ | ⟨-, h3, -⟩
      · exact hne (h2.symm.trans h3)
      · exact h3 hk
    · rcases hend with ⟨-, h3, -⟩ | ⟨-, -, h3⟩
      · exact h3 hk
      · exact hne (h2.symm.trans h3)
  refine ⟨hxn, ?_⟩
  rw [hbd (sideAt k u) ⟨hxm.1, hxn⟩ ⟨k + 2, sideAt_add_two k u⟩]
  rcases hend with ⟨hak, hbk, hτ⟩ | ⟨hbk, hak, hτ⟩
  · have hD2 : ¬ (sideAt k u (b + 2) = 0 ∧ y 1 v < sideAt k u v) := fun h =>
      hbk (add_right_cancel (eq_add_two_of_sideAt_eq_zero hu.1 hu.2 h.1))
    have hD1 : sideAt k u (a + 2) = 0 := by rw [hak, sideAt_add_two]
    rw [or_iff_left hD2, and_iff_right hD1]
    subst hak
    rw [h0] at hs0
    rcases hvk v hva with h | h
    · rw [h, sideAt_self]
      constructor
      · intro hlt
        exact ⟨fun _ => rfl, fun _ => by linarith⟩
      · intro hiff
        have := hiff.2 rfl
        linarith
    · rw [h, sideAt_add_one]
      constructor
      · intro hlt
        exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' hk1⟩
      · intro hiff
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact absurd (hiff.1 (by linarith)) hk1
        · linarith
  · have hD1 : ¬ (sideAt k u (a + 2) = 0 ∧ y 0 v < sideAt k u v) := fun h =>
      hak (add_right_cancel (eq_add_two_of_sideAt_eq_zero hu.1 hu.2 h.1))
    have hD2 : sideAt k u (b + 2) = 0 := by rw [hbk, sideAt_add_two]
    rw [or_iff_right hD1, and_iff_right hD2]
    subst hbk
    rw [h1] at hs1
    rcases hvk v hvb with h | h
    · rw [h, sideAt_self]
      constructor
      · intro hlt
        exact ⟨fun _ => rfl, fun _ => by linarith⟩
      · intro hiff
        have := hiff.2 rfl
        linarith
    · rw [h, sideAt_add_one]
      constructor
      · intro hlt
        exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' hk1⟩
      · intro hiff
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact absurd (hiff.1 (by linarith)) hk1
        · linarith

/-- **The sign function of a family of disjoint crosscuts.**  Let `Y p`, for `p` in a finite
set, be pairwise disjoint arcs of the triangle, the arc `Y p` running from the side `a p` to
another side `b p` through the open triangle.  There is a function `s` which is continuous on
the triangle off the arcs, with the values `1` and `-1` there, which takes both values in
every neighbourhood of every point of every arc, and which on the side `k` is `-1` to the power
of the number of arcs round the vertex `k` near this vertex, and `-1` to the power of the number
of arcs round the vertex `k + 1` near that vertex. -/
theorem exists_sign_of_crosscuts (hab : ∀ p, a p ≠ b p)
    (hc : ∀ p, ContinuousOn (Y p) (Icc 0 1)) (hinj : ∀ p, InjOn (Y p) (Icc 0 1))
    (hmem : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, Y p u ∈ idealTriangle)
    (hpos : ∀ p, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < Y p u i) (h0 : ∀ p, Y p 0 (a p + 2) = 0)
    (h1 : ∀ p, Y p 1 (b p + 2) = 0)
    (hdisj : ∀ p q, p ≠ q → Disjoint (Y p '' Icc 0 1) (Y q '' Icc 0 1)) :
    ∃ s : (Fin 3 → ℝ) → ℝ,
      ContinuousOn s (idealTriangle \ ⋃ p, Y p '' Icc 0 1) ∧
      (∀ x ∈ idealTriangle \ ⋃ p, Y p '' Icc 0 1, s x = 1 ∨ s x = -1) ∧
      (∀ z ∈ ⋃ p, Y p '' Icc 0 1, ∀ W ∈ 𝓝 z,
        (∃ x ∈ W ∩ (idealTriangle \ ⋃ p, Y p '' Icc 0 1), s x = 1) ∧
          ∃ x ∈ W ∩ (idealTriangle \ ⋃ p, Y p '' Icc 0 1), s x = -1) ∧
      (∀ k, ∃ δ > 0, ∀ u ∈ Ioo 0 δ, s (sideAt k u) =
        (-1) ^ (Finset.univ.filter fun p => commonVertex (a p) (b p) = k).card) ∧
      (∀ k, ∃ δ > 0, ∀ u ∈ Ioo (1 - δ) 1, s (sideAt k u) =
        (-1) ^ (Finset.univ.filter fun p => commonVertex (a p) (b p) = k + 1).card) ∧
      ∀ k τ, sideAt k τ ∈ ⋃ p, Y p '' Icc 0 1 → ∀ W ∈ 𝓝 τ,
        (∃ u ∈ W ∩ Ioo 0 1, sideAt k u ∉ ⋃ p, Y p '' Icc 0 1 ∧ s (sideAt k u) = 1) ∧
          ∃ u ∈ W ∩ Ioo 0 1, sideAt k u ∉ ⋃ p, Y p '' Icc 0 1 ∧ s (sideAt k u) = -1 := by
  classical
  choose s hs_cont hs_pm hs_flip hs_bd using fun p =>
    exists_sign_of_crosscut (hab p) (commonVertex_ne_left (hab p)) (commonVertex_ne_right (hab p))
      (hc p) (hinj p) (hmem p) (hpos p) (h0 p) (h1 p)
  have hsub : ∀ p, idealTriangle \ ⋃ q, Y q '' Icc 0 1 ⊆
      stdSimplex ℝ (Fin 3) \ Y p '' Icc 0 1 :=
    fun p x hx => ⟨hx.1.1, fun h => hx.2 (mem_iUnion.2 ⟨p, h⟩)⟩
  have hmin : ∀ δ : ι → ℝ, (∀ p, 0 < δ p) → ∃ δ₀ > 0, ∀ p, δ₀ ≤ δ p := by
    intro δ hδ
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
    · obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ p, hδ p, fun q => hp q (Finset.mem_univ q)⟩
  refine ⟨fun x => ∏ p, s p x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_finsetProd _ fun p _ => (hs_cont p).mono (hsub p)
  · exact fun x hx => prod_eq_one_or_neg_one _ fun p _ => hs_pm p x (hsub p hx)
  · intro z hz W hW
    obtain ⟨p₀, hzp⟩ := mem_iUnion.1 hz
    have hzt : z ∈ idealTriangle := by
      obtain ⟨u, hu, rfl⟩ := hzp
      exact hmem p₀ u hu
    have hzq : ∀ q, q ≠ p₀ → z ∈ stdSimplex ℝ (Fin 3) \ Y q '' Icc 0 1 := fun q hq =>
      ⟨hzt.1, fun h => Set.disjoint_left.1 (hdisj q p₀ hq) h hzp⟩
    -- the other factors are constant near `z`
    have hother : ∀ q, q ≠ p₀ → ∃ V ∈ 𝓝 z,
        ∀ x ∈ V ∩ (stdSimplex ℝ (Fin 3) \ Y q '' Icc 0 1), s q x = s q z := fun q hq =>
      eventually_eq_of_continuousWithinAt_of_eq_or (hzq q hq) (hs_cont q z (hzq q hq))
        (hs_pm q)
    choose! V hV hVs using hother
    have hclosed : ∀ q, IsClosed (Y q '' Icc 0 1) := fun q =>
      (isCompact_Icc.image_of_continuousOn (hc q)).isClosed
    have hW' : W ∩ ⋂ q ∈ Finset.univ.erase p₀, (V q ∩ (Y q '' Icc 0 1)ᶜ) ∈ 𝓝 z := by
      refine Filter.inter_mem hW ((Filter.biInter_finset_mem _).2 fun q hq => ?_)
      have hq' : q ≠ p₀ := Finset.ne_of_mem_erase hq
      exact Filter.inter_mem (hV q hq') ((hclosed q).isOpen_compl.mem_nhds (hzq q hq').2)
    have hc1 := prod_eq_one_or_neg_one (Finset.univ.erase p₀) (g := fun q => s q z)
      fun q hq => hs_pm q z (hzq q (Finset.ne_of_mem_erase hq))
    have hval : ∀ x ∈ (W ∩ ⋂ q ∈ Finset.univ.erase p₀, (V q ∩ (Y q '' Icc 0 1)ᶜ)) ∩
        (idealTriangle \ Y p₀ '' Icc 0 1),
        x ∈ W ∩ (idealTriangle \ ⋃ p, Y p '' Icc 0 1) ∧
          ∏ p, s p x = s p₀ x * ∏ q ∈ Finset.univ.erase p₀, s q z := by
      intro x hx
      have hxq : ∀ q, q ≠ p₀ → x ∈ V q ∩ (Y q '' Icc 0 1)ᶜ := fun q hq =>
        mem_iInter₂.1 hx.1.2 q (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩)
      refine ⟨⟨hx.1.1, hx.2.1, fun hmemU => ?_⟩, ?_⟩
      · obtain ⟨q, hq⟩ := mem_iUnion.1 hmemU
        by_cases hqp : q = p₀
        · exact hx.2.2 (hqp ▸ hq)
        · exact (hxq q hqp).2 hq
      · rw [← Finset.mul_prod_erase Finset.univ (fun q => s q x) (Finset.mem_univ p₀)]
        congr 1
        refine Finset.prod_congr rfl fun q hq => ?_
        have hq' : q ≠ p₀ := Finset.ne_of_mem_erase hq
        exact hVs q hq' x ⟨(hxq q hq').1, hx.2.1.1, (hxq q hq').2⟩
    obtain ⟨⟨x₁, hx₁, hx₁s⟩, ⟨x₂, hx₂, hx₂s⟩⟩ := hs_flip p₀ z hzp _ hW'
    obtain ⟨hx₁m, hx₁v⟩ := hval x₁ hx₁
    obtain ⟨hx₂m, hx₂v⟩ := hval x₂ hx₂
    rcases hc1 with hc1 | hc1
    · exact ⟨⟨x₁, hx₁m, hx₁v.trans (by rw [hx₁s, hc1, mul_one])⟩,
        ⟨x₂, hx₂m, hx₂v.trans (by rw [hx₂s, hc1, mul_one])⟩⟩
    · exact ⟨⟨x₂, hx₂m, hx₂v.trans (by rw [hx₂s, hc1]; norm_num)⟩,
        ⟨x₁, hx₁m, hx₁v.trans (by rw [hx₁s, hc1, one_mul])⟩⟩
  · intro k
    choose δ hδ0 hδs using fun p => exists_forall_sign_sideAt_of_lt (hab p) (hmem p) (hpos p)
      (h0 p) (h1 p) (hs_pm p) (hs_bd p) k
    obtain ⟨δ₀, hδ₀, hle⟩ := hmin δ hδ0
    refine ⟨δ₀, hδ₀, fun u hu => ?_⟩
    change ∏ p, s p (sideAt k u) = _
    rw [Finset.prod_congr rfl fun p _ => (hδs p u ⟨hu.1, hu.2.trans_le (hle p)⟩).2,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · intro k
    choose δ hδ0 hδs using fun p => exists_forall_sign_sideAt_of_gt (hab p) (hmem p) (hpos p)
      (h0 p) (h1 p) (hs_pm p) (hs_bd p) k
    obtain ⟨δ₀, hδ₀, hle⟩ := hmin δ hδ0
    refine ⟨δ₀, hδ₀, fun u hu => ?_⟩
    change ∏ p, s p (sideAt k u) = _
    rw [Finset.prod_congr rfl fun p _ =>
        (hδs p u ⟨by linarith [hu.1, hle p], hu.2⟩).2,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · intro k τ hτ W hW
    obtain ⟨p₀, hzp⟩ := mem_iUnion.1 hτ
    have hzt : sideAt k τ ∈ idealTriangle := by
      obtain ⟨u, hu, hue⟩ := hzp
      exact hue ▸ hmem p₀ u hu
    have hτ01 : τ ∈ Ioo (0 : ℝ) 1 := by
      have h2 := idealTriangle_pos_of_side hzt (sideAt_add_two k τ)
      rw [sideAt_self, sideAt_add_one] at h2
      exact ⟨h2.2, by linarith [h2.1]⟩
    have hzq : ∀ q, q ≠ p₀ → sideAt k τ ∈ stdSimplex ℝ (Fin 3) \ Y q '' Icc 0 1 := fun q hq =>
      ⟨hzt.1, fun h => Set.disjoint_left.1 (hdisj q p₀ hq) h hzp⟩
    have hother : ∀ q, q ≠ p₀ → ∃ V ∈ 𝓝 (sideAt k τ),
        ∀ x ∈ V ∩ (stdSimplex ℝ (Fin 3) \ Y q '' Icc 0 1), s q x = s q (sideAt k τ) :=
      fun q hq => eventually_eq_of_continuousWithinAt_of_eq_or (hzq q hq)
        (hs_cont q _ (hzq q hq)) (hs_pm q)
    choose! V hV hVs using hother
    have hclosed : ∀ q, IsClosed (Y q '' Icc 0 1) := fun q =>
      (isCompact_Icc.image_of_continuousOn (hc q)).isClosed
    have hcont : Continuous (sideAt k) := continuous_pi fun i => by
      unfold sideAt
      split_ifs <;> fun_prop
    have hW' : (W ∩ Ioo 0 1) ∩ ⋂ q ∈ Finset.univ.erase p₀,
        sideAt k ⁻¹' (V q ∩ (Y q '' Icc 0 1)ᶜ) ∈ 𝓝 τ := by
      refine Filter.inter_mem (Filter.inter_mem hW (Ioo_mem_nhds hτ01.1 hτ01.2))
        ((Filter.biInter_finset_mem _).2 fun q hq => ?_)
      have hq' : q ≠ p₀ := Finset.ne_of_mem_erase hq
      exact hcont.continuousAt (Filter.inter_mem (hV q hq')
        ((hclosed q).isOpen_compl.mem_nhds (hzq q hq').2))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW'
    have hc1 := prod_eq_one_or_neg_one (Finset.univ.erase p₀)
      (g := fun q => s q (sideAt k τ))
      fun q hq => hs_pm q _ (hzq q (Finset.ne_of_mem_erase hq))
    -- the value of the product at a parameter near `τ`
    have hval : ∀ u, dist u τ < δ → u ≠ τ → u ∈ W ∩ Ioo 0 1 ∧
        sideAt k u ∉ ⋃ p, Y p '' Icc 0 1 ∧
        ∏ p, s p (sideAt k u) = s p₀ (sideAt k u) *
          ∏ q ∈ Finset.univ.erase p₀, s q (sideAt k τ) ∧
        (s p₀ (sideAt k u) = 1 ∨ s p₀ (sideAt k u) = -1) ∧
        (s p₀ (sideAt k u) = -1 ↔ (u < τ ↔ commonVertex (a p₀) (b p₀) = k)) := by
      intro u hu hne
      have hu' := hball (Metric.mem_ball.2 hu)
      have hxq : ∀ q, q ≠ p₀ → sideAt k u ∈ V q ∩ (Y q '' Icc 0 1)ᶜ := fun q hq =>
        mem_iInter₂.1 hu'.2 q (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩)
      have h3 := sign_sideAt_eq_neg_one_iff (hab p₀) (hmem p₀) (hpos p₀) (h0 p₀) (h1 p₀)
        (hs_bd p₀) hzp hu'.1.2 hne
      have hum : sideAt k u ∈ idealTriangle := sideAt_mem k hu'.1.2.1 hu'.1.2.2
      refine ⟨hu'.1, fun hmemU => ?_, ?_, hs_pm p₀ _ ⟨hum.1, h3.1⟩, h3.2⟩
      · obtain ⟨q, hq⟩ := mem_iUnion.1 hmemU
        by_cases hqp : q = p₀
        · exact h3.1 (hqp ▸ hq)
        · exact (hxq q hqp).2 hq
      · rw [← Finset.mul_prod_erase Finset.univ (fun q => s q (sideAt k u))
          (Finset.mem_univ p₀)]
        congr 1
        refine Finset.prod_congr rfl fun q hq => ?_
        have hq' : q ≠ p₀ := Finset.ne_of_mem_erase hq
        exact hVs q hq' _ ⟨(hxq q hq').1, hum.1, (hxq q hq').2⟩
    obtain ⟨hu₁, hn₁, hv₁, hpm₁, hiff₁⟩ := hval (τ - δ / 2)
      (by rw [Real.dist_eq, show τ - δ / 2 - τ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]; linarith) (by linarith)
    obtain ⟨hu₂, hn₂, hv₂, hpm₂, hiff₂⟩ := hval (τ + δ / 2)
      (by rw [Real.dist_eq, show τ + δ / 2 - τ = δ / 2 by ring,
        abs_of_pos (by linarith)]; linarith) (by linarith)
    have hlt₁ : τ - δ / 2 < τ := by linarith
    have hlt₂ : ¬ τ + δ / 2 < τ := by linarith
    -- exactly one of the two values of the factor of the arc is `-1`
    have hkey : (s p₀ (sideAt k (τ - δ / 2)) = -1 ∧ s p₀ (sideAt k (τ + δ / 2)) = 1) ∨
        (s p₀ (sideAt k (τ - δ / 2)) = 1 ∧ s p₀ (sideAt k (τ + δ / 2)) = -1) := by
      by_cases hvk : commonVertex (a p₀) (b p₀) = k
      · refine Or.inl ⟨hiff₁.2 ⟨fun _ => hvk, fun _ => hlt₁⟩, ?_⟩
        rcases hpm₂ with h | h
        · exact h
        · exact absurd ((hiff₂.1 h).2 hvk) hlt₂
      · refine Or.inr ⟨?_, hiff₂.2 ⟨fun h => absurd h hlt₂, fun h => absurd h hvk⟩⟩
        rcases hpm₁ with h | h
        · exact h
        · exact absurd ((hiff₁.1 h).1 hlt₁) hvk
    rcases hkey with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hc1 with hc1 | hc1
    · exact ⟨⟨_, hu₂, hn₂, hv₂.trans (by rw [e₂, hc1, mul_one])⟩,
        ⟨_, hu₁, hn₁, hv₁.trans (by rw [e₁, hc1, mul_one])⟩⟩
    · exact ⟨⟨_, hu₁, hn₁, hv₁.trans (by rw [e₁, hc1]; norm_num)⟩,
        ⟨_, hu₂, hn₂, hv₂.trans (by rw [e₂, hc1, one_mul])⟩⟩
    · exact ⟨⟨_, hu₁, hn₁, hv₁.trans (by rw [e₁, hc1, mul_one])⟩,
        ⟨_, hu₂, hn₂, hv₂.trans (by rw [e₂, hc1, mul_one])⟩⟩
    · exact ⟨⟨_, hu₂, hn₂, hv₂.trans (by rw [e₂, hc1]; norm_num)⟩,
        ⟨_, hu₁, hn₁, hv₁.trans (by rw [e₁, hc1, one_mul])⟩⟩

/-- **The ends of the arcs on a side.**  For pairwise disjoint arcs of the triangle, each
joining two different sides through the open triangle, the number of points of the arcs on the
side `k` is the number of arcs round the vertex `k` plus the number of arcs round the vertex
`k + 1`. -/
theorem ncard_setOf_sideAt_mem_iUnion (hab : ∀ p, a p ≠ b p)
    (hmem : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, Y p u ∈ idealTriangle)
    (hpos : ∀ p, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < Y p u i) (h0 : ∀ p, Y p 0 (a p + 2) = 0)
    (h1 : ∀ p, Y p 1 (b p + 2) = 0)
    (hdisj : ∀ p q, p ≠ q → Disjoint (Y p '' Icc 0 1) (Y q '' Icc 0 1)) (k : Fin 3) :
    {τ : ℝ | sideAt k τ ∈ ⋃ p, Y p '' Icc 0 1}.ncard =
      (Finset.univ.filter fun p => commonVertex (a p) (b p) = k).card +
        (Finset.univ.filter fun p => commonVertex (a p) (b p) = k + 1).card := by
  classical
  -- the end of an arc on the side `k`
  set e : ι → ℝ := fun p => if a p = k then Y p 0 (k + 1) else Y p 1 (k + 1) with he
  have hend : ∀ p, a p = k ∨ b p = k → sideAt k (e p) ∈ Y p '' Icc 0 1 := by
    intro p hp
    by_cases hak : a p = k
    · have hm := hmem p 0 (left_mem_Icc.2 zero_le_one)
      have hz : Y p 0 (k + 2) = 0 := hak ▸ h0 p
      simp only [he, if_pos hak]
      rw [← eq_sideAt hm hz]
      exact mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
    · have hbk : b p = k := hp.resolve_left hak
      have hm := hmem p 1 (right_mem_Icc.2 zero_le_one)
      have hz : Y p 1 (k + 2) = 0 := hbk ▸ h1 p
      simp only [he, if_neg hak]
      rw [← eq_sideAt hm hz]
      exact mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
  have hset : {τ : ℝ | sideAt k τ ∈ ⋃ p, Y p '' Icc 0 1} =
      e '' ((Finset.univ.filter fun p => a p = k ∨ b p = k : Finset ι) : Set ι) := by
    ext τ
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Finset.coe_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨p, w, hw, hwe⟩
      rcases eq_zero_or_eq_one_of_sideAt_eq (hmem p) (hpos p) (h0 p) (h1 p) hw hwe with
        ⟨rfl, hk⟩ | ⟨rfl, hk⟩
      · refine ⟨p, Or.inl hk, ?_⟩
        simp only [he, if_pos hk]
        rw [hwe, sideAt_add_one]
      · have hak : a p ≠ k := fun h => hab p (h.trans hk.symm)
        refine ⟨p, Or.inr hk, ?_⟩
        simp only [he, if_neg hak]
        rw [hwe, sideAt_add_one]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hend p hp⟩
  have hinj : InjOn e ((Finset.univ.filter fun p => a p = k ∨ b p = k : Finset ι) : Set ι) := by
    intro p hp q hq hpq
    by_contra hne
    have hp' := hend p (by simpa using hp)
    have hq' := hend q (by simpa using hq)
    rw [hpq] at hp'
    exact Set.disjoint_left.1 (hdisj p q hne) hp' hq'
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset,
    ← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (commonVertex_eq_or_iff (hab p) k).symm
  · refine Finset.disjoint_filter.2 fun p _ h1' h2' => ?_
    rw [h1'] at h2'
    revert h2'
    fin_cases k <;> decide

end Family

end Surface
