/-
Circles, squares and the boundary of the standard boxes of planar algebras.
-/
import Canon.Lemmas.Planar.RoundNetwork

/-!
# Circles and squares in the standard boxes

The standard `k`-box `PlanarAlgebra.standardBox k` is the closed rectangle with corners `(0, 0)`
and `(k + 1, 1)`; its boundary is made of its four edges
(`PlanarAlgebra.mem_frontier_standardBox'`).  The file computes how some circles and two squares
meet the standard boxes of sizes `0` and `1` and their boundaries: these are the curves and
boxes of the networks made of one circle (`PlanarAlgebra.roundNetwork`) or of one box
(`PlanarAlgebra.quarterBoxNetwork`, `PlanarAlgebra.diamondNetwork`).  The complement of the
open standard `0`-box is connected
(`PlanarAlgebra.isPreconnected_compl_interior_standardBox_zero`).
-/

open Set Metric Complex

namespace PlanarAlgebra

/-! ### The standard box and its boundary -/

/-- Membership in the standard `k`-box, with the length `k + 1` of the box evaluated. -/
theorem mem_standardBox' {k : ℕ} {a : ℝ} (ha : (k : ℝ) + 1 = a) {z : ℂ} :
    z ∈ standardBox k ↔ z.re ∈ Icc 0 a ∧ z.im ∈ Icc (0 : ℝ) 1 := by
  subst ha
  rfl

/-- The standard box is closed. -/
theorem isClosed_standardBox (k : ℕ) : IsClosed (standardBox k) :=
  (isClosed_Icc (a := (0 : ℝ)) (b := (k : ℝ) + 1)).reProdIm (isClosed_Icc (a := (0 : ℝ)) (b := 1))

/-- The boundary of the standard `k`-box is made of its four edges: a point of the box lies on
the boundary exactly when it lies on one of the lines `x = 0`, `x = k + 1`, `y = 0` and
`y = 1`. -/
theorem mem_frontier_standardBox' {k : ℕ} {a : ℝ} (ha : (k : ℝ) + 1 = a) {z : ℂ} :
    z ∈ frontier (standardBox k) ↔
      (z.re ∈ Icc 0 a ∧ z.im ∈ Icc (0 : ℝ) 1) ∧ (z.re = 0 ∨ z.re = a ∨ z.im = 0 ∨ z.im = 1) := by
  subst ha
  have hbox : standardBox k = Icc (0 : ℝ) (k + 1) ×ℂ Icc (0 : ℝ) 1 := rfl
  rw [frontier, (isClosed_standardBox k).closure_eq, hbox, interior_reProdIm, interior_Icc,
    interior_Icc, mem_sdiff, mem_reProdIm, mem_reProdIm]
  simp only [mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩
    refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, ?_⟩
    by_contra hne
    push Not at hne
    exact h ⟨⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2.1⟩,
      lt_of_le_of_ne h3 (Ne.symm hne.2.2.1), lt_of_le_of_ne h4 hne.2.2.2⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun hi => ?_⟩
    rcases h with h | h | h | h <;> linarith [hi.1.1, hi.1.2, hi.2.1, hi.2.2]

/-- The boundary of the standard box lies in the box. -/
theorem frontier_standardBox_subset (k : ℕ) : frontier (standardBox k) ⊆ standardBox k :=
  (isClosed_standardBox k).frontier_subset

/-- The standard `k`-box has no marked points exactly when `k = 0`. -/
theorem range_standardBoxMark_eq_empty_iff (k : ℕ) : range (standardBoxMark k) = ∅ ↔ k = 0 := by
  rw [range_eq_empty_iff]
  exact ⟨fun h => by_contra fun hk => h.false ⟨0, by omega⟩, fun h => h ▸ Fin.isEmpty'⟩

/-! ### Circles and the standard `1`-box -/

/-- The circle with centre `(61/40, 1/2)` and radius `29/40` meets the boundary of the standard
`1`-box exactly at its two marked points. -/
theorem frontier_standardBox_inter_sphere_strand :
    frontier (standardBox 1) ∩ sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) = {⟨1, 1⟩, ⟨1, 0⟩} := by
  ext z
  rw [mem_inter_iff, mem_frontier_standardBox' (k := 1) (a := 2) (by norm_num),
    mem_sphere_iff_sq (by norm_num), mem_insert_iff, mem_singleton_iff, Complex.ext_iff,
    Complex.ext_iff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩, hs⟩
    rcases h with h | h | h | h
    · rw [h] at hs
      nlinarith [sq_nonneg (z.im - 1 / 2)]
    · rw [h] at hs
      nlinarith [mul_nonneg h3 (sub_nonneg.2 h4)]
    · rw [h] at hs
      have h5 : (z.re - 1) * (z.re - 82 / 40) = 0 := by nlinarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact Or.inr ⟨by linarith, h⟩
      · linarith
    · rw [h] at hs
      have h5 : (z.re - 1) * (z.re - 82 / 40) = 0 := by nlinarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact Or.inl ⟨by linarith, h⟩
      · linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> norm_num

/-- The part in the standard `1`-box of the circle with centre `(61/40, 1/2)` and radius
`29/40` is its arc to the left of the line `x = 1`. -/
theorem sphere_strand_inter_standardBox :
    sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) ∩ standardBox 1 =
      {z | z ∈ sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) ∧ z.re ≤ 1} := by
  ext z
  rw [mem_inter_iff, mem_standardBox' (k := 1) (a := 2) (by norm_num), mem_ofPred_eq,
    mem_sphere_iff_sq (by norm_num)]
  simp only [mem_Icc]
  refine and_congr_right fun hs => ⟨fun h => ?_, fun h => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    by_contra hlt
    push Not at hlt
    nlinarith [mul_nonneg h3 (sub_nonneg.2 h4),
      mul_pos (sub_pos.2 hlt) (sub_pos.2 (show z.re < 82 / 40 by linarith))]
  · nlinarith [sq_nonneg (z.im - 1 / 2), sq_nonneg (z.re - 61 / 40)]
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ 82 / 40 - z.re by linarith),
      sq_nonneg z.im, sq_nonneg (z.im - 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ 82 / 40 - z.re by linarith),
      sq_nonneg z.im, sq_nonneg (z.im - 1)]

/-- The corner `(2, 1)` of the standard `1`-box lies inside the circle with centre
`(61/40, 1/2)` and radius `29/40`. -/
theorem corner_mem_closedBall_strand :
    (⟨2, 1⟩ : ℂ) ∈ closedBall (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) := by
  rw [mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-- The point `(9/4, 1/2)` lies on the circle with centre `(61/40, 1/2)` and radius `29/40`
and outside the standard `1`-box. -/
theorem mem_sphere_strand_diff_standardBox :
    (⟨9 / 4, 1 / 2⟩ : ℂ) ∈ sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) \ standardBox 1 := by
  rw [mem_sdiff, mem_sphere_iff_sq (by norm_num),
    mem_standardBox' (k := 1) (a := 2) (by norm_num)]
  simp only [mem_Icc]
  norm_num

/-- The circle with centre `(1, 1/2)` and radius `1/2` meets the boundary of the standard
`1`-box exactly at its two marked points, where it touches the boundary from inside. -/
theorem frontier_standardBox_inter_sphere_tangent :
    frontier (standardBox 1) ∩ sphere (⟨1, 1 / 2⟩ : ℂ) (1 / 2) = {⟨1, 1⟩, ⟨1, 0⟩} := by
  ext z
  rw [mem_inter_iff, mem_frontier_standardBox' (k := 1) (a := 2) (by norm_num),
    mem_sphere_iff_sq (by norm_num), mem_insert_iff, mem_singleton_iff, Complex.ext_iff,
    Complex.ext_iff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨-, h⟩, hs⟩
    rcases h with h | h | h | h
    · rw [h] at hs
      nlinarith [sq_nonneg (z.im - 1 / 2)]
    · rw [h] at hs
      nlinarith [sq_nonneg (z.im - 1 / 2)]
    · rw [h] at hs
      have h5 : (z.re - 1) ^ 2 = 0 := by nlinarith
      exact Or.inr ⟨by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5], h⟩
    · rw [h] at hs
      have h5 : (z.re - 1) ^ 2 = 0 := by nlinarith
      exact Or.inl ⟨by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5], h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> norm_num

/-- The point `(7/4, 1)`, which is not a marked point, lies on the boundary of the standard
`1`-box and on the circle with centre `(11/8, 1/2)` and radius `5/8`. -/
theorem mem_frontier_standardBox_inter_sphere_third :
    (⟨7 / 4, 1⟩ : ℂ) ∈ frontier (standardBox 1) ∩ sphere (⟨11 / 8, 1 / 2⟩ : ℂ) (5 / 8) := by
  rw [mem_inter_iff, mem_frontier_standardBox' (k := 1) (a := 2) (by norm_num),
    mem_sphere_iff_sq (by norm_num)]
  simp only [mem_Icc]
  norm_num

/-- The marked points `(1, 1)` and `(1, 0)` of the standard `1`-box lie on its boundary and on
the circle with centre `(11/8, 1/2)` and radius `5/8`. -/
theorem marks_subset_frontier_standardBox_inter_sphere_third :
    ({⟨1, 1⟩, ⟨1, 0⟩} : Set ℂ) ⊆
      frontier (standardBox 1) ∩ sphere (⟨11 / 8, 1 / 2⟩ : ℂ) (5 / 8) := by
  rintro z (rfl | rfl) <;>
    rw [mem_inter_iff, mem_frontier_standardBox' (k := 1) (a := 2) (by norm_num),
      mem_sphere_iff_sq (by norm_num)] <;>
    simp only [mem_Icc] <;> norm_num

/-- The box of `diamondNetwork` meets the boundary of the standard `1`-box exactly at the two
marked points `(1, 1)` and `(1, 0)`. -/
theorem frontier_standardBox_inter_diamond :
    frontier (standardBox 1) ∩ boxUnion diamondNetwork.size diamondNetwork.chart =
      {⟨1, 1⟩, ⟨1, 0⟩} := by
  rw [boxUnion_diamondNetwork]
  ext z
  rw [mem_inter_iff, mem_frontier_standardBox' (k := 1) (a := 2) (by norm_num), mem_insert_iff,
    mem_singleton_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [mem_Icc, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, h⟩, ⟨h1, h2⟩, h3, h4⟩
    rcases h with h | h | h | h
    · linarith
    · linarith
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨by linarith, h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> norm_num

/-! ### A circle and a square in the standard `0`-box -/

/-- The circle with centre `(1/2, 1/2)` and radius `1/4` lies in the standard `0`-box. -/
theorem sphere_loop_subset_standardBox :
    sphere (⟨1 / 2, 1 / 2⟩ : ℂ) (1 / 4) ⊆ standardBox 0 := by
  intro z hz
  rw [mem_sphere_iff_sq (by norm_num)] at hz
  rw [mem_standardBox' (k := 0) (a := 1) (by norm_num)]
  simp only [mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg (z.im - 1 / 2), sq_nonneg (z.re - 1),
      sq_nonneg z.re, sq_nonneg (z.im - 1), sq_nonneg z.im]

/-- The circle with centre `(1/2, 1/2)` and radius `1/4` does not meet the boundary of the
standard `0`-box. -/
theorem frontier_standardBox_inter_sphere_loop :
    frontier (standardBox 0) ∩ sphere (⟨1 / 2, 1 / 2⟩ : ℂ) (1 / 4) = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  rw [mem_inter_iff, mem_frontier_standardBox' (k := 0) (a := 1) (by norm_num),
    mem_sphere_iff_sq (by norm_num)] at hz
  obtain ⟨⟨-, h⟩, hs⟩ := hz
  rcases h with h | h | h | h <;> rw [h] at hs <;>
    nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg (z.im - 1 / 2)]

/-- The origin lies outside the circle with centre `(1/2, 1/2)` and radius `1/4`. -/
theorem zero_notMem_closedBall_loop : (0 : ℂ) ∉ closedBall (⟨1 / 2, 1 / 2⟩ : ℂ) (1 / 4) := by
  rw [mem_closedBall_iff_sq (by norm_num)]
  norm_num

/-- The square with corners `(3/8, 3/8)` and `(5/8, 5/8)` lies in the standard `0`-box and does
not meet its boundary. -/
theorem quarterBox_subset_standardBox :
    Icc (3 / 8 : ℝ) (5 / 8) ×ℂ Icc (3 / 8 : ℝ) (5 / 8) ⊆ standardBox 0 ∧
      frontier (standardBox 0) ∩ (Icc (3 / 8 : ℝ) (5 / 8) ×ℂ Icc (3 / 8 : ℝ) (5 / 8)) = ∅ := by
  constructor
  · intro z hz
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hz
    rw [mem_standardBox' (k := 0) (a := 1) (by norm_num)]
    simp only [mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    rw [mem_inter_iff, mem_frontier_standardBox' (k := 0) (a := 1) (by norm_num), mem_reProdIm,
      mem_Icc, mem_Icc] at hz
    obtain ⟨⟨-, h⟩, ⟨h5, h6⟩, h7, h8⟩ := hz
    rcases h with h | h | h | h <;> linarith

/-- The origin lies outside the square with corners `(3/8, 3/8)` and `(5/8, 5/8)`. -/
theorem zero_notMem_quarterBox :
    (0 : ℂ) ∉ Icc (3 / 8 : ℝ) (5 / 8) ×ℂ Icc (3 / 8 : ℝ) (5 / 8) := by
  rw [mem_reProdIm, mem_Icc]
  norm_num

/-! ### The complement of the open standard `0`-box -/

/-- The interior of the standard `0`-box is the open unit square. -/
theorem mem_interior_standardBox_zero {z : ℂ} :
    z ∈ interior (standardBox 0) ↔ (0 < z.re ∧ z.re < 1) ∧ 0 < z.im ∧ z.im < 1 := by
  have h : standardBox 0 = Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 :=
    Set.ext fun w => mem_standardBox' (k := 0) (a := 1) (by norm_num)
  rw [h, interior_reProdIm, interior_Icc]
  rfl

/-- The complement of the interior of the standard `0`-box is connected: it is the union of
four half-planes, each of which meets the next. -/
theorem isPreconnected_compl_interior_standardBox_zero :
    IsPreconnected (interior (standardBox 0))ᶜ := by
  have hre : ∀ s : Set ℝ, Convex ℝ s → IsPreconnected {z : ℂ | z.re ∈ s} := fun s hs =>
    (hs.linear_preimage Complex.reLm).isPreconnected
  have him : ∀ s : Set ℝ, Convex ℝ s → IsPreconnected {z : ℂ | z.im ∈ s} := fun s hs =>
    (hs.linear_preimage Complex.imLm).isPreconnected
  have h12 : IsPreconnected ({z : ℂ | z.re ∈ Iic (0 : ℝ)} ∪ {z : ℂ | z.im ∈ Iic (0 : ℝ)}) :=
    IsPreconnected.union 0 (by simp) (by simp) (hre _ (convex_Iic 0)) (him _ (convex_Iic 0))
  have h123 : IsPreconnected (({z : ℂ | z.re ∈ Iic (0 : ℝ)} ∪ {z : ℂ | z.im ∈ Iic (0 : ℝ)}) ∪
      {z : ℂ | z.re ∈ Ici (1 : ℝ)}) :=
    IsPreconnected.union 1 (Or.inr (by simp)) (by simp) h12 (hre _ (convex_Ici 1))
  have h1234 : IsPreconnected ((({z : ℂ | z.re ∈ Iic (0 : ℝ)} ∪ {z : ℂ | z.im ∈ Iic (0 : ℝ)}) ∪
      {z : ℂ | z.re ∈ Ici (1 : ℝ)}) ∪ {z : ℂ | z.im ∈ Ici (1 : ℝ)}) :=
    IsPreconnected.union I (Or.inl (Or.inl (by simp))) (by simp) h123 (him _ (convex_Ici 1))
  convert h1234 using 1
  ext z
  simp only [mem_compl_iff, mem_interior_standardBox_zero, mem_union, mem_ofPred_eq, mem_Iic,
    mem_Ici]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact h ⟨⟨hne.1.1.1, hne.1.2⟩, hne.1.1.2, hne.2⟩
  · rintro (((h | h) | h) | h) ⟨⟨h1, h2⟩, h3, h4⟩ <;> linarith

/-- A point of norm larger than `2` lies outside the standard `0`-box. -/
theorem notMem_interior_standardBox_zero_of_norm {z : ℂ} (hz : 2 < ‖z‖) :
    z ∉ interior (standardBox 0) := by
  rw [mem_interior_standardBox_zero]
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos h1, abs_of_pos h3] at this
  linarith

end PlanarAlgebra
