/-
The diagonal and the antidiagonal of the torus and the resolution of their union.
-/
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.Lemmas.MarkedSurface.Naturality

/-!
# The diagonal and the antidiagonal of the torus

On the torus `Circle × Circle` the diagonal `{(a, a)}` and the antidiagonal `{(a, a⁻¹)}` cross
at the two points `(1, 1)` and `(-1, -1)`; in the angles `x`, `y` of the two factors their union
is the set `|y| = |x|`.  Resolving the union at `(-1, -1)` gives the loop that runs twice around
the first factor and the loop that runs twice around the second factor.

* `MarkedSurface.image_shearMulRight_torus_loop`, `MarkedSurface.isCurveDiagram_torusDiagonal`,
  `MarkedSurface.isCurveDiagram_torusAntidiagonal`: the two diagonals are the images of the loop
  `Circle × {1}` under the shear `(a, b) ↦ (a, a b)` and its inverse, and curve diagrams.
* `MarkedSurface.image_shearMulRight_torus_slope`,
  `MarkedSurface.image_shearMulRight_symm_torus_slope`: the shear and its inverse map the curve
  `b = a ^ n` onto the curves `b = a ^ (n + 1)` and `b = a ^ (n - 1)`.
* `MarkedSurface.torusDiagonals_eq`, `MarkedSurface.torusDiagonal_inter_antidiagonal`: their
  union and their intersection.
* `MarkedSurface.isResolution_torusCross`: the resolutions of the union at `(1, 1)`.
* `MarkedSurface.isResolution_torusDiagonals`: the resolutions of the union at `(-1, -1)`, by
  the half turn of both factors.
* `MarkedSurface.transverse_torusDiagonals`: the two diagonals meet transversally.
-/

open Set

namespace MarkedSurface

/-! ### The two diagonals -/

/-- The shear `(a, b) ↦ (a, a b)` of the torus maps the loop `Circle × {1}` onto the diagonal. -/
theorem image_shearMulRight_torus_loop :
    Homeomorph.shearMulRight Circle '' {q : Circle × Circle | q.2 = 1} =
      {q : Circle × Circle | q.2 = q.1} := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  change q.1⁻¹ * q.2 = 1 ↔ q.2 = q.1
  rw [inv_mul_eq_one, eq_comm]

/-- The inverse `(a, b) ↦ (a, a⁻¹ b)` of the shear of the torus maps the loop `Circle × {1}`
onto the antidiagonal. -/
theorem image_shearMulRight_symm_torus_loop :
    (Homeomorph.shearMulRight Circle).symm '' {q : Circle × Circle | q.2 = 1} =
      {q : Circle × Circle | q.2 = q.1⁻¹} := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  change q.1 * q.2 = 1 ↔ q.2 = q.1⁻¹
  exact mul_eq_one_iff_eq_inv'

/-- The shear `(a, b) ↦ (a, a b)` of the torus maps the curve `b = a ^ n` onto the curve
`b = a ^ (n + 1)`, for every integer `n`. -/
theorem image_shearMulRight_torus_slope (n : ℤ) :
    Homeomorph.shearMulRight Circle '' {q : Circle × Circle | q.2 = q.1 ^ n} =
      {q : Circle × Circle | q.2 = q.1 ^ (n + 1)} := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  change q.1⁻¹ * q.2 = q.1 ^ n ↔ q.2 = q.1 ^ (n + 1)
  rw [inv_mul_eq_iff_eq_mul, zpow_add_one, mul_comm]

/-- The inverse `(a, b) ↦ (a, a⁻¹ b)` of the shear of the torus maps the curve `b = a ^ n` onto
the curve `b = a ^ (n - 1)`, for every integer `n`. -/
theorem image_shearMulRight_symm_torus_slope (n : ℤ) :
    (Homeomorph.shearMulRight Circle).symm '' {q : Circle × Circle | q.2 = q.1 ^ n} =
      {q : Circle × Circle | q.2 = q.1 ^ (n - 1)} := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  change q.1 * q.2 = q.1 ^ n ↔ q.2 = q.1 ^ (n - 1)
  rw [zpow_sub_one, mul_comm, ← eq_mul_inv_iff_mul_eq]

/-- The shear `(a, b) ↦ (a, a b)` of the torus maps the loop `{1} × Circle` onto itself, and so
does its inverse. -/
theorem image_shearMulRight_torus_loop_swap :
    Homeomorph.shearMulRight Circle '' {q : Circle × Circle | q.1 = 1} =
        {q : Circle × Circle | q.1 = 1} ∧
      (Homeomorph.shearMulRight Circle).symm '' {q : Circle × Circle | q.1 = 1} =
        {q : Circle × Circle | q.1 = 1} := by
  constructor
  · rw [Homeomorph.image_eq_preimage_symm]
    rfl
  · rw [Homeomorph.image_symm]
    rfl

/-- The union of the diagonal and the antidiagonal of the torus is the set `|y| = |x|`, in the
angles `x` and `y` of the two factors. -/
theorem torusDiagonals_eq :
    ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹}) =
      {q : Circle × Circle | |(q.2 : ℂ).arg| = |(q.1 : ℂ).arg|} := by
  ext q
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · rw [h]
    · rw [h, Circle.coe_inv, Complex.abs_arg_inv]
  · intro h
    rcases abs_eq_abs.1 h with h' | h'
    · left
      rw [← Circle.exp_arg q.2, h', Circle.exp_arg]
    · right
      rw [← Circle.exp_arg q.2, h', Circle.exp_neg, Circle.exp_arg]

/-- The diagonal and the antidiagonal of the torus meet in the two points `(1, 1)` and
`(-1, -1)`. -/
theorem torusDiagonal_inter_antidiagonal :
    {q : Circle × Circle | q.2 = q.1} ∩ {q : Circle × Circle | q.2 = q.1⁻¹} =
      {(1, 1), (Circle.exp Real.pi, Circle.exp Real.pi)} := by
  have hpi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h : (q.1 : ℂ) * (q.1 : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.coe_one]
      exact congrArg _ (mul_eq_one_iff_eq_inv'.2 (h₁.symm.trans h₂))
    rcases mul_self_eq_one_iff.1 h with h | h
    · left
      have h1 : q.1 = 1 := Circle.ext h
      exact Prod.ext h1 (h₁.trans h1)
    · right
      have h1 : q.1 = Circle.exp Real.pi := Circle.ext (h.trans hpi.symm)
      exact Prod.ext h1 (h₁.trans h1)
  · have h : Circle.exp Real.pi = (Circle.exp Real.pi)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    rintro (rfl | rfl)
    · exact ⟨rfl, inv_one.symm⟩
    · exact ⟨rfl, h⟩

/-- The diagonal of the torus is a line in a planar chart at each of its points. -/
theorem planarAt_torusDiagonal {p : Circle × Circle} (hp : p.2 = p.1) :
    PlanarAt {q : Circle × Circle | q.2 = q.1} p {z : ℂ | z.im = 0} := by
  have h1 : (Homeomorph.shearMulRight Circle).symm p ∈ {q : Circle × Circle | q.2 = 1} := by
    change p.1⁻¹ * p.2 = 1
    rw [hp, inv_mul_cancel]
  have h := (planarAt_torus_loop h1).image (Homeomorph.shearMulRight Circle)
  rwa [image_shearMulRight_torus_loop, Homeomorph.apply_symm_apply] at h

/-- The antidiagonal of the torus is a line in a planar chart at each of its points. -/
theorem planarAt_torusAntidiagonal {p : Circle × Circle} (hp : p.2 = p.1⁻¹) :
    PlanarAt {q : Circle × Circle | q.2 = q.1⁻¹} p {z : ℂ | z.im = 0} := by
  have h1 : Homeomorph.shearMulRight Circle p ∈ {q : Circle × Circle | q.2 = 1} := by
    change p.1 * p.2 = 1
    rw [hp, mul_inv_cancel]
  have h := (planarAt_torus_loop h1).image (Homeomorph.shearMulRight Circle).symm
  rwa [image_shearMulRight_symm_torus_loop, Homeomorph.symm_apply_apply] at h

/-- The diagonal of the torus is a curve diagram. -/
theorem isCurveDiagram_torusDiagonal :
    IsCurveDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} := by
  have h := (isIrreducible_torus_loop.1).image (Homeomorph.shearMulRight Circle)
  rwa [image_shearMulRight_torus_loop, Set.image_empty] at h

/-- The antidiagonal of the torus is a curve diagram. -/
theorem isCurveDiagram_torusAntidiagonal :
    IsCurveDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1⁻¹} := by
  have h := (isIrreducible_torus_loop.1).image (Homeomorph.shearMulRight Circle).symm
  rwa [image_shearMulRight_symm_torus_loop, Set.image_empty] at h

/-! ### The resolution at `(1, 1)` -/

/-- One of `(x + y) / 2 / t` and `(y - x) / 2 / t` vanishes exactly if `|y| = |x|`. -/
theorem half_add_div_eq_zero_or_half_sub_div_eq_zero_iff (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    ((x + y) / 2 / t = 0 ∨ (y - x) / 2 / t = 0) ↔ |y| = |x| := by
  have h : ∀ u : ℝ, u / t = 0 ↔ u = 0 := fun u => by rw [div_eq_zero_iff, or_iff_left ht.ne']
  rw [h, h, half_add_eq_zero_or_half_sub_eq_zero_iff]

/-- In the coordinates `(x + y) / 2 / t` and `(y - x) / 2 / t`, for `t > 0`, the sum of the
absolute values is the larger of `|x|` and `|y|`, divided by `t`. -/
theorem abs_half_add_div_add_abs_half_sub_div (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    |(x + y) / 2 / t| + |(y - x) / 2 / t| = max |x| |y| / t := by
  have h : ∀ u : ℝ, |u / t| = |u| / t := fun u => by rw [abs_div, abs_of_pos ht]
  rw [h, h, ← add_div, abs_half_add_add_abs_half_sub]

/-- For `t > 0` the product of `(x + y) / 2 / t` and `(y - x) / 2 / t` is nonnegative exactly
if `|x| ≤ |y|`. -/
theorem half_add_div_mul_half_sub_div_nonneg_iff (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 * ((x + y) / 2 / t * ((y - x) / 2 / t)) ↔ |x| ≤ |y| := by
  rw [one_mul, div_mul_div_comm, le_div_iff₀ (mul_pos ht ht), zero_mul,
    half_add_mul_half_sub_nonneg_iff]

/-- For `t > 0` the product of `(x + y) / 2 / t` and `(y - x) / 2 / t` is nonpositive exactly
if `|y| ≤ |x|`. -/
theorem half_add_div_mul_half_sub_div_nonpos_iff (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ -1 * ((x + y) / 2 / t * ((y - x) / 2 / t)) ↔ |y| ≤ |x| := by
  rw [div_mul_div_comm, ← mul_div_assoc, le_div_iff₀ (mul_pos ht ht), zero_mul,
    half_add_mul_half_sub_nonpos_iff]

/-- The set `|y| = |x|` of the torus, in the angles `x` and `y` of the two factors, is resolved
at its crossing `(1, 1)` into the sets `|y| = max |x| (π - 2)` and `|x| = max |y| (π - 2)`: in
the chart that sends a point with angles `x` and `y`, for `|x|, |y| < 2`, to
`(x + i y) (1 - i) / (2 (π - 2))`, these are the two smoothings of the cross. -/
theorem isResolution_torusCross :
    IsResolution (∅ : Set (Circle × Circle))
      {q : Circle × Circle | |(q.2 : ℂ).arg| = |(q.1 : ℂ).arg|} (1, 1)
      {q : Circle × Circle | |(q.2 : ℂ).arg| = max |(q.1 : ℂ).arg| (Real.pi - 2)}
      {q : Circle × Circle | |(q.1 : ℂ).arg| = max |(q.2 : ℂ).arg| (Real.pi - 2)} := by
  obtain ⟨c, hcs, hct, hc⟩ := exists_arcChart
  have ht : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have ht2 : Real.pi - 2 < 2 := by linarith [Real.pi_lt_four]
  generalize Real.pi - 2 = t at ht ht2 ⊢
  have hinv : ((1 - Complex.I) / 2 * ((t⁻¹ : ℝ) : ℂ))⁻¹ = (1 + Complex.I) * ((t : ℝ) : ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : ((1 - Complex.I) / 2 : ℂ) * (1 + Complex.I) = 1 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    have h2 : ((t⁻¹ : ℝ) : ℂ) * ((t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one]
    linear_combination ((t⁻¹ : ℝ) : ℂ) * ((t : ℝ) : ℂ) * h1 + h2
  have hne : ((1 - Complex.I) / 2 * ((t⁻¹ : ℝ) : ℂ) : ℂ) ≠ 0 := by
    intro h
    rw [h, inv_zero] at hinv
    have := congrArg Complex.re hinv
    simp at this
    exact ht.ne' this.symm
  set e : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    ((c.prod c).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph).transHomeomorph
      (Homeomorph.mulLeft₀ _ hne) with he
  have hsrc : ∀ q : Circle × Circle,
      q ∈ e.source ↔ |(q.1 : ℂ).arg| < 2 ∧ |(q.2 : ℂ).arg| < 2 := fun q => by
    change q ∈ c.source ×ˢ c.source ↔ _
    rw [hcs]
    rfl
  have hre : ∀ q : Circle × Circle, (e q).re = ((q.1 : ℂ).arg + (q.2 : ℂ).arg) / 2 / t :=
    fun q => by
      change ((1 - Complex.I) / 2 * ((t⁻¹ : ℝ) : ℂ) *
        Complex.equivRealProdCLM.symm (c q.1, c q.2)).re = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  have him : ∀ q : Circle × Circle, (e q).im = ((q.2 : ℂ).arg - (q.1 : ℂ).arg) / 2 / t :=
    fun q => by
      change ((1 - Complex.I) / 2 * ((t⁻¹ : ℝ) : ℂ) *
        Complex.equivRealProdCLM.symm (c q.1, c q.2)).im = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  have htgt : ∀ w : ℂ, w ∈ e.target ↔ |t * (w.re - w.im)| < 2 ∧ |t * (w.re + w.im)| < 2 :=
    fun w => by
      have h1 : ((1 + Complex.I) * ((t : ℝ) : ℂ) * w).re = t * (w.re - w.im) := by
        simp
        ring
      have h2 : ((1 + Complex.I) * ((t : ℝ) : ℂ) * w).im = t * (w.re + w.im) := by
        simp
        ring
      change Complex.equivRealProdCLM (((1 - Complex.I) / 2 * ((t⁻¹ : ℝ) : ℂ))⁻¹ * w) ∈
        c.target ×ˢ c.target ↔ _
      rw [hinv, hct]
      change ((1 + Complex.I) * ((t : ℝ) : ℂ) * w).re ∈ Ioo (-2 : ℝ) 2 ∧
        ((1 + Complex.I) * ((t : ℝ) : ℂ) * w).im ∈ Ioo (-2 : ℝ) 2 ↔ _
      rw [h1, h2, abs_lt, abs_lt]
      rfl
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    simp
  · change (1 - Complex.I) / 2 * ((t⁻¹ : ℝ) : ℂ) *
      Complex.equivRealProdCLM.symm (c 1, c 1) = 0
    rw [hc, Complex.equivRealProdCLM_symm_apply]
    simp
  · intro w hw
    rw [htgt, abs_mul, abs_mul, abs_of_pos ht]
    have hw' : |w.re| + |w.im| ≤ 1 := hw
    have h1 : |w.re - w.im| ≤ 1 := (abs_sub _ _).trans hw'
    have h2 : |w.re + w.im| ≤ 1 := (abs_add_le _ _).trans hw'
    constructor <;> nlinarith
  · exact fun x hx => hx.2.elim
  · rw [image_inter_source_eq_iff]
    intro q hq
    change _ ↔ (e q).re = 0 ∨ (e q).im = 0
    rw [hre, him, half_add_div_eq_zero_or_half_sub_div_eq_zero_iff _ _ ht]
    rfl
  · rw [image_inter_source_eq_iff]
    intro q hq
    rw [hsrc] at hq
    change _ ↔ (1 ≤ |(e q).re| + |(e q).im| ∧ ((e q).re = 0 ∨ (e q).im = 0)) ∨
      (|(e q).re| + |(e q).im| = 1 ∧ 0 ≤ 1 * ((e q).re * (e q).im))
    rw [hre, him, half_add_div_eq_zero_or_half_sub_div_eq_zero_iff _ _ ht,
      abs_half_add_div_add_abs_half_sub_div _ _ ht,
      half_add_div_mul_half_sub_div_nonneg_iff _ _ ht, le_div_iff₀ ht, one_mul,
      div_eq_one_iff_eq ht.ne']
    simp only [mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a at *
    generalize |(q.2 : ℂ).arg| = b at *
    clear * - hq ht
    grind
  · rw [image_inter_source_eq_iff]
    intro q hq
    rw [hsrc] at hq
    change _ ↔ (1 ≤ |(e q).re| + |(e q).im| ∧ ((e q).re = 0 ∨ (e q).im = 0)) ∨
      (|(e q).re| + |(e q).im| = 1 ∧ 0 ≤ -1 * ((e q).re * (e q).im))
    rw [hre, him, half_add_div_eq_zero_or_half_sub_div_eq_zero_iff _ _ ht,
      abs_half_add_div_add_abs_half_sub_div _ _ ht,
      half_add_div_mul_half_sub_div_nonpos_iff _ _ ht, le_div_iff₀ ht, one_mul,
      div_eq_one_iff_eq ht.ne']
    simp only [mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a at *
    generalize |(q.2 : ℂ).arg| = b at *
    clear * - hq ht
    grind
  · ext q
    simp only [mem_sdiff, hsrc, mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a
    generalize |(q.2 : ℂ).arg| = b
    clear * - a b ht ht2
    grind
  · ext q
    simp only [mem_sdiff, hsrc, mem_ofPred_eq]
    generalize |(q.1 : ℂ).arg| = a
    generalize |(q.2 : ℂ).arg| = b
    clear * - a b ht ht2
    grind

/-! ### The half turn of both factors -/

/-- Multiplying a point of the circle by `-1` replaces the absolute value `|x|` of its angle
by `π - |x|`. -/
theorem abs_arg_exp_pi_mul (a : Circle) :
    |((Circle.exp Real.pi * a : Circle) : ℂ).arg| = Real.pi - |(a : ℂ).arg| := by
  have h1 := Complex.neg_pi_lt_arg (a : ℂ)
  have h2 := Complex.arg_le_pi (a : ℂ)
  have ha : Circle.exp Real.pi * a = Circle.exp ((a : ℂ).arg + Real.pi) := by
    rw [Circle.exp_add, Circle.exp_arg, mul_comm]
  rw [ha]
  rcases h2.lt_or_eq with h | h
  · exact abs_arg_exp_add_pi h1 h
  · rw [h, show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi]
    simp [abs_of_pos Real.pi_pos]

/-- The half turn of both factors of the torus is an involution: a point lies in the image of a
set exactly when its own image lies in the set. -/
theorem mem_image_mulLeft_exp_pi_iff (S : Set (Circle × Circle)) (q : Circle × Circle) :
    q ∈ Homeomorph.mulLeft ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle) '' S ↔
      (Circle.exp Real.pi * q.1, Circle.exp Real.pi * q.2) ∈ S := by
  have hpi : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi]
  have hinv : ∀ p : Circle × Circle, (Circle.exp Real.pi * (Circle.exp Real.pi * p.1),
      Circle.exp Real.pi * (Circle.exp Real.pi * p.2)) = p := fun p => by
    rw [← mul_assoc, ← mul_assoc, hpi, one_mul, one_mul]
  constructor
  · rintro ⟨p, hp, rfl⟩
    show (Circle.exp Real.pi * (Circle.exp Real.pi * p.1),
      Circle.exp Real.pi * (Circle.exp Real.pi * p.2)) ∈ S
    rw [hinv]
    exact hp
  · intro h
    exact ⟨_, h, hinv q⟩

/-- A point of the torus lies in the image of the loop `torusDouble` under the exchange of the
two factors exactly when its angles satisfy `|x| = min |y| 2`. -/
theorem mem_prodComm_image_torusDouble_iff (q : Circle × Circle) :
    q ∈ Homeomorph.prodComm Circle Circle '' torusDouble ↔ |(q.1 : ℂ).arg| = cutAngle q.2 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro h
    exact ⟨(q.2, q.1), h, rfl⟩

/-- The union of the diagonal and the antidiagonal of the torus is resolved at its crossing
`(-1, -1)` into the loop that runs twice around the first factor and the loop that runs twice
around the second factor. -/
theorem isResolution_torusDiagonals :
    IsResolution (∅ : Set (Circle × Circle))
      ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹})
      (Circle.exp Real.pi, Circle.exp Real.pi) torusDouble
      (Homeomorph.prodComm Circle Circle '' torusDouble) := by
  have key := IsResolution.image
    (Homeomorph.mulLeft ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle))
    isResolution_torusCross
  -- the half turn keeps the set `|y| = |x|`
  have h1 : Homeomorph.mulLeft ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle) ''
      {q : Circle × Circle | |(q.2 : ℂ).arg| = |(q.1 : ℂ).arg|} =
      {q : Circle × Circle | |(q.2 : ℂ).arg| = |(q.1 : ℂ).arg|} := by
    ext q
    rw [mem_image_mulLeft_exp_pi_iff]
    simp only [mem_ofPred_eq, abs_arg_exp_pi_mul]
    constructor <;> intro h <;> linarith
  -- it carries the set `|y| = max |x| (π - 2)` to the loop `|y| = min |x| 2`
  have h2 : Homeomorph.mulLeft ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle) ''
      {q : Circle × Circle | |(q.2 : ℂ).arg| = max |(q.1 : ℂ).arg| (Real.pi - 2)} =
      torusDouble := by
    ext q
    rw [mem_image_mulLeft_exp_pi_iff]
    simp only [mem_ofPred_eq, abs_arg_exp_pi_mul, torusDouble, cutAngle, max_sub_sub_left]
    constructor <;> intro h <;> linarith
  -- and the set `|x| = max |y| (π - 2)` to the loop `|x| = min |y| 2`
  have h3 : Homeomorph.mulLeft ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle) ''
      {q : Circle × Circle | |(q.1 : ℂ).arg| = max |(q.2 : ℂ).arg| (Real.pi - 2)} =
      Homeomorph.prodComm Circle Circle '' torusDouble := by
    ext q
    rw [mem_image_mulLeft_exp_pi_iff, mem_prodComm_image_torusDouble_iff]
    simp only [mem_ofPred_eq, abs_arg_exp_pi_mul, cutAngle, max_sub_sub_left]
    constructor <;> intro h <;> linarith
  have hp : Homeomorph.mulLeft ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle)
      (1, 1) = (Circle.exp Real.pi, Circle.exp Real.pi) :=
    Prod.ext (mul_one _) (mul_one _)
  rw [image_empty, h1, h2, h3, hp] at key
  rw [torusDiagonals_eq]
  exact key

/-! ### Transversality -/

/-- In a planar chart at the point `(1, 1)` of the torus the diagonal is the real axis and the
antidiagonal is the imaginary axis: the chart sends a point with angles `x` and `y`, for
`|x|, |y| < 2`, to `(x + i y) (1 - i) / 2`. -/
theorem exists_chart_torusDiagonals :
    ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ, ((1 : Circle), (1 : Circle)) ∈ e.source ∧
      e (1, 1) = 0 ∧
      e '' ({q : Circle × Circle | q.2 = q.1} ∩ e.source) = {z : ℂ | z.im = 0} ∩ e.target ∧
      e '' ({q : Circle × Circle | q.2 = q.1⁻¹} ∩ e.source) = {z : ℂ | z.re = 0} ∩ e.target := by
  obtain ⟨c, hcs, hct, hc⟩ := exists_arcChart
  have hne : ((1 - Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  set e : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    ((c.prod c).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph).transHomeomorph
      (Homeomorph.mulLeft₀ _ hne) with he
  have hsrc : ∀ q : Circle × Circle,
      q ∈ e.source ↔ |(q.1 : ℂ).arg| < 2 ∧ |(q.2 : ℂ).arg| < 2 := fun q => by
    change q ∈ c.source ×ˢ c.source ↔ _
    rw [hcs]
    rfl
  have hre : ∀ q : Circle × Circle, (e q).re = ((q.1 : ℂ).arg + (q.2 : ℂ).arg) / 2 :=
    fun q => by
      change ((1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c q.1, c q.2)).re = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  have him : ∀ q : Circle × Circle, (e q).im = ((q.2 : ℂ).arg - (q.1 : ℂ).arg) / 2 :=
    fun q => by
      change ((1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c q.1, c q.2)).im = _
      rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
      simp
      ring
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    simp
  · change (1 - Complex.I) / 2 * Complex.equivRealProdCLM.symm (c 1, c 1) = 0
    rw [hc, Complex.equivRealProdCLM_symm_apply]
    simp
  · rw [image_inter_source_eq_iff]
    intro q hq
    change q.2 = q.1 ↔ (e q).im = 0
    rw [him]
    constructor
    · intro h
      rw [h, sub_self, zero_div]
    · intro h
      have h' : (q.2 : ℂ).arg = (q.1 : ℂ).arg := by linarith
      rw [← Circle.exp_arg q.2, h', Circle.exp_arg]
  · rw [image_inter_source_eq_iff]
    intro q hq
    rw [hsrc] at hq
    change q.2 = q.1⁻¹ ↔ (e q).re = 0
    rw [hre]
    have hpi : (q.1 : ℂ).arg ≠ Real.pi := fun h => by
      have h2 := hq.1
      rw [h, abs_of_pos Real.pi_pos] at h2
      linarith [Real.pi_gt_three]
    constructor
    · intro h
      rw [h, Circle.coe_inv, Complex.arg_inv, if_neg hpi]
      ring
    · intro h
      have h' : (q.2 : ℂ).arg = -(q.1 : ℂ).arg := by linarith
      rw [← Circle.exp_arg q.2, h', Circle.exp_neg, Circle.exp_arg]

/-- The diagonal and the antidiagonal of the torus meet transversally. -/
theorem transverse_torusDiagonals :
    Transverse (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1}
      {q : Circle × Circle | q.2 = q.1⁻¹} := by
  refine ⟨fun p hp _ => ?_, fun p _ hp => absurd hp (notMem_empty p)⟩
  obtain ⟨e, he, he0, hD, hA⟩ := exists_chart_torusDiagonals
  rw [torusDiagonal_inter_antidiagonal] at hp
  rcases hp with rfl | rfl
  · exact ⟨e, he, he0, hD, hA⟩
  · have hpi : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
      rw [← Circle.exp_add, show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi]
    have hinv : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := inv_eq_of_mul_eq_one_left hpi
    set T : Circle × Circle ≃ₜ Circle × Circle :=
      Homeomorph.mulLeft ((Circle.exp Real.pi, Circle.exp Real.pi) : Circle × Circle) with hT
    have h1 : T '' {q : Circle × Circle | q.2 = q.1} = {q : Circle × Circle | q.2 = q.1} := by
      ext q
      rw [mem_image_mulLeft_exp_pi_iff]
      exact mul_right_inj _
    have h2 : T '' {q : Circle × Circle | q.2 = q.1⁻¹} =
        {q : Circle × Circle | q.2 = q.1⁻¹} := by
      ext q
      rw [mem_image_mulLeft_exp_pi_iff]
      change Circle.exp Real.pi * q.2 = (Circle.exp Real.pi * q.1)⁻¹ ↔ q.2 = q.1⁻¹
      rw [mul_inv, hinv, mul_right_inj]
    have hD' := image_image_inter_transOpenPartialHomeomorph T e hD
    have hA' := image_image_inter_transOpenPartialHomeomorph T e hA
    rw [h1] at hD'
    rw [h2] at hA'
    have hsymm : T.symm (Circle.exp Real.pi, Circle.exp Real.pi) = (1, 1) := by
      rw [Homeomorph.symm_apply_eq]
      exact (Prod.ext (mul_one _) (mul_one _)).symm
    refine ⟨T.symm.transOpenPartialHomeomorph e, ?_, ?_, hD', hA'⟩
    · change T.symm (Circle.exp Real.pi, Circle.exp Real.pi) ∈ e.source
      rw [hsymm]
      exact he
    · change e (T.symm (Circle.exp Real.pi, Circle.exp Real.pi)) = 0
      rw [hsymm]
      exact he0

end MarkedSurface
