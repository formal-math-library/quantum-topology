/-
The two loops `Circle × {1}` and `{1} × Circle` of the torus and the resolutions of their union.
-/
import Canon.Lemmas.MarkedSurface.TorusDiagonals

/-!
# The two factor loops of the torus

On the torus `Circle × Circle` the loops `Circle × {1}` and `{1} × Circle` cross once, at the
point `(1, 1)`.  The two resolutions of their union at this point are ambient isotopic to the
antidiagonal and to the diagonal.

* `MarkedSurface.isCurveDiagram_torus_loop_swap`,
  `MarkedSurface.torus_loop_inter_torus_loop_swap`, `MarkedSurface.transverse_torusAxes`: the
  loop `{1} × Circle` is a curve diagram, and the two loops meet once, transversally.
* `MarkedSurface.isResolution_torusAxes`: the resolutions of the union at `(1, 1)` are the two
  smoothings `MarkedSurface.torusAxesSmoothing 1` and `MarkedSurface.torusAxesSmoothing (-1)`.
* `MarkedSurface.image_torusTilt_torusAxesSmoothing`: the tilt `MarkedSurface.torusTilt` maps
  the first smoothing onto a graph over the first factor.
* `MarkedSurface.ambientIsotopic_torusAxesSmoothing_one`,
  `MarkedSurface.ambientIsotopic_torusAxesSmoothing_neg_one`: the two smoothings are ambient
  isotopic to the antidiagonal and to the diagonal.
-/

open Set

namespace MarkedSurface

/-- A smoothing of the union of the loops `Circle × {1}` and `{1} × Circle` of the torus at
their common point `(1, 1)`: in the angles `x` and `y` of the two factors, the part
`|x| + |y| ≥ π / 2` of the two loops together with the two sides of the square
`|x| + |y| = π / 2` in the quadrants where `ε * (x * y)` is nonnegative. -/
def torusAxesSmoothing (ε : ℝ) : Set (Circle × Circle) :=
  {q | (Real.pi / 2 ≤ |(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| ∧ (q.1 = 1 ∨ q.2 = 1)) ∨
    (|(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| = Real.pi / 2 ∧
      0 ≤ ε * ((q.1 : ℂ).arg * (q.2 : ℂ).arg))}

/-- The function `b ↦ arcsin (im b) / 2` on the circle is continuous. -/
theorem continuous_half_arcsin_im : Continuous fun b : Circle => Real.arcsin (b : ℂ).im / 2 :=
  (Real.continuous_arcsin.comp (Complex.continuous_im.comp continuous_subtype_val)).div_const 2

/-- The tilt of the torus: the shear that turns the first factor, over the point `b` of the
second factor, by the angle `arcsin (im b) / 2`. -/
noncomputable def torusTilt : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.prodComm Circle Circle).trans
    ((torusShear (fun b => Real.arcsin (b : ℂ).im / 2) continuous_half_arcsin_im).trans
      (Homeomorph.prodComm Circle Circle))

/-- The tilt of the torus in coordinates. -/
theorem torusTilt_apply (q : Circle × Circle) :
    torusTilt q = (q.1 * Circle.exp (Real.arcsin (q.2 : ℂ).im / 2), q.2) :=
  rfl

/-- The inverse of the tilt of the torus in coordinates. -/
theorem torusTilt_symm_apply (q : Circle × Circle) :
    torusTilt.symm q = (q.1 * Circle.exp (-(Real.arcsin (q.2 : ℂ).im / 2)), q.2) :=
  rfl

/-! ### The two loops -/

/-- The exchange of the two factors of the torus maps the loop `Circle × {1}` onto the loop
`{1} × Circle`. -/
theorem image_prodComm_torus_loop :
    Homeomorph.prodComm Circle Circle '' {q : Circle × Circle | q.2 = 1} =
      {q : Circle × Circle | q.1 = 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro h
    exact ⟨(q.2, q.1), h, rfl⟩

/-- The loop `{1} × Circle` of the torus is a line in a planar chart at each of its points. -/
theorem planarAt_torus_loop_swap {p : Circle × Circle} (hp : p.1 = 1) :
    PlanarAt {q : Circle × Circle | q.1 = 1} p {z : ℂ | z.im = 0} := by
  have h1 : Homeomorph.prodComm Circle Circle p ∈ {q : Circle × Circle | q.2 = 1} := hp
  have h := (planarAt_torus_loop h1).image (Homeomorph.prodComm Circle Circle)
  rwa [image_prodComm_torus_loop] at h

/-- The loop `{1} × Circle` of the torus is a curve diagram. -/
theorem isCurveDiagram_torus_loop_swap :
    IsCurveDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} := by
  have h := (isIrreducible_torus_loop.1).image (Homeomorph.prodComm Circle Circle)
  rwa [image_prodComm_torus_loop, Set.image_empty] at h

/-- The loops `Circle × {1}` and `{1} × Circle` of the torus meet in the point `(1, 1)`. -/
theorem torus_loop_inter_torus_loop_swap :
    {q : Circle × Circle | q.2 = 1} ∩ {q : Circle × Circle | q.1 = 1} = {(1, 1)} := by
  ext q
  constructor
  · rintro ⟨h2, h1⟩
    exact Prod.ext h1 h2
  · intro h
    rw [mem_singleton_iff] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- In a planar chart at the point `(1, 1)` of the torus the loop `Circle × {1}` is the real
axis and the loop `{1} × Circle` is the imaginary axis: the chart sends a point with angles `x`
and `y`, for `|x|, |y| < 2`, to `x + i y`. -/
theorem exists_chart_torusAxes :
    ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ, ((1 : Circle), (1 : Circle)) ∈ e.source ∧
      e (1, 1) = 0 ∧
      e '' ({q : Circle × Circle | q.2 = 1} ∩ e.source) = {z : ℂ | z.im = 0} ∩ e.target ∧
      e '' ({q : Circle × Circle | q.1 = 1} ∩ e.source) = {z : ℂ | z.re = 0} ∩ e.target := by
  obtain ⟨c, hcs, -, hc⟩ := exists_arcChart
  set e : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    (c.prod c).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  have hsrc : ∀ q : Circle × Circle,
      q ∈ e.source ↔ |(q.1 : ℂ).arg| < 2 ∧ |(q.2 : ℂ).arg| < 2 := fun q => by
    change q ∈ c.source ×ˢ c.source ↔ _
    rw [hcs]
    rfl
  have hre : ∀ q : Circle × Circle, (e q).re = (q.1 : ℂ).arg := fun q => by
    change (Complex.equivRealProdCLM.symm (c q.1, c q.2)).re = _
    rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
    simp
  have him : ∀ q : Circle × Circle, (e q).im = (q.2 : ℂ).arg := fun q => by
    change (Complex.equivRealProdCLM.symm (c q.1, c q.2)).im = _
    rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
    simp
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    simp
  · change Complex.equivRealProdCLM.symm (c 1, c 1) = 0
    rw [hc, Complex.equivRealProdCLM_symm_apply]
    simp
  · rw [image_inter_source_eq_iff]
    intro q _
    change q.2 = 1 ↔ (e q).im = 0
    rw [him, ← Circle.arg_eq_zero]
  · rw [image_inter_source_eq_iff]
    intro q _
    change q.1 = 1 ↔ (e q).re = 0
    rw [hre, ← Circle.arg_eq_zero]

/-- The loops `Circle × {1}` and `{1} × Circle` of the torus meet transversally. -/
theorem transverse_torusAxes :
    Transverse (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      {q : Circle × Circle | q.1 = 1} := by
  refine ⟨fun p hp _ => ?_, fun p _ hp => absurd hp (notMem_empty p)⟩
  obtain ⟨e, he, he0, h1, h2⟩ := exists_chart_torusAxes
  rw [torus_loop_inter_torus_loop_swap, mem_singleton_iff] at hp
  subst hp
  exact ⟨e, he, he0, h1, h2⟩

/-! ### The resolution at `(1, 1)` -/

/-- The product of `2 / π` and a real number vanishes exactly if the number does. -/
theorem two_div_pi_mul_eq_zero_iff (x : ℝ) : 2 / Real.pi * x = 0 ↔ x = 0 := by
  rw [mul_eq_zero, or_iff_right (div_pos two_pos Real.pi_pos).ne']

/-- The conditions of the smoothings of the cross in the coordinates `2 x / π` and `2 y / π`. -/
theorem smoothing_two_div_pi_iff (ε x y : ℝ) :
    ((1 ≤ |2 / Real.pi * x| + |2 / Real.pi * y| ∧
        (2 / Real.pi * x = 0 ∨ 2 / Real.pi * y = 0)) ∨
      (|2 / Real.pi * x| + |2 / Real.pi * y| = 1 ∧
        0 ≤ ε * (2 / Real.pi * x * (2 / Real.pi * y)))) ↔
      ((Real.pi / 2 ≤ |x| + |y| ∧ (x = 0 ∨ y = 0)) ∨
        (|x| + |y| = Real.pi / 2 ∧ 0 ≤ ε * (x * y))) := by
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < 2 / Real.pi := div_pos two_pos hpi
  have h1 : |2 / Real.pi * x| + |2 / Real.pi * y| = 2 / Real.pi * (|x| + |y|) := by
    rw [abs_mul, abs_mul, abs_of_pos hs, mul_add]
  have h2 : ε * (2 / Real.pi * x * (2 / Real.pi * y)) =
      2 / Real.pi * (2 / Real.pi) * (ε * (x * y)) := by ring
  have h3 : (1 ≤ 2 / Real.pi * (|x| + |y|)) ↔ Real.pi / 2 ≤ |x| + |y| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi, div_le_iff₀ two_pos]
    constructor <;> intro h <;> linarith
  have h4 : 2 / Real.pi * (|x| + |y|) = 1 ↔ |x| + |y| = Real.pi / 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hpi.ne', eq_div_iff two_ne_zero]
    constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4, two_div_pi_mul_eq_zero_iff, two_div_pi_mul_eq_zero_iff,
    mul_nonneg_iff_of_pos_left (mul_pos hs hs)]

/-- Outside the square `|x|, |y| < 2` of the angles a smoothing of the two loops is their union. -/
theorem torusAxesSmoothing_diff_iff (ε : ℝ) (q : Circle × Circle) {s : Set (Circle × Circle)}
    (hs : q ∈ s ↔ |(q.1 : ℂ).arg| < 2 ∧ |(q.2 : ℂ).arg| < 2) :
    q ∈ torusAxesSmoothing ε \ s ↔
      q ∈ ({q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.1 = 1}) \ s := by
  have h1 := abs_nonneg (q.1 : ℂ).arg
  have h2 := abs_nonneg (q.2 : ℂ).arg
  have h4 := Real.pi_lt_four
  rw [mem_sdiff, mem_sdiff, hs]
  change (((Real.pi / 2 ≤ |(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| ∧ (q.1 = 1 ∨ q.2 = 1)) ∨
      (|(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| = Real.pi / 2 ∧
        0 ≤ ε * ((q.1 : ℂ).arg * (q.2 : ℂ).arg))) ∧ _) ↔ ((q.2 = 1 ∨ q.1 = 1) ∧ _)
  generalize |(q.1 : ℂ).arg| = a at *
  generalize |(q.2 : ℂ).arg| = b at *
  constructor
  · rintro ⟨h | h, hn⟩
    · exact ⟨h.2.symm, hn⟩
    · exact absurd ⟨by linarith [h.1], by linarith [h.1]⟩ hn
  · rintro ⟨h, hn⟩
    refine ⟨Or.inl ⟨?_, h.symm⟩, hn⟩
    by_contra hlt
    exact hn ⟨by linarith, by linarith⟩

/-- The union of the loops `Circle × {1}` and `{1} × Circle` of the torus is resolved at its
crossing `(1, 1)` into the two smoothings `torusAxesSmoothing 1` and `torusAxesSmoothing (-1)`:
in the chart that sends a point with angles `x` and `y`, for `|x|, |y| < 2`, to
`2 (x + i y) / π`, these are the two smoothings of the cross. -/
theorem isResolution_torusAxes :
    IsResolution (∅ : Set (Circle × Circle))
      ({q : Circle × Circle | q.2 = 1} ∪ {q : Circle × Circle | q.1 = 1}) (1, 1)
      (torusAxesSmoothing 1) (torusAxesSmoothing (-1)) := by
  obtain ⟨c, hcs, hct, hc⟩ := exists_arcChart
  have hne : (((2 / Real.pi : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_pos two_pos Real.pi_pos).ne'
  have hinv : (((2 / Real.pi : ℝ)) : ℂ)⁻¹ = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, inv_div]
  set e : OpenPartialHomeomorph (Circle × Circle) ℂ :=
    ((c.prod c).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph).transHomeomorph
      (Homeomorph.mulLeft₀ _ hne) with he
  have hsrc : ∀ q : Circle × Circle,
      q ∈ e.source ↔ |(q.1 : ℂ).arg| < 2 ∧ |(q.2 : ℂ).arg| < 2 := fun q => by
    change q ∈ c.source ×ˢ c.source ↔ _
    rw [hcs]
    rfl
  have hre : ∀ q : Circle × Circle, (e q).re = 2 / Real.pi * (q.1 : ℂ).arg := fun q => by
    change (((2 / Real.pi : ℝ) : ℂ) * Complex.equivRealProdCLM.symm (c q.1, c q.2)).re = _
    rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
    simp
  have him : ∀ q : Circle × Circle, (e q).im = 2 / Real.pi * (q.2 : ℂ).arg := fun q => by
    change (((2 / Real.pi : ℝ) : ℂ) * Complex.equivRealProdCLM.symm (c q.1, c q.2)).im = _
    rw [hc, hc, Complex.equivRealProdCLM_symm_apply]
    simp
  have htgt : ∀ w : ℂ,
      w ∈ e.target ↔ |Real.pi / 2 * w.re| < 2 ∧ |Real.pi / 2 * w.im| < 2 := fun w => by
      change Complex.equivRealProdCLM ((((2 / Real.pi : ℝ)) : ℂ)⁻¹ * w) ∈
        c.target ×ˢ c.target ↔ _
      rw [hinv, hct]
      change (((Real.pi / 2 : ℝ) : ℂ) * w).re ∈ Ioo (-2 : ℝ) 2 ∧
        (((Real.pi / 2 : ℝ) : ℂ) * w).im ∈ Ioo (-2 : ℝ) 2 ↔ _
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_lt, abs_lt]
      rfl
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    simp
  · change ((2 / Real.pi : ℝ) : ℂ) * Complex.equivRealProdCLM.symm (c 1, c 1) = 0
    rw [hc, Complex.equivRealProdCLM_symm_apply]
    simp
  · intro w hw
    rw [htgt, abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos two_pos)]
    have hw' : |w.re| + |w.im| ≤ 1 := hw
    have h1 := abs_nonneg w.re
    have h2 := abs_nonneg w.im
    have h4 := Real.pi_lt_four
    have h0 : (0 : ℝ) ≤ Real.pi / 2 := (div_pos Real.pi_pos two_pos).le
    have h5 : Real.pi / 2 * |w.re| ≤ Real.pi / 2 := mul_le_of_le_one_right h0 (by linarith)
    have h6 : Real.pi / 2 * |w.im| ≤ Real.pi / 2 := mul_le_of_le_one_right h0 (by linarith)
    constructor <;> linarith
  · exact fun x hx => hx.2.elim
  · rw [image_inter_source_eq_iff]
    intro q hq
    change (q.2 = 1 ∨ q.1 = 1) ↔ (e q).re = 0 ∨ (e q).im = 0
    rw [hre, him, two_div_pi_mul_eq_zero_iff, two_div_pi_mul_eq_zero_iff,
      ← Circle.arg_eq_zero, ← Circle.arg_eq_zero, or_comm]
  · rw [image_inter_source_eq_iff]
    intro q hq
    change ((Real.pi / 2 ≤ |(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| ∧ (q.1 = 1 ∨ q.2 = 1)) ∨
        (|(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| = Real.pi / 2 ∧
          0 ≤ 1 * ((q.1 : ℂ).arg * (q.2 : ℂ).arg))) ↔
      (1 ≤ |(e q).re| + |(e q).im| ∧ ((e q).re = 0 ∨ (e q).im = 0)) ∨
        (|(e q).re| + |(e q).im| = 1 ∧ 0 ≤ 1 * ((e q).re * (e q).im))
    rw [hre, him, smoothing_two_div_pi_iff, ← Circle.arg_eq_zero,
      ← Circle.arg_eq_zero]
  · rw [image_inter_source_eq_iff]
    intro q hq
    change ((Real.pi / 2 ≤ |(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| ∧ (q.1 = 1 ∨ q.2 = 1)) ∨
        (|(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| = Real.pi / 2 ∧
          0 ≤ -1 * ((q.1 : ℂ).arg * (q.2 : ℂ).arg))) ↔
      (1 ≤ |(e q).re| + |(e q).im| ∧ ((e q).re = 0 ∨ (e q).im = 0)) ∨
        (|(e q).re| + |(e q).im| = 1 ∧ 0 ≤ -1 * ((e q).re * (e q).im))
    rw [hre, him, smoothing_two_div_pi_iff, ← Circle.arg_eq_zero,
      ← Circle.arg_eq_zero]
  · ext q
    exact torusAxesSmoothing_diff_iff 1 q (hsrc q)
  · ext q
    exact torusAxesSmoothing_diff_iff (-1) q (hsrc q)

/-! ### The first smoothing is a graph after a tilt -/

/-- The imaginary part of the point of the circle with angle `t` is `sin t`. -/
theorem im_circle_exp (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- Every point of the circle has an angle in `(-π, π]`. -/
theorem exists_circle_exp_eq (a : Circle) :
    ∃ x : ℝ, -Real.pi < x ∧ x ≤ Real.pi ∧ Circle.exp x = a :=
  ⟨(a : ℂ).arg, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, Circle.exp_arg a⟩

/-- The point of the circle with angle `x` in `(-π, π]` is `1` only for `x = 0`. -/
theorem circle_exp_eq_one_iff {x : ℝ} (h1 : -Real.pi < x) (h2 : x ≤ Real.pi) :
    Circle.exp x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h3 := Circle.arg_exp h1 h2
    rw [h] at h3
    simpa using h3.symm
  · rintro rfl
    exact Circle.exp_zero

/-- The arcsine of the sine of an angle between `π / 2` and `π` is `π` minus the angle. -/
theorem arcsin_sin_of_half_pi_le {t : ℝ} (h1 : Real.pi / 2 ≤ t) (h2 : t ≤ Real.pi) :
    Real.arcsin (Real.sin t) = Real.pi - t := by
  rw [← Real.sin_pi_sub, Real.arcsin_sin (by linarith) (by linarith)]

/-- The arcsine of the sine of an angle between `-π` and `-π / 2` is `-π` minus the angle. -/
theorem arcsin_sin_of_le_neg_half_pi {t : ℝ} (h1 : -Real.pi ≤ t) (h2 : t ≤ -(Real.pi / 2)) :
    Real.arcsin (Real.sin t) = -Real.pi - t := by
  have h : Real.sin t = Real.sin (-Real.pi - t) := by
    rw [show -Real.pi - t = -(t + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
  rw [h, Real.arcsin_sin (by linarith) (by linarith)]

/-- A point lies in the image of the graph of `c` under the inverse of the shear
`(a, b) ↦ (a, a b)` exactly when the product of its coordinates is `exp (i c)` of the first. -/
theorem mem_image_shearMulRight_symm_torusGraph (c : Circle → ℝ) (q : Circle × Circle) :
    q ∈ (Homeomorph.shearMulRight Circle).symm '' torusGraph c ↔
      q.1 * q.2 = Circle.exp (c q.1) := by
  rw [Homeomorph.image_eq_preimage_symm]
  exact Iff.rfl

/-- The first smoothing in the angles `x, y ∈ (-π, π]` of a point of the torus: the part
`|x| + |y| ≥ π / 2` of the two axes and the sides of the square `|x| + |y| = π / 2` in the
quadrants `x y ≥ 0`. -/
theorem exp_mem_torusAxesSmoothing_one {x y : ℝ} (hx1 : -Real.pi < x) (hx2 : x ≤ Real.pi)
    (hy1 : -Real.pi < y) (hy2 : y ≤ Real.pi) :
    (Circle.exp x, Circle.exp y) ∈ torusAxesSmoothing 1 ↔
      (Real.pi / 2 ≤ |x| + |y| ∧ (x = 0 ∨ y = 0)) ∨
        (|x| + |y| = Real.pi / 2 ∧ 0 ≤ x * y) := by
  unfold torusAxesSmoothing
  simp only [Set.mem_ofPred_eq]
  rw [Circle.arg_exp hx1 hx2, Circle.arg_exp hy1 hy2, circle_exp_eq_one_iff hx1 hx2,
    circle_exp_eq_one_iff hy1 hy2, one_mul]

/-- The tilt of a point of the first smoothing with angles `x` and `y` lies on the graph: the
product of its coordinates is `exp (i (π - arcsin (sin X)))` for the angle `X` of the first. -/
theorem exp_tilt_mul_exp {x y : ℝ} (hx1 : -Real.pi < x) (hx2 : x ≤ Real.pi)
    (hy1 : -Real.pi < y) (hy2 : y ≤ Real.pi)
    (h : (Real.pi / 2 ≤ |x| + |y| ∧ (x = 0 ∨ y = 0)) ∨
      (|x| + |y| = Real.pi / 2 ∧ 0 ≤ x * y)) :
    Circle.exp (x + Real.arcsin (Real.sin y) / 2) * Circle.exp y =
      Circle.exp (Real.pi - Real.arcsin (Real.sin (x + Real.arcsin (Real.sin y) / 2))) := by
  have hpi := Real.pi_pos
  rw [← Circle.exp_add]
  rcases h with ⟨h1, rfl | rfl⟩ | ⟨h1, h2⟩
  · rw [abs_zero, zero_add] at h1
    rcases le_abs.1 h1 with h3 | h3
    · have e1 : Real.arcsin (Real.sin y) = Real.pi - y := arcsin_sin_of_half_pi_le h3 hy2
      have e2 : Real.arcsin (Real.sin (0 + (Real.pi - y) / 2)) = 0 + (Real.pi - y) / 2 :=
        Real.arcsin_sin (by linarith) (by linarith)
      rw [e1, e2]
      exact congrArg Circle.exp (by ring)
    · have e1 : Real.arcsin (Real.sin y) = -Real.pi - y :=
        arcsin_sin_of_le_neg_half_pi hy1.le (by linarith)
      have e2 : Real.arcsin (Real.sin (0 + (-Real.pi - y) / 2)) = 0 + (-Real.pi - y) / 2 :=
        Real.arcsin_sin (by linarith) (by linarith)
      rw [e1, e2]
      exact (Circle.exp_add_two_pi _).symm.trans (congrArg Circle.exp (by ring))
  · rw [abs_zero, add_zero] at h1
    rw [Real.sin_zero, Real.arcsin_zero, zero_div, add_zero, add_zero]
    rcases le_abs.1 h1 with h3 | h3
    · rw [arcsin_sin_of_half_pi_le h3 hx2]
      exact congrArg Circle.exp (by ring)
    · rw [arcsin_sin_of_le_neg_half_pi hx1.le (by linarith)]
      exact (Circle.exp_add_two_pi _).symm.trans (congrArg Circle.exp (by ring))
  · rcases mul_nonneg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [abs_of_nonneg h3, abs_of_nonneg h4] at h1
      have e1 : Real.arcsin (Real.sin y) = y := Real.arcsin_sin (by linarith) (by linarith)
      have e2 : Real.arcsin (Real.sin (x + y / 2)) = x + y / 2 :=
        Real.arcsin_sin (by linarith) (by linarith)
      rw [e1, e2]
      exact congrArg Circle.exp (by linarith)
    · rw [abs_of_nonpos h3, abs_of_nonpos h4] at h1
      have e1 : Real.arcsin (Real.sin y) = y := Real.arcsin_sin (by linarith) (by linarith)
      have e2 : Real.arcsin (Real.sin (x + y / 2)) = x + y / 2 :=
        Real.arcsin_sin (by linarith) (by linarith)
      rw [e1, e2]
      exact (Circle.exp_add_two_pi _).symm.trans (congrArg Circle.exp (by linarith))

/-- A point of the graph whose first coordinate has the angle `X ∈ (-π, π]` is the tilt of a
point of the first smoothing. -/
theorem tilt_symm_mem_of_mul_eq {X : ℝ} (hX1 : -Real.pi < X) (hX2 : X ≤ Real.pi) {b : Circle}
    (h : Circle.exp X * b = Circle.exp (Real.pi - Real.arcsin (Real.sin X))) :
    (Circle.exp X * Circle.exp (-(Real.arcsin (b : ℂ).im / 2)), b) ∈ torusAxesSmoothing 1 := by
  have hpi := Real.pi_pos
  have hb : b = Circle.exp (Real.pi - Real.arcsin (Real.sin X) - X) := by
    rw [sub_eq_add_neg _ X, Circle.exp_add, ← h, Circle.exp_neg, mul_comm (Circle.exp X) b,
      mul_inv_cancel_right]
  by_cases hX : Real.pi / 2 ≤ |X|
  · have hb0 : b = Circle.exp 0 := by
      rcases le_abs.1 hX with h1 | h1
      · rw [hb, arcsin_sin_of_half_pi_le h1 hX2]
        exact congrArg Circle.exp (by ring)
      · rw [hb, arcsin_sin_of_le_neg_half_pi hX1.le (by linarith)]
        exact (congrArg Circle.exp (by ring)).trans (Circle.exp_add_two_pi 0)
    subst hb0
    have hfirst : Circle.exp X * Circle.exp (-(Real.arcsin (Real.sin 0) / 2)) = Circle.exp X := by
      rw [Real.sin_zero, Real.arcsin_zero, zero_div, neg_zero, Circle.exp_zero, mul_one]
    rw [im_circle_exp, hfirst,
      exp_mem_torusAxesSmoothing_one hX1 hX2 (by linarith) (by linarith)]
    exact Or.inl ⟨by rw [abs_zero, add_zero]; exact hX, Or.inr rfl⟩
  · rw [not_le, abs_lt] at hX
    obtain ⟨hX3, hX4⟩ := hX
    have e : Real.arcsin (Real.sin X) = X := Real.arcsin_sin (by linarith) (by linarith)
    rw [e] at hb
    rcases le_or_gt 0 X with h0 | h0
    · have hby : b = Circle.exp (Real.pi - 2 * X) := by
        rw [hb]
        exact congrArg Circle.exp (by ring)
      subst hby
      rcases le_or_gt (Real.pi / 4) X with h3 | h3
      · have ey : Real.arcsin (Real.sin (Real.pi - 2 * X)) = Real.pi - 2 * X :=
          Real.arcsin_sin (by linarith) (by linarith)
        have hfirst : Circle.exp X * Circle.exp (-(Real.arcsin (Real.sin (Real.pi - 2 * X)) / 2))
            = Circle.exp (2 * X - Real.pi / 2) := by
          rw [ey, ← Circle.exp_add]
          exact congrArg Circle.exp (by ring)
        rw [im_circle_exp, hfirst, exp_mem_torusAxesSmoothing_one (by linarith) (by linarith)
          (by linarith) (by linarith)]
        refine Or.inr ⟨?_, mul_nonneg (by linarith) (by linarith)⟩
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      · have ey : Real.arcsin (Real.sin (Real.pi - 2 * X)) = Real.pi - (Real.pi - 2 * X) :=
          arcsin_sin_of_half_pi_le (by linarith) (by linarith)
        have hfirst : Circle.exp X * Circle.exp (-(Real.arcsin (Real.sin (Real.pi - 2 * X)) / 2))
            = Circle.exp 0 := by
          rw [ey, ← Circle.exp_add]
          exact congrArg Circle.exp (by ring)
        rw [im_circle_exp, hfirst, exp_mem_torusAxesSmoothing_one (by linarith) (by linarith)
          (by linarith) (by linarith)]
        refine Or.inl ⟨?_, Or.inl rfl⟩
        rw [abs_zero, zero_add, abs_of_nonneg (by linarith)]
        linarith
    · have hby : b = Circle.exp (-Real.pi - 2 * X) := by
        rw [hb]
        exact (congrArg Circle.exp (by ring)).trans (Circle.exp_add_two_pi _)
      subst hby
      rcases le_or_gt (-(Real.pi / 4)) X with h3 | h3
      · have ey : Real.arcsin (Real.sin (-Real.pi - 2 * X)) = -Real.pi - (-Real.pi - 2 * X) :=
          arcsin_sin_of_le_neg_half_pi (by linarith) (by linarith)
        have hfirst : Circle.exp X * Circle.exp (-(Real.arcsin (Real.sin (-Real.pi - 2 * X)) / 2))
            = Circle.exp 0 := by
          rw [ey, ← Circle.exp_add]
          exact congrArg Circle.exp (by ring)
        rw [im_circle_exp, hfirst, exp_mem_torusAxesSmoothing_one (by linarith) (by linarith)
          (by linarith) (by linarith)]
        refine Or.inl ⟨?_, Or.inl rfl⟩
        rw [abs_zero, zero_add, abs_of_nonpos (by linarith)]
        linarith
      · have ey : Real.arcsin (Real.sin (-Real.pi - 2 * X)) = -Real.pi - 2 * X :=
          Real.arcsin_sin (by linarith) (by linarith)
        have hfirst : Circle.exp X * Circle.exp (-(Real.arcsin (Real.sin (-Real.pi - 2 * X)) / 2))
            = Circle.exp (2 * X + Real.pi / 2) := by
          rw [ey, ← Circle.exp_add]
          exact congrArg Circle.exp (by ring)
        rw [im_circle_exp, hfirst, exp_mem_torusAxesSmoothing_one (by linarith) (by linarith)
          (by linarith) (by linarith)]
        refine Or.inr ⟨?_, mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring

/-- The tilt of the torus maps the first smoothing onto a graph over the first factor: the
set of the points `(a, a⁻¹ exp (i (π - arcsin (im a))))`, the image of the graph of the function
`a ↦ π - arcsin (im a)` under the inverse of the shear `(a, b) ↦ (a, a b)`. -/
theorem image_torusTilt_torusAxesSmoothing :
    torusTilt '' torusAxesSmoothing 1 =
      (Homeomorph.shearMulRight Circle).symm ''
        torusGraph fun a => Real.pi - Real.arcsin (a : ℂ).im := by
  ext q
  rw [mem_image_shearMulRight_symm_torusGraph]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    obtain ⟨x, hx1, hx2, rfl⟩ := exists_circle_exp_eq a
    obtain ⟨y, hy1, hy2, rfl⟩ := exists_circle_exp_eq b
    rw [exp_mem_torusAxesSmoothing_one hx1 hx2 hy1 hy2] at hp
    change Circle.exp x * Circle.exp (Real.arcsin (Circle.exp y : ℂ).im / 2) * Circle.exp y =
      Circle.exp (Real.pi - Real.arcsin
        ((Circle.exp x * Circle.exp (Real.arcsin (Circle.exp y : ℂ).im / 2) : Circle) : ℂ).im)
    rw [im_circle_exp, ← Circle.exp_add, im_circle_exp]
    exact exp_tilt_mul_exp hx1 hx2 hy1 hy2 hp
  · intro hq
    obtain ⟨A, b⟩ := q
    obtain ⟨X, hX1, hX2, rfl⟩ := exists_circle_exp_eq A
    rw [Homeomorph.image_eq_preimage_symm]
    change Circle.exp X * b = Circle.exp (Real.pi - Real.arcsin (Circle.exp X : ℂ).im) at hq
    rw [im_circle_exp] at hq
    exact tilt_symm_mem_of_mul_eq hX1 hX2 hq

/-! ### The isotopies -/

/-- A subset of the torus is ambient isotopic to its image under a shear. -/
theorem ambientIsotopic_image_torusShear (c : Circle → ℝ) (hc : Continuous c)
    (K : Set (Circle × Circle)) :
    AmbientIsotopic (∅ : Set (Circle × Circle)) K (torusShear c hc '' K) := by
  refine ⟨fun t => torusShear (fun a => (t : ℝ) * c a) (by fun_prop), ?_, ?_,
    fun _ x hx => absurd hx (notMem_empty x), ?_⟩
  · change Continuous fun x : unitInterval × (Circle × Circle) =>
      (x.2.1, x.2.2 * Circle.exp ((x.1 : ℝ) * c x.2.1))
    fun_prop
  · ext x
    · rfl
    · change ((x.2 * Circle.exp (((0 : unitInterval) : ℝ) * c x.1) : Circle) : ℂ) = x.2
      rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, mul_one]
  · refine congrArg (fun h : Circle × Circle ≃ₜ Circle × Circle => h '' K) ?_
    ext x
    · rfl
    · change ((x.2 * Circle.exp (((1 : unitInterval) : ℝ) * c x.1) : Circle) : ℂ) =
        (x.2 * Circle.exp (c x.1) : Circle)
      rw [Set.Icc.coe_one, one_mul]

/-- A subset of the torus is ambient isotopic to its image under the tilt. -/
theorem ambientIsotopic_image_torusTilt (K : Set (Circle × Circle)) :
    AmbientIsotopic (∅ : Set (Circle × Circle)) K (torusTilt '' K) := by
  have h := (ambientIsotopic_image_torusShear _ continuous_half_arcsin_im
    (Homeomorph.prodComm Circle Circle '' K)).image (Homeomorph.prodComm Circle Circle)
  rw [image_empty, image_image, image_image, image_image] at h
  have h1 : (fun x : Circle × Circle => Homeomorph.prodComm Circle Circle
      (Homeomorph.prodComm Circle Circle x)) = id := rfl
  rw [h1, image_id] at h
  exact h

/-- The first smoothing of the union of the two loops of the torus is ambient isotopic to the
antidiagonal. -/
theorem ambientIsotopic_torusAxesSmoothing_one :
    AmbientIsotopic (∅ : Set (Circle × Circle)) (torusAxesSmoothing 1)
      {q : Circle × Circle | q.2 = q.1⁻¹} := by
  have h1 := ambientIsotopic_image_torusTilt (torusAxesSmoothing 1)
  rw [image_torusTilt_torusAxesSmoothing] at h1
  have hg : Continuous fun a : Circle => Real.pi - Real.arcsin (a : ℂ).im :=
    continuous_const.sub
      (Real.continuous_arcsin.comp (Complex.continuous_im.comp continuous_subtype_val))
  have h2 := (ambientIsotopic_torusGraph hg (continuous_const (y := (0 : ℝ)))).image
    (Homeomorph.shearMulRight Circle).symm
  rw [image_empty, torusGraph_zero, image_shearMulRight_symm_torus_loop] at h2
  exact exists_isotopy_trans h1 h2

/-- The inversion of the second factor of the torus exchanges the two smoothings. -/
theorem image_inv_torusAxesSmoothing :
    (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle) '' torusAxesSmoothing 1 =
      torusAxesSmoothing (-1) := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  change (Real.pi / 2 ≤ |(q.1 : ℂ).arg| + |((q.2⁻¹ : Circle) : ℂ).arg| ∧
        (q.1 = 1 ∨ q.2⁻¹ = 1)) ∨
      (|(q.1 : ℂ).arg| + |((q.2⁻¹ : Circle) : ℂ).arg| = Real.pi / 2 ∧
        0 ≤ 1 * ((q.1 : ℂ).arg * ((q.2⁻¹ : Circle) : ℂ).arg)) ↔
    (Real.pi / 2 ≤ |(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| ∧ (q.1 = 1 ∨ q.2 = 1)) ∨
      (|(q.1 : ℂ).arg| + |(q.2 : ℂ).arg| = Real.pi / 2 ∧
        0 ≤ -1 * ((q.1 : ℂ).arg * (q.2 : ℂ).arg))
  rw [Circle.coe_inv, Complex.abs_arg_inv, inv_eq_one]
  refine or_congr_right (and_congr_right fun h => ?_)
  have hne : (q.2 : ℂ).arg ≠ Real.pi := by
    intro hπ
    rw [hπ, abs_of_pos Real.pi_pos] at h
    linarith [abs_nonneg (q.1 : ℂ).arg, Real.pi_pos]
  rw [Complex.arg_inv, if_neg hne, mul_neg, mul_neg, one_mul, neg_one_mul]

/-- The second smoothing of the union of the two loops of the torus is ambient isotopic to the
diagonal. -/
theorem ambientIsotopic_torusAxesSmoothing_neg_one :
    AmbientIsotopic (∅ : Set (Circle × Circle)) (torusAxesSmoothing (-1))
      {q : Circle × Circle | q.2 = q.1} := by
  have h := ambientIsotopic_torusAxesSmoothing_one.image
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))
  rw [image_empty, image_inv_torusAxesSmoothing] at h
  convert h using 1
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  change q.2 = q.1 ↔ q.2⁻¹ = q.1⁻¹
  rw [inv_inj]

end MarkedSurface
