/-
The circle of a meridian laid out over the two halves of the circle.
-/
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.SolutionModel

/-!
# The two halves of the circle

The inverse Cayley map takes `[-1, 1]` onto the right half of the circle, and its mirror image
in the imaginary axis takes it onto the left half.  The map `(x, y) ↦ (x |x|, 2 y) / (1 + y²)` of
the circle to itself takes a point of either half to the image of its height on that half.

## Main definitions and results

* `TopologicalFour.SolvableAlgebraic.flipCircle`, `TopologicalFour.SolvableAlgebraic.sideCircle`.
* `TopologicalFour.SolvableAlgebraic.sideCircle_eq_heightCircle_iff`,
  `TopologicalFour.SolvableAlgebraic.sideCircle_eq_flip_iff`: the values of `sideCircle`.
-/

open Set Function Topology

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- The reflection `(x, y) ↦ (-x, y)` of the circle. -/
def flipCircle (z : Circle) : Circle :=
  ⟨⟨-(z : ℂ).re, (z : ℂ).im⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, neg_mul_neg,
      ← Complex.normSq_apply, Circle.normSq_coe])⟩

/-- The real coordinate of the reflection. -/
@[simp] theorem re_flipCircle (z : Circle) : (flipCircle z : ℂ).re = -(z : ℂ).re := rfl

/-- The imaginary coordinate of the reflection. -/
@[simp] theorem im_flipCircle (z : Circle) : (flipCircle z : ℂ).im = (z : ℂ).im := rfl

/-- The reflection is an involution. -/
theorem flipCircle_flipCircle (z : Circle) : flipCircle (flipCircle z) = z :=
  Circle.ext (Complex.ext (by simp) (by simp))

/-- The reflection is continuous. -/
theorem continuous_flipCircle : Continuous flipCircle :=
  Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_re.comp continuous_subtype_val).neg.prodMk
      (Complex.continuous_im.comp continuous_subtype_val))) _

/-- The coordinates of a point of the circle. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [pow_two, pow_two, ← Complex.normSq_apply, Circle.normSq_coe]

/-- The height of a point of the circle is at most one. -/
theorem abs_im_le_one (z : Circle) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le

/-- The inverse Cayley map takes the segment to the right half of the circle. -/
theorem re_heightCircle_nonneg {v : ℝ} (hv : |v| ≤ 1) : 0 ≤ (heightCircle v : ℂ).re := by
  rw [re_heightCircle]
  exact div_nonneg (by nlinarith [sq_abs v, abs_nonneg v]) (by positivity)

/-- Only the ends of the segment go to the imaginary axis. -/
theorem re_heightCircle_eq_zero_iff (v : ℝ) : (heightCircle v : ℂ).re = 0 ↔ |v| = 1 := by
  rw [re_heightCircle, div_eq_zero_iff, or_iff_left (by positivity : (1 + v ^ 2 : ℝ) ≠ 0)]
  constructor
  · intro h
    nlinarith [sq_abs v, abs_nonneg v]
  · intro h
    nlinarith [sq_abs v]

/-- The height determines a point of either closed half of the circle. -/
theorem heightCircle_eq_flip_heightCircle_iff {v v' : ℝ} (hv : |v| ≤ 1) (hv' : |v'| ≤ 1) :
    heightCircle v = flipCircle (heightCircle v') ↔ v = v' ∧ |v| = 1 := by
  constructor
  · intro h
    have hre : (heightCircle v : ℂ).re = -(heightCircle v' : ℂ).re :=
      congrArg (fun z : Circle => (z : ℂ).re) h
    have h1 := re_heightCircle_nonneg hv
    have h2 := re_heightCircle_nonneg hv'
    have e1 := (re_heightCircle_eq_zero_iff v).1 (by linarith)
    have e2 := (re_heightCircle_eq_zero_iff v').1 (by linarith)
    have hf : flipCircle (heightCircle v') = heightCircle v' := by
      refine Circle.ext (Complex.ext ?_ rfl)
      rw [re_flipCircle, (re_heightCircle_eq_zero_iff v').2 e2, neg_zero]
    exact ⟨isOpenEmbedding_heightCircle.injective (h.trans hf), e1⟩
  · rintro ⟨rfl, h⟩
    refine Circle.ext (Complex.ext ?_ rfl)
    rw [re_flipCircle, (re_heightCircle_eq_zero_iff v).2 h, neg_zero]

/-- The map of the circle which lays a height out on the half of its point. -/
def sideCircle (b : Circle) : Circle :=
  ⟨⟨(b : ℂ).re * |(b : ℂ).re| / (1 + (b : ℂ).im ^ 2), 2 * (b : ℂ).im / (1 + (b : ℂ).im ^ 2)⟩,
    mem_sphere_zero_iff_norm.2 (by
    have h := re_sq_add_im_sq b
    have hd : (1 + (b : ℂ).im ^ 2) ≠ 0 := by positivity
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    field_simp
    rw [sq_abs]
    linear_combination ((b : ℂ).re ^ 2 + 1 - (b : ℂ).im ^ 2) * h)⟩

/-- The map is continuous. -/
theorem continuous_sideCircle : Continuous sideCircle := by
  have hre : Continuous fun b : Circle => (b : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun b : Circle => (b : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hd : Continuous fun b : Circle => 1 + (b : ℂ).im ^ 2 := continuous_const.add (him.pow 2)
  have h0 : ∀ b : Circle, 1 + (b : ℂ).im ^ 2 ≠ 0 := fun b => by positivity
  exact Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    (((hre.mul hre.abs).div hd h0).prodMk ((continuous_const.mul him).div hd h0))) _

/-- On the right half the map is the inverse Cayley map of the height. -/
theorem sideCircle_of_nonneg {b : Circle} (hb : 0 ≤ (b : ℂ).re) :
    sideCircle b = heightCircle (b : ℂ).im := by
  refine Circle.ext (Complex.ext ?_ rfl)
  show (b : ℂ).re * |(b : ℂ).re| / _ = (1 - (b : ℂ).im ^ 2) / _
  rw [abs_of_nonneg hb]
  congr 1
  linarith [re_sq_add_im_sq b]

/-- On the left half it is the reflected one. -/
theorem sideCircle_of_nonpos {b : Circle} (hb : (b : ℂ).re ≤ 0) :
    sideCircle b = flipCircle (heightCircle (b : ℂ).im) := by
  refine Circle.ext (Complex.ext ?_ rfl)
  show (b : ℂ).re * |(b : ℂ).re| / _ = -((1 - (b : ℂ).im ^ 2) / _)
  rw [abs_of_nonpos hb, ← neg_div]
  congr 1
  linarith [re_sq_add_im_sq b]

/-- The points over the right half. -/
theorem sideCircle_eq_heightCircle_iff {b : Circle} {v : ℝ} (hv : |v| ≤ 1) :
    sideCircle b = heightCircle v ↔ v = (b : ℂ).im ∧ 0 ≤ (b : ℂ).re := by
  refine ⟨fun h => ?_, fun ⟨e, hb⟩ => e ▸ sideCircle_of_nonneg hb⟩
  rcases le_total 0 (b : ℂ).re with hb | hb
  · rw [sideCircle_of_nonneg hb] at h
    exact ⟨(isOpenEmbedding_heightCircle.injective h).symm, hb⟩
  · rw [sideCircle_of_nonpos hb] at h
    obtain ⟨e, h1⟩ := (heightCircle_eq_flip_heightCircle_iff hv (abs_im_le_one b)).1 h.symm
    have h0 : (b : ℂ).re ^ 2 = 0 := by
      have := re_sq_add_im_sq b
      rw [← sq_abs (b : ℂ).im, ← e, h1] at this
      linarith
    exact ⟨e, ((sq_eq_zero_iff).1 h0).ge⟩

/-- The points over the left half. -/
theorem sideCircle_eq_flip_iff {b : Circle} {v : ℝ} (hv : |v| ≤ 1) :
    sideCircle b = flipCircle (heightCircle v) ↔ v = (b : ℂ).im ∧ (b : ℂ).re ≤ 0 := by
  refine ⟨fun h => ?_, fun ⟨e, hb⟩ => e ▸ sideCircle_of_nonpos hb⟩
  rcases le_total (b : ℂ).re 0 with hb | hb
  · rw [sideCircle_of_nonpos hb] at h
    exact ⟨(isOpenEmbedding_heightCircle.injective
      (by simpa only [flipCircle_flipCircle] using congrArg flipCircle h)).symm, hb⟩
  · rw [sideCircle_of_nonneg hb] at h
    obtain ⟨e, h1⟩ := (heightCircle_eq_flip_heightCircle_iff (abs_im_le_one b) hv).1 h
    have h0 : (b : ℂ).re ^ 2 = 0 := by
      have := re_sq_add_im_sq b
      rw [← sq_abs (b : ℂ).im, h1] at this
      linarith
    exact ⟨e.symm, ((sq_eq_zero_iff).1 h0).le⟩

/-- The map is injective. -/
theorem sideCircle_injective : Injective sideCircle := by
  intro b b' h
  have key : ∀ {b b' : Circle}, 0 ≤ (b : ℂ).re → sideCircle b' = sideCircle b →
      (b' : ℂ).im = (b : ℂ).im ∧ 0 ≤ (b' : ℂ).re := fun {b b'} hb e => by
    rw [sideCircle_of_nonneg hb] at e
    obtain ⟨e1, e2⟩ := (sideCircle_eq_heightCircle_iff (abs_im_le_one b)).1 e
    exact ⟨e1.symm, e2⟩
  have key' : ∀ {b b' : Circle}, (b : ℂ).re ≤ 0 → sideCircle b' = sideCircle b →
      (b' : ℂ).im = (b : ℂ).im ∧ (b' : ℂ).re ≤ 0 := fun {b b'} hb e => by
    rw [sideCircle_of_nonpos hb] at e
    obtain ⟨e1, e2⟩ := (sideCircle_eq_flip_iff (abs_im_le_one b)).1 e
    exact ⟨e1.symm, e2⟩
  have h1 := re_sq_add_im_sq b
  have h2 := re_sq_add_im_sq b'
  rcases le_total 0 (b : ℂ).re with hb | hb
  · obtain ⟨e, hb'⟩ := key hb h.symm
    exact Circle.ext (Complex.ext ((pow_left_inj₀ hb hb' two_ne_zero).1 (by rw [e] at h2; linarith))
      e.symm)
  · obtain ⟨e, hb'⟩ := key' hb h.symm
    refine Circle.ext (Complex.ext ?_ e.symm)
    rw [← neg_inj]
    exact (pow_left_inj₀ (neg_nonneg.2 hb) (neg_nonneg.2 hb') two_ne_zero).1
      (by rw [e] at h2; rw [neg_sq, neg_sq]; linarith)

/-- Every point of the circle is a height on the right or on the left. -/
theorem exists_eq_heightCircle_or_flip (u : Circle) :
    ∃ v : ℝ, |v| ≤ 1 ∧ (u = heightCircle v ∨ u = flipCircle (heightCircle v)) := by
  have key : ∀ z : Circle, 0 ≤ (z : ℂ).re → ∃ v : ℝ, |v| ≤ 1 ∧ z = heightCircle v := by
    intro z hz
    obtain ⟨v, rfl⟩ : z ∈ range heightCircle :=
      range_heightCircle.symm.subset (show (z : ℂ).re ≠ -1 by linarith)
    refine ⟨v, ?_, rfl⟩
    rw [re_heightCircle, le_div_iff₀ (by positivity), zero_mul] at hz
    exact abs_le_one_iff_mul_self_le_one.2 (by linarith)
  rcases le_total 0 (u : ℂ).re with hu | hu
  · obtain ⟨v, hv, e⟩ := key u hu
    exact ⟨v, hv, Or.inl e⟩
  · obtain ⟨v, hv, e⟩ := key (flipCircle u) (by simpa using hu)
    exact ⟨v, hv, Or.inr (by rw [← e, flipCircle_flipCircle])⟩

end TopologicalFour.SolvableAlgebraic
