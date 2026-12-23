/-
The reflections of the multiplication tangle in the two axes.
-/
import Canon.Lemmas.Planar.MultiplicationTangle

/-!
# Reflections of the multiplication tangle

The picture of the multiplication `1`-tangle is symmetric in both axes. The two marked points of
each disc divide its circle into a left and a right half, which the reflection in the imaginary axis
exchanges. The reflection in the real axis exchanges the two internal discs.

## Main definitions

* `PlanarAlgebra.MulPicture.halfCircle`: the left or the right half of a circle.
* `PlanarAlgebra.MulPicture.axisReflection`: the reflection in the imaginary axis.

## Main results

* `PlanarAlgebra.MulPicture.exists_halfCircle_eq`: a half circle is an interval between the marked
  points.
* `PlanarAlgebra.MulPicture.halfCircle_subset_closure_iff`: the region next to it.
* `PlanarAlgebra.MulPicture.image_conj_disc`, `PlanarAlgebra.MulPicture.image_conj_support`: the
  reflection in the real axis.
-/

open Set Complex Metric PlanarCurve

namespace PlanarAlgebra.MulPicture

/-! ### The reflection in the imaginary axis -/

/-- The right half of the circle of the disc `i` for `r = true`, and its left half for
`r = false`. -/
def halfCircle (r : Bool) (i : Fin 3) : Set ℂ :=
  {z | z ∈ mulChart i '' sphere 0 1 ∧ if r then 0 < z.re else z.re < 0}

/-- The reflection in the imaginary axis. -/
noncomputable def axisReflection : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)

/-- The reflection in the imaginary axis is an involution. -/
theorem mem_image_axisReflection {A : Set ℂ} {z : ℂ} :
    z ∈ axisReflection '' A ↔ axisReflection z ∈ A := by
  have h : ∀ w, axisReflection (axisReflection w) = w := fun w => by
    apply Complex.ext <;> simp [axisReflection]
  exact ⟨fun ⟨w, hw, e⟩ => e ▸ (h w).symm ▸ hw, fun hz => ⟨_, hz, h z⟩⟩

/-- The reflection in the imaginary axis preserves the circles with their marked points. -/
theorem image_circle (i : Fin 3) : axisReflection '' (mulChart i '' sphere 0 1 \ ↑(mulMarks i)) =
    mulChart i '' sphere 0 1 \ ↑(mulMarks i) := by
  ext z
  have hre : (axisReflection z).re = -z.re := by simp [axisReflection]
  have him : (axisReflection z).im = z.im := by simp [axisReflection]
  have h0 : ∀ {w : ℂ}, w ∈ mulMarks i → w.re = 0 := fun hw => by
    obtain ⟨x, -, rfl⟩ := exists_mulEnd_of_mem_mulMarks hw
    exact axisPt_re _
  have hm : axisReflection z ∈ mulMarks i ↔ z ∈ mulMarks i := by
    have e : z.re = 0 → axisReflection z = z := fun h => Complex.ext (by rw [hre, h, neg_zero]) him
    refine ⟨fun h => ?_, fun h => (e (h0 h)).symm ▸ h⟩
    have := h0 h
    rwa [e (by linarith)] at h
  rw [mem_image_axisReflection, Set.mem_sdiff, Set.mem_sdiff, mem_mulChart_sphere_iff,
    mem_mulChart_sphere_iff, hre, him, neg_sq, Finset.mem_coe, Finset.mem_coe, hm]

/-- The right half of a circle is the mirror image of its left half. -/
theorem image_mulStar (i : Fin 3) : axisReflection '' mulStar i = halfCircle true i := by
  ext z
  have hre : (axisReflection z).re = -z.re := by simp [axisReflection]
  have him : (axisReflection z).im = z.im := by simp [axisReflection]
  rw [mem_image_axisReflection, mulStar_eq]
  simp only [halfCircle, mem_ofPred_eq, mem_mulChart_sphere_iff, hre, him, neg_sq, if_true,
    neg_lt_zero]

/-- The two halves of a circle are the intervals between its marked points. -/
theorem exists_halfCircle_eq (r : Bool) (i : Fin 3) :
    ∃ z ∈ mulChart i '' sphere 0 1 \ ↑(mulMarks i),
      halfCircle r i = connectedComponentIn (mulChart i '' sphere 0 1 \ ↑(mulMarks i)) z := by
  cases r
  · refine ⟨leftPt i, leftPt_mem i, ?_⟩
    rw [← mulStar, mulStar_eq]
    simp [halfCircle]
  · refine ⟨axisReflection (leftPt i), image_circle i ▸ mem_image_of_mem _ (leftPt_mem i), ?_⟩
    rw [← image_mulStar, mulStar, axisReflection.image_connectedComponentIn (leftPt_mem i),
      image_circle]

/-- The right halves of the circles lie next to the right region, and the left halves do not. -/
theorem halfCircle_subset_closure_iff (r : Bool) (i : Fin 3) :
    halfCircle r i ⊆ closure (mulSide 1) ↔ r = true := by
  cases r
  · refine iff_of_false (fun h => ?_) Bool.false_ne_true
    have h1 : leftPt i ∈ halfCircle false i := ⟨(leftPt_mem i).1, by simpa using leftPt_re_neg i⟩
    have h2 : closure (mulSide 1) ⊆ {z : ℂ | 0 ≤ z.re} :=
      closure_minimal (fun z hz => by simpa using hz.2.1.le)
        (isClosed_le continuous_const Complex.continuous_re)
    exact (leftPt_re_neg i).not_ge (h2 (h h1))
  · refine iff_of_true ?_ rfl
    have h : axisReflection '' mulSide (-1) = mulSide 1 := by
      ext z
      rw [mem_image_axisReflection]
      simp [mulSide, axisReflection]
    rw [← image_mulStar, ← h, ← axisReflection.image_closure]
    exact image_mono (mulStar_subset_closure i)

/-! ### The reflection in the real axis -/

/-- A point lies in the mirror image of a set under the reflection in the real axis when its mirror
image lies in the set. -/
theorem mem_image_conj {A : Set ℂ} {z : ℂ} :
    z ∈ Complex.conjCLE.toHomeomorph '' A ↔ starRingEnd ℂ z ∈ A :=
  ⟨fun ⟨w, hw, e⟩ => by rw [← e]; simpa using hw, fun hz => ⟨_, hz, by simp⟩⟩

/-- The reflection in the real axis exchanges the two internal discs of the multiplication tangle,
with their marked points and their stars. -/
theorem image_conj_disc (i : Fin 3) :
    Complex.conjCLE.toHomeomorph '' (mulChart i '' closedBall 0 1) =
        mulChart (renumberIdx swapDiscs i) '' closedBall 0 1 ∧
      Complex.conjCLE.toHomeomorph '' ↑(mulMarks i) = ↑(mulMarks (renumberIdx swapDiscs i)) ∧
      Complex.conjCLE.toHomeomorph '' mulStar i = mulStar (renumberIdx swapDiscs i) := by
  have hc : mulCentre (renumberIdx swapDiscs i) = -mulCentre i := by
    fin_cases i
    · simp [renumberIdx, mulCentre]
    · simp [renumberIdx_swapDiscs_one, mulCentre]
      norm_num
    · simp [renumberIdx_swapDiscs_two, mulCentre]
      norm_num
  have hs : mulScale (renumberIdx swapDiscs i) = mulScale i := by
    fin_cases i
    · simp [renumberIdx, mulScale]
    · simp [renumberIdx_swapDiscs_one, mulScale]
    · simp [renumberIdx_swapDiscs_two, mulScale]
  have hd : ∀ j : Fin 3, mulChart j '' closedBall 0 1 =
      closedBall (axisPt (mulCentre j)) (1 / mulScale j) := fun j => by
    fin_cases j
    · simp [mulChart, mulCentre, mulScale, axisPt]
    · simp [mulChart, mulCentre, mulScale, quarterAt_image_closedBall]
    · simp [mulChart, mulCentre, mulScale, quarterAt_image_closedBall]
  have hm : ∀ (j : Fin 3) (z : ℂ), z ∈ mulMarks j ↔ z ∈ mulChart j '' sphere 0 1 ∧ z.re = 0 :=
    fun j z => by
      refine ⟨fun h => ⟨mulDiagram.marks_sub j h, ?_⟩, fun h => mem_mulMarks_of_re_eq_zero h.1 h.2⟩
      obtain ⟨x, -, rfl⟩ := exists_mulEnd_of_mem_mulMarks h
      exact axisPt_re _
  refine ⟨?_, ?_, ?_⟩
  · ext z
    have h1 : starRingEnd ℂ z - axisPt (mulCentre i) =
        starRingEnd ℂ (z - axisPt (-mulCentre i)) := by
      apply Complex.ext <;> simp [axisPt, sub_eq_add_neg]
    rw [mem_image_conj, hd, hd, hc, hs, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm,
      h1, RCLike.norm_conj]
  · ext z
    rw [mem_image_conj, Finset.mem_coe, Finset.mem_coe, hm, hm]
    simp only [mem_mulChart_sphere_iff, Complex.conj_re, Complex.conj_im, hc, hs]
    rw [show (-z.im - mulCentre i) ^ 2 = (z.im - -mulCentre i) ^ 2 by ring]
  · ext z
    rw [mem_image_conj, mulStar_eq, mulStar_eq]
    simp only [mem_ofPred_eq, mem_mulChart_sphere_iff, Complex.conj_re, Complex.conj_im, hc, hs]
    rw [show (-z.im - mulCentre i) ^ 2 = (z.im - -mulCentre i) ^ 2 by ring]

/-- The reflection in the real axis preserves the strings and the regions of the multiplication
tangle. -/
theorem image_conj_support : Complex.conjCLE.toHomeomorph '' mulCurves.support = mulCurves.support ∧
    Complex.conjCLE.toHomeomorph '' mulSide 1 = mulSide 1 := by
  constructor
  · ext z
    rw [mem_image_conj, mem_mulCurves_support, mem_mulCurves_support, Complex.conj_re,
      Complex.conj_im]
    refine and_congr_right fun _ => (Equiv.subLeft (2 : Fin 3)).exists_congr fun a => ?_
    have h1 : mulBot (2 - a) = -mulTop a := by
      fin_cases a <;> simp [mulBot, mulTop] <;> norm_num
    have h2 : mulTop (2 - a) = -mulBot a := by
      fin_cases a <;> simp [mulBot, mulTop] <;> norm_num
    rw [Equiv.subLeft_apply, h1, h2, mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  · ext z
    rw [mem_image_conj]
    simp only [mulSide, mem_ofPred_eq, Complex.conj_re, Complex.conj_im]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨by linarith, h2, by linarith, by linarith⟩

end PlanarAlgebra.MulPicture
