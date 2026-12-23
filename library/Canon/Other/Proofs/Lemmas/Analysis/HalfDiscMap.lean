import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The half disc as a disc with three marked boundary points

The Cayley map at a point `P` of the unit circle carries the real line onto the circle less `P`. For
real `α > 0` and `β` the map `z ↦ α * (2 z / (1 + z ^ 2)) + β` followed by this one is a
homeomorphism of the closed upper half disc onto the closed disc, conformal on the open one, that
carries `i` to `P` and the diameter onto the arc of the interval `(β - α, β + α)`.
-/

noncomputable section

open Complex Set Metric
open scoped ComplexConjugate ContDiff

namespace Canon

/-- The inverse Cayley map at a point `P` of the circle: the upper half plane goes to the disc and
infinity to `P`. -/
def lineToCircle (P u : ℂ) : ℂ := P * (u - I) / (u + I)

/-- The map of the upper half disc onto the disc. -/
def halfDiscMap (P : ℂ) (α β : ℝ) (z : ℂ) : ℂ :=
  P * (2 * α * z + (β - I) * (1 + z ^ 2)) / (2 * α * z + (β + I) * (1 + z ^ 2))

/-- The closed upper half disc. -/
def upperHalfBall : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

variable {P : ℂ}

/-- The denominator of the Cayley map does not vanish on the upper half plane. -/
lemma add_I_ne_zero {u : ℂ} (hu : 0 ≤ u.im) : u + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

/-- Upper half plane to disc and line to circle. -/
lemma norm_lineToCircle (hP : ‖P‖ = 1) {u : ℂ} (hu : 0 ≤ u.im) :
    (0 < u.im → ‖lineToCircle P u‖ < 1) ∧ (u.im = 0 → ‖lineToCircle P u‖ = 1) := by
  have h0 := norm_pos_iff.2 (add_I_ne_zero hu)
  have key : ‖u + I‖ ^ 2 - ‖u - I‖ ^ 2 = 4 * u.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
    ring
  rw [lineToCircle, norm_div, norm_mul, hP, one_mul, div_lt_one h0, div_eq_one_iff_eq h0.ne']
  exact ⟨fun h => by nlinarith [norm_nonneg (u - I)],
    fun h => by nlinarith [norm_nonneg (u - I)]⟩

/-- The point at infinity is not the image of a point. -/
lemma lineToCircle_ne (hP : ‖P‖ = 1) {u : ℂ} (hu : 0 ≤ u.im) : lineToCircle P u ≠ P := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  intro h
  rw [lineToCircle, div_eq_iff (add_I_ne_zero hu)] at h
  have := congrArg Complex.im (mul_left_cancel₀ hP0 h)
  simp at this
  linarith

/-- The Cayley map is one to one. -/
lemma lineToCircle_injective (hP : ‖P‖ = 1) {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    (h : lineToCircle P u = lineToCircle P v) : u = v := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  rw [lineToCircle, lineToCircle, div_eq_div_iff (add_I_ne_zero hu) (add_I_ne_zero hv),
    mul_assoc, mul_assoc] at h
  have h' := mul_left_cancel₀ hP0 h
  have h2 : (2 * I) * (u - v) = 0 := by linear_combination h'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by simp))

/-- Every point of the circle but `P` comes from the line. -/
lemma exists_lineToCircle_eq (hP : ‖P‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hne : ζ ≠ P) :
    ∃ x : ℝ, lineToCircle P x = ζ := by
  have hd : P - ζ ≠ 0 := sub_ne_zero.2 hne.symm
  set u := I * (P + ζ) / (P - ζ) with hudef
  have him : u.im = 0 := by
    have e : ∀ a b : ℂ, (I * (a + b) / (a - b)).im =
        (normSq a - normSq b) / normSq (a - b) := fun a b => by
      simp only [div_im, mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im,
        normSq_apply]
      ring
    rw [hudef, e, normSq_eq_norm_sq, normSq_eq_norm_sq, hP, hζ]
    simp
  refine ⟨u.re, ?_⟩
  rw [show ((u.re : ℝ) : ℂ) = u from Complex.ext rfl (by simp [him]), lineToCircle,
    div_eq_iff (add_I_ne_zero him.ge)]
  have e : u * (P - ζ) = I * (P + ζ) := div_mul_cancel₀ _ hd
  linear_combination e

/-- The derivative of the Cayley map does not vanish. -/
lemma hasDerivAt_lineToCircle (hP : ‖P‖ = 1) {u : ℂ} (hu : 0 ≤ u.im) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (lineToCircle P) d u := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  refine ⟨P * (2 * I) / (u + I) ^ 2, by simp [hP0, add_I_ne_zero hu], ?_⟩
  exact (((hasDerivAt_id u).sub_const I).const_mul P |>.div ((hasDerivAt_id u).add_const I)
    (add_I_ne_zero hu)).congr_deriv (by simp; ring)

/-- The Cayley map is smooth on the closed upper half plane. -/
lemma contDiffAt_lineToCircle {u : ℂ} (hu : 0 ≤ u.im) : ContDiffAt ℝ ∞ (lineToCircle P) u :=
  (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul
    ((contDiffAt_id.add contDiffAt_const).inv (add_I_ne_zero hu))

variable {α β : ℝ}

/-- The gap between denominator and numerator. -/
lemma normSq_halfDisc_gap (z : ℂ) :
    normSq (2 * α * z + (β + I) * (1 + z ^ 2)) - normSq (2 * α * z + (β - I) * (1 + z ^ 2)) =
      8 * α * (z.im * (1 - normSq z)) := by
  simp only [pow_two, normSq_apply, mul_im, mul_re, add_re, add_im, sub_re, sub_im, one_re, one_im,
    I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  ring

/-- The denominator does not vanish on the closed half disc. -/
lemma halfDisc_den_ne_zero (hα : 0 < α) {z : ℂ} (hz : z ∈ upperHalfBall) :
    2 * α * z + (β + I) * (1 + z ^ 2) ≠ 0 := by
  intro h
  have h1 : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz.1)
  have hg := normSq_halfDisc_gap (α := α) (β := β) z
  rw [h, map_zero] at hg
  have hb : 1 + z ^ 2 = 0 := by
    by_contra hb
    have hn : normSq (2 * α * z + (β - I) * (1 + z ^ 2)) = 4 * normSq (1 + z ^ 2) := by
      rw [show 2 * α * z + (β - I) * (1 + z ^ 2) = -(2 * I) * (1 + z ^ 2) by linear_combination h,
        map_mul]
      norm_num [normSq_neg]
    have := normSq_pos.2 hb
    nlinarith [mul_nonneg hz.2 (sub_nonneg.2 h1)]
  rw [hb, mul_zero, add_zero] at h
  have hz0 : z = 0 := (mul_eq_zero.1 h).resolve_left (by simp [hα.ne'])
  simp [hz0] at hb

/-- Where the half disc goes. -/
lemma norm_halfDiscMap (hP : ‖P‖ = 1) (hα : 0 < α) {z : ℂ} (hz : z ∈ upperHalfBall) :
    ‖halfDiscMap P α β z‖ ≤ 1 ∧ (0 < z.im → ‖z‖ < 1 → ‖halfDiscMap P α β z‖ < 1) ∧
      (z.im = 0 ∨ ‖z‖ = 1 → ‖halfDiscMap P α β z‖ = 1) := by
  have h0 := norm_pos_iff.2 (halfDisc_den_ne_zero (β := β) hα hz)
  have hg := normSq_halfDisc_gap (α := α) (β := β) z
  simp only [normSq_eq_norm_sq] at hg
  have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
  have h2 : (0 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [halfDiscMap, norm_div, norm_mul, hP, one_mul, div_le_one h0, div_lt_one h0,
    div_eq_one_iff_eq h0.ne']
  refine ⟨?_, fun hi hn => ?_, fun h => ?_⟩
  · nlinarith [norm_nonneg (2 * α * z + (β - I) * (1 + z ^ 2)),
      mul_nonneg hα.le (mul_nonneg hz.2 h2)]
  · have h3 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg (2 * α * z + (β - I) * (1 + z ^ 2)), mul_pos hα (mul_pos hi h3)]
  · have h4 : z.im * (1 - ‖z‖ ^ 2) = 0 := by rcases h with h | h <;> simp [h]
    rw [h4] at hg
    nlinarith [norm_nonneg (2 * α * z + (β - I) * (1 + z ^ 2))]

/-- The map is one to one on the closed half disc. -/
lemma injOn_halfDiscMap (hP : ‖P‖ = 1) (hα : 0 < α) :
    InjOn (halfDiscMap P α β) upperHalfBall := by
  intro z hz w hw h
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  rw [halfDiscMap, halfDiscMap, div_eq_div_iff (halfDisc_den_ne_zero hα hz)
    (halfDisc_den_ne_zero hα hw)] at h
  have h' := mul_left_cancel₀ hP0 (a := P)
    (b := (2 * α * z + (β - I) * (1 + z ^ 2)) * (2 * α * w + (β + I) * (1 + w ^ 2)))
    (c := (2 * α * w + (β - I) * (1 + w ^ 2)) * (2 * α * z + (β + I) * (1 + z ^ 2)))
    (by linear_combination h)
  have h2 : (4 * I * α) * ((z - w) * (1 - z * w)) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by simp [hα.ne'])) with h3 | h3
  · exact sub_eq_zero.1 h3
  have hzw : z * w = 1 := (sub_eq_zero.1 h3).symm
  have hn : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, hzw, norm_one]
  have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz.1)
    (by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.1 hw.1])
  have hconj : w = conj z := by
    refine mul_left_cancel₀ (fun h => by simp [h] at hzw) (hzw.trans ?_)
    rw [mul_conj, normSq_eq_norm_sq, hz1]
    simp
  have him : z.im = 0 := le_antisymm (by
    have := hw.2
    rw [hconj] at this
    simpa using this) hz.2
  rw [hconj]
  exact Complex.ext rfl (by simp [him])

/-- The map is onto the closed disc. -/
lemma exists_halfDiscMap_eq (hP : ‖P‖ = 1) (hα : 0 < α) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    ∃ z ∈ upperHalfBall, halfDiscMap P α β z = ξ := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have hη : ‖ξ / P‖ ≤ 1 := by rwa [norm_div, hP, div_one]
  set η := ξ / P with hηdef
  set B := β * (1 - η) - I * (1 + η)
  have key : ∀ z ∈ upperHalfBall, 2 * α * (1 - η) * z + B * (1 + z ^ 2) = 0 →
      halfDiscMap P α β z = ξ := fun z hz h => by
    rw [halfDiscMap, div_eq_iff (halfDisc_den_ne_zero hα hz)]
    have hξη : ξ = η * P := (div_mul_cancel₀ ξ hP0).symm
    rw [hξη]
    linear_combination P * h
  by_cases hB : B = 0
  · have h0 : (0 : ℂ) ∈ upperHalfBall :=
      ⟨mem_closedBall_self zero_le_one, show 0 ≤ (0 : ℂ).im from le_of_eq (by simp)⟩
    exact ⟨0, h0, key 0 h0 (by simp [hB])⟩
  set A := 2 * α * (1 - η)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (A ^ 2 - 4 * B ^ 2)
  have hz₀ : ∀ z : ℂ, z = (-A + r) / (2 * B) → A * z + B * (1 + z ^ 2) = 0 := fun z hz => by
    rw [hz]
    field_simp
    linear_combination -hr
  obtain ⟨z, hz, hzle⟩ : ∃ z : ℂ, A * z + B * (1 + z ^ 2) = 0 ∧ ‖z‖ ≤ 1 := by
    have h0 := hz₀ _ rfl
    generalize (-A + r) / (2 * B) = w at h0
    have hw0 : w ≠ 0 := fun h => hB (by simpa [h] using h0)
    rcases le_total ‖w‖ 1 with h | h
    · exact ⟨w, h0, h⟩
    · refine ⟨w⁻¹, ?_, by rw [norm_inv]; exact inv_le_one_of_one_le₀ h⟩
      field_simp
      linear_combination h0
  rcases le_or_gt 0 z.im with him | him
  · exact ⟨z, ⟨mem_closedBall_zero_iff.2 hzle, him⟩, key z ⟨mem_closedBall_zero_iff.2 hzle, him⟩ hz⟩
  rcases hzle.lt_or_eq with hlt | heq
  · exfalso
    have e : 2 * α * z + (β - I) * (1 + z ^ 2) = η * (2 * α * z + (β + I) * (1 + z ^ 2)) := by
      linear_combination hz
    have hg := normSq_halfDisc_gap (α := α) (β := β) z
    rw [e, map_mul] at hg
    have h1 : normSq η ≤ 1 := by rw [normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hη
    have h2 : normSq z < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    nlinarith [normSq_nonneg (2 * α * z + (β + I) * (1 + z ^ 2)),
      mul_pos hα (mul_pos (neg_pos.2 him) (sub_pos.2 h2))]
  · have hmem : conj z ∈ upperHalfBall :=
      ⟨by rw [mem_closedBall_zero_iff, norm_conj]; exact heq.le, by simpa using him.le⟩
    refine ⟨conj z, hmem, key _ hmem ?_⟩
    have hz0 : z ≠ 0 := fun h => by simp [h] at heq
    have hinv : conj z = z⁻¹ := by
      refine mul_left_cancel₀ hz0 ?_
      rw [mul_conj, normSq_eq_norm_sq, heq, mul_inv_cancel₀ hz0]
      simp
    rw [hinv]
    field_simp
    linear_combination hz

/-- In the coordinate of the line the map is affine after `z ↦ 2 z / (1 + z ^ 2)`. -/
lemma halfDiscMap_eq_lineToCircle {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) :
    halfDiscMap P α β z = lineToCircle P (α * (2 * z / (1 + z ^ 2)) + β) := by
  rw [lineToCircle, show (α : ℂ) * (2 * z / (1 + z ^ 2)) + β - I =
      (2 * α * z + (β - I) * (1 + z ^ 2)) / (1 + z ^ 2) by field_simp; ring,
    show (α : ℂ) * (2 * z / (1 + z ^ 2)) + β + I =
      (2 * α * z + (β + I) * (1 + z ^ 2)) / (1 + z ^ 2) by field_simp; ring,
    ← mul_div_assoc, div_div_div_cancel_right₀ hz, halfDiscMap]

/-- The top of the half disc goes to `P`. -/
lemma halfDiscMap_I (hα : 0 < α) : halfDiscMap P α β I = P := by
  have : (2 * α * I : ℂ) ≠ 0 := by simp [hα.ne']
  rw [halfDiscMap]
  simp only [I_sq, add_neg_cancel, mul_zero, add_zero]
  exact mul_div_cancel_right₀ P this

/-- The derivative does not vanish off the ends of the diameter. -/
lemma hasDerivAt_halfDiscMap (hP : ‖P‖ = 1) (hα : 0 < α) {z : ℂ} (hz : z ∈ upperHalfBall)
    (hne : 1 - z ^ 2 ≠ 0) : ∃ d, d ≠ 0 ∧ HasDerivAt (halfDiscMap P α β) d z := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have hd := halfDisc_den_ne_zero (β := β) hα hz
  refine ⟨P * (4 * I * α * (1 - z ^ 2)) / (2 * α * z + (β + I) * (1 + z ^ 2)) ^ 2,
    div_ne_zero (by simp [hP0, hα.ne', hne]) (pow_ne_zero _ hd), ?_⟩
  have hb : ∀ c : ℂ, HasDerivAt (fun w : ℂ => 2 * α * w + c * (1 + w ^ 2))
      (2 * α + c * (2 * z)) z := fun c =>
    (((hasDerivAt_id z).const_mul (2 * α : ℂ)).add
      ((((hasDerivAt_id z).fun_pow 2).const_add 1).const_mul c)).congr_deriv (by simp)
  exact (((hb (β - I)).const_mul P).div (hb (β + I)) hd).congr_deriv (by ring)

/-- The map is smooth on the closed half disc. -/
lemma contDiffAt_halfDiscMap (hα : 0 < α) {z : ℂ} (hz : z ∈ upperHalfBall) :
    ContDiffAt ℝ ∞ (halfDiscMap P α β) z := by
  have h : ∀ c : ℂ, ContDiffAt ℝ ∞ (fun w : ℂ => 2 * α * w + c * (1 + w ^ 2)) z := fun c =>
    (contDiffAt_const.mul contDiffAt_id).add
      (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.pow 2)))
  exact (contDiffAt_const.mul (h (β - I))).mul ((h (β + I)).inv (halfDisc_den_ne_zero hα hz))

/-- The map is continuous on the closed half disc. -/
lemma continuousOn_halfDiscMap (hα : 0 < α) :
    ContinuousOn (halfDiscMap P α β) upperHalfBall :=
  fun _ hz => (contDiffAt_halfDiscMap hα hz).continuousAt.continuousWithinAt

end Canon
