/-
The perturbed energy of maps of the round sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Energy
import Canon.Lemmas.Riemannian.Elliptisation.GaussBonnetSphere
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The perturbed energy of maps of the sphere

The sphere is read on the plane with the density `4 / (1 + |z|²)²` of its round area.  For `1 ≤ a`
the perturbed energy of a map integrates `((1 + 2 e)^a - 1) / (2 a)`, where `e` is the energy
density against the round area; at `a = 1` this is the energy.  It increases with `a`, lies above
its tangents in `a` to the right, and lies above its tangents in `e`.  The derivative in `a`
controls `(1 + 2 e)^a log (1 + 2 e)`, which is what makes critical maps of bounded derivative in
`a` behave like harmonic maps as `a` tends to one.

## Main definitions

* `Riemannian.Width.roundDensity`, `Riemannian.Width.roundEnergyDensity`.
* `Riemannian.Width.perturb`, `Riemannian.Width.perturbDeriv`,
  `Riemannian.Width.perturbedEnergy`.

## Main results

* `Riemannian.Width.add_mul_perturbDeriv_le`, `Riemannian.Width.add_mul_le_perturb`: tangents.
* `Riemannian.Width.rpow_mul_log_eq`: the entropy in terms of the derivative in `a`.
* `Riemannian.Width.meanDensity_inv`: conformal invariance under inversion.
-/

open Complex MeasureTheory Set
open StableMappingClass.Moduli

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

/-- The area density of the round sphere in stereographic coordinates. -/
def roundDensity (z : ℂ) : ℝ :=
  4 / (1 + normSq z) ^ 2

/-- The round density is positive. -/
theorem roundDensity_pos (z : ℂ) : 0 < roundDensity z := by
  have := normSq_nonneg z
  unfold roundDensity
  positivity

/-- The round density is continuous. -/
theorem continuous_roundDensity : Continuous roundDensity := by
  refine continuous_const.div ((continuous_const.add continuous_normSq).pow 2) fun z => ?_
  have := normSq_nonneg z
  positivity

/-- The round density transforms under inversion like the density of an area. -/
theorem roundDensity_inv {z : ℂ} (hz : z ≠ 0) :
    roundDensity z⁻¹ = normSq z ^ 2 * roundDensity z := by
  have h0 : 0 < normSq z := normSq_pos.2 hz
  rw [roundDensity, roundDensity, normSq_inv]
  field_simp
  ring

/-- The perturbation `((1 + 2 e)^a - 1) / (2 a)` of `e`. -/
def perturb (a e : ℝ) : ℝ :=
  ((1 + 2 * e) ^ a - 1) / (2 * a)

/-- The derivative of `perturb` in `a`. -/
def perturbDeriv (a e : ℝ) : ℝ :=
  ((1 + 2 * e) ^ a * (a * Real.log (1 + 2 * e)) - ((1 + 2 * e) ^ a - 1)) / (2 * a ^ 2)

variable {a a' e e' : ℝ}

/-- At `a = 1` nothing is perturbed. -/
@[simp] theorem perturb_one (e : ℝ) : perturb 1 e = e := by
  simp [perturb]

/-- A point of zero energy density contributes nothing. -/
@[simp] theorem perturb_zero (a : ℝ) : perturb a 0 = 0 := by
  simp [perturb]

/-- The derivative in `a`. -/
theorem hasDerivAt_perturb_left (ha : a ≠ 0) (he : 0 ≤ e) :
    HasDerivAt (fun b => perturb b e) (perturbDeriv a e) a := by
  have h := (((hasDerivAt_id a).const_rpow (by linarith : (0 : ℝ) < 1 + 2 * e)).sub_const 1).div
    ((hasDerivAt_id a).const_mul 2) (mul_ne_zero two_ne_zero ha)
  refine h.congr_deriv ?_
  simp only [perturbDeriv, id]
  field_simp

/-- The entropy term in terms of the perturbation and its derivative in `a`. -/
theorem rpow_mul_log_eq (ha : a ≠ 0) (e : ℝ) :
    (1 + 2 * e) ^ a * Real.log (1 + 2 * e) = 2 * a * perturbDeriv a e + 2 * perturb a e := by
  unfold perturb perturbDeriv
  field_simp
  ring

/-- The derivative in `a` is non-negative. -/
theorem perturbDeriv_nonneg (he : 0 ≤ e) : 0 ≤ perturbDeriv a e := by
  have h0 : (0 : ℝ) < 1 + 2 * e := by linarith
  refine div_nonneg ?_ (by positivity)
  rw [Real.rpow_def_of_pos h0, mul_comm (Real.log _) a]
  set x := a * Real.log (1 + 2 * e)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  nlinarith

/-- The perturbation lies above its tangents in `a`, to the right of the point of contact. -/
theorem add_mul_perturbDeriv_le (ha : 0 < a) (h : a ≤ a') (he : 0 ≤ e) :
    perturb a e + (a' - a) * perturbDeriv a e ≤ perturb a' e := by
  have h0 : (0 : ℝ) < 1 + 2 * e := by linarith
  have hL : 0 ≤ Real.log (1 + 2 * e) := Real.log_nonneg (by linarith)
  have ha' : 0 < a' := ha.trans_le h
  simp only [perturb, perturbDeriv, Real.rpow_def_of_pos h0]
  set L := Real.log (1 + 2 * e)
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ a' = a + d := ⟨a' - a, by linarith, by ring⟩
  rw [show L * (a + d) = L * a + L * d by ring, Real.exp_add, add_sub_cancel_left]
  have hx : 0 ≤ L * a := mul_nonneg hL ha.le
  have hE := Real.quadratic_le_exp_of_nonneg (mul_nonneg hL hd)
  have hX := Real.quadratic_le_exp_of_nonneg hx
  have hpos := Real.exp_pos (L * a)
  set X := Real.exp (L * a)
  set D := Real.exp (L * d)
  have hkey : 1 ≤ X * (1 - L * a + (L * a) ^ 2 / 2) := by
    have h1 : 0 ≤ 1 - L * a + (L * a) ^ 2 / 2 := by nlinarith [sq_nonneg (L * a - 1)]
    nlinarith [mul_le_mul_of_nonneg_right hX h1, pow_nonneg hx 4]
  have hmain : (a + d) * a * (X - 1) + (a + d) * d * (X * (a * L) - (X - 1)) ≤
      a ^ 2 * (X * D - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg a) hpos.le),
      mul_le_mul_of_nonneg_left hkey (sq_nonneg d)]
  rw [← sub_nonneg,
    show (X * D - 1) / (2 * (a + d)) -
        ((X - 1) / (2 * a) + d * ((X * (a * L) - (X - 1)) / (2 * a ^ 2))) =
      (a ^ 2 * (X * D - 1) - ((a + d) * a * (X - 1) + (a + d) * d * (X * (a * L) - (X - 1)))) /
        (2 * a ^ 2 * (a + d)) by field_simp]
  exact div_nonneg (sub_nonneg.2 hmain) (by positivity)

/-- The perturbation increases with `a`. -/
theorem perturb_mono (ha : 0 < a) (h : a ≤ a') (he : 0 ≤ e) : perturb a e ≤ perturb a' e := by
  linarith [add_mul_perturbDeriv_le ha h he, mul_nonneg (sub_nonneg.2 h)
    (perturbDeriv_nonneg (a := a) he)]

/-- The perturbation is at least the unperturbed density. -/
theorem le_perturb (ha : 1 ≤ a) (he : 0 ≤ e) : e ≤ perturb a e :=
  (perturb_one e).symm.trans_le (perturb_mono one_pos ha he)

/-- The perturbation lies above its tangents in `e`; their slope is `(1 + 2 e)^(a - 1)`. -/
theorem add_mul_le_perturb (ha : 1 ≤ a) (he : 0 ≤ e) (he' : 0 ≤ e') :
    perturb a e + (1 + 2 * e) ^ (a - 1) * (e' - e) ≤ perturb a e' := by
  have h0 : (0 : ℝ) < 1 + 2 * e := by linarith
  have hb := one_add_mul_self_le_rpow_one_add (s := 2 * (e' - e) / (1 + 2 * e))
    (by rw [le_div_iff₀ h0]; linarith) ha
  rw [show 1 + 2 * (e' - e) / (1 + 2 * e) = (1 + 2 * e') / (1 + 2 * e) by field_simp; ring,
    Real.div_rpow (by linarith) h0.le, le_div_iff₀ (Real.rpow_pos_of_pos h0 a)] at hb
  rw [perturb, perturb, Real.rpow_sub_one h0.ne', ← sub_nonneg,
    show ((1 + 2 * e') ^ a - 1) / (2 * a) -
        (((1 + 2 * e) ^ a - 1) / (2 * a) + (1 + 2 * e) ^ a / (1 + 2 * e) * (e' - e)) =
      ((1 + 2 * e') ^ a - (1 + a * (2 * (e' - e) / (1 + 2 * e))) * (1 + 2 * e) ^ a) / (2 * a) by
        field_simp; ring]
  exact div_nonneg (sub_nonneg.2 hb) (by linarith)

/-- The perturbation is at most the tangent slope times `e`. -/
theorem perturb_le_rpow_mul (ha : 1 ≤ a) (he : 0 ≤ e) :
    perturb a e ≤ (1 + 2 * e) ^ (a - 1) * e := by
  linarith [add_mul_le_perturb ha he (e' := 0) le_rfl, perturb_zero a]

/-- The tangent slope times `e` exceeds the perturbation by little when `a` is close to one. -/
theorem rpow_mul_sub_perturb_le (ha : 1 ≤ a) (he : 0 ≤ e) :
    (1 + 2 * e) ^ (a - 1) * e - perturb a e ≤ (a - 1) * (perturb a e + 1 / 2) := by
  have h0 : (0 : ℝ) < 1 + 2 * e := by linarith
  have h1 : 1 ≤ (1 + 2 * e) ^ (a - 1) := Real.one_le_rpow (by linarith) (by linarith)
  have h2 : perturb a e * (2 * a) = (1 + 2 * e) ^ a - 1 := by
    rw [perturb, div_mul_cancel₀ _ (by positivity)]
  have h3 : (1 + 2 * e) ^ a = (1 + 2 * e) ^ (a - 1) * (1 + 2 * e) := by
    rw [Real.rpow_sub_one h0.ne', div_mul_cancel₀ _ h0.ne']
  nlinarith

/-- The tangent slope is close to one where the entropy is small. -/
theorem mul_rpow_sub_one_le (ha : 1 ≤ a) (he : 0 ≤ e) :
    e * ((1 + 2 * e) ^ (a - 1) - 1) ≤ (a - 1) * ((1 + 2 * e) ^ a * Real.log (1 + 2 * e)) := by
  have h0 : (0 : ℝ) < 1 + 2 * e := by linarith
  have hL : 0 ≤ Real.log (1 + 2 * e) := Real.log_nonneg (by linarith)
  have hsplit : (1 + 2 * e) ^ a = (1 + 2 * e) ^ (a - 1) * (1 + 2 * e) := by
    rw [Real.rpow_sub_one h0.ne', div_mul_cancel₀ _ h0.ne']
  rw [hsplit, Real.rpow_def_of_pos h0]
  set L := Real.log (1 + 2 * e)
  have hy : 0 ≤ L * (a - 1) := mul_nonneg hL (by linarith)
  set X := Real.exp (L * (a - 1)) with hX
  have h : X - 1 ≤ X * (L * (a - 1)) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(L * (a - 1))))
      (Real.exp_nonneg (L * (a - 1)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    rw [hX]
    linarith
  have h4 : 0 ≤ X * (L * (a - 1)) := mul_nonneg (Real.exp_nonneg _) hy
  nlinarith [mul_le_mul_of_nonneg_left h he]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ}

variable (G) in
/-- The energy density against the round area. -/
def roundEnergyDensity (u : ℂ → E) (z : ℂ) : ℝ :=
  meanDensity G u z / roundDensity z

variable (G) in
/-- The perturbed energy of a map of the sphere. -/
def perturbedEnergy (a : ℝ) (u : ℂ → E) : ℝ :=
  ∫ z, roundDensity z * perturb a (roundEnergyDensity G u z)

/-- The unperturbed energy is the energy. -/
theorem perturbedEnergy_one (u : ℂ → E) : perturbedEnergy G 1 u = energy G u :=
  integral_congr_ae (Filter.Eventually.of_forall fun z => by
    simp [roundEnergyDensity, mul_div_cancel₀ _ (roundDensity_pos z).ne'])

/-- The energy density against the round area is non-negative. -/
theorem roundEnergyDensity_nonneg (hp : ∀ x v, 0 ≤ G x v v) (u : ℂ → E) (z : ℂ) :
    0 ≤ roundEnergyDensity G u z :=
  div_nonneg (meanDensity_nonneg hp u z) (roundDensity_pos z).le

/-- **Inversion preserves the energy density.** -/
theorem meanDensity_inv (hs : ∀ x v w, G x v w = G x w v) {u : ℂ → E} {z : ℂ} (hz : z ≠ 0)
    (hu : DifferentiableAt ℝ u z⁻¹) :
    meanDensity G u z⁻¹ = normSq z ^ 2 * meanDensity G (fun w => u w⁻¹) z := by
  have hd := hasDerivAt_inv (𝕜 := ℂ) hz
  have hf : fderiv ℝ (fun w : ℂ => w⁻¹) z =
      (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ :=
    (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  have hw : wirtinger (fun w : ℂ => w⁻¹) z = -(z ^ 2)⁻¹ := by
    apply Complex.ext <;> simp [wirtinger, hf]
  have hwb : wirtingerBar (fun w : ℂ => w⁻¹) z = 0 := by
    apply Complex.ext <;> simp [wirtingerBar, hf]
  have hn : 0 < normSq z := normSq_pos.2 hz
  have h := meanDensity_mul_det (G := G) hs (u := u) (e := fun w : ℂ => w⁻¹) (z := z) hu
    (hd.hasFDerivAt.restrictScalars ℝ).differentiableAt
    (by rw [hw, hwb, normSq_neg, normSq_inv, map_pow, map_zero]; positivity)
  rw [hwb, zero_div, twist_zero, det_fderiv, hw, hwb, normSq_neg, normSq_inv, map_pow, map_zero,
    sub_zero] at h
  rw [show (u ∘ fun w : ℂ => w⁻¹) = fun w => u w⁻¹ from rfl] at h
  rw [← h]
  field_simp

/-- The energy density against the round area does not depend on the chart. -/
theorem roundEnergyDensity_inv (hs : ∀ x v w, G x v w = G x w v) {u : ℂ → E} {z : ℂ} (hz : z ≠ 0)
    (hu : DifferentiableAt ℝ u z⁻¹) :
    roundEnergyDensity G (fun w => u w⁻¹) z = roundEnergyDensity G u z⁻¹ := by
  have hn : 0 < normSq z := normSq_pos.2 hz
  rw [roundEnergyDensity, roundEnergyDensity, meanDensity_inv hs hz hu, roundDensity_inv hz]
  field_simp

/-- The round area is finite. -/
theorem integrable_roundDensity : Integrable roundDensity := by
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (r := 4) (by simp; norm_num)).const_mul 4
    |>.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [roundDensity, normSq_eq_norm_sq]
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, div_eq_mul_inv]

/-- A bounded measurable density gives an integrable perturbed energy. -/
theorem integrable_perturb {e : ℂ → ℝ} {B : ℝ} (ha : 1 ≤ a) (hm : AEStronglyMeasurable e volume)
    (he : ∀ z, 0 ≤ e z) (hB : ∀ z, e z ≤ B) :
    Integrable fun z => roundDensity z * perturb a (e z) := by
  refine (integrable_roundDensity.mul_const ((1 + 2 * B) ^ (a - 1) * B)).mono' ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · refine continuous_roundDensity.aestronglyMeasurable.mul ?_
    have hc : Continuous fun x : ℝ => perturb a x :=
      (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
        fun _ => Or.inr (by linarith)).sub continuous_const).div_const _
    exact hc.comp_aestronglyMeasurable hm
  · have h0 := le_perturb ha (he z)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (roundDensity_pos z).le ((he z).trans h0))]
    refine mul_le_mul_of_nonneg_left ((perturb_le_rpow_mul ha (he z)).trans ?_)
      (roundDensity_pos z).le
    have h1 : (0 : ℝ) ≤ 1 + 2 * B := by linarith [he z, hB z]
    exact mul_le_mul (Real.rpow_le_rpow (by linarith [he z]) (by linarith [hB z]) (by linarith))
      (hB z) (he z) (Real.rpow_nonneg h1 _)

/-- A bounded measurable density gives an integrable derivative in the parameter. -/
theorem integrable_perturbDeriv {e : ℂ → ℝ} {B : ℝ} (ha : 1 ≤ a)
    (hm : AEStronglyMeasurable e volume) (he : ∀ z, 0 ≤ e z) (hB : ∀ z, e z ≤ B) :
    Integrable fun z => roundDensity z * perturbDeriv a (e z) := by
  refine (integrable_perturb (a := a + 1) (by linarith) hm he hB).mono' ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · refine continuous_roundDensity.aestronglyMeasurable.mul ?_
    have hmeas : Measurable fun x : ℝ => perturbDeriv a x := by
      unfold perturbDeriv
      fun_prop
    exact (hmeas.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  · have h0 := perturbDeriv_nonneg (a := a) (he z)
    have h1 := add_mul_perturbDeriv_le (a' := a + 1) (by linarith : (0 : ℝ) < a) (by linarith) (he z)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (roundDensity_pos z).le h0)]
    refine mul_le_mul_of_nonneg_left ?_ (roundDensity_pos z).le
    linarith [le_perturb ha (he z), he z]

/-- The integral inequality behind the bound on left difference quotients: if the parameter
grows by `d` the perturbed energy grows by at least `d` times the integral of the derivative. -/
theorem perturbedEnergy_add_le {u : ℂ → E} (hp : ∀ x v, 0 ≤ G x v v) (ha : 0 < a) (h : a ≤ a')
    (hi : Integrable fun z => roundDensity z * perturb a (roundEnergyDensity G u z))
    (hd : Integrable fun z => roundDensity z * perturbDeriv a (roundEnergyDensity G u z))
    (hi' : Integrable fun z => roundDensity z * perturb a' (roundEnergyDensity G u z)) :
    perturbedEnergy G a u +
        (a' - a) * ∫ z, roundDensity z * perturbDeriv a (roundEnergyDensity G u z) ≤
      perturbedEnergy G a' u := by
  rw [perturbedEnergy, ← integral_const_mul, ← integral_add hi (hd.const_mul _)]
  refine integral_mono (hi.add (hd.const_mul _)) hi' fun z => ?_
  have := mul_le_mul_of_nonneg_left
    (add_mul_perturbDeriv_le ha h (roundEnergyDensity_nonneg hp u z)) (roundDensity_pos z).le
  calc roundDensity z * perturb a (roundEnergyDensity G u z) +
        (a' - a) * (roundDensity z * perturbDeriv a (roundEnergyDensity G u z))
      = roundDensity z * (perturb a (roundEnergyDensity G u z) +
          (a' - a) * perturbDeriv a (roundEnergyDensity G u z)) := by ring
    _ ≤ _ := this

end Riemannian.Width
