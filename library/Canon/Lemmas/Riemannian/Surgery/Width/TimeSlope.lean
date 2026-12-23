/-
The perturbed energy along a family of metrics, and the window of a left difference quotient.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.FirstVariation

/-!
# The perturbed energy along a family of metrics

If two fields of forms differ, along the image of a map, by `h` times a third one up to `C h²`
times themselves, their perturbed energies differ by `h` times the time derivative up to a
multiple of `h²`.  With the tangent in the parameter this gives, for a sweep-out that is almost
optimal a short time earlier and at a larger parameter, that every almost maximal slice has large
time derivative and bounded derivative in the parameter: the parameter trick of Struwe.

## Main definitions

* `Riemannian.Width.perturbedTimeDeriv`, `Riemannian.Width.perturbedEntropy`.

## Main results

* `Riemannian.Width.perturbedEnergy_le_add_timeDeriv`: the expansion.
* `Riemannian.Width.window_of_left_slope`: the almost maximal slices.
* `Riemannian.Width.IsSphereMap.integrable_perturb`: finiteness for maps of the sphere.
-/

open MeasureTheory Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the perturbed energy along fields of forms with derivative `G'`. -/
def perturbedTimeDeriv (G G' : E → E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ) (u : ℂ → E) : ℝ :=
  ∫ z, (1 + 2 * roundEnergyDensity G u z) ^ (a - 1) * meanDensity G' u z

/-- The derivative of the perturbed energy in the parameter. -/
def perturbedEntropy (G : E → E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ) (u : ℂ → E) : ℝ :=
  ∫ z, roundDensity z * perturbDeriv a (roundEnergyDensity G u z)

variable {G₀ G₁ G' : E → E →L[ℝ] E →L[ℝ] ℝ} {u : ℂ → E} {a C h : ℝ}

/-- The derivative in the parameter is non-negative. -/
theorem perturbedEntropy_nonneg (hp : ∀ x v, 0 ≤ G₀ x v v) (u : ℂ → E) :
    0 ≤ perturbedEntropy G₀ a u :=
  integral_nonneg fun z =>
    mul_nonneg (roundDensity_pos z).le (perturbDeriv_nonneg (roundEnergyDensity_nonneg hp u z))

/-- If on the tangent vectors of `u` the forms differ by `h` times `G'` up to `C h²` times
themselves, the perturbed densities differ accordingly. -/
theorem perturb_le_add_timeDeriv (hp₀ : ∀ x v, 0 ≤ G₀ x v v) (hp₁ : ∀ x v, 0 ≤ G₁ x v v)
    (ha : 1 ≤ a) (hC : 0 ≤ C) {z : ℂ}
    (hd : ∀ v, G₁ (u z) v v ≤ G₀ (u z) v v + h * G' (u z) v v + C * h ^ 2 * G₁ (u z) v v) :
    roundDensity z * perturb a (roundEnergyDensity G₁ u z) ≤
      roundDensity z * perturb a (roundEnergyDensity G₀ u z) +
        h * ((1 + 2 * roundEnergyDensity G₁ u z) ^ (a - 1) * meanDensity G' u z) +
        C * h ^ 2 * (a * (roundDensity z * perturb a (roundEnergyDensity G₁ u z)) +
          (a - 1) / 2 * roundDensity z) := by
  have hρ := roundDensity_pos z
  set e₀ := roundEnergyDensity G₀ u z with he₀
  set e₁ := roundEnergyDensity G₁ u z with he₁
  have h0 : 0 ≤ e₀ := roundEnergyDensity_nonneg hp₀ u z
  have h1 : 0 ≤ e₁ := roundEnergyDensity_nonneg hp₁ u z
  set w := (1 + 2 * e₁) ^ (a - 1) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by linarith) _
  have hm₀ : roundDensity z * e₀ = meanDensity G₀ u z := mul_div_cancel₀ _ hρ.ne'
  have hm₁ : roundDensity z * e₁ = meanDensity G₁ u z := mul_div_cancel₀ _ hρ.ne'
  have hdiff : meanDensity G₁ u z - meanDensity G₀ u z ≤
      h * meanDensity G' u z + C * h ^ 2 * meanDensity G₁ u z := by
    have h1' := hd (fderiv ℝ u z 1)
    have h2' := hd (fderiv ℝ u z Complex.I)
    simp only [meanDensity]
    linarith
  have hconv := mul_le_mul_of_nonneg_left (add_mul_le_perturb ha h1 (e' := e₀) h0) hρ.le
  have hwe := mul_le_mul_of_nonneg_left (rpow_mul_sub_perturb_le ha h1) hρ.le
  have hCh : 0 ≤ C * h ^ 2 := mul_nonneg hC (sq_nonneg h)
  have e1 : C * h ^ 2 * (w * (roundDensity z * e₁)) ≤ C * h ^ 2 *
      (a * (roundDensity z * perturb a e₁) + (a - 1) / 2 * roundDensity z) :=
    mul_le_mul_of_nonneg_left (by rw [← hw] at hwe; linarith) hCh
  have e2 := mul_le_mul_of_nonneg_left hdiff hw0
  rw [← hm₀, ← hm₁] at e2
  rw [← hw] at hconv
  linarith

/-- **The expansion in time.** -/
theorem perturbedEnergy_le_add_timeDeriv (hp₀ : ∀ x v, 0 ≤ G₀ x v v) (hp₁ : ∀ x v, 0 ≤ G₁ x v v)
    (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hd : ∀ z v, G₁ (u z) v v ≤ G₀ (u z) v v + h * G' (u z) v v + C * h ^ 2 * G₁ (u z) v v)
    (hi₀ : Integrable fun z => roundDensity z * perturb a (roundEnergyDensity G₀ u z))
    (hi₁ : Integrable fun z => roundDensity z * perturb a (roundEnergyDensity G₁ u z))
    (hi' : Integrable fun z =>
      (1 + 2 * roundEnergyDensity G₁ u z) ^ (a - 1) * meanDensity G' u z) :
    perturbedEnergy G₁ a u ≤ perturbedEnergy G₀ a u + h * perturbedTimeDeriv G₁ G' a u +
      C * h ^ 2 * (a * perturbedEnergy G₁ a u + (a - 1) / 2 * ∫ z, roundDensity z) := by
  have hA : Integrable fun z => roundDensity z * perturb a (roundEnergyDensity G₀ u z) +
      h * ((1 + 2 * roundEnergyDensity G₁ u z) ^ (a - 1) * meanDensity G' u z) :=
    hi₀.add (hi'.const_mul h)
  have hR : Integrable fun z => a * (roundDensity z * perturb a (roundEnergyDensity G₁ u z)) +
      (a - 1) / 2 * roundDensity z :=
    (hi₁.const_mul a).add (integrable_roundDensity.const_mul _)
  have hle := integral_mono hi₁ (hA.add (hR.const_mul (C * h ^ 2)))
    fun z => perturb_le_add_timeDeriv hp₀ hp₁ ha hC (hd z)
  simp only [perturbedEnergy, perturbedTimeDeriv]
  refine hle.trans_eq ?_
  rw [integral_add' hA (hR.const_mul (C * h ^ 2)), integral_const_mul,
    integral_add hi₀ (hi'.const_mul h), integral_const_mul,
    integral_add (hi₁.const_mul a) (integrable_roundDensity.const_mul _), integral_const_mul,
    integral_const_mul]

/-- **The window of a left difference quotient.**  `F` is the energy of a slice, `F₀` that of the
same slice a time `h` earlier at the larger parameter, at most `γ₀ + h²`; `D` and `P` are the
derivatives in time and in the parameter.  If `γ₀ + r h ≤ γ` and `(C + 1) h ≤ η`, slices with
`γ - η h ≤ F` have `r - 2 η ≤ D - κ P`, and all slices have `F ≤ γ + L h`. -/
theorem window_of_left_slope {F F₀ D P γ γ₀ κ r η L : ℝ} (hh : 0 < h) (hη : (C + 1) * h ≤ η)
    (hF₀ : F₀ ≤ γ₀ + h ^ 2) (hstep : F + κ * h * P ≤ F₀ + h * D + C * h ^ 2)
    (hγ : γ₀ + r * h ≤ γ) (hκ : 0 ≤ κ * P) (hL : D - r + η ≤ L) :
    F ≤ γ + L * h ∧ (γ - η * h ≤ F → r - 2 * η ≤ D - κ * P) := by
  have h1 : (C + 1) * h * h ≤ η * h := mul_le_mul_of_nonneg_right hη hh.le
  refine ⟨?_, fun hwin => ?_⟩
  · have h2 : h * (D - r + η) ≤ h * L := mul_le_mul_of_nonneg_left hL hh.le
    have h3 : 0 ≤ h * (κ * P) := mul_nonneg hh.le hκ
    nlinarith
  · refine le_of_mul_le_mul_left ?_ hh
    nlinarith

/-- The energy density of a map of the sphere is continuous. -/
theorem IsSphereMap.continuous_meanDensity {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hG : Continuous G)
    (hu : IsSphereMap u) : Continuous (meanDensity G u) := by
  have hu' := hu.1.continuous_fderiv (by simp)
  have h : ∀ v : ℂ, Continuous fun z => G (u z) (fderiv ℝ u z v) (fderiv ℝ u z v) := fun v =>
    ((hG.comp hu.1.continuous).clm_apply (hu'.clm_apply continuous_const)).clm_apply
      (hu'.clm_apply continuous_const)
  exact ((h 1).add (h Complex.I)).div_const 2

/-- The perturbed energy of a map of the sphere, and its derivative in the parameter, are
finite. -/
theorem IsSphereMap.integrable_perturb {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hs : ∀ x v w, G x v w = G x w v) (hp : ∀ x v, 0 ≤ G x v v) (hG : Continuous G)
    (hu : IsSphereMap u) (ha : 1 ≤ a) :
    (Integrable fun z => roundDensity z * perturb a (roundEnergyDensity G u z)) ∧
      Integrable fun z => roundDensity z * perturbDeriv a (roundEnergyDensity G u z) := by
  obtain ⟨B, hB⟩ := hu.exists_bound hs hG
  have hm : AEStronglyMeasurable (roundEnergyDensity G u) volume :=
    ((hu.continuous_meanDensity hG).div continuous_roundDensity
      fun z => (roundDensity_pos z).ne').aestronglyMeasurable
  have h0 := roundEnergyDensity_nonneg hp u
  exact ⟨Width.integrable_perturb ha hm h0 hB, integrable_perturbDeriv ha hm h0 hB⟩

/-- **One step of the parameter trick.**  Later by `h` and at the smaller parameter, the energy
plus `κ h` times the derivative in the parameter is at most the energy, plus `h` times the time
derivative, up to a multiple of `h²`. -/
theorem perturbedEnergy_add_entropy_le {a' : ℝ} (hs₀ : ∀ x v w, G₀ x v w = G₀ x w v)
    (hp₀ : ∀ x v, 0 ≤ G₀ x v v) (hG₀ : Continuous G₀) (hs₁ : ∀ x v w, G₁ x v w = G₁ x w v)
    (hp₁ : ∀ x v, 0 ≤ G₁ x v v) (hG₁ : Continuous G₁) (hu : IsSphereMap u) (ha : 1 ≤ a)
    (ha' : a ≤ a') (hC : 0 ≤ C)
    (hd : ∀ z v, G₁ (u z) v v ≤ G₀ (u z) v v + h * G' (u z) v v + C * h ^ 2 * G₁ (u z) v v)
    (hi' : Integrable fun z =>
      (1 + 2 * roundEnergyDensity G₁ u z) ^ (a - 1) * meanDensity G' u z) :
    perturbedEnergy G₁ a u + (a' - a) * perturbedEntropy G₀ a u ≤
      perturbedEnergy G₀ a' u + h * perturbedTimeDeriv G₁ G' a u +
        C * h ^ 2 * (a * perturbedEnergy G₁ a u + (a - 1) / 2 * ∫ z, roundDensity z) := by
  obtain ⟨hi₀, hd₀⟩ := hu.integrable_perturb hs₀ hp₀ hG₀ ha
  have h1 := perturbedEnergy_le_add_timeDeriv hp₀ hp₁ ha hC hd hi₀
    (hu.integrable_perturb hs₁ hp₁ hG₁ ha).1 hi'
  have h2 := perturbedEnergy_add_le hp₀ (by linarith) ha' hi₀ hd₀
    (hu.integrable_perturb hs₀ hp₀ hG₀ (ha.trans ha')).1
  rw [perturbedEntropy]
  linarith

end Riemannian.Width
