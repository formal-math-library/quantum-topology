/-
Sweep-outs selected by a left difference quotient of the perturbed width.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Value

/-!
# Sweep-outs selected by a left difference quotient

Let `G s` be fields of forms with derivative `G'` at the time `t`, up to second order.  If all
short left difference quotients at `t` of the perturbed width, along a parameter moving at the
rate `κ`, exceed `r`, then for every short `h` the class has a member all of whose slices have
energy at most the width plus `L h`, and whose slices within `η h` of the width have time
derivative minus `κ` times the derivative in the parameter at least `r - 2 η`.

## Main results

* `Riemannian.Width.exists_selected_sweepOut`.
-/

open Filter MeasureTheory Set
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G G' : E → E →L[ℝ] E →L[ℝ] ℝ} {u : ℂ → E} {a C : ℝ}

/-- The time derivative of the density is bounded by the perturbed density. -/
theorem abs_rpow_mul_meanDensity_le (hp : ∀ x v, 0 ≤ G x v v) (ha : 1 ≤ a) (hC : 0 ≤ C) {z : ℂ}
    (hb : ∀ v, |G' (u z) v v| ≤ C * G (u z) v v) :
    |(1 + 2 * roundEnergyDensity G u z) ^ (a - 1) * meanDensity G' u z| ≤
      C * (a * (roundDensity z * perturb a (roundEnergyDensity G u z)) +
        (a - 1) / 2 * roundDensity z) := by
  have hρ := roundDensity_pos z
  set e := roundEnergyDensity G u z
  have he : 0 ≤ e := roundEnergyDensity_nonneg hp u z
  have hw : 0 ≤ (1 + 2 * e) ^ (a - 1) := Real.rpow_nonneg (by linarith) _
  have h1 : |meanDensity G' u z| ≤ C * (roundDensity z * e) := by
    rw [show roundDensity z * e = meanDensity G u z from mul_div_cancel₀ _ hρ.ne']
    simp only [meanDensity, abs_div, abs_two]
    rw [div_le_iff₀ two_pos]
    refine (abs_add_le _ _).trans ((add_le_add (hb _) (hb _)).trans_eq ?_)
    ring
  rw [abs_mul, abs_of_nonneg hw]
  calc (1 + 2 * e) ^ (a - 1) * |meanDensity G' u z|
      ≤ (1 + 2 * e) ^ (a - 1) * (C * (roundDensity z * e)) := mul_le_mul_of_nonneg_left h1 hw
    _ = C * (roundDensity z * ((1 + 2 * e) ^ (a - 1) * e)) := by ring
    _ ≤ C * (roundDensity z * (a * perturb a e + (a - 1) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith [rpow_mul_sub_perturb_le ha he]) hρ.le) hC
    _ = _ := by ring

/-- The time derivative of the energy of a map of the sphere is finite and bounded by the
energy. -/
theorem IsSphereMap.perturbedTimeDeriv_le (hs : ∀ x v w, G x v w = G x w v)
    (hp : ∀ x v, 0 ≤ G x v v) (hG : Continuous G) (hG' : Continuous G') (hu : IsSphereMap u)
    (ha : 1 ≤ a) (hC : 0 ≤ C) (hb : ∀ z v, |G' (u z) v v| ≤ C * G (u z) v v) :
    (Integrable fun z => (1 + 2 * roundEnergyDensity G u z) ^ (a - 1) * meanDensity G' u z) ∧
      perturbedTimeDeriv G G' a u ≤
        C * (a * perturbedEnergy G a u + (a - 1) / 2 * ∫ z, roundDensity z) := by
  have hi := (hu.integrable_perturb hs hp hG ha).1
  have hbd : Integrable fun z => C * (a * (roundDensity z * perturb a (roundEnergyDensity G u z)) +
      (a - 1) / 2 * roundDensity z) :=
    ((hi.const_mul a).add (integrable_roundDensity.const_mul _)).const_mul C
  have hint : Integrable fun z =>
      (1 + 2 * roundEnergyDensity G u z) ^ (a - 1) * meanDensity G' u z := by
    refine hbd.mono' ?_ (Eventually.of_forall fun z =>
      (Real.norm_eq_abs _).le.trans (abs_rpow_mul_meanDensity_le hp ha hC (hb z)))
    refine (Continuous.mul ?_ (hu.continuous_meanDensity hG')).aestronglyMeasurable
    exact (continuous_const.add (continuous_const.mul ((hu.continuous_meanDensity hG).div
      continuous_roundDensity fun z => (roundDensity_pos z).ne'))).rpow_const
        fun _ => Or.inr (by linarith)
  refine ⟨hint, (integral_mono hint hbd fun z =>
    (le_abs_self _).trans (abs_rpow_mul_meanDensity_le hp ha hC (hb z))).trans_eq ?_⟩
  rw [integral_const_mul, integral_add (hi.const_mul a) (integrable_roundDensity.const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

/-- **The selection.**  See the documentation of the file. -/
theorem exists_selected_sweepOut {K : Set E} {𝒮 : Set (ℝ → ℂ → E)}
    {G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ} (h𝒮 : ∀ u ∈ 𝒮, IsSweepOut K u) (hne : 𝒮.Nonempty)
    (hs : ∀ s x v w, G s x v w = G s x w v) (hp : ∀ s x v, 0 ≤ G s x v v)
    (hG : ∀ s, Continuous (G s)) (hG' : Continuous G') {t κ r η : ℝ} (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hκ : 0 < κ) (hη : 0 < η) (hC : 0 ≤ C) (hb : ∀ x ∈ K, ∀ v, |G' x v v| ≤ C * G t x v v)
    (htaylor : ∀ᶠ h in 𝓝[>] 0, ∀ x ∈ K, ∀ v,
      G t x v v ≤ G (t - h) x v v + h * G' x v v + C * h ^ 2 * G t x v v)
    (hslope : ∀ᶠ h in 𝓝[>] 0, perturbedWidth (G (t - h)) (a + κ * h) 𝒮 + r * h ≤
      perturbedWidth (G t) a 𝒮) :
    ∃ L, ∀ᶠ h in 𝓝[>] 0, ∃ u ∈ 𝒮, ∀ s,
      perturbedEnergy (G t) a (u s) ≤ perturbedWidth (G t) a 𝒮 + L * h ∧
      (perturbedWidth (G t) a 𝒮 - η * h ≤ perturbedEnergy (G t) a (u s) →
        r - 2 * η ≤ perturbedTimeDeriv (G t) G' a (u s) -
          κ * perturbedEntropy (G (t - h)) a (u s)) := by
  set γ := perturbedWidth (G t) a 𝒮
  set A := ∫ z, roundDensity z
  have hA : 0 ≤ A := integral_nonneg fun z => (roundDensity_pos z).le
  set M := 2 * (|γ| + |r| + A + 1) with hM_def
  have hM : 0 ≤ M := by positivity
  set C₂ := C * (a * M + (a - 1) / 2 * A) with hC₂
  have hC₂0 : 0 ≤ C₂ := mul_nonneg hC (add_nonneg (mul_nonneg (by linarith) hM)
    (mul_nonneg (by linarith) hA))
  refine ⟨C₂ - r + η, ?_⟩
  have hsmall : ∀ {b : ℝ}, 0 < b → ∀ᶠ h : ℝ in 𝓝[>] 0, h < b := fun hb0 =>
    (eventually_lt_nhds hb0).filter_mono nhdsWithin_le_nhds
  filter_upwards [htaylor, hslope, eventually_mem_nhdsWithin, hsmall one_pos,
    hsmall (show (0 : ℝ) < 1 / (10 * (C + 1)) by positivity),
    hsmall (show (0 : ℝ) < η / (C₂ + 1) by positivity)] with h hT hW (hh : 0 < h) hh1 hh2 hh3
  rw [lt_div_iff₀ (by positivity)] at hh2 hh3
  have hh2' : h ^ 2 ≤ h := by nlinarith
  obtain ⟨u, hu, hbu⟩ := exists_le_perturbedWidth_add h𝒮 hne (hs (t - h)) (hp (t - h)) (hG _)
    (show (1 : ℝ) ≤ a + κ * h by linarith [mul_pos hκ hh]) (show (0 : ℝ) < h ^ 2 by positivity)
  refine ⟨u, hu, fun s => ?_⟩
  have hsm := (h𝒮 u hu).isSphereMap s
  have hK := (h𝒮 u hu).2.2.1 s
  obtain ⟨hi', hD⟩ := hsm.perturbedTimeDeriv_le (hs t) (hp t) (hG t) hG' ha hC
    fun z => hb _ (hK z)
  set F := perturbedEnergy (G t) a (u s)
  set D := perturbedTimeDeriv (G t) G' a (u s)
  set P := perturbedEntropy (G (t - h)) a (u s)
  have hP : 0 ≤ κ * P := mul_nonneg hκ.le (perturbedEntropy_nonneg (hp _) _)
  have hstep := perturbedEnergy_add_entropy_le (hs (t - h)) (hp (t - h)) (hG _) (hs t) (hp t)
    (hG t) hsm ha (show a ≤ a + κ * h by linarith [mul_pos hκ hh]) hC (fun z => hT _ (hK z)) hi'
  rw [add_sub_cancel_left] at hstep
  have hF₀ := hbu s
  have hF : F ≤ M := by
    have h3 : h * D + C * h ^ 2 * (a * F + (a - 1) / 2 * A) ≤
        2 * h * C * (a * F + (a - 1) / 2 * A) := by
      have h4 := mul_le_mul_of_nonneg_left hD hh.le
      have hF0 : 0 ≤ a * F + (a - 1) / 2 * A :=
        add_nonneg (mul_nonneg (by linarith) (perturbedEnergy_nonneg (hp t) ha _))
          (mul_nonneg (by linarith) hA)
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2' hC) hF0
      linarith
    have h6 : 2 * h * C * (a * F + (a - 1) / 2 * A) ≤ 2 / 5 * F + 1 / 10 * A := by
      have hF0 : 0 ≤ F := perturbedEnergy_nonneg (hp t) ha _
      have h7 : a * F + (a - 1) / 2 * A ≤ 2 * F + 1 / 2 * A :=
        add_le_add (mul_le_mul_of_nonneg_right ha2 hF0)
          (mul_le_mul_of_nonneg_right (by linarith) hA)
      have h8 : h * C ≤ 1 / 10 := by nlinarith
      calc 2 * h * C * (a * F + (a - 1) / 2 * A) ≤ 2 * h * C * (2 * F + 1 / 2 * A) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = (h * C) * (4 * F + A) := by ring
        _ ≤ 1 / 10 * (4 * F + A) := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = _ := by ring
    have h9 : -(r * h) ≤ |r| := by
      have h10 := mul_le_mul_of_nonneg_right (neg_le_abs r) hh.le
      nlinarith [abs_nonneg r]
    have hκP : 0 ≤ h * (κ * P) := mul_nonneg hh.le hP
    have : (3 / 5 : ℝ) * F ≤ |γ| + |r| + 1 + 1 / 10 * A := by
      linarith [le_abs_self γ]
    rw [hM_def]
    linarith [abs_nonneg γ, abs_nonneg r]
  have hR : C * (a * F + (a - 1) / 2 * A) ≤ C₂ :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hF (by linarith)) le_rfl) hC
  refine window_of_left_slope (C := C₂) (F₀ := perturbedEnergy (G (t - h)) (a + κ * h) (u s))
    hh (by linarith) hF₀ ?_ hW hP (by linarith)
  have := mul_le_mul_of_nonneg_right hR (sq_nonneg h)
  linarith

end Riemannian.Width
