/-
Division of smooth functions by coordinates on which they vanish.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Integral

/-!
# Division by scales

A smooth function vanishing where a last real coordinate is zero is that coordinate times a smooth
function, which vanishes on open sets where the first does.  A function of two scales vanishing
when either of them is zero is their product times a smooth function of the same support.

## Main results

* `QuantisationTheory.BVBFV.exists_eq_smul_of_zero_at_zero`
* `QuantisationTheory.BVBFV.exists_eq_mul_smul_of_zero_on_axes`
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV


variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace W]

/-- **Division by a coordinate.** -/
theorem exists_eq_smul_of_zero_at_zero {F : P × ℝ → W} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ z, F (z, 0) = 0) :
    ∃ H : P × ℝ → W, ContDiff ℝ ∞ H ∧ (∀ x, F x = x.2 • H x) ∧
      ∀ U : Set (P × ℝ), IsOpen U → (∀ x ∈ U, F x = 0) → ∀ x ∈ U, H x = 0 := by
  let ψ : P × ℝ → ℝ → W := fun x s => fderiv ℝ F (x.1, s * x.2) (0, 1)
  have hψ : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    (((hF.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const).comp
      (f := fun p : (P × ℝ) × ℝ => (p.1.1, p.2 * p.1.2)) (by fun_prop))
  let H : P × ℝ → W := fun x => ∫ s in (0 : ℝ)..1, ψ x s
  have hH : ContDiff ℝ ∞ H := contDiff_intervalIntegral_of_contDiff hψ
  have heq : ∀ x, F x = x.2 • H x := by
    intro x
    have hd : ∀ s, HasDerivAt (fun s => F (x.1, s * x.2)) (x.2 • ψ x s) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => (x.1, s * x.2)) ((0 : P), x.2) s :=
        (hasDerivAt_const s x.1).prodMk (hasDerivAt_mul_const x.2)
      refine (((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1).congr_deriv ?_
      rw [show ((0 : P), x.2) = x.2 • ((0 : P), (1 : ℝ)) by simp, map_smul]
    have hc : Continuous fun s => x.2 • ψ x s :=
      continuous_const.smul (hψ.continuous.comp (Continuous.prodMk_right x))
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hd s) (hc.intervalIntegrable _ _)
    simp only [intervalIntegral.integral_smul, one_mul, zero_mul, h0, sub_zero] at h2
    exact h2.symm
  refine ⟨H, hH, heq, fun U hU hzero x hx => ?_⟩
  rcases eq_or_ne x.2 0 with hx2 | hx2
  · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), H (x.1, t) = 0 := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (x.1, t) ∈ U :=
        (Continuous.prodMk_right x.1).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (by rw [← hx2]; exact hx))
      filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t ht (ht0 : t ≠ 0)
      exact (smul_eq_zero.1 ((heq (x.1, t)).symm.trans (hzero _ ht))).resolve_left ht0
    have hlim : Tendsto (fun t => H (x.1, t)) (𝓝[≠] (0 : ℝ)) (𝓝 (H x)) := by
      have h := ((hH.continuous.comp (Continuous.prodMk_right x.1)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [show x = (x.1, (0 : ℝ)) from Prod.ext rfl hx2]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))
  · exact (smul_eq_zero.1 ((heq x).symm.trans (hzero x hx))).resolve_left hx2

/-- **Division by the product of two scales.** -/
theorem exists_eq_mul_smul_of_zero_on_axes {R : ℝ} {f : P × ℝ × ℝ → W} (hf : ContDiff ℝ ∞ f)
    (hsup : VanishesOffSquare R f) (ha : ∀ z b, f (z, 0, b) = 0) (hb : ∀ z a, f (z, a, 0) = 0) :
    ∃ h : P × ℝ × ℝ → W, ContDiff ℝ ∞ h ∧ VanishesOffSquare R h ∧
      ∀ z a b, f (z, a, b) = (a * b) • h (z, a, b) := by
  obtain ⟨H₁, hH₁, he₁, hs₁⟩ := exists_eq_smul_of_zero_at_zero
    (F := fun x : (P × ℝ) × ℝ => f (x.1.1, x.2, x.1.2)) (hf.comp (by fun_prop))
    (fun z => ha z.1 z.2)
  have hU : IsOpen {x : (P × ℝ) × ℝ | R < |x.2| ∨ R < |x.1.2|} :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_fst.snd))
  have hz₁ : ∀ z a b, R < |a| ∨ R < |b| → H₁ ((z, b), a) = 0 := fun z a b hab =>
    hs₁ _ hU (fun x hx => hsup x.1.1 x.2 x.1.2 hx) _ hab
  have h0 : ∀ z : P × ℝ, H₁ ((z.1, 0), z.2) = 0 := by
    intro z
    have hne : ∀ t : ℝ, t ≠ 0 → H₁ ((z.1, 0), t) = 0 := fun t ht =>
      (smul_eq_zero.1 (((he₁ ((z.1, 0), t)).symm.trans (hb z.1 t)))).resolve_left ht
    have hc : Continuous fun t => H₁ ((z.1, 0), t) :=
      hH₁.continuous.comp (Continuous.prodMk_right _)
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc continuous_const
      fun t ht => hne t ht) z.2
  obtain ⟨H₂, hH₂, he₂, hs₂⟩ := exists_eq_smul_of_zero_at_zero
    (F := fun x : (P × ℝ) × ℝ => H₁ ((x.1.1, x.2), x.1.2)) (hH₁.comp (by fun_prop)) h0
  refine ⟨fun x => H₂ ((x.1, x.2.1), x.2.2), hH₂.comp (by fun_prop), fun z a b hab => ?_,
    fun z a b => ?_⟩
  · refine hs₂ {x : (P × ℝ) × ℝ | R < |x.1.2| ∨ R < |x.2|}
      ((isOpen_lt continuous_const (continuous_abs.comp continuous_fst.snd)).union
        (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)))
      (fun x hx => hz₁ x.1.1 x.1.2 x.2 hx) _ hab
  · have h1 := he₁ ((z, b), a)
    have h2 := he₂ ((z, a), b)
    simp only at h1 h2 ⊢
    rw [h1, h2, smul_smul]

end QuantisationTheory.BVBFV

end
