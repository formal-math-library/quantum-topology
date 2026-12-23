/-
Gauge equivalence on the slice is the relation of the residual gauge group.
-/
import Canon.Lemmas.SeibergWitten.Compactness.HarmonicCoordinates
import Canon.Lemmas.SeibergWitten.GaugeGroup.Action
import Canon.Lemmas.SeibergWitten.GaugeGroup.Regularity
import Canon.Lemmas.SeibergWitten.Invariance.ResidualGauge
import Canon.Lemmas.SeibergWitten.Invariance.Spaces

/-!
# Gauge equivalence on the slice

A gauge transformation of class `L²_2` which carries a point of the slice into the slice has a
closed and co-closed form.  So the form is harmonic, the transformation is smooth up to a null
set, and it lies in the residual gauge group.

## Main results

* `SeibergWitten.exists_residualGauge_of_gaugeImage`: the transformation is residual.
* `SeibergWitten.gaugeEquivalent_iff_exists_residualGauge`: the equivalence.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.FrameHodge
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The form of a gauge transformation between two points of the slice is harmonic. -/
theorem exists_mem_harmonicForms_of_gaugeImage (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {γ : M → ℂ} (hγ : IsGaugeTransformation he γ) {f f' : coclosedSlice he}
    (h : IsGaugeImage he u γ f.1 f'.1) :
    ∃ b ∈ harmonicForms he,
      ∀ᵐ x ∂frameVolume e, (f'.1.1 x).1.2 = (f.1.1 x).1.2 + (2 : ℝ) • b x := by
  obtain ⟨θ, dθ, hjet⟩ := h.exists_ae_jet hE hu hγ
  obtain ⟨P, hP⟩ := Manifold.SobolevEmbedding.exists_jetComp he
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  set J : ↥(frameSobolevJets (Fin 3 → ℝ) he) := (2⁻¹ : ℝ) • (P f'.1 - P f.1) with hJ
  have hJv : ∀ᵐ x ∂frameVolume e, (∀ i j, dθ x i j - dθ x j i =
      ∑ k, structureFunction he i j k x * θ x k) ∧ J.1 x = (θ x, dθ x) := by
    filter_upwards [hjet, hP f.1, hP f'.1, Lp.coeFn_sub (P f'.1).1 (P f.1).1,
      Lp.coeFn_smul (2⁻¹ : ℝ) ((P f'.1).1 - (P f.1).1)] with x hx h1 h2 h3 h4
    refine ⟨hx.1, ?_⟩
    rw [hJ, Submodule.coe_smul, Submodule.coe_sub, h4, Pi.smul_apply, h3, Pi.sub_apply, h1, h2,
      hx.2]
    refine Prod.ext ?_ (funext fun i => ?_) <;> simp [smul_smul]
  have hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0 := by
    filter_upwards [hJv, hjet, f.2, f'.2] with x h1 h2 h3 h4
    rw [h2.2] at h4
    simp only [h1.2, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
    linarith
  have hcurl : ∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2)
      - (J.1 x).2 (k + 2) (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0 := by
    filter_upwards [hJv] with x h1 k
    rw [h1.2, h1.1, sub_self]
  obtain ⟨b, hb, hJb⟩ := exists_mem_harmonicForms_of_closed_coclosed_jet hdiv hcurl
  refine ⟨b, hb, ?_⟩
  filter_upwards [hJb, hJv, hjet] with x h1 h2 h3
  rw [h3.2, ← h1, h2.2]

/-- **A gauge transformation between two points of the slice is residual.** -/
theorem exists_residualGauge_of_gaugeImage (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {γ : M → ℂ} (hγ : IsGaugeTransformation he γ) {f f' : coclosedSlice he}
    (h : IsGaugeImage he u γ f.1 f'.1) :
    ∃ g : residualGauge he, γ =ᵐ[frameVolume e] (fun x => ((g : M → Circle) x : ℂ)) ∧
      ∀ᵐ x ∂frameVolume e, (f'.1.1 x).1 =
        (spinorSMul (direction he u x) (conj ((g : M → Circle) x : ℂ)) (f.1.1 x).1.1,
          (f.1.1 x).1.2 + (2 : ℝ) • gaugeForm e (fun y => ((g : M → Circle) y : ℂ)) x) := by
  obtain ⟨b, hb, hfb⟩ := exists_mem_harmonicForms_of_gaugeImage hE hu hγ h
  obtain ⟨dγ, hdγ, himg⟩ := h
  obtain ⟨g, _, hg, -, hre⟩ := hγ.exists_derivs hE
  have hdb : ∀ i, IsWeakFrameDeriv he i γ fun x => Complex.I * b x i * γ x := fun i => by
    refine (hdγ i).congr (ae_eq_refl _) ?_
    filter_upwards [hfb, himg, hre, hγ.2, (hdγ i).ae_eq (hg i).1] with x h1 h2 h3 h4 h5
    have hb' : b x i = (conj (γ x) * dγ i x).im := by
      have := h2.2 i
      rw [h1, Complex.inv_eq_conj h4] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    rw [hb']
    exact eq_I_mul_im_mul h4 (by rw [h5]; exact h3.1 i)
  obtain ⟨γ₀, hγ₀, h1, hae, hd⟩ := exists_smooth_gauge_representative hγ
    (fun i => contMDiff_pi_space.1 (contMDiff_and_signature_eq_zero hb).1 i) hdb
  have hform : gaugeForm e γ₀ = b := by
    funext x i
    rw [gaugeForm, hd i x, mul_left_comm, Complex.conj_mul', h1]
    simp
  let g₀ : residualGauge he := ⟨fun x => ⟨γ₀ x, mem_sphere_zero_iff_norm.2 (h1 x)⟩,
    hγ₀, hform.symm ▸ hb⟩
  refine ⟨g₀, hae, ?_⟩
  filter_upwards [hfb, himg, hγ.2, hae] with x e1 e2 e3 e4
  refine Prod.ext ?_ ?_
  · rw [e2.1, Complex.inv_eq_conj e3, e4]
  · rw [e1, ← hform]

/-- **Gauge equivalence on the slice** is the relation of the residual gauge group. -/
theorem gaugeEquivalent_iff_exists_residualGauge (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (f f' : coclosedSlice he) :
    GaugeEquivalent he u f.1 f'.1 ↔ ∃ g : residualGauge he, ∀ᵐ x ∂frameVolume e,
      (f'.1.1 x).1 =
        (spinorSMul (direction he u x) (conj ((g : M → Circle) x : ℂ)) (f.1.1 x).1.1,
          (f.1.1 x).1.2 + (2 : ℝ) • gaugeForm e (fun y => ((g : M → Circle) y : ℂ)) x) := by
  refine ⟨fun ⟨γ, hγ, _, h⟩ => (exists_residualGauge_of_gaugeImage hE hu hγ h).imp
    fun _ hg => hg.2, ?_⟩
  rintro ⟨g, hg⟩
  refine ⟨_, isGaugeTransformation_of_smooth he g.2.1 fun x => Circle.norm_coe _, hu,
    fun i => frameDeriv e i fun y => ((g : M → Circle) y : ℂ),
    fun i => isWeakFrameDeriv_frameDeriv he i (g.2.1.of_le (by simp)), ?_⟩
  filter_upwards [hg] with x hx
  rw [hx, Complex.inv_eq_conj (Circle.norm_coe _)]
  exact ⟨rfl, fun i => rfl⟩

end SeibergWitten
