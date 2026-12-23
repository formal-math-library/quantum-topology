/-
Every configuration is gauge equivalent to a co-closed one with bounded harmonic coordinates.
-/
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.SeibergWitten.Compactness.HarmonicCoordinates
import Canon.Lemmas.SeibergWitten.Compactness.UniformBound
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential

/-!
# The gauge group reaches the compact piece

A gauge transformation `exp (i f)` makes the one-form of a configuration co-closed, and a map to
the circle whose angular form is harmonic then brings its harmonic coordinates into a fixed ball.
So the compact piece of the zeros of the transported equations meets every gauge orbit of them.

## Main results

* `SeibergWitten.exists_coclosed_exp`, `SeibergWitten.exists_gaugeEquivalent_coclosed`: the gauge
  of Coulomb.
* `SeibergWitten.exists_gaugeCarries_angularForm`: maps to the circle with harmonic angular form.
* `SeibergWitten.exists_angularCoeffs_norm_add_smul_le`: the lattice is cocompact.
* `SeibergWitten.exists_gaugeEquivalent_coclosed_coordinates_le`: the cover.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.FrameHodge

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}
  {P : Configuration he →L[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he)}
  (hP : ∀ f, ∀ᵐ x ∂frameVolume e,
    (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2))

omit [T2Space M] [CompactSpace M] in
include hP in
/-- A configuration is co-closed exactly when the jet of its one-form is. -/
theorem coclosed_iff (f : Configuration he) :
    (∀ᵐ x ∂frameVolume e,
        ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0) ↔
      ∀ᵐ x ∂frameVolume e,
        ∑ i, (((P f).1 x).2 i i + frameDivergence he i x * ((P f).1 x).1 i) = 0 := by
  constructor <;> intro h
  · filter_upwards [h, hP f] with x h1 h2
    rw [h2]
    exact h1
  · filter_upwards [h, hP f] with x h1 h2
    rw [h2] at h1
    exact h1

include hP in
/-- **The gauge of Coulomb, by an exponential.**  A configuration becomes co-closed under
`exp (i f)` for a function `f` with square integrable derivatives. -/
theorem exists_coclosed_exp (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) :
    ∃ (c' : Configuration he) (f : M → ℝ) (g : Fin 3 → M → ℝ), GaugeEquivalent he u c c' ∧
      MemLp f 2 (frameVolume e) ∧
      (∀ i, IsWeakFrameDeriv he i f (g i) ∧ MemLp (g i) 2 (frameVolume e)) ∧
      (∀ᵐ x ∂frameVolume e,
        (c'.1 x).1.1 =
          spinorSMul (direction he u x) (Complex.exp (-(f x * Complex.I))) (c.1 x).1.1 ∧
        (c'.1 x).1.2 = (c.1 x).1.2 + (2 : ℝ) • fun i => g i x) ∧
      ∀ᵐ x ∂frameVolume e,
        ∑ i, (((c'.1 x).2 i).2 i + frameDivergence he i x * (c'.1 x).1.2 i) = 0 := by
  obtain ⟨f, df, hf, hdf, hdiv⟩ := exists_exactPart he ((-(1 / 2 : ℝ)) • P c)
  have hg : ∀ i, IsWeakFrameDeriv he i f (fun x => (df.1 x).1 i) ∧
      MemLp (fun x => (df.1 x).1 i) 2 (frameVolume e) := fun i =>
    ⟨hdf i, memLp_component
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).comp_memLp' (Lp.memLp df.1)) i⟩
  obtain ⟨c', hcc', hc'⟩ := exists_gaugeEquivalent_exp_mul_I hE hu hf hg c
  refine ⟨c', f, fun i x => (df.1 x).1 i, hcc', hf.memLp, hg, hc', (coclosed_iff hP c').2 ?_⟩
  have hJ : P c' = P c + (2 : ℝ) • df := eq_of_fst_ae_eq (by
    filter_upwards [hc', hP c, hP c', coeFn_jet_add_smul (P c) df 2] with x h1 h2 h3 h4
    rw [h3, h4, h2]
    exact h1.2)
  filter_upwards [coeFn_jet_add_smul (P c) df 2, hdiv,
    Lp.coeFn_smul (-(1 / 2 : ℝ)) (P c).1] with x h1 h2 h3
  rw [Submodule.coe_smul, h3] at h2
  rw [hJ, h1]
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, smul_eq_mul, Fin.sum_univ_three] at h2 ⊢
  linarith

include hP in
/-- **The gauge of Coulomb.**  Every configuration is gauge equivalent to one whose one-form is
co-closed in the frame. -/
theorem exists_gaugeEquivalent_coclosed (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) :
    ∃ c' : Configuration he, GaugeEquivalent he u c c' ∧
      ∀ᵐ x ∂frameVolume e,
        ∑ i, (((c'.1 x).2 i).2 i + frameDivergence he i x * (c'.1 x).1.2 i) = 0 := by
  obtain ⟨c', -, -, hcc', -, -, -, hdiv⟩ := exists_coclosed_exp hP hE hu c
  exact ⟨c', hcc', hdiv⟩

omit hP in
/-- **Maps to the circle with harmonic angular form.**  Such a map is a gauge transformation and
moves a one-form by a combination of the harmonic forms. -/
theorem exists_gaugeCarries_angularForm (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {n : ℕ} {h : Fin n → M → Fin 3 → ℝ} {l : Fin n → ℝ} {F : M → ℂ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hF1 : ∀ x, ‖F x‖ = 1)
    (hFl : ∀ x i, angularForm I F x (fun _ => e i x) = ∑ k, l k * h k x i)
    (c : Configuration he) :
    ∃ c' : Configuration he, GaugeCarries he u F c c' ∧ ∀ᵐ x ∂frameVolume e,
      (c'.1 x).1.2 = (c.1 x).1.2 + (4 * Real.pi) • fun i => ∑ k, l k * h k x i := by
  have hγ : IsGaugeTransformation he F :=
    ⟨memFrameL2Sobolev_of_contMDiff he 2 hF, ae_of_all _ hF1⟩
  obtain ⟨c', hc'⟩ := exists_isGaugeImage hE hu hγ c
  refine ⟨c', ⟨hγ, hu, hc'⟩, ?_⟩
  obtain ⟨dγ, hdγ, h'⟩ := hc'
  have hW : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = frameDeriv e i F x :=
    ae_all_iff.2 fun i => (hdγ i).ae_eq (isWeakFrameDeriv_frameDeriv he i (hF.of_le (by simp)))
  filter_upwards [h', hW] with x hx hw
  funext i
  rw [hx.2 i, hw i, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  show _ + 2 * _ = _ + 4 * Real.pi * ∑ k, l k * h k x i
  rw [← hFl x i, angularForm_apply_frame, Complex.inv_eq_conj (hF1 x)]
  have := Real.pi_ne_zero
  field_simp
  ring

omit hP in
/-- **Cocompactness of the translations.**  Every vector of coordinates is moved into a fixed ball
by the translation of a map to the circle with harmonic angular form. -/
theorem exists_angularCoeffs_norm_add_smul_le {n : ℕ} {h : Fin n → M → Fin 3 → ℝ}
    (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k) :
    ∃ R : ℝ, ∀ w : Fin n → ℝ, ∃ l ∈ angularCoeffs I e h, ‖w + (4 * Real.pi) • l‖ ≤ R := by
  obtain ⟨R, hR⟩ := exists_bound_sub_angular he hh horth hexp
  refine ⟨4 * Real.pi * R, fun w => ?_⟩
  obtain ⟨l, hl, hle⟩ := hR (-(4 * Real.pi)⁻¹ • w)
  refine ⟨l, hl, ?_⟩
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  have e : w + (4 * Real.pi) • l = -((4 * Real.pi) • (-(4 * Real.pi)⁻¹ • w - l)) := by
    rw [smul_sub, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    abel
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_left hle hpos.le

include hP in
/-- **The cover.**  There is a bound such that every configuration is gauge equivalent to one with
co-closed one-form and harmonic coordinates below the bound. -/
theorem exists_gaugeEquivalent_coclosed_coordinates_le (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {n : ℕ} {h : Fin n → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k)
    {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ)}
    (hπ : ∀ J k, π J k = ∫ x, ∑ i, (J.1 x).1 i * h k x i ∂frameVolume e) :
    ∃ R : ℝ, ∀ c : Configuration he, ∃ c' : Configuration he, GaugeEquivalent he u c c' ∧
      (∀ᵐ x ∂frameVolume e,
        ∑ i, (((c'.1 x).2 i).2 i + frameDivergence he i x * (c'.1 x).1.2 i) = 0) ∧
      ‖π (P c')‖ ≤ R := by
  obtain ⟨R, hR⟩ := exists_angularCoeffs_norm_add_smul_le hh horth hexp
  refine ⟨R, fun c => ?_⟩
  obtain ⟨c₁, h₁, hco⟩ := exists_gaugeEquivalent_coclosed hP hE hu c
  obtain ⟨l, ⟨F, hF, hF1, hFl⟩, hle⟩ := hR (π (P c₁))
  obtain ⟨c₂, h₂, hc₂⟩ := exists_gaugeCarries_angularForm hE hu hF hF1 hFl c₁
  obtain ⟨hπ₂, hco₂⟩ := harmonicCoordinates_add_sum hh horth hπ (4 * Real.pi) l
    (J := P c₁) (K := P c₂) (by
      filter_upwards [hc₂, hP c₁, hP c₂] with x e1 e2 e3
      rw [e3, e2]
      exact e1)
  exact ⟨c₂, h₁.trans hE ⟨F, h₂⟩, (coclosed_iff hP c₂).2 (hco₂ ((coclosed_iff hP c₁).1 hco)),
    hπ₂ ▸ hle⟩

end SeibergWitten

end
