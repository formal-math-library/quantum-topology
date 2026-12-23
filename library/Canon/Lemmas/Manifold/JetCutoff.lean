/-
Multiplication of jets of class `L²_1` by bounded smooth functions with bounded derivatives.
-/
import Canon.Manifold.SobolevJets
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.Manifold.WeakFrameLeibniz
import Canon.Lemmas.Manifold.Divergence.Frame
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Cut-offs of jets

On a framed manifold, compact or not, a smooth function which is bounded with its derivatives
along the frame multiplies the space `L²_1` into itself, by the rule of Leibniz.

## Main definitions

* `Manifold.IsBoundedCutoff`: smooth, bounded, with bounded derivatives along the frame.
* `Manifold.jetSmul`: the multiplication.

## Main results

* `Manifold.coeFn_jetSmul`: the rule of Leibniz.
* `Manifold.isBoundedCutoff_comp`: a bounded function of an exhaustion with bounded derivatives.
-/

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- A smooth real function, bounded with its derivatives along the frame. -/
structure IsBoundedCutoff (e : ι → (x : M) → TangentSpace I x) (θ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ θ
  exists_bound : ∃ C, ∀ x, |θ x| ≤ C ∧ ∀ i, |frameDeriv e i θ x| ≤ C

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map on jets at a point of the multiplication by a function. -/
def leibnizField (e : ι → (x : M) → TangentSpace I x) (θ : M → ℝ) (x : M) :
    V × (ι → V) →L[ℝ] V × (ι → V) :=
  θ x • ContinuousLinearMap.id ℝ (V × (ι → V)) +
    (ContinuousLinearMap.inr ℝ V (ι → V)).comp
      (ContinuousLinearMap.pi fun i => frameDeriv e i θ x • ContinuousLinearMap.fst ℝ V (ι → V))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M] [Fintype ι] in
/-- Its value. -/
theorem leibnizField_apply (θ : M → ℝ) (x : M) (J : V × (ι → V)) :
    leibnizField e θ x J = (θ x • J.1, fun i => θ x • J.2 i + frameDeriv e i θ x • J.1) := by
  ext <;> simp [leibnizField]

omit [BoundarylessManifold I M] in
/-- The multiplication of jets at a point is an essentially bounded field. -/
theorem memLp_top_leibnizField (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) [FiniteDimensional ℝ V] :
    MemLp (leibnizField (V := V) e θ) ∞ (frameVolume e) := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have hd : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ.contMDiff
      (by simp)
  have hc : Continuous (leibnizField (V := V) e θ) := continuous_clm_apply.2 fun J => by
    simp only [leibnizField_apply]
    exact (hθ.contMDiff.continuous.smul continuous_const).prodMk (continuous_pi fun i =>
      (hθ.contMDiff.continuous.smul continuous_const).add ((hd i).smul continuous_const))
  refine memLp_top_of_bound hc.aestronglyMeasurable (2 * C) (ae_of_all _ fun x => ?_)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x).1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  rw [leibnizField_apply]
  have h1 : ‖θ x • J.1‖ ≤ C * ‖J‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hC x).1 (norm_fst_le J) (norm_nonneg _) hC0
  refine norm_prod_le_iff.2 ⟨h1.trans (by nlinarith [norm_nonneg J]),
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_add_le _ _).trans ?_⟩
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [mul_le_mul (hC x).1 ((norm_le_pi_norm J.2 i).trans (norm_snd_le J)) (norm_nonneg _) hC0,
    mul_le_mul ((hC x).2 i) (norm_fst_le J) (norm_nonneg _) hC0]

variable [T2Space M] [FiniteDimensional ℝ V]

/-- The product of a jet is a jet. -/
theorem fieldMulL_leibnizField_mem (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) (J : ↥(frameSobolevJets V he)) :
    fieldMulL (frameVolume e) (leibnizField e θ) (memLp_top_leibnizField he hθ) J.1 ∈
      frameSobolevJets V he := fun i => by
  have := isLocallyFiniteMeasure_frameVolume he
  have hf : LocallyIntegrable (fun x => (J.1 x).1) (frameVolume e) :=
    ((ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1)).locallyIntegrable one_le_two
  have h := (J.2 i).smul_left hθ.contMDiff
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ.contMDiff
      (by simp)) hf
  refine h.congr ?_ ?_
  · filter_upwards [coeFn_fieldMulL (memLp_top_leibnizField (V := V) he hθ) J.1] with x hx
    rw [hx, leibnizField_apply]
  · filter_upwards [coeFn_fieldMulL (memLp_top_leibnizField (V := V) he hθ) J.1] with x hx
    rw [hx, leibnizField_apply]

/-- Multiplication of jets by a bounded function with bounded derivatives. -/
def jetSmul (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ} (hθ : IsBoundedCutoff e θ) :
    ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V he) :=
  (fieldMulL (frameVolume e) (leibnizField e θ) (memLp_top_leibnizField he hθ) ∘L
    (frameSobolevJets V he).subtypeL).codRestrict (frameSobolevJets V he) fun J => by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      exact fieldMulL_leibnizField_mem he hθ J

/-- **The rule of Leibniz.** -/
theorem coeFn_jetSmul (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (J : ↥(frameSobolevJets V he)) :
    (jetSmul he hθ J).1 =ᵐ[frameVolume e] fun x =>
      (θ x • (J.1 x).1, fun i => θ x • (J.1 x).2 i + frameDeriv e i θ x • (J.1 x).1) := by
  filter_upwards [coeFn_fieldMulL (memLp_top_leibnizField (V := V) he hθ) J.1] with x hx
  rw [← leibnizField_apply]
  exact hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [Fintype ι] [IsManifold I ∞ M] in
/-- A bounded function with bounded derivative of a function with bounded derivatives. -/
theorem isBoundedCutoff_comp {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) {B : ℝ}
    (hB : ∀ x i, |frameDeriv e i τ x| ≤ B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {C : ℝ}
    (hC : ∀ t, |ψ t| ≤ C ∧ |deriv ψ t| ≤ C) : IsBoundedCutoff e (fun x => ψ (τ x)) := by
  refine ⟨hψ.comp_contMDiff hτ, max C (C * B), fun x => ⟨(hC _).1.trans (le_max_left _ _),
    fun i => ?_⟩⟩
  have h : frameDeriv e i (fun y => ψ (τ y)) x = deriv ψ (τ x) * frameDeriv e i τ x := by
    have hψ' : DifferentiableAt ℝ ψ (τ x) := (hψ.differentiable (by simp)) _
    have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr hψ'.hasFDerivAt).comp x
      (hτ.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
    have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1
    refine (h2.trans ?_)
    change fderiv ℝ ψ (τ x) (frameDeriv e i τ x) = _
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [h, abs_mul]
  exact (mul_le_mul (hC _).2 (hB x i) (abs_nonneg _) ((abs_nonneg _).trans (hC 0).1)).trans
    (le_max_right _ _)

end Manifold
