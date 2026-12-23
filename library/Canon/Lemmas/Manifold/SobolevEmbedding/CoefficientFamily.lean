/-
Operators with continuous coefficients depend linearly and boundedly on the coefficients.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Operators as functions of their coefficients

On a compact space the operator of a continuous field of linear maps is a bounded linear function
of the field, for the uniform norm, and so is the bilinear operator on jets of class `L²_1` of a
field of bilinear maps.  A smooth curve of coefficients gives a smooth curve of operators.

## Main results

* `Manifold.SobolevEmbedding.exists_coefficientLpCLM`: linear fields.
* `Manifold.SobolevEmbedding.exists_bilinLpCLM`: bilinear fields.
-/

open MeasureTheory Set Module Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace Manifold.SobolevEmbedding

/-- The operator of a field of linear maps given by coefficients is linear in them and bounded. -/
theorem norm_coefficientLp_le {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [CompactSpace M] {ν : Measure M} {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] V →L[ℝ] W) (A : C(M, X)) {f : Lp V 2 ν} {F : Lp W 2 ν}
    (hF : ⇑F =ᵐ[ν] fun x => L (A x) (f x)) : ‖F‖ ≤ ‖L‖ * ‖A‖ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hF] with x hx
  rw [hx]
  exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (A.norm_coe_le_norm x) L.opNorm_nonneg) (norm_nonneg _))

/-- **The operator as a function of the coefficients of a field of linear maps.** -/
theorem exists_coefficientLpCLM {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (ν : Measure M) {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (L : X →L[ℝ] V →L[ℝ] W) :
    ∃ T : C(M, X) →L[ℝ] (Lp V 2 ν →L[ℝ] Lp W 2 ν),
      ∀ A f, ⇑(T A f) =ᵐ[ν] fun x => L (A x) (f x) := by
  choose T hT using fun A : C(M, X) =>
    exists_coefficientLp (ν := ν) (A := fun x => L (A x)) (L.continuous.comp A.continuous)
  let T' : C(M, X) →ₗ[ℝ] (Lp V 2 ν →L[ℝ] Lp W 2 ν) :=
    { toFun := T
      map_add' := fun A B => ContinuousLinearMap.ext fun f => Lp.ext (by
        rw [_root_.add_apply]
        filter_upwards [Lp.coeFn_add (T A f) (T B f), hT (A + B) f, hT A f, hT B f]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, h3, h4, ContinuousMap.add_apply, map_add, _root_.add_apply])
      map_smul' := fun c A => ContinuousLinearMap.ext fun f => Lp.ext (by
        rw [_root_.smul_apply, RingHom.id_apply]
        filter_upwards [Lp.coeFn_smul c (T A f), hT (c • A) f, hT A f] with x h1 h2 h3
        rw [h1, Pi.smul_apply, h2, h3, ContinuousMap.smul_apply, map_smul, _root_.smul_apply]) }
  exact ⟨T'.mkContinuous ‖L‖ fun A => (T A).opNorm_le_bound (by positivity) fun f =>
    norm_coefficientLp_le L A (hT A f), hT⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [T2Space M] [FiniteDimensional ℝ W] in
/-- The bound of the bilinear operator by the uniform norm of its coefficients. -/
theorem norm_bilinLp_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {he : IsLocalFrameOn I E ∞ e univ} {C₁ C₂ : ℝ≥0}
    (h₁ : ∀ J : ↥(frameSobolevJets V he), MemLp (fun x => (J.1 x).1) 4 (frameVolume e) ∧
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ C₁ * eLpNorm J.1 2 (frameVolume e))
    (h₂ : ∀ K : ↥(frameSobolevJets V' he), MemLp (fun x => (K.1 x).1) 4 (frameVolume e) ∧
      eLpNorm (fun x => (K.1 x).1) 4 (frameVolume e) ≤ C₂ * eLpNorm K.1 2 (frameVolume e))
    {L : X → V →L[ℝ] V' →L[ℝ] W} {c : ℝ≥0} (hc : ∀ z, ‖L z‖ ≤ c * ‖z‖) (A : C(M, X))
    {F : Lp W 2 (frameVolume e)}
    (J : ↥(frameSobolevJets V he)) (K : ↥(frameSobolevJets V' he))
    (hF : ⇑F =ᵐ[frameVolume e] fun x => L (A x) (J.1 x).1 (K.1 x).1) :
    ‖F‖ ≤ c * ‖A‖ * (C₁ * ‖J‖) * (C₂ * ‖K‖) := by
  obtain ⟨hJ, hJle⟩ := h₁ J
  obtain ⟨hK, hKle⟩ := h₂ K
  have hCA : ∀ x, ‖L (A x)‖ ≤ c * ‖A‖ := fun x =>
    (hc _).trans (mul_le_mul_of_nonneg_left (A.norm_coe_le_norm x) c.coe_nonneg)
  have h : eLpNorm F 2 (frameVolume e) ≤ ((c : ℝ) * ‖A‖).toNNReal *
      (C₁ * eLpNorm J.1 2 (frameVolume e)) * (C₂ * eLpNorm K.1 2 (frameVolume e)) :=
    (le_of_eq (eLpNorm_congr_ae hF)).trans ((eLpNorm_bilin_coeff_le hCA hJ.1 hK.1).trans
      (mul_le_mul' (mul_le_mul' le_rfl hJle) hKle))
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono ?_ h).trans (le_of_eq ?_)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal, ← Lp.norm_def, ← Lp.norm_def,
      Real.coe_toNNReal _ (mul_nonneg c.coe_nonneg (norm_nonneg _))]
    rfl

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ W] in
/-- A square integrable class given by a linear field is linear in the field. -/
theorem bilinLp_apply_add {X : Type*} [AddCommGroup X] [Module ℝ X]
    {he : IsLocalFrameOn I E ∞ e univ} (L : X →ₗ[ℝ] V →L[ℝ] V' →L[ℝ] W) {A B : M → X}
    {J : ↥(frameSobolevJets V he)} {K : ↥(frameSobolevJets V' he)}
    {FA FB F : Lp W 2 (frameVolume e)} (r : ℝ)
    (hA : ⇑FA =ᵐ[frameVolume e] fun x => L (A x) (J.1 x).1 (K.1 x).1)
    (hB : ⇑FB =ᵐ[frameVolume e] fun x => L (B x) (J.1 x).1 (K.1 x).1)
    (hF : ⇑F =ᵐ[frameVolume e] fun x => L (A x + r • B x) (J.1 x).1 (K.1 x).1) :
    F = FA + r • FB := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add FA (r • FB), Lp.coeFn_smul r FB, hA, hB, hF] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, map_add, map_smul, _root_.add_apply,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] in
/-- A family of bounded bilinear maps which is linear in its index on vectors and bounded is a
bounded linear map. -/
theorem exists_clm_bilinear {C D D' Y : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : C → D →L[ℝ] D' →L[ℝ] Y)
    (hlin : ∀ (r : ℝ) A B J K, T (A + r • B) J K = T A J K + r • T B J K) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ A J K, ‖T A J K‖ ≤ κ * ‖A‖ * ‖J‖ * ‖K‖) :
    ∃ S : C →L[ℝ] D →L[ℝ] D' →L[ℝ] Y, ∀ A, S A = T A := by
  have h0 : ∀ J K, T 0 J K = 0 := fun J K => by
    have h := hb 0 J K
    rw [norm_zero, mul_zero, zero_mul, zero_mul] at h
    exact norm_le_zero_iff.1 h
  let L : C →ₗ[ℝ] D →L[ℝ] D' →L[ℝ] Y :=
    { toFun := T
      map_add' := fun A B => ContinuousLinearMap.ext fun J => ContinuousLinearMap.ext fun K => by
        simpa using hlin 1 A B J K
      map_smul' := fun r A => ContinuousLinearMap.ext fun J => ContinuousLinearMap.ext fun K => by
        simpa [h0] using hlin r 0 A J K }
  have hL : ∀ A, ‖L A‖ ≤ κ * ‖A‖ := fun A =>
    (T A).opNorm_le_bound₂ (mul_nonneg hκ (norm_nonneg _)) (hb A)
  have hc : Continuous L := AddMonoidHomClass.continuous_of_bound L κ hL
  exact ⟨⟨L, hc⟩, fun A => rfl⟩

/-- **The bilinear operator as a function of the coefficients of a field of bilinear maps.** -/
theorem exists_bilinLpCLM (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] V →L[ℝ] V' →L[ℝ] W) {c : ℝ≥0} (hc : ∀ z, ‖L z‖ ≤ c * ‖z‖) :
    ∃ T : C(M, X) →L[ℝ] (↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V' he) →L[ℝ]
          Lp W 2 (frameVolume e)),
      ∀ A J K, ⇑(T A J K) =ᵐ[frameVolume e] fun x => L (A x) (J.1 x).1 (K.1 x).1 := by
  choose T hT using fun A : C(M, X) =>
    exists_bilinLp hE he (B := fun x => L (A x)) (L.continuous.comp A.continuous)
  obtain ⟨C₁, h₁⟩ := exists_eLpNorm_fst_le_jet (V := V) hE he (p := 4) (by norm_num)
  obtain ⟨C₂, h₂⟩ := exists_eLpNorm_fst_le_jet (V := V') hE he (p := 4) (by norm_num)
  have hlin : ∀ (r : ℝ) A B J K, T (A + r • B) J K = T A J K + r • T B J K := fun r A B J K =>
    bilinLp_apply_add L.toLinearMap r (hT A J K) (hT B J K) (hT (A + r • B) J K)
  have hb : ∀ A J K, ‖T A J K‖ ≤ (c : ℝ) * C₁ * C₂ * ‖A‖ * ‖J‖ * ‖K‖ := fun A J K =>
    (norm_bilinLp_le h₁ h₂ hc A J K (hT A J K)).trans (le_of_eq (by ring))
  obtain ⟨S, hS⟩ := exists_clm_bilinear T hlin (by positivity) hb
  exact ⟨S, fun A J K => by rw [hS A]; exact hT A J K⟩

end Manifold.SobolevEmbedding
