/-
Coefficients on square integrable functions and on jets of class `L²_1`.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Embedding
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Operators with continuous coefficients on `L²` and `L²_1`

A continuous field of linear maps on a compact space acts on square integrable functions, and in
dimension three a continuous field of bilinear maps takes two jets of class `L²_1` to a square
integrable function, both functions being of class `L⁴`.

## Main results

* `Manifold.SobolevEmbedding.exists_coefficientLp`: the operator of a field of linear maps.
* `Manifold.SobolevEmbedding.exists_bilinLp`: the bilinear operator of a field of bilinear maps.
* `Manifold.SobolevEmbedding.exists_jetComp`: composition of jets with a fixed linear map.
-/

open MeasureTheory Set Module Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace Manifold.SobolevEmbedding

/-- A continuous function with values in finite-dimensional linear maps is detected on vectors. -/
theorem continuous_toContinuousLinearMap {X V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : X → V →L[ℝ] W}
    (h : ∀ v, Continuous fun x => A x v) : Continuous A :=
  continuous_clm_apply.2 h

section Lp

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {ν : Measure M}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A continuous field of linear maps acts on square integrable functions.** -/
theorem exists_coefficientLp {A : M → V →L[ℝ] W} (hA : Continuous A) :
    ∃ T : Lp V 2 ν →L[ℝ] Lp W 2 ν, ∀ f, ⇑(T f) =ᵐ[ν] fun x => A x (f x) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖A x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace A).exists_bound_of_continuous hA
    exact ⟨C, hC⟩
  have hm : ∀ f : Lp V 2 ν, MemLp (fun x => A x (f x)) 2 ν := fun f =>
    (Lp.memLp f).of_le_mul (c := C)
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hA.aestronglyMeasurable
        (Lp.memLp f).1)
      (ae_of_all _ fun x => ((A x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))
  let T : Lp V 2 ν →ₗ[ℝ] Lp W 2 ν :=
    { toFun := fun f => (hm f).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [Pi.add_apply] at hx ⊢
        rw [hx, map_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [Pi.smul_apply] at hx ⊢
        rw [hx, map_smul] }
  refine ⟨T.mkContinuous |C| fun f => ?_, fun f => (hm f).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hm f).coeFn_toLp] with x hx
  show ‖(hm f).toLp _ x‖ ≤ _
  rw [hx]
  exact ((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _))

end Lp

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A fixed linear map acts on jets of class `L²_1`**, on the function and on its weak
derivatives. -/
theorem exists_jetComp (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] W) :
    ∃ T : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets W he),
      ∀ J, ∀ᵐ x ∂frameVolume e,
        (T J).1 x = (L ((J.1 x).1), fun i => L ((J.1 x).2 i)) := by
  let L' : V × (ι → V) →L[ℝ] W × (ι → W) :=
    L.prodMap (ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i))
  have hmem : ∀ J : ↥(frameSobolevJets V he),
      L'.compLpL 2 (frameVolume e) J.1 ∈ frameSobolevJets W he := fun J i => by
    refine ((J.2 i).clm_comp L).congr ?_ ?_
    all_goals
      filter_upwards [L'.coeFn_compLp J.1] with x hx
      show _ = _
      rw [show (L'.compLpL 2 (frameVolume e) J.1) x = L' (J.1 x) from hx]
      rfl
  exact ⟨((L'.compLpL 2 (frameVolume e)).comp (frameSobolevJets V he).subtypeL).codRestrict _ hmem,
    fun J => L'.coeFn_compLp J.1⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W] in
/-- The bound of Hölder for a bilinear expression with variable coefficients in two functions of
class `L⁴`. -/
theorem eLpNorm_bilin_coeff_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {B : X → V →L[ℝ] V' →L[ℝ] W} {C : ℝ} (hC : ∀ x, ‖B x‖ ≤ C) {f : X → V} {g : X → V'}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x => B x (f x) (g x)) 2 ν ≤ C.toNNReal * eLpNorm f 4 ν * eLpNorm g 4 ν := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h1 : eLpNorm (fun x => B x (f x) (g x)) 2 ν ≤
      C.toNNReal * eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 ν := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C.toNNReal)
      (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) _
    simp only [coe_nnnorm, NNReal.coe_mul, norm_mul, norm_norm]
    calc ‖B x (f x) (g x)‖ ≤ ‖B x‖ * ‖f x‖ * ‖g x‖ := (B x).le_opNorm₂ _ _
      _ = ‖B x‖ * (‖f x‖ * ‖g x‖) := mul_assoc _ _ _
      _ ≤ C.toNNReal * (‖f x‖ * ‖g x‖) :=
          mul_le_mul_of_nonneg_right ((hC x).trans (Real.le_coe_toNNReal C)) (by positivity)
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2)
    hf.norm hg.norm (fun r s => r * s) 1 (ae_of_all _ fun x => by simp)).trans (le_of_eq ?_))
  rw [eLpNorm_norm, eLpNorm_norm]
  simp

/-- A continuous field of bilinear maps takes two jets of class `L²_1` to a square integrable
function, with a bound by the norms of the jets. -/
theorem exists_eLpNorm_bilin_coeff_le [T2Space M] [CompactSpace M] (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {B : M → V →L[ℝ] V' →L[ℝ] W} (hB : Continuous B) :
    ∃ c : ℝ≥0, ∀ (J : ↥(frameSobolevJets V he)) (K : ↥(frameSobolevJets V' he)),
      MemLp (fun x => B x (J.1 x).1 (K.1 x).1) 2 (frameVolume e) ∧
        eLpNorm (fun x => B x (J.1 x).1 (K.1 x).1) 2 (frameVolume e) ≤
          c * eLpNorm J.1 2 (frameVolume e) * eLpNorm K.1 2 (frameVolume e) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖B x‖ ≤ C := by
    have hn : Continuous fun x => ‖B x‖ :=
      (continuous_norm (E := V →L[ℝ] V' →L[ℝ] W)).comp hB
    obtain ⟨C, hC⟩ := (isCompact_range hn).bddAbove
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  obtain ⟨C₁, h₁⟩ := exists_eLpNorm_fst_le_jet (V := V) hE he (p := 4) (by norm_num)
  obtain ⟨C₂, h₂⟩ := exists_eLpNorm_fst_le_jet (V := V') hE he (p := 4) (by norm_num)
  refine ⟨C.toNNReal * C₁ * C₂, fun J K => ?_⟩
  obtain ⟨hJ, hJle⟩ := h₁ J
  obtain ⟨hK, hKle⟩ := h₂ K
  have hle := (eLpNorm_bilin_coeff_le hC hJ.1 hK.1).trans
    (mul_le_mul' (mul_le_mul' le_rfl hJle) hKle)
  have hmeas : AEStronglyMeasurable (fun x => B x (J.1 x).1 (K.1 x).1) (frameVolume e) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hB.aestronglyMeasurable
        hJ.1) hK.1
  refine ⟨⟨hmeas, hle.trans_lt ?_⟩, hle.trans (le_of_eq ?_)⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp J.1).eLpNorm_lt_top))
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp K.1).eLpNorm_lt_top)
  · push_cast
    ring

/-- **A continuous field of bilinear maps takes two jets of class `L²_1` to a square integrable
function**, on a closed three-manifold with a frame. -/
theorem exists_bilinLp [T2Space M] [CompactSpace M] (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {B : M → V →L[ℝ] V' →L[ℝ] W} (hB : Continuous B) :
    ∃ T : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V' he) →L[ℝ]
        Lp W 2 (frameVolume e),
      ∀ J K, ⇑(T J K) =ᵐ[frameVolume e] fun x => B x (J.1 x).1 (K.1 x).1 := by
  obtain ⟨c, hm⟩ := exists_eLpNorm_bilin_coeff_le hE he hB
  let T : ↥(frameSobolevJets V he) →ₗ[ℝ] ↥(frameSobolevJets V' he) →ₗ[ℝ]
      Lp W 2 (frameVolume e) :=
    LinearMap.mk₂ ℝ (fun J K => (hm J K).1.toLp)
      (fun J J' K => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add J.1 J'.1] with x hx
        simp only [Submodule.coe_add, Pi.add_apply] at hx ⊢
        rw [hx, Prod.fst_add, map_add, _root_.add_apply])
      (fun a J K => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a J.1] with x hx
        simp only [SetLike.val_smul, Pi.smul_apply] at hx ⊢
        rw [hx, Prod.smul_fst, map_smul, _root_.smul_apply])
      (fun J K K' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add K.1 K'.1] with x hx
        simp only [Submodule.coe_add, Pi.add_apply] at hx ⊢
        rw [hx, Prod.fst_add, map_add])
      (fun a J K => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a K.1] with x hx
        simp only [SetLike.val_smul, Pi.smul_apply] at hx ⊢
        rw [hx, Prod.smul_fst, map_smul])
  refine ⟨T.mkContinuous₂ c fun J K => ?_, fun J K => (hm J K).1.coeFn_toLp⟩
  show ‖(hm J K).1.toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono ?_ (hm J K).2).trans (le_of_eq ?_)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
      (Lp.eLpNorm_ne_top _)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    rfl

end Jets

end Manifold.SobolevEmbedding
