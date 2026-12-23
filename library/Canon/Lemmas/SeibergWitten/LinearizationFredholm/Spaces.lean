/-
Values of Sobolev jets in Lebesgue spaces and compactness of multiplication operators.
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Geometry.Manifold.Metrizable
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.FieldMul
import Canon.Lemmas.Manifold.SobolevEmbedding.Embedding
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces.Basic

/-!
# Values of jets of class `L²_1` on closed three-manifolds

On a closed three-manifold with a frame the value of a jet of class `L²_1` lies in `L²`, compactly
(`SeibergWitten.isCompactOperator_jetValue`), and in `L⁴`, continuously.  Hence multiplication by a
continuous field of bilinear maps and a fixed `L⁴` function is a compact operator from `L²_1` to
`L²`: it is the limit in norm of the operators of continuous functions, which factor through the
compact inclusion in `L²`.

## Main definitions

* `SeibergWitten.jetValueFour`: the value of a jet in `L⁴`.
* `SeibergWitten.jetFieldMul`: multiplication of the value by a field and an `L⁴` function.

## Main results

* `SeibergWitten.isCompactOperator_jetFieldMul`: the compactness of multiplication.
-/

open Set Filter Topology MeasureTheory Module Manifold
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The value of a jet is of class `L⁴`. -/
theorem memLp_four_fst (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets V he)) : MemLp (fun x => (J.1 x).1) 4 (frameVolume e) :=
  ((SobolevEmbedding.exists_eLpNorm_fst_le_jet hE he (by norm_num)).choose_spec J).1

/-- The value of a jet in `L⁴`, as a linear map. -/
def jetValueFourLinear (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets V he) →ₗ[ℝ] Lp V 4 (frameVolume e) where
  toFun J := (memLp_four_fst hE he J).toLp _
  map_add' J K := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add J.1 K.1] with x hx
    show ((J.1 + K.1 : Lp (V × (ι → V)) 2 (frameVolume e)) x).1 = _
    rw [hx]
    rfl
  map_smul' c J := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c J.1] with x hx
    show ((c • J.1 : Lp (V × (ι → V)) 2 (frameVolume e)) x).1 = _
    rw [hx]
    rfl

/-- The value of a jet in `L⁴`. -/
def jetValueFour (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ↥(frameSobolevJets V he) →L[ℝ] Lp V 4 (frameVolume e) :=
  (jetValueFourLinear hE he).mkContinuous
    ((SobolevEmbedding.exists_eLpNorm_fst_le_jet (V := V) hE he
      (show (4 : ℝ≥0∞) ≤ 6 by norm_num)).choose) fun J => by
    have h := ((SobolevEmbedding.exists_eLpNorm_fst_le_jet (V := V) hE he
      (show (4 : ℝ≥0∞) ≤ 6 by norm_num)).choose_spec J).2
    rw [jetValueFourLinear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Submodule.coe_norm,
      Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h

/-- The value in `L⁴` is the value. -/
theorem coeFn_jetValueFour (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets V he)) :
    jetValueFour hE he V J =ᵐ[frameVolume e] fun x => (J.1 x).1 :=
  MemLp.coeFn_toLp (memLp_four_fst hE he J)

variable {C W : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Multiplication of the value of a jet by a continuous field of bilinear maps and a function
of class `L⁴`, linear and continuous in the function. -/
def jetFieldMul (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (B : C(M, C →L[ℝ] V →L[ℝ] W)) :
    Lp C 4 (frameVolume e) →L[ℝ] ↥(frameSobolevJets V he) →L[ℝ] Lp W 2 (frameVolume e) :=
  haveI := isFiniteMeasure_frameVolume he
  haveI := secondCountableTopology_of_compact he
  (ContinuousLinearMap.precomp (Lp W 2 (frameVolume e)) (jetValueFour hE he V)) ∘L
    fieldMul (frameVolume e) B

/-- Multiplication is pointwise. -/
theorem coeFn_jetFieldMul (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (B : C(M, C →L[ℝ] V →L[ℝ] W)) (c : Lp C 4 (frameVolume e)) (J : ↥(frameSobolevJets V he)) :
    jetFieldMul hE he B c J =ᵐ[frameVolume e] fun x => B x (c x) (J.1 x).1 := by
  have := isFiniteMeasure_frameVolume he
  have := secondCountableTopology_of_compact he
  filter_upwards [coeFn_fieldMul (frameVolume e) B c (jetValueFour hE he V J),
    coeFn_jetValueFour hE he J] with x hx hx'
  rw [← hx']
  exact hx

/-- **Compactness of multiplication.**  Multiplication by a continuous field and a function of
class `L⁴` is a compact operator from `L²_1` to `L²`. -/
theorem isCompactOperator_jetFieldMul [CompleteSpace W] (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (B : C(M, C →L[ℝ] V →L[ℝ] W))
    (c : Lp C 4 (frameVolume e)) : IsCompactOperator (jetFieldMul hE he B c) := by
  have := isFiniteMeasure_frameVolume he
  have := secondCountableTopology_of_compact he
  refine (ContinuousMap.toLp_denseRange (μ := frameVolume e) C ℝ (p := 4) (by norm_num)).induction_on
    c (isClosed_setOfPred_isCompactOperator.preimage (jetFieldMul hE he B).continuous) fun g => ?_
  set L : C(M, V →L[ℝ] W) := ⟨fun x => B x (g x), B.continuous.clm_apply g.continuous⟩
  have hfac : jetFieldMul hE he B (ContinuousMap.toLp 4 (frameVolume e) ℝ g) =
      (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL (frameVolume e) ∞ 2 2
        (ContinuousMap.toLp ∞ (frameVolume e) ℝ L) ∘L jetValue he V := by
    refine ContinuousLinearMap.ext fun J => Lp.ext ?_
    have h3 := coeFn_jetValue he J
    filter_upwards [coeFn_jetFieldMul hE he B (ContinuousMap.toLp 4 (frameVolume e) ℝ g) J,
      (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder (r := 2)
        (ContinuousMap.toLp ∞ (frameVolume e) ℝ L) (jetValue he V J),
      ContinuousMap.coeFn_toLp (p := 4) (frameVolume e) (𝕜 := ℝ) g,
      ContinuousMap.coeFn_toLp (p := ∞) (frameVolume e) (𝕜 := ℝ) L,
      h3] with x h h2 hg hL hJ
    rw [h, hg]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
    rw [h2, hL, hJ]
    rfl
  show IsCompactOperator (jetFieldMul hE he B (ContinuousMap.toLp 4 (frameVolume e) ℝ g))
  rw [hfac]
  exact (isCompactOperator_jetValue (V := V) he).clm_comp
    ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL (frameVolume e) ∞ 2 2
      (ContinuousMap.toLp ∞ (frameVolume e) ℝ L))

end SeibergWitten
