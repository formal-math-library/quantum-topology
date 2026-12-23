/-
First order operators with continuous coefficients on jets of class `L²_1`.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.SeibergWitten.CubeLinearization

/-!
# Operators with continuous coefficients on jets

On a closed manifold with a frame a continuous field of linear maps acts boundedly on square
integrable functions, and on the values and derivatives of functions of class `L²_1`, linearly and
continuously in the field.  Smooth functions are of class `L²_1`, and square integrable functions
orthogonal to all of them vanish.

## Main definitions

* `FarTopology.InstantonClosed.fieldOp`: multiplication by a continuous field.
* `FarTopology.InstantonClosed.jetOp`: a field applied to the value and derivatives of a jet.
-/

open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Field

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Multiplication of square integrable functions by a continuous field of linear maps, linear and
continuous in the field. -/
def fieldOp (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, V →L[ℝ] W) →L[ℝ] Lp V 2 μ →L[ℝ] Lp W 2 μ :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL μ ∞ 2 2 ∘L ContinuousMap.toLp ∞ μ ℝ

omit [SecondCountableTopology X] in
/-- Multiplication is pointwise. -/
theorem coeFn_fieldOp (μ : Measure X) [IsFiniteMeasure μ] (B : C(X, V →L[ℝ] W)) (f : Lp V 2 μ) :
    fieldOp μ B f =ᵐ[μ] fun x => B x (f x) := by
  filter_upwards [(ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder (r := 2)
      (ContinuousMap.toLp ∞ μ ℝ B) f,
    ContinuousMap.coeFn_toLp (p := ∞) μ (𝕜 := ℝ) B] with x h hB
  simp only [fieldOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  rw [h, hB]
  rfl

end Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A field of linear maps applied to the value and the derivatives of a jet of class `L²_1`,
linear and continuous in the field. -/
def jetOp (he : IsLocalFrameOn I E ∞ e univ) (V W : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    C(M, (V × (ι → V)) →L[ℝ] W) →L[ℝ] ↥(frameSobolevJets V he) →L[ℝ]
      Lp W 2 (frameVolume e) :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume he
  haveI := SeibergWitten.secondCountableTopology_of_compact he
  (frameSobolevJets V he).subtypeL.precomp (Lp W 2 (frameVolume e)) ∘L fieldOp (frameVolume e)

omit [T2Space M] in
/-- The field is applied pointwise. -/
theorem coeFn_jetOp (he : IsLocalFrameOn I E ∞ e univ)
    (B : C(M, (V × (ι → V)) →L[ℝ] W)) (J : ↥(frameSobolevJets V he)) :
    jetOp he V W B J =ᵐ[frameVolume e] fun x => B x (J.1 x) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  exact coeFn_fieldOp (frameVolume e) B J.1

/-- A smooth function is of class `L²_1`, with its derivatives along the frame. -/
theorem exists_jet_of_smooth (he : IsLocalFrameOn I E ∞ e univ) {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) :
    ∃ J : ↥(frameSobolevJets V he),
      (∀ᵐ x ∂frameVolume e, J.1 x = (F x, fun i => frameDeriv e i F x)) ∧
        SeibergWitten.jetValue he V J =ᵐ[frameVolume e] F := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : Continuous fun x => ((F x, fun i => frameDeriv e i F x) : V × (ι → V)) :=
    hF.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hF.of_le (by simp)) le_rfl)
  have hm : MemLp (fun x => ((F x, fun i => frameDeriv e i F x) : V × (ι → V))) 2
      (frameVolume e) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set J := Manifold.sobolevJetOf he _ hm
    fun i => isWeakFrameDeriv_frameDeriv he i (hF.of_le (by simp))
  have hJ : ∀ᵐ x ∂frameVolume e, J.1 x = (F x, fun i => frameDeriv e i F x) :=
    Manifold.sobolevJetOf_ae he _ _ _
  refine ⟨J, hJ, ?_⟩
  filter_upwards [SeibergWitten.coeFn_jetValue he J, hJ] with x h1 h2
  rw [h1, h2]

omit [BoundarylessManifold I M] in
/-- A square integrable function orthogonal to all smooth functions vanishes. -/
theorem eq_zero_of_forall_smooth {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {he : IsLocalFrameOn I E ∞ e univ}
    {d : Lp F 2 (frameVolume e)}
    (horth : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ → ∫ x, ⟪d x, φ x⟫ ∂frameVolume e = 0) :
    d = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  refine Lp.ext ?_
  have hd0 : ∀ w : F, ∀ᵐ x ∂frameVolume e, ⟪d x, w⟫ = 0 := fun w => by
    have hm : LocallyIntegrable (fun x => ⟪d x, w⟫) (frameVolume e) := fun x => by
      obtain ⟨s, hs, hsi⟩ := (Lp.memLp d).locallyIntegrable one_le_two x
      exact ⟨s, hs, Integrable.inner_const hsi w⟩
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hm fun g hg _ => ?_
    rw [← horth (fun x => g x • w) (hg.smul contMDiff_const)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_right, smul_eq_mul]
  have hall : ∀ᵐ x ∂frameVolume e, ∀ i, ⟪d x, stdOrthonormalBasis ℝ F i⟫ = 0 :=
    ae_all_iff.2 fun i => hd0 _
  filter_upwards [hall, Lp.coeFn_zero F 2 (frameVolume e)] with x hx h0
  rw [h0, Pi.zero_apply, ← (stdOrthonormalBasis ℝ F).sum_repr' (d x)]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_comm, hx i, zero_smul]

end FarTopology.InstantonClosed
