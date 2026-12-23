/-
The co-closed slice of the configurations and its closure in square mean.
-/
import Canon.Lemmas.SeibergWitten.Compactness.ZeroSet
import Canon.Lemmas.SeibergWitten.FrameTransport.Symmetric
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Canon.Lemmas.SeibergWitten.Invariance.Spaces.Basic

/-!
# The slice and its phases

For the invariance of the count the configurations of a reference frame `e` are restricted to
those with co-closed one-form.  They are included in the closure of their values in the Euclidean
`L²` space of triples, and multiplication of the spinor by `i` generates the phases.

## Main definitions and results

* `SeibergWitten.sliceTarget`, `SeibergWitten.sliceIncl`: its closure in square mean, with the
  inclusion.
* `SeibergWitten.exists_slicePhase`: the generator of the phases on both spaces.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The slice is a normed group (a shortcut for the search of instances). -/
instance normedAddCommGroupCoclosedSlice (he : IsLocalFrameOn I E ∞ e univ) :
    NormedAddCommGroup (coclosedSlice he) :=
  (coclosedSlice he).normedAddCommGroup

/-- The slice is a normed space (a shortcut for the search of instances). -/
instance normedSpaceCoclosedSlice (he : IsLocalFrameOn I E ∞ e univ) :
    NormedSpace ℝ (coclosedSlice he) :=
  (coclosedSlice he).normedSpace

omit [T2Space M] [CompactSpace M] in
theorem completeSpace_coclosedSlice (he : IsLocalFrameOn I E ∞ e univ) :
    CompleteSpace (coclosedSlice he) :=
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ)) he
  (isClosed_coclosedSlice he).completeSpace_coe

omit [T2Space M] in
/-- The slice is separable. -/
theorem separableSpace_coclosedSlice (he : IsLocalFrameOn I E ∞ e univ) :
    TopologicalSpace.SeparableSpace (coclosedSlice he) := by
  have := secondCountableTopology_of_compact he
  have := isFiniteMeasure_frameVolume he
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Configuration he) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  infer_instance

/-- The values of the configurations in the slice, as square integrable Euclidean triples. -/
def sliceValue (he : IsLocalFrameOn I E ∞ e univ) :
    coclosedSlice he →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  (pairEmbedding (frameVolume e)).comp
    ((jetValue he (ℍ[ℝ] × (Fin 3 → ℝ))).comp (coclosedSlice he).subtypeL)

/-- The closure of the slice in square mean. -/
abbrev sliceTarget (he : IsLocalFrameOn I E ∞ e univ) :
    Submodule ℝ (Lp TripleSpace 2 (frameVolume e)) :=
  (LinearMap.range (sliceValue he).toLinearMap).topologicalClosure

/-- The inclusion of the slice in its closure in square mean. -/
def sliceIncl (he : IsLocalFrameOn I E ∞ e univ) : coclosedSlice he →L[ℝ] sliceTarget he :=
  (sliceValue he).codRestrict _ fun f =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f)

omit [T2Space M] [CompactSpace M] in
theorem coe_sliceIncl (he : IsLocalFrameOn I E ∞ e univ) (f : coclosedSlice he) :
    (sliceIncl he f : Lp TripleSpace 2 (frameVolume e)) = sliceValue he f :=
  rfl

omit [T2Space M] [CompactSpace M] in
theorem coeFn_sliceValue (he : IsLocalFrameOn I E ∞ e univ) (f : coclosedSlice he) :
    ⇑(sliceValue he f) =ᵐ[frameVolume e] fun x => tripleEquiv (pairToTriple (f.1.1 x).1) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
      (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) f.1), coeFn_jetValue he f.1] with x h1 h2
  exact h1.trans (congrArg (fun p => tripleEquiv (pairToTriple p)) h2)

theorem injective_sliceIncl (he : IsLocalFrameOn I E ∞ e univ) :
    Function.Injective (sliceIncl he) := by
  intro f g h
  refine Subtype.ext (injective_jetValue he (Lp.ext ?_))
  have h' : sliceValue he f = sliceValue he g := congrArg Subtype.val h
  filter_upwards [coeFn_sliceValue he f, coeFn_sliceValue he g, coeFn_jetValue he f.1,
    coeFn_jetValue he g.1] with x h1 h2 h3 h4
  rw [h3, h4]
  have := tripleEquiv.injective (h1.symm.trans ((congrArg (fun F : Lp TripleSpace 2
    (frameVolume e) => F x) h').trans h2))
  simp only [pairToTriple_apply, Prod.mk.injEq, and_true] at this
  exact Prod.ext this.1 this.2

theorem isCompactOperator_sliceIncl (he : IsLocalFrameOn I E ∞ e univ) :
    IsCompactOperator (sliceIncl he) := by
  refine IsCompactOperator.codRestrict ?_ _ (Submodule.isClosed_topologicalClosure _)
  exact ((isCompactOperator_jetValue (V := ℍ[ℝ] × (Fin 3 → ℝ)) he).comp_clm
    (coclosedSlice he).subtypeL).clm_comp (pairEmbedding (frameVolume e))

/-- Multiplication of the spinor by `i`, along the direction `n`, on Euclidean triples. -/
def phaseAt (n : Fin 3 → ℝ) : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp
    (((-(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ n)).prodMap 0).comp
      (tripleEquiv.symm : TripleSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))

theorem phaseAt_tripleEquiv (n : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    phaseAt n (tripleEquiv v) = tripleEquiv (spinorSMul n Complex.I v.1, 0, 0) := by
  simp [phaseAt, spinorSMul_I, Prod.map, Prod.ext_iff]

theorem inner_phaseAt (n : Fin 3 → ℝ) (p q : TripleSpace) :
    ⟪phaseAt n p, q⟫ = -⟪p, phaseAt n q⟫ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  obtain ⟨w, rfl⟩ := tripleEquiv.surjective q
  rw [phaseAt_tripleEquiv, phaseAt_tripleEquiv]
  simp [inner_tripleEquiv_eq_add, Quaternion.inner_def, spinorSMul_I,
    imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

theorem phaseAt_cube {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) (p : TripleSpace) :
    phaseAt n (phaseAt n (phaseAt n p)) = -phaseAt n p := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  simp only [phaseAt_tripleEquiv, ← map_neg]
  refine congrArg tripleEquiv (Prod.ext ?_ (by simp))
  have hI : imQ n * imQ n = -1 := by
    rw [Fin.sum_univ_three] at hn
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> nlinarith
  simp [spinorSMul_I, mul_assoc, hI]

/-- **The generator of the phases** on the closure of the slice and on the slice. -/
theorem exists_slicePhase (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, ∑ j, n x j ^ 2 = 1) :
    ∃ (J : sliceTarget he →L[ℝ] sliceTarget he) (JD : coclosedSlice he →L[ℝ] coclosedSlice he),
      (∀ y y', ⟪J y, y'⟫ = -⟪y, J y'⟫) ∧ (∀ y, J (J (J y)) = -J y) ∧
      (∀ f, sliceIncl he (JD f) = J (sliceIncl he f)) ∧
      (∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => phaseAt (n x) ((y : Lp TripleSpace 2 (frameVolume e)) x)) ∧
      ∀ f, ∀ᵐ x ∂frameVolume e,
        ((JD f).1.1 x).1 = (spinorSMul (n x) Complex.I (f.1.1 x).1.1, 0) := by
  obtain ⟨P, hP⟩ := exists_coefficientLp (ν := frameVolume e) (A := fun x => phaseAt (n x))
    (continuous_toContinuousLinearMap fun p => by
      have hc := continuous_imQ.comp hn.continuous
      obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
      simp only [phaseAt_tripleEquiv, spinorSMul_I]
      exact tripleEquiv.continuous.comp
        (((continuous_const.mul hc).neg).prodMk continuous_const))
  obtain ⟨T, hT⟩ := exists_jetPhase he hn
  have hlift : ∀ f : coclosedSlice he, sliceValue he (T f.1) = P (sliceValue he f) := fun f => by
    refine Lp.ext ?_
    filter_upwards [coeFn_sliceValue he (T f.1), hT f.1, hP (sliceValue he f),
      coeFn_sliceValue he f] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, phaseAt_tripleEquiv]
    rfl
  have hmaps : ∀ y ∈ sliceTarget he, P y ∈ sliceTarget he := fun y hy => by
    refine map_mem_closure P.continuous hy ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨T f.1, hlift f⟩
  refine ⟨(P.comp (sliceTarget he).subtypeL).codRestrict _ fun y => hmaps y y.2,
    T.comp (coclosedSlice he).subtypeL, fun y y' => ?_, fun y => ?_,
    fun f => Subtype.ext (hlift f), fun y => hP y, fun f => hT f.1⟩
  · show ⟪P y.1, y'.1⟫ = -⟪y.1, P y'.1⟫
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hP y.1, hP y'.1] with x h1 h2
    rw [h1, h2, inner_phaseAt]
  · refine Subtype.ext (Lp.ext ?_)
    show ⇑(P (P (P y.1))) =ᵐ[_] ⇑(-P y.1)
    filter_upwards [hP (P (P y.1)), hP (P y.1), hP y.1, Lp.coeFn_neg (P y.1)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, Pi.neg_apply, h3, phaseAt_cube (hn1 x)]

end SeibergWitten
