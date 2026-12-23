/-
Multiplication of triples and their jets by bounded smooth fields, on a manifold with ends.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.SeibergWitten.Cylinder.EndParity

/-!
# Multiplication by bounded fields

A smooth field with bounded derivatives acts through a bilinear map on the square integrable
triples and on their jets, pointwise and by the rule of Leibniz.

## Main definitions and results

* `SeibergWitten.Cylinder.bilinearJet`: the jet of a product.
* `SeibergWitten.Cylinder.exists_bilinear_maps`: the two maps.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- The jet of a product with a factor of the value `p` and derivatives `dp`. -/
def bilinearJet {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : Z →L[ℝ] V →L[ℝ] V) (p : Z) (dp : Fin 3 → Z) :
    V × (Fin 3 → V) →L[ℝ] V × (Fin 3 → V) :=
  (L p ∘L ContinuousLinearMap.fst ℝ V _).prod (ContinuousLinearMap.pi fun i =>
    L p ∘L ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ V _ +
      L (dp i) ∘L ContinuousLinearMap.fst ℝ V _)

/-- Its value. -/
theorem bilinearJet_apply {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Z →L[ℝ] V →L[ℝ] V) (p : Z) (dp : Fin 3 → Z)
    (J : V × (Fin 3 → V)) :
    bilinearJet L p dp J = (L p J.1, fun i => L p (J.2 i) + L (dp i) J.1) := rfl

/-- It is continuous in the factor. -/
private theorem continuous_bilinearJet {X Z V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Z →L[ℝ] V →L[ℝ] V) {p : X → Z} {dp : Fin 3 → X → Z}
    (hp : Continuous p) (hdp : ∀ i, Continuous (dp i)) :
    Continuous fun x => bilinearJet L (p x) fun i => dp i x :=
  continuous_clm_apply.2 fun J => by
    simp only [bilinearJet_apply]
    refine Continuous.prodMk ((L.continuous.comp hp).clm_apply continuous_const)
      (continuous_pi fun i => ?_)
    exact ((L.continuous.comp hp).clm_apply continuous_const).add
      ((L.continuous.comp (hdp i)).clm_apply continuous_const)

/-- Its norm. -/
private theorem norm_bilinearJet_le {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Z →L[ℝ] V →L[ℝ] V) {p : Z} {dp : Fin 3 → Z}
    {B : ℝ} (hp : ‖p‖ ≤ B) (hdp : ∀ i, ‖dp i‖ ≤ B) :
    ‖bilinearJet L p dp‖ ≤ 2 * (‖L‖ * B) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  have h : ∀ z, ‖z‖ ≤ B → ∀ v : V, ‖v‖ ≤ ‖J‖ → ‖L z v‖ ≤ ‖L‖ * B * ‖J‖ := fun z hz v hv =>
    (L.le_opNorm₂ z v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hz L.opNorm_nonneg) hv
      (norm_nonneg _) (by positivity))
  rw [bilinearJet_apply]
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  · refine (h p hp _ (norm_fst_le J)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg L) hB) (norm_nonneg J)]
  · refine (norm_add_le _ _).trans ?_
    linarith [h p hp _ ((norm_le_pi_norm J.2 i).trans (norm_snd_le J)),
      h (dp i) (hdp i) _ (norm_fst_le J)]

private theorem memLp_bounded {X V W : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SecondCountableTopologyEither X (V →L[ℝ] W)] {F : X → V →L[ℝ] W} (hF : Continuous F)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) : MemLp F ∞ μ :=
  memLp_top_of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

private theorem memLp_conj {X Z V W : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SecondCountableTopologyEither X (W →L[ℝ] W)] (L : Z →L[ℝ] V →L[ℝ] V) (a : V →L[ℝ] W)
    (b : W →L[ℝ] V) {p : X → Z} (hp : Continuous p) {B : ℝ} (hB : ∀ x, ‖p x‖ ≤ B) :
    MemLp (fun x => a ∘L L (p x) ∘L b) ∞ μ :=
  memLp_bounded (continuous_const.clm_comp ((L.continuous.comp hp).clm_comp continuous_const))
    (C := ‖a‖ * (‖L‖ * B * ‖b‖)) fun x => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **Multiplication of triples and of jets by a bounded smooth field.** -/
theorem exists_bilinear_maps (L : Z →L[ℝ] V₈ →L[ℝ] V₈) {p : M → Z}
    (hp : ContMDiff I 𝓘(ℝ, Z) ∞ p) {B : ℝ} (hB : ∀ x, ‖p x‖ ≤ B)
    (hdB : ∀ i x, ‖frameDeriv e i p x‖ ≤ B) :
    ∃ (KL : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (KX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
      (∀ v, KL v =ᵐ[frameVolume e] fun x => tripleEquiv (L (p x) (tripleEquiv.symm (v x)))) ∧
      ∀ a, ∀ᵐ x ∂frameVolume e,
        (KX a).1 x = bilinearJet L (p x) (fun i => frameDeriv e i p x) (a.1 x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hdc : ∀ i, Continuous (frameDeriv e i p) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hp).continuous
  set κ : M → V₈ × (Fin 3 → V₈) →L[ℝ] V₈ × (Fin 3 → V₈) :=
    fun x => bilinearJet L (p x) fun i => frameDeriv e i p x with hκ
  have hκm : MemLp κ ∞ (frameVolume e) := memLp_bounded (V := V₈ × (Fin 3 → V₈))
    (W := V₈ × (Fin 3 → V₈)) (continuous_bilinearJet L hp.continuous hdc)
    fun x => norm_bilinearJet_le L (hB x) fun i => hdB i x
  have hKm : MemLp (fun x => (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L L (p x) ∘L
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)) ∞ (frameVolume e) :=
    memLp_conj (V := V₈) (W := TripleSpace) L _ _ hp.continuous hB
  have hmem : ∀ J : ↥(frameSobolevJets V₈ he),
      fieldMulL (frameVolume e) κ hκm J.1 ∈ frameSobolevJets V₈ he := by
    intro J i
    have hf : LocallyIntegrable (fun x => (J.1 x).1) (frameVolume e) :=
      ((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp'
        (Lp.memLp J.1)).locallyIntegrable one_le_two
    refine ((J.2 i).bilin_left L hp hf).congr ?_ ?_ <;>
    · filter_upwards [coeFn_fieldMulL hκm J.1] with x hx
      rw [hx, hκ, bilinearJet_apply]
  exact ⟨fieldMulL (frameVolume e) _ hKm, fun J => ⟨_, hmem J⟩, coeFn_fieldMulL hKm,
    fun a => coeFn_fieldMulL hκm a.1⟩

end SeibergWitten.Cylinder
