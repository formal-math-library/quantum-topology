/-
The volume of the half-turn manifold: the image of the Haar measure of the torus is twice the
volume of the twisted frame.
-/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Canon.Lemmas.Manifold.HalfTurnFrame
import Canon.Lemmas.Manifold.TorusFrame

/-!
# The volume of the half-turn manifold

The half-turn manifold is the quotient of the three-torus by the half turn, a free involution
which preserves the Haar measure.  The volume of its twisted frame, the Riemannian volume of the
flat metric, is therefore half the image of the Haar measure of mass one of the torus, and
integrals, null sets and `Lᵖ` classes on the half-turn manifold can be computed on the torus.

## Main results

* `Manifold.HalfTurn.measurePreserving_halfTurn`: the half turn preserves the Haar measure.
* `Manifold.HalfTurn.measurableSet_image_mk`: the projection from the torus carries measurable
  sets to measurable sets.
* `Manifold.HalfTurn.map_mk_haar`: the image of the Haar measure of the torus is twice the volume
  of the twisted frame.
* `Manifold.HalfTurn.ae_comp_mk_iff`: a property holds almost everywhere on the half-turn
  manifold exactly when it does on the torus, after composition with the projection.
* `Manifold.HalfTurn.aestronglyMeasurable_comp_mk_iff`, `Manifold.HalfTurn.memLp_comp_mk_iff`,
  `Manifold.HalfTurn.integrable_comp_mk_iff`: measurability, `Lᵖ` classes and integrability are
  tested on the torus.
* `Manifold.HalfTurn.integral_comp_mk`: the integral over the torus of a function pulled back
  from the half-turn manifold is twice its integral.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

namespace HalfTurn

/-- The half turn of the three-torus preserves the Haar measure. -/
theorem measurePreserving_halfTurn :
    MeasurePreserving FlatTorus.halfTurn (FlatTorus.haar 3) (FlatTorus.haar 3) := by
  have h : ∀ i : Fin 3, MeasurePreserving
      (fun x : UnitAddCircle => if i = 0 then x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else -x)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    intro i
    by_cases hi : i = 0
    · simp only [hi, if_true]
      exact measurePreserving_add_right _ _
    · simp only [hi, if_false]
      exact Measure.measurePreserving_neg _
  exact measurePreserving_pi _ _ h

/-- The projection of the three-torus onto the half-turn manifold is continuous. -/
theorem continuous_mk : Continuous mk :=
  isLocalHomeomorph_mk.continuous

/-- The projection of the three-torus onto the half-turn manifold carries measurable sets to
measurable sets: the torus is covered by finitely many open sets on which the projection is
injective. -/
theorem measurableSet_image_mk {B : Set (FlatTorus 3)} (hB : MeasurableSet B) :
    MeasurableSet (mk '' B) := by
  have : PolishSpace (FlatTorus 3) := inferInstanceAs (PolishSpace (UnitAddTorus (Fin 3)))
  have hloc : ∀ q : FlatTorus 3, ∃ U : Set (FlatTorus 3), IsOpen U ∧ q ∈ U ∧ InjOn mk U := by
    intro q
    obtain ⟨e, hq, he⟩ := isLocalHomeomorph_mk q
    exact ⟨e.source, e.open_source, hq, he ▸ e.injOn⟩
  choose U hUo hqU hinj using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun q _ => mem_iUnion.2 ⟨q, hqU q⟩)
  have hB' : B = ⋃ q ∈ t, B ∩ U q := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, exists_and_left, exists_prop]
    refine ⟨fun hx => ⟨hx, ?_⟩, fun hx => hx.1⟩
    simpa using ht (mem_univ x)
  rw [hB', image_iUnion₂]
  exact MeasurableSet.biUnion t.countable_toSet fun q _ =>
    (hB.inter (hUo q).measurableSet).image_of_continuousOn_injOn continuous_mk.continuousOn
      ((hinj q).mono inter_subset_right)

/-- An orthonormal family of three vectors of `ℝ³` spans a parallelepiped of volume one. -/
theorem volume_parallelepiped_of_inner {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i j, inner ℝ (v i) (v j) = if i = j then (1 : ℝ) else 0) :
    volume (parallelepiped v) = 1 := by
  have hon : Orthonormal ℝ v := orthonormal_iff_ite.2 hv
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [top_le_iff]
    exact hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  have h := (OrthonormalBasis.mk hon hsp).volume_parallelepiped
  rwa [OrthonormalBasis.coe_mk] at h

/-- The volume of the twisted frame in the preferred chart at `Q`: the image under the covering
projection of Lebesgue measure on the image of the chart. -/
theorem chartVolume_frame (Q : HalfTurn) :
    chartVolume frame Q = Measure.map proj (volume.restrict (extChartAt (𝓡 3) Q).target) := by
  unfold chartVolume
  have hsymm : ((extChartAt (𝓡 3) Q).symm : EuclideanSpace ℝ (Fin 3) → HalfTurn) = proj :=
    funext (extChartAt_symm_apply Q)
  have hmeas : MeasurableSet (extChartAt (𝓡 3) Q).target :=
    (isOpen_extChartAt_target Q).measurableSet
  have hdens : ∀ y ∈ (extChartAt (𝓡 3) Q).target,
      (volume (parallelepiped fun i =>
        tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) Q).symm y) Q ((extChartAt (𝓡 3) Q).symm y)
          (frame i ((extChartAt (𝓡 3) Q).symm y))))⁻¹ = (1 : ℝ≥0∞) := by
    intro y hy
    have hL := isDeckLinear_tangentCoordChange (mem_extChartAt_source (I := 𝓡 3)
      ((extChartAt (𝓡 3) Q).symm y)) ((extChartAt (𝓡 3) Q).map_target hy)
    rw [volume_parallelepiped_of_inner, inv_one]
    intro i j
    exact (hL.inner_map_map _ _).trans (inner_frame i j _)
  rw [← restrict_withDensity hmeas,
    withDensity_inv_parallelepiped_eq volume
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar
      (fun (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) =>
        tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) Q).symm y) Q ((extChartAt (𝓡 3) Q).symm y)
          (frame i ((extChartAt (𝓡 3) Q).symm y))),
    restrict_withDensity hmeas,
    withDensity_congr_ae ((ae_restrict_iff' hmeas).2 (ae_of_all _ hdens)), hsymm,
    withDensity_const, one_smul]

/-- The image under the projection of the Haar measure on an open set on which the projection
is injective is half the image of the Haar measure, restricted to the image of that set: the
preimage of a part of the image consists of a part of the set and its half turn, which are
disjoint and of equal measure. -/
theorem map_mk_restrict_of_injOn {A : Set (FlatTorus 3)} (hA : IsOpen A) (hinj : InjOn mk A) :
    Measure.map mk ((FlatTorus.haar 3).restrict A) =
      ((2 : ℝ≥0∞)⁻¹ • Measure.map mk (FlatTorus.haar 3)).restrict (mk '' A) := by
  have hm : Measurable mk := continuous_mk.measurable
  have hAm : MeasurableSet (mk '' A) := measurableSet_image_mk hA.measurableSet
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), Measure.restrict_apply hS,
    Measure.smul_apply, Measure.map_apply hm (hS.inter hAm)]
  have hpre : mk ⁻¹' (S ∩ mk '' A) =
      (mk ⁻¹' S ∩ A) ∪ FlatTorus.halfTurn ⁻¹' (mk ⁻¹' S ∩ A) := by
    ext q
    simp only [mem_preimage, mem_inter_iff, mem_union, mem_image]
    constructor
    · rintro ⟨hqS, a, haA, haq⟩
      rcases mk_eq_mk_iff.1 haq with h | h
      · exact Or.inl ⟨hqS, h ▸ haA⟩
      · refine Or.inr ⟨?_, ?_⟩
        · rw [mk_halfTurn]
          exact hqS
        · rw [h, FlatTorus.halfTurn_halfTurn]
          exact haA
    · rintro (⟨hqS, hqA⟩ | ⟨hqS, hqA⟩)
      · exact ⟨hqS, q, hqA, rfl⟩
      · rw [mk_halfTurn] at hqS
        exact ⟨hqS, _, hqA, mk_halfTurn q⟩
  have hdisj : Disjoint (mk ⁻¹' S ∩ A) (FlatTorus.halfTurn ⁻¹' (mk ⁻¹' S ∩ A)) := by
    rw [Set.disjoint_left]
    rintro q ⟨-, hqA⟩ ⟨-, hq'A⟩
    exact FlatTorus.halfTurn_ne q (hinj hq'A hqA (mk_halfTurn q))
  have hBm : MeasurableSet (mk ⁻¹' S ∩ A) := (hm hS).inter hA.measurableSet
  rw [hpre, measure_union hdisj (measurePreserving_halfTurn.measurable hBm),
    measurePreserving_halfTurn.measure_preimage hBm.nullMeasurableSet, ← two_mul, smul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The volume of the twisted frame of the half-turn manifold is half the image of the Haar
measure of mass one of the torus. -/
theorem frameVolume_frame :
    frameVolume frame = (2 : ℝ≥0∞)⁻¹ • Measure.map mk (FlatTorus.haar 3) := by
  unfold frameVolume
  have h : ∀ Q : HalfTurn, chartVolume frame Q =
      ((2 : ℝ≥0∞)⁻¹ • Measure.map mk (FlatTorus.haar 3)).restrict
        (extChartAt (𝓡 3) Q).source := by
    intro Q
    have hsymm : ((extChartAt (𝓡 3) Q).symm : EuclideanSpace ℝ (Fin 3) → HalfTurn) = proj :=
      funext (extChartAt_symm_apply Q)
    have hT : IsOpen (extChartAt (𝓡 3) Q).target := isOpen_extChartAt_target Q
    have hinj : InjOn proj (extChartAt (𝓡 3) Q).target := by
      rw [← hsymm]
      exact (extChartAt (𝓡 3) Q).symm.injOn
    have himg : proj '' (extChartAt (𝓡 3) Q).target = (extChartAt (𝓡 3) Q).source := by
      rw [← hsymm]
      exact (extChartAt (𝓡 3) Q).symm_image_target_eq_source
    have hinj₁ : InjOn (FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3)
        (extChartAt (𝓡 3) Q).target :=
      fun x hx y hy hxy => hinj hx hy (congrArg mk hxy)
    have hinj₂ : InjOn mk ((FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3) ''
        (extChartAt (𝓡 3) Q).target) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact congrArg FlatTorus.proj (hinj hx hy hxy)
    have hcomp : proj = mk ∘ (FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3) := rfl
    rw [chartVolume_frame, hcomp,
      ← Measure.map_map continuous_mk.measurable FlatTorus.continuous_proj.measurable,
      FlatTorus.map_proj_restrict_of_injOn hT hinj₁, FlatTorus.map_proj_restrict_unitBox,
      map_mk_restrict_of_injOn (FlatTorus.isOpenMap_proj _ hT) hinj₂, ← image_comp, ← hcomp,
      himg]
  simp only [h]
  exact FlatTorus.iSup_restrict_eq_of_iUnion_eq_univ _ (fun Q => isOpen_extChartAt_source Q)
    (eq_univ_of_forall fun Q => mem_iUnion.2 ⟨Q, mem_extChartAt_source Q⟩)

/-- The image of the Haar measure of mass one of the torus in the half-turn manifold is twice
the volume of the twisted frame: the half-turn manifold has volume one half. -/
theorem map_mk_haar :
    Measure.map mk (FlatTorus.haar 3) = (2 : ℝ≥0∞) • frameVolume frame := by
  rw [frameVolume_frame, smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_smul]

/-- A property of the points of the half-turn manifold holds almost everywhere for the volume
of the twisted frame exactly when it holds almost everywhere on the torus for the Haar measure,
after composition with the projection.  No measurability is asked of the property. -/
theorem ae_comp_mk_iff (P : HalfTurn → Prop) :
    (∀ᵐ q ∂FlatTorus.haar 3, P (mk q)) ↔ ∀ᵐ Q ∂frameVolume frame, P Q := by
  have hm : Measurable mk := continuous_mk.measurable
  rw [frameVolume_frame,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)]
  refine ⟨fun h => ?_, fun h => ae_of_ae_map hm.aemeasurable h⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 h)
  have hS : MeasurableSet (mk '' N) := measurableSet_image_mk hNm
  have hsub : {Q | ¬P Q} ⊆ mk '' N := by
    intro Q hQ
    obtain ⟨q, rfl⟩ := mk_surjective Q
    exact ⟨q, hN hQ, rfl⟩
  have hpre : mk ⁻¹' (mk '' N) ⊆ N ∪ FlatTorus.halfTurn ⁻¹' N := by
    rintro q ⟨a, haN, haq⟩
    rcases mk_eq_mk_iff.1 haq with h | h
    · exact Or.inl (h ▸ haN)
    · refine Or.inr ?_
      rw [mem_preimage, h, FlatTorus.halfTurn_halfTurn]
      exact haN
  refine mem_ae_iff.2 (measure_mono_null hsub ?_)
  rw [Measure.map_apply hm hS]
  refine measure_mono_null hpre (measure_union_null hN0 ?_)
  rw [measurePreserving_halfTurn.measure_preimage hNm.nullMeasurableSet]
  exact hN0

section Functions

variable {V : Type*} [NormedAddCommGroup V]

/-- A function on the half-turn manifold whose composite with the projection from the torus is
strongly measurable is strongly measurable. -/
theorem stronglyMeasurable_of_comp_mk {g : HalfTurn → V}
    (hg : StronglyMeasurable fun q => g (mk q)) : StronglyMeasurable g := by
  borelize V
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun B hB => ?_, ?_⟩
  · have h : g ⁻¹' B = mk '' ((fun q => g (mk q)) ⁻¹' B) := by
      ext Q
      constructor
      · intro hQ
        obtain ⟨q, rfl⟩ := mk_surjective Q
        exact ⟨q, hQ, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq
    rw [h]
    exact measurableSet_image_mk (hg.measurable hB)
  · have h : range g = range fun q => g (mk q) := by
      ext v
      constructor
      · rintro ⟨Q, rfl⟩
        obtain ⟨q, rfl⟩ := mk_surjective Q
        exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨mk q, rfl⟩
    rw [h]
    exact hg.isSeparable_range

/-- A function on the half-turn manifold is almost everywhere strongly measurable for the volume
of the twisted frame exactly when its composite with the projection from the torus is, for the
Haar measure. -/
theorem aestronglyMeasurable_comp_mk_iff {f : HalfTurn → V} :
    AEStronglyMeasurable (f ∘ mk) (FlatTorus.haar 3) ↔
      AEStronglyMeasurable f (frameVolume frame) := by
  have hm : Measurable mk := continuous_mk.measurable
  constructor
  · intro hf
    -- a strongly measurable modification on the torus, made invariant under the half turn
    set G : FlatTorus 3 → V := hf.mk _ with hG
    have hGm : StronglyMeasurable G := hf.stronglyMeasurable_mk
    have hGae : ∀ᵐ q ∂FlatTorus.haar 3, f (mk q) = G q := hf.ae_eq_mk
    have hGae' : ∀ᵐ q ∂FlatTorus.haar 3, f (mk q) = G (FlatTorus.halfTurn q) := by
      have h := measurePreserving_halfTurn.quasiMeasurePreserving.ae hGae
      filter_upwards [h] with q hq
      rw [← hq, mk_halfTurn]
    set E : Set (FlatTorus 3) := {q | G q = G (FlatTorus.halfTurn q)} with hE
    have hEm : MeasurableSet E :=
      hGm.measurableSet_eq_fun (hGm.comp_measurable measurePreserving_halfTurn.measurable)
    have hEinv : ∀ q, FlatTorus.halfTurn q ∈ E ↔ q ∈ E := by
      intro q
      simp only [hE, mem_ofPred_eq, FlatTorus.halfTurn_halfTurn]
      exact eq_comm
    set G' : FlatTorus 3 → V := E.indicator G with hG'
    have hG'm : StronglyMeasurable G' := hGm.indicator hEm
    have hG'inv : ∀ q, G' (FlatTorus.halfTurn q) = G' q := by
      intro q
      by_cases hq : q ∈ E
      · rw [hG', indicator_of_mem ((hEinv q).2 hq), indicator_of_mem hq]
        exact hq.symm
      · rw [hG', indicator_of_notMem (fun h => hq ((hEinv q).1 h)), indicator_of_notMem hq]
    set g : HalfTurn → V := fun Q => G' (Function.surjInv mk_surjective Q) with hg
    have hgmk : ∀ q, g (mk q) = G' q := by
      intro q
      rcases mk_eq_mk_iff.1 (Function.surjInv_eq mk_surjective (mk q)).symm with h | h
      · rw [hg]
        simp only
        rw [h]
      · rw [hg]
        simp only
        rw [h, hG'inv]
    have hgm : StronglyMeasurable g :=
      stronglyMeasurable_of_comp_mk (by simpa only [hgmk] using hG'm)
    refine ⟨g, hgm, (ae_comp_mk_iff fun Q => f Q = g Q).1 ?_⟩
    filter_upwards [hGae, hGae'] with q hq hq'
    rw [hgmk, hG', indicator_of_mem (show q ∈ E from hq.symm.trans hq')]
    exact hq
  · intro hf
    have h : AEStronglyMeasurable f (Measure.map mk (FlatTorus.haar 3)) := by
      rw [map_mk_haar]
      exact hf.smul_measure _
    exact h.comp_measurable hm

/-- A function on the half-turn manifold belongs to `Lᵖ` of the volume of the twisted frame
exactly when its composite with the projection from the torus belongs to `Lᵖ` of the Haar
measure. -/
theorem memLp_comp_mk_iff {f : HalfTurn → V} (p : ℝ≥0∞) :
    MemLp (f ∘ mk) p (FlatTorus.haar 3) ↔ MemLp f p (frameVolume frame) := by
  have hm : Measurable mk := continuous_mk.measurable
  constructor
  · intro hf
    have h1 : AEStronglyMeasurable f (frameVolume frame) :=
      aestronglyMeasurable_comp_mk_iff.1 hf.1
    have h2 : AEStronglyMeasurable f (Measure.map mk (FlatTorus.haar 3)) := by
      rw [map_mk_haar]
      exact h1.smul_measure _
    have h3 : MemLp f p (Measure.map mk (FlatTorus.haar 3)) :=
      (memLp_map_measure_iff h2 hm.aemeasurable).2 hf
    rw [frameVolume_frame]
    exact h3.smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
  · intro hf
    have h3 : MemLp f p (Measure.map mk (FlatTorus.haar 3)) := by
      rw [map_mk_haar]
      exact hf.smul_measure ENNReal.ofNat_ne_top
    exact (memLp_map_measure_iff h3.1 hm.aemeasurable).1 h3

/-- A function on the half-turn manifold is integrable for the volume of the twisted frame
exactly when its composite with the projection from the torus is integrable for the Haar
measure. -/
theorem integrable_comp_mk_iff {f : HalfTurn → V} :
    Integrable (f ∘ mk) (FlatTorus.haar 3) ↔ Integrable f (frameVolume frame) := by
  rw [← memLp_one_iff_integrable, ← memLp_one_iff_integrable]
  exact memLp_comp_mk_iff 1

/-- The integral over the torus of the composite of a function on the half-turn manifold with
the projection is twice its integral for the volume of the twisted frame.  Nothing is asked of
the function: both sides vanish when it is not integrable. -/
theorem integral_comp_mk [NormedSpace ℝ V] (f : HalfTurn → V) :
    ∫ q, f (mk q) ∂FlatTorus.haar 3 = (2 : ℝ) • ∫ Q, f Q ∂frameVolume frame := by
  have hm : Measurable mk := continuous_mk.measurable
  by_cases hf : AEStronglyMeasurable f (frameVolume frame)
  · have h : AEStronglyMeasurable f (Measure.map mk (FlatTorus.haar 3)) := by
      rw [map_mk_haar]
      exact hf.smul_measure _
    rw [← integral_map hm.aemeasurable h, map_mk_haar, integral_smul_measure]
    simp
  · have h : ¬AEStronglyMeasurable (fun q => f (mk q)) (FlatTorus.haar 3) :=
      fun h => hf (aestronglyMeasurable_comp_mk_iff.1 h)
    rw [integral_non_aestronglyMeasurable hf, integral_non_aestronglyMeasurable h, smul_zero]

end Functions

end HalfTurn

end Manifold
