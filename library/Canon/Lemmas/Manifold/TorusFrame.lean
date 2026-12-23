import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.TorusFrame.Basic
import Canon.Manifold.FrameCalculus
import Canon.Manifold.FrameSobolev
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The coordinate frame of the flat torus

The flat torus `ℝᵈ / ℤᵈ` carries the frame of the coordinate vector fields, the images of the
constant vector fields of `ℝᵈ` under the covering projection.  It is the simplest frame on a
closed manifold: its fields commute and are divergence free, the derivative along a field is a
partial derivative of the pull-back to `ℝᵈ`, and its volume is the Haar measure of mass one.

## Main definitions

* `Manifold.FlatTorus.torusFrame`: the frame of the coordinate vector fields of the flat torus.
* `Manifold.FlatTorus.unitBox d`: the box `[0, 1)ᵈ`, a fundamental domain of the covering.
* `Manifold.FlatTorus.haar d`: the Haar measure of mass one of the torus, the product of the
  Haar measures of mass one of the circles.
* `Manifold.FlatTorus.torusPhase n`: the character `exp (2 π i ∑ j, n j * x j)` of the torus.

## Main results

* `Manifold.FlatTorus.isLocalFrameOn_torusFrame`: the coordinate fields form a smooth frame.
* `Manifold.FlatTorus.mlieBracket_torusFrame`, `Manifold.FlatTorus.structureFunction_torusFrame`,
  `Manifold.FlatTorus.frameDivergence_torusFrame`: the fields commute, and the structure
  functions and the divergences of the frame vanish.
* `Manifold.FlatTorus.mfderiv_proj_eq_fderiv`, `Manifold.FlatTorus.frameDeriv_torusFrame_proj`:
  the differential of a function on the torus is the derivative of its pull-back to `ℝᵈ`.
* `Manifold.FlatTorus.frameVolume_torusFrame`, `Manifold.FlatTorus.frameVolume_torusFrame_eq_haar`:
  the volume of the frame is the image of Lebesgue measure on the unit box, and is the Haar
  measure of mass one.
* `Manifold.FlatTorus.integral_frameDeriv_torusFrame`: the integral over the torus of a derivative
  along a coordinate field vanishes (integration by parts on a closed manifold).
* `Manifold.FlatTorus.isWeakFrameDeriv_torusFrame`,
  `Manifold.FlatTorus.memFrameL2Sobolev_torusFrame`:
  classical derivatives are weak derivatives, and functions of class `Cᵏ` are of Sobolev class
  `L²_k`.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The inverse of the differential of the covering projection is the identity. -/
theorem mfderiv_proj_inverse_apply (z v : EuclideanSpace ℝ (Fin d)) :
    (mfderiv (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) z).inverse v = v := by
  rw [mfderiv_proj]
  show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).inverse v = v
  rw [ContinuousLinearMap.inverse_id]
  rfl

/-- The pull-back of a field of the frame of the torus to `ℝᵈ` is a constant vector field. -/
theorem mpullback_proj_torusFrame (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    VectorField.mpullback (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)
      (torusFrame i) z = (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) :=
  mfderiv_proj_inverse_apply z _

/-- Constant vector fields on `ℝᵈ` commute. -/
theorem mlieBracket_eq_zero_of_const
    {V W : (x : EuclideanSpace ℝ (Fin d)) → TangentSpace (𝓡 d) x}
    {v w : EuclideanSpace ℝ (Fin d)} (hV : ∀ x, V x = v) (hW : ∀ x, W x = w)
    (z : EuclideanSpace ℝ (Fin d)) : VectorField.mlieBracket (𝓡 d) V W z = 0 := by
  have key : ∀ V' W' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ x, V' x = v) → (∀ x, W' x = w) → VectorField.lieBracketWithin ℝ V' W' univ z = 0 := by
    intro V' W' hV' hW'
    obtain rfl : V' = fun _ => v := funext hV'
    obtain rfl : W' = fun _ => w := funext hW'
    rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
    simp
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact key V W hV hW

/-- The coordinate vector fields of the flat torus commute. -/
theorem mlieBracket_torusFrame (i j : Fin d) (q : FlatTorus d) :
    VectorField.mlieBracket (𝓡 d) (torusFrame i) (torusFrame j) q = 0 := by
  obtain ⟨z, rfl⟩ := proj_surjective q
  have hV : ∀ k, MDifferentiableAt (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (fun q : FlatTorus d => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) q
        (torusFrame k q) : TangentBundle (𝓡 d) (FlatTorus d))) (proj z) :=
    fun k => (contMDiff_torusFrame k (proj z)).mdifferentiableAt (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have h := VectorField.mpullback_mlieBracket (I := 𝓡 d) (I' := 𝓡 d) (n := ∞)
    (f := (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)) (V := torusFrame i)
    (W := torusFrame j) (x₀ := z) (hV i) (hV j) (contMDiff_proj ∞ z) h2
  have h1 : VectorField.mpullback (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)
      (VectorField.mlieBracket (𝓡 d) (torusFrame i) (torusFrame j)) z =
      VectorField.mlieBracket (𝓡 d) (torusFrame i) (torusFrame j) (proj z) :=
    mfderiv_proj_inverse_apply z _
  rw [h1] at h
  rw [h]
  exact mlieBracket_eq_zero_of_const (mpullback_proj_torusFrame i) (mpullback_proj_torusFrame j) z

/-- The structure functions of the coordinate frame of the flat torus vanish. -/
theorem structureFunction_torusFrame (i j k : Fin d) (q : FlatTorus d) :
    structureFunction (isLocalFrameOn_torusFrame (d := d)) i j k q = 0 := by
  rw [structureFunction, mlieBracket_torusFrame, map_zero]

/-- The coordinate vector fields of the flat torus are divergence free. -/
theorem frameDivergence_torusFrame (i : Fin d) (q : FlatTorus d) :
    frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q = 0 := by
  simp [frameDivergence, structureFunction_torusFrame]

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function on the torus is of class `Cⁿ` exactly when its composite with the covering
projection is a function of class `Cⁿ` on `ℝᵈ`. -/
theorem contMDiff_iff_contDiff_comp_proj {n : WithTop ℕ∞} (f : FlatTorus d → V) :
    ContMDiff (𝓡 d) 𝓘(ℝ, V) n f ↔ ContDiff ℝ n (f ∘ proj) := by
  constructor
  · intro h
    exact contMDiff_iff_contDiff.1 (h.comp (contMDiff_proj n))
  · intro h q
    rw [contMDiffAt_iff]
    change ContinuousAt f q ∧ ContDiffWithinAt ℝ n (writtenInExtChartAt (𝓡 d) 𝓘(ℝ, V) q f)
      (range (𝓡 d)) (extChartAt (𝓡 d) q q)
    rw [writtenInExtChartAt_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    refine ⟨?_, h.contDiffAt⟩
    obtain ⟨x, rfl⟩ := proj_surjective q
    exact isOpenQuotientMap_proj.continuousAt_comp_iff.1 h.continuous.continuousAt

/-- The standard basis of `ℝᵈ` spans a parallelepiped of volume one. -/
theorem volume_parallelepiped_single :
    volume (parallelepiped fun i : Fin d =>
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))) = 1 := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).volume_parallelepiped
  have h2 : (fun i : Fin d => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))) =
      ⇑(EuclideanSpace.basisFun (Fin d) ℝ) := by
    funext i
    rw [EuclideanSpace.basisFun_apply]
  rw [h2]
  exact h

/-- The volume of the coordinate frame of the torus in the preferred chart at `q`: the image
under the covering projection of Lebesgue measure on the image of the chart. -/
theorem chartVolume_torusFrame (q : FlatTorus d) :
    chartVolume (torusFrame (d := d)) q =
      Measure.map proj (volume.restrict (extChartAt (𝓡 d) q).target) := by
  unfold chartVolume
  have hsymm : ((extChartAt (𝓡 d) q).symm : EuclideanSpace ℝ (Fin d) → FlatTorus d) = proj :=
    funext (extChartAt_symm_apply q)
  have hmeas : MeasurableSet (extChartAt (𝓡 d) q).target :=
    (isOpen_extChartAt_target q).measurableSet
  have hdens : ∀ y ∈ (extChartAt (𝓡 d) q).target,
      ((finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar (parallelepiped fun i =>
        tangentCoordChange (𝓡 d) ((extChartAt (𝓡 d) q).symm y) q ((extChartAt (𝓡 d) q).symm y)
          (torusFrame i ((extChartAt (𝓡 d) q).symm y))))⁻¹ =
      ((finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar (parallelepiped fun i : Fin d =>
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))))⁻¹ := by
    intro y hy
    rw [tangentCoordChange_eq_id (mem_extChartAt_source _) ((extChartAt (𝓡 d) q).map_target hy)]
    rfl
  rw [withDensity_congr_ae ((ae_restrict_iff' hmeas).2 (ae_of_all _ hdens)), hsymm,
    ← restrict_withDensity hmeas,
    withDensity_inv_parallelepiped_eq volume (finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar
      (fun (i : Fin d) (_ : EuclideanSpace ℝ (Fin d)) =>
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))),
    volume_parallelepiped_single, inv_one, withDensity_const, one_smul]

/-- The unit box `[0, 1)ᵈ` of `ℝᵈ`, a fundamental domain of the covering projection onto the
torus. -/
def unitBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- The unit box is the fundamental domain of the lattice spanned by the standard basis. -/
theorem unitBox_eq : unitBox d =
    ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
  ext x
  simp only [unitBox, ZSpan.mem_fundamentalDomain, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, mem_ofPred_eq]

/-- The unit box is a measurable set. -/
theorem measurableSet_unitBox : MeasurableSet (unitBox d) := by
  rw [unitBox_eq]
  exact ZSpan.fundamentalDomain_measurableSet _

/-- The vectors of the lattice spanned by the standard basis are the vectors in the kernel of the
covering projection. -/
theorem mem_span_basisFun_iff (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) ↔
      proj v = (0 : FlatTorus d) := by
  rw [Basis.mem_span_iff_repr_mem, ← proj_zero, eq_comm (a := proj v), proj_eq_proj_iff]
  refine forall_congr' fun i => ?_
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp [eq_comm]

/-- Translating a point by a vector of the lattice does not change its image in the torus. -/
theorem proj_vadd
    (g : (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).toAddSubgroup)
    (x : EuclideanSpace ℝ (Fin d)) : proj (g +ᵥ x) = proj x := by
  have h : proj ((g : EuclideanSpace ℝ (Fin d)) + x) = proj x := by
    rw [proj_add, (mem_span_basisFun_iff _).1 g.2, zero_add]
  exact h

/-- The image under the covering projection of Lebesgue measure on an open set on which the
projection is injective is the restriction to the image of that set of the image of Lebesgue
measure on the unit box: the translates of the box by the lattice tile `ℝᵈ`. -/
theorem map_proj_restrict_of_injOn {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsOpen T)
    (hinj : InjOn (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) T) :
    Measure.map proj (volume.restrict T) =
      (Measure.map proj (volume.restrict (unitBox d))).restrict (proj '' T) := by
  have hpm : Measurable (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
    continuous_proj.measurable
  have hUm : MeasurableSet ((proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) '' T) :=
    (isOpenMap_proj T hT).measurableSet
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hpm hS, Measure.restrict_apply hS, Measure.map_apply hpm (hS.inter hUm),
    Measure.restrict_apply (hpm hS), Measure.restrict_apply (hpm (hS.inter hUm))]
  have hAm : MeasurableSet (proj ⁻¹' S ∩ T) := (hpm hS).inter hT.measurableSet
  have hfund := ZSpan.isAddFundamentalDomain' (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have : Countable
      (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).toAddSubgroup :=
    (inferInstance : Countable
      (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)))
  rw [hfund.measure_eq_tsum (proj ⁻¹' S ∩ T), ← unitBox_eq, ← measure_iUnion]
  · congr 1
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_vadd_set]
    constructor
    · rintro ⟨g, ⟨a, ⟨haS, haT⟩, rfl⟩, hz⟩
      rw [proj_vadd]
      exact ⟨⟨haS, mem_image_of_mem _ haT⟩, hz⟩
    · rintro ⟨⟨hzS, t, htT, hzt⟩, hz⟩
      have h0 : proj (z - t) = (0 : FlatTorus d) := by
        have h1 := proj_add t (z - t)
        rw [add_sub_cancel, hzt] at h1
        exact add_eq_left.mp h1.symm
      refine ⟨⟨z - t, (mem_span_basisFun_iff _).2 h0⟩, ⟨t, ⟨?_, htT⟩, ?_⟩, hz⟩
      · rw [hzt]
        exact hzS
      · exact sub_add_cancel z t
  · intro g g' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨⟨a, ⟨-, haT⟩, rfl⟩, -⟩ ⟨⟨a', ⟨-, haT'⟩, h⟩, -⟩
    have h' : g' +ᵥ a' = g +ᵥ a := h
    have h1 : proj a' = (proj a : FlatTorus d) := by
      rw [← proj_vadd g' a', h', proj_vadd]
    have h2 : a' = a := hinj haT' haT h1
    rw [h2] at h'
    have h3 : (g' : EuclideanSpace ℝ (Fin d)) + a = g + a := h'
    exact hne (Subtype.ext (add_right_cancel h3).symm)
  · intro g
    exact (hAm.const_vadd g).inter measurableSet_unitBox

/-- On a compact space, a measure is the supremum of its restrictions to the members of an
open cover. -/
theorem iSup_restrict_eq_of_iUnion_eq_univ {α ι : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [CompactSpace α] (μ : Measure α) {U : ι → Set α}
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) : ⨆ i, μ.restrict (U i) = μ := by
  have hle : ⨆ i, μ.restrict (U i) ≤ μ := iSup_le fun i => Measure.restrict_le_self
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hc.ge
  have h1 : ∀ i ∈ t, (⨆ i, μ.restrict (U i)).restrict (U i) = μ.restrict (U i) := by
    intro i _
    refine le_antisymm (Measure.restrict_mono le_rfl hle) ?_
    calc μ.restrict (U i) = (μ.restrict (U i)).restrict (U i) := by
          rw [Measure.restrict_restrict_of_subset le_rfl]
      _ ≤ (⨆ i, μ.restrict (U i)).restrict (U i) :=
          Measure.restrict_mono le_rfl (le_iSup (fun i => μ.restrict (U i)) i)
  have h2 := Measure.restrict_biUnion_finset_congr.2 h1
  have h3 : ⋃ i ∈ t, U i = univ := univ_subset_iff.1 ht
  rw [h3, Measure.restrict_univ, Measure.restrict_univ] at h2
  exact h2

/-- The volume of the coordinate frame of the flat torus is the image under the covering
projection of Lebesgue measure on the unit box. -/
theorem frameVolume_torusFrame :
    frameVolume (torusFrame (d := d)) = Measure.map proj (volume.restrict (unitBox d)) := by
  unfold frameVolume
  have h : ∀ q : FlatTorus d, chartVolume (torusFrame (d := d)) q =
      (Measure.map proj (volume.restrict (unitBox d))).restrict (extChartAt (𝓡 d) q).source := by
    intro q
    have hsymm : ((extChartAt (𝓡 d) q).symm : EuclideanSpace ℝ (Fin d) → FlatTorus d) = proj :=
      funext (extChartAt_symm_apply q)
    have hinj : InjOn (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)
        (extChartAt (𝓡 d) q).target := by
      rw [← hsymm]
      exact (extChartAt (𝓡 d) q).symm.injOn
    have himg : (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) '' (extChartAt (𝓡 d) q).target =
        (extChartAt (𝓡 d) q).source := by
      rw [← hsymm]
      exact (extChartAt (𝓡 d) q).symm_image_target_eq_source
    rw [chartVolume_torusFrame, map_proj_restrict_of_injOn (isOpen_extChartAt_target q) hinj,
      himg]
  simp only [h]
  exact iSup_restrict_eq_of_iUnion_eq_univ _ (fun q => isOpen_extChartAt_source q)
    (eq_univ_of_forall fun q => mem_iUnion.2 ⟨q, mem_extChartAt_source q⟩)

/-- The image of Lebesgue measure on `[0, 1)` in the circle `ℝ / ℤ` is the Haar measure of mass
one. -/
theorem map_coe_restrict_Ico :
    Measure.map ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ico (0 : ℝ) 1)) =
      AddCircle.haarAddCircle := by
  have h := (AddCircle.measurePreserving_mk 1 0).map_eq
  rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact h

/-- The image of Lebesgue measure on the box `[0, 1)ᵈ` in the product of `d` circles is the
product of the Haar measures of mass one. -/
theorem map_coe_restrict_pi_Ico :
    Measure.map ((fun (y : Fin d → ℝ) (i : Fin d) => (y i : UnitAddCircle)) ∘
        (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ))
      (volume.restrict ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        (Set.pi univ fun _ : Fin d => Ico (0 : ℝ) 1))) =
      Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have hB : MeasurableSet (Set.pi univ fun _ : Fin d => Ico (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin d)
  have hπ : Measurable (fun (y : Fin d → ℝ) (i : Fin d) => (y i : UnitAddCircle)) :=
    measurable_pi_lambda _ fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have hsf : ∀ _ : Fin d, SigmaFinite
      (Measure.map ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ico (0 : ℝ) 1))) := by
    intro _
    rw [map_coe_restrict_Ico]
    infer_instance
  rw [← Measure.map_map hπ hmp.measurable, (hmp.restrict_preimage hB).map_eq,
    volume_pi, Measure.restrict_pi_pi,
    Measure.pi_map_pi (fun _ => AddCircle.measurable_mk'.aemeasurable)]
  simp only [map_coe_restrict_Ico]

/-- The image under the covering projection of Lebesgue measure on the unit box is the Haar
measure of mass one of the torus. -/
theorem map_proj_restrict_unitBox :
    Measure.map proj (volume.restrict (unitBox d)) = haar d := by
  have h2 : unitBox d = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
      (Set.pi univ fun _ : Fin d => Ico (0 : ℝ) 1) := by
    ext x
    simp [unitBox]
  rw [h2]
  exact map_coe_restrict_pi_Ico

/-- The integral of a function on the torus for the Haar measure is invariant under
translations. -/
theorem integral_add_left_haar (f : FlatTorus d → V) (a : FlatTorus d) :
    ∫ q, f (a + q) ∂haar d = ∫ q, f q ∂haar d :=
  integral_add_left_eq_self
    (μ := Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (f : UnitAddTorus (Fin d) → V) (a : UnitAddTorus (Fin d))

/-- A continuous function on the torus is bounded. -/
theorem exists_norm_le_of_continuous {W : Type*} [NormedAddCommGroup W] {f : FlatTorus d → W}
    (hf : Continuous f) :
    ∃ C, ∀ q, ‖f q‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun q => hC q (mem_univ q)⟩

/-- A continuous function on the torus belongs to every `Lᵖ` space of the Haar measure. -/
theorem memLp_haar_of_continuous {W : Type*} [NormedAddCommGroup W] {f : FlatTorus d → W}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p (haar d) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous hf
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- A function on the torus whose pull-back to `ℝᵈ` is continuously differentiable has
continuous derivatives along the coordinate vector fields. -/
theorem continuous_frameDeriv_torusFrame {u : FlatTorus d → V} (hu : ContDiff ℝ 1 (u ∘ proj))
    (i : Fin d) : Continuous (frameDeriv torusFrame i u) := by
  refine isQuotientMap_proj.continuous_iff.2 ?_
  have hg : frameDeriv torusFrame i u ∘ proj =
      fun x => fderiv ℝ (u ∘ proj) x (EuclideanSpace.single i 1) :=
    funext (frameDeriv_torusFrame_proj i u)
  rw [hg]
  exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Integration by parts on the torus.**  The integral over the torus of the derivative of a
continuously differentiable function along a coordinate vector field vanishes: the integral of
the function is invariant under translations. -/
theorem integral_frameDeriv_torusFrame {u : FlatTorus d → V} (hu : ContDiff ℝ 1 (u ∘ proj))
    (i : Fin d) : ∫ q, frameDeriv torusFrame i u q ∂haar d = 0 := by
  have hcu : Continuous u := isQuotientMap_proj.continuous_iff.2 hu.continuous
  have hcg : Continuous (frameDeriv torusFrame i u) := continuous_frameDeriv_torusFrame hu i
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous hcg
  have hdiff : ∀ (q : FlatTorus d) (t : ℝ),
      HasDerivAt (fun s : ℝ => u (proj (s • EuclideanSpace.single i (1 : ℝ)) + q))
        (frameDeriv torusFrame i u (proj (t • EuclideanSpace.single i (1 : ℝ)) + q)) t := by
    intro q t
    obtain ⟨x, rfl⟩ := proj_surjective q
    have h1 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single i (1 : ℝ) + x)
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) t :=
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).add_const x
    have h2 : HasFDerivAt (u ∘ proj)
        (fderiv ℝ (u ∘ proj) (t • EuclideanSpace.single i (1 : ℝ) + x))
        (t • EuclideanSpace.single i (1 : ℝ) + x) :=
      ((hu.differentiable one_ne_zero) _).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t h1
    rw [one_smul, ← frameDeriv_torusFrame_proj, proj_add] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, proj_add]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haar d) (𝕜 := ℝ)
    (F := fun (t : ℝ) (q : FlatTorus d) => u (proj (t • EuclideanSpace.single i (1 : ℝ)) + q))
    (F' := fun (t : ℝ) (q : FlatTorus d) =>
      frameDeriv torusFrame i u (proj (t • EuclideanSpace.single i (1 : ℝ)) + q))
    (x₀ := 0) (s := univ) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun t =>
      (hcu.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    ((memLp_haar_of_continuous (hcu.comp (continuous_const.add continuous_id)) 1).integrable
      le_rfl)
    (hcg.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun q t _ => hC _) (integrable_const C)
    (ae_of_all _ fun q t _ => hdiff q t)
  have hconst : (fun t : ℝ => ∫ q, u (proj (t • EuclideanSpace.single i (1 : ℝ)) + q) ∂haar d) =
      fun _ => ∫ q, u q ∂haar d := funext fun t => integral_add_left_haar u _
  rw [hconst] at key
  have h0 := key.2.unique (hasDerivAt_const (0 : ℝ) (∫ q, u q ∂haar d))
  rw [← h0]
  simp only [zero_smul, proj_zero, zero_add]

/-- The volume of the coordinate frame of the flat torus is the Haar measure of mass one. -/
theorem frameVolume_torusFrame_eq_haar : frameVolume (torusFrame (d := d)) = haar d := by
  rw [frameVolume_torusFrame, map_proj_restrict_unitBox]

/-- The volume of the coordinate frame of the flat torus has total mass one. -/
theorem isProbabilityMeasure_frameVolume_torusFrame :
    IsProbabilityMeasure (frameVolume (torusFrame (d := d))) := by
  rw [frameVolume_torusFrame_eq_haar]
  infer_instance

/-- The volume of the coordinate frame of the flat torus is not the zero measure. -/
theorem frameVolume_torusFrame_ne_zero : frameVolume (torusFrame (d := d)) ≠ 0 :=
  (isProbabilityMeasure_frameVolume_torusFrame (d := d)).ne_zero

/-- The integral of a function over the torus for the Haar measure is the integral of its
pull-back to `ℝᵈ` over the unit box. -/
theorem integral_haar_eq_integral_unitBox {g : FlatTorus d → V}
    (hg : AEStronglyMeasurable g (haar d)) :
    ∫ q, g q ∂haar d = ∫ x in unitBox d, g (proj x) := by
  rw [← map_proj_restrict_unitBox] at hg ⊢
  exact integral_map continuous_proj.measurable.aemeasurable hg

/-- On the flat torus a function whose pull-back to `ℝᵈ` is continuously differentiable has its
derivative along a coordinate vector field as weak derivative. -/
theorem isWeakFrameDeriv_torusFrame [CompleteSpace V] {f : FlatTorus d → V}
    (hf : ContDiff ℝ 1 (f ∘ proj)) (i : Fin d) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame i f (frameDeriv torusFrame i f) := by
  intro w hw _
  have hw' : ContDiff ℝ ∞ (w ∘ proj) := (contMDiff_iff_contDiff_comp_proj w).1 hw
  have hw1 : ContDiff ℝ 1 (w ∘ proj) := hw'.of_le (by simp)
  have hu : ContDiff ℝ 1 ((fun q => w q • f q) ∘ proj) := hw1.smul hf
  have hcw : Continuous w := isQuotientMap_proj.continuous_iff.2 hw1.continuous
  have hcf : Continuous f := isQuotientMap_proj.continuous_iff.2 hf.continuous
  have hprod : ∀ q, frameDeriv torusFrame i (fun q => w q • f q) q =
      w q • frameDeriv torusFrame i f q + frameDeriv torusFrame i w q • f q := by
    intro q
    obtain ⟨x, rfl⟩ := proj_surjective q
    rw [frameDeriv_torusFrame_proj, frameDeriv_torusFrame_proj, frameDeriv_torusFrame_proj]
    have h := fderiv_fun_smul ((hw1.differentiable one_ne_zero) x)
      ((hf.differentiable one_ne_zero) x)
    have h' : fderiv ℝ ((fun q => w q • f q) ∘ proj) x =
        (w ∘ proj) x • fderiv ℝ (f ∘ proj) x +
          (fderiv ℝ (w ∘ proj) x).smulRight ((f ∘ proj) x) := h
    rw [h']
    rfl
  have hdiv : (fun q => (frameDeriv torusFrame i w q +
      frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q * w q) • f q) =
      fun q => frameDeriv torusFrame i w q • f q := by
    funext q
    rw [frameDivergence_torusFrame, zero_mul, add_zero]
  have i1 : Integrable (fun q => w q • frameDeriv torusFrame i f q) (haar d) :=
    (memLp_haar_of_continuous (hcw.smul (continuous_frameDeriv_torusFrame hf i)) 1).integrable
      le_rfl
  have i2 : Integrable (fun q => frameDeriv torusFrame i w q • f q) (haar d) :=
    (memLp_haar_of_continuous ((continuous_frameDeriv_torusFrame hw1 i).smul hcf) 1).integrable
      le_rfl
  rw [frameVolume_torusFrame_eq_haar, hdiv]
  refine ⟨i1, i2, ?_⟩
  have h0 := integral_frameDeriv_torusFrame hu i
  simp only [hprod] at h0
  rw [integral_add i1 i2] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- On the flat torus a function whose pull-back to `ℝᵈ` is of class `Cᵏ` is of Sobolev class
`L²_k`, with the iterated classical derivatives along the coordinate fields as weak
derivatives. -/
theorem memFrameL2Sobolev_torusFrame [CompleteSpace V] (k : ℕ) {f : FlatTorus d → V}
    (hf : ContDiff ℝ k (f ∘ proj)) : MemFrameL2Sobolev isLocalFrameOn_torusFrame k f := by
  induction k generalizing f with
  | zero =>
    have hcf : Continuous f := isQuotientMap_proj.continuous_iff.2 hf.continuous
    have h := memLp_haar_of_continuous hcf 2
    rw [← frameVolume_torusFrame_eq_haar] at h
    exact h
  | succ k ih =>
    have hcf : Continuous f := isQuotientMap_proj.continuous_iff.2 hf.continuous
    have h := memLp_haar_of_continuous hcf 2
    rw [← frameVolume_torusFrame_eq_haar] at h
    have hf1 : ContDiff ℝ 1 (f ∘ proj) := hf.of_le (by simp)
    refine ⟨h, fun i => frameDeriv torusFrame i f, fun i =>
      ⟨isWeakFrameDeriv_torusFrame hf1 i, ih ?_⟩⟩
    have hg : frameDeriv torusFrame i f ∘ proj =
        fun x => fderiv ℝ (f ∘ proj) x (EuclideanSpace.single i 1) :=
      funext (frameDeriv_torusFrame_proj i f)
    rw [hg]
    exact (hf.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const

/-- The derivatives of a constant function on the torus vanish. -/
theorem frameDeriv_torusFrame_const (i : Fin d) (p : V) (q : FlatTorus d) :
    frameDeriv torusFrame i (fun _ : FlatTorus d => p) q = 0 := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [frameDeriv_torusFrame_proj]
  have h : ((fun _ : FlatTorus d => p) ∘ proj : EuclideanSpace ℝ (Fin d) → V) = fun _ => p := rfl
  rw [h]
  simp

/-- The derivative along a coordinate field of the composite of a differentiable function on the
torus with a continuous linear map. -/
theorem frameDeriv_torusFrame_clm_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (L : V' →L[ℝ] V) {g : FlatTorus d → V'}
    (hg : ContDiff ℝ 1 (g ∘ proj)) (i : Fin d) (q : FlatTorus d) :
    frameDeriv torusFrame i (fun q => L (g q)) q = L (frameDeriv torusFrame i g q) := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [frameDeriv_torusFrame_proj, frameDeriv_torusFrame_proj]
  have h := (L.hasFDerivAt.comp x ((hg.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  have h' : fderiv ℝ ((fun q => L (g q)) ∘ proj) x = L.comp (fderiv ℝ (g ∘ proj) x) := h
  rw [h']
  rfl

/-- The characters of the torus are smooth. -/
theorem contDiff_torusPhase (n : Fin d → ℤ) : ContDiff ℝ ∞ (torusPhase n ∘ proj) := by
  have h : (torusPhase n ∘ proj : EuclideanSpace ℝ (Fin d) → ℂ) = fun x =>
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (x j : ℂ)) :=
    funext (torusPhase_proj n)
  rw [h]
  refine Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun j _ => ?_))
  have hj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => x j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hj)

/-- The derivative of the character with frequency `n` along the `i`-th coordinate field:
`e i γ = 2 π i (n i) γ`. -/
theorem frameDeriv_torusPhase (n : Fin d → ℤ) (i : Fin d) (q : FlatTorus d) :
    frameDeriv torusFrame i (torusPhase n) q =
      (2 * Real.pi * (n i) * Complex.I) * torusPhase n q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hd : DifferentiableAt ℝ (torusPhase n ∘ proj) x :=
    ((contDiff_torusPhase n).differentiable (by simp)).differentiableAt
  rw [frameDeriv_torusFrame_proj, ← hd.lineDeriv_eq_fderiv, lineDeriv]
  have h3 : (fun t : ℝ => (torusPhase n ∘ proj) (x + t • EuclideanSpace.single i (1 : ℝ))) =
      fun t : ℝ => torusPhase n (proj x) *
        Complex.exp (((2 * Real.pi * (n i) : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
    funext t
    rw [Function.comp_apply, torusPhase_proj, torusPhase_proj, ← Complex.exp_add]
    congr 1
    have h4 : ∀ j, (((x + t • EuclideanSpace.single i (1 : ℝ)) j : ℝ) : ℂ) =
        (x j : ℂ) + (t : ℂ) * (if j = i then 1 else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    simp only [h4, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast
    ring
  have h5 : HasDerivAt (fun t : ℝ => torusPhase n (proj x) *
      Complex.exp (((2 * Real.pi * (n i) : ℝ) : ℂ) * Complex.I * (t : ℂ)))
      (torusPhase n (proj x) * (Complex.exp (((2 * Real.pi * (n i) : ℝ) : ℂ) * Complex.I *
        ((0 : ℝ) : ℂ)) * ((((2 * Real.pi * (n i) : ℝ) : ℂ) * Complex.I) * 1))) 0 := by
    have h6 : HasDerivAt (fun t : ℝ => (((2 * Real.pi * (n i) : ℝ) : ℂ) * Complex.I) * (t : ℂ))
        ((((2 * Real.pi * (n i) : ℝ) : ℂ) * Complex.I) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul _
    exact h6.cexp.const_mul _
  rw [h3, h5.deriv]
  push_cast
  simp
  ring

end FlatTorus

end Manifold
