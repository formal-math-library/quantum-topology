/-
The translation of a rigid surface as a solution of the linearised equation.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CurrentGraphs
import Canon.Lemmas.EmbeddedContact.Nearby.TermBound
import Canon.Lemmas.EmbeddedContact.Nearby.TranslationSign
import Canon.Lemmas.FloerApplications.Taubes.Systems.Basic
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentChart
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentKernel
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphProper
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphValues

/-!
# The translation of a rigid surface

The surface of a rigid current is a graph over a holomorphic curve, with a regular linearised
equation. The translations in the direction of time move it along a normal field, which is bounded
and solves the linearised equation. So this field is of class `L²_1`. The equation that is given by
a nonnegative multiple of the vector field `v` is positive on it.

## Main results

* `SeibergWitten.VortexSurface.exists_translationField`: **the translation** is of class `L²_1`.
* `SeibergWitten.VortexSurface.squareForm_translation_pos`: its products with equations.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Manifold Manifold3 MeasureTheory
open MonopoleFloer FurtherProofs.InstantonKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexPosition Set Topology
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T} (k : Fin R.card)
  {t : (R.current k).curve.Domain → ℂ}
  (ht : (R.current k).IsTranslation R.addition (R.current k).function t)

include hP ht

set_option maxHeartbeats 1000000 in
/-- **The translation** of a rigid surface is a solution of class `L²_1` of the linearised equation.
-/
theorem exists_translationField (h : IsBoundedTerm (R.current k).curve fun z => fderiv ℝ
      (graphTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition (R.current k).curve
        (R.current k).frame (R.current k).field z)
          (fieldJet (R.current k).field (R.current k).function z)) :
    ∃ K : SobolevField (R.current k).isFramedCurve.isSurfaceField,
      termOperator (R.current k).isFramedCurve.isSurfaceField h K = 0 ∧
        ∀ᵐ z ∂(surfaceMetric (R.current k).isFramedCurve.isSurfaceField).volume,
          (weakJet (R.current k).isFramedCurve.isSurfaceField K z).1 = t z := by
  have hR := hP.isReebFrame
  let C := R.current k
  obtain ⟨n, x₀, κ, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  have hs := C.isFramedCurve.isCurve.2.2.2.2.1
  have hf := C.isRigidGraph.contMDiffOn
  have h1 : IsNormalSolution (P.isLocalFrameOn 0) v (simplePart C.toCurrent) fun _ => 1 :=
    fun p hp =>
      let ⟨K, Ψ, J, h0, h1⟩ := exists_isAxisChart_simplePart hP R k hp
      let ⟨g, hg⟩ := h1.exists_isNormalFunction_one hR.contMDiff hR.dotProduct_self
      ⟨K, Ψ, J, g, h0, h1, hg⟩
  obtain ⟨g, hg, hgb, hge, hgt⟩ := h1.exists_function hs hR.contMDiff hR.dotProduct_self hbox
    hcover hf C.isFramedCurve.isSurfaceField C.isRigidGraph.exists_lt rfl
    (fun z hz => C.currentWeight_eq_one (C.image_graph ▸ mem_image_of_mem _ hz))
    ⟨1, fun p => norm_one.le⟩
  obtain ⟨K, h2, h3⟩ := C.isRigidGraph.isRegularTerm.exists_eq_of_norm_le _ h.continuousOn
    h.exists_norm_le C.continuous_weight C.tsupport_subset hg hgb hge
  refine ⟨K, (termOperator_eq_iff h).2 ?_, ?_⟩
  · filter_upwards [h2, Lp.coeFn_zero ℂ 2 (surfaceMetric C.isFramedCurve.isSurfaceField).volume]
      with z k1 k2
    rw [k1, k2, Pi.zero_apply, add_zero]
  · filter_upwards [h3] with z k1
    obtain ⟨j, ζ, hζ, hζz⟩ := mem_iUnion.1 (hcover z.2)
    have hr : ‖C.function z‖ < C.radius := by
      obtain ⟨r', hr', hfr'⟩ := C.isRigidGraph.exists_lt
      exact ((norm_fst_le (fieldJet C.field C.function z)).trans (hfr' z z.2)).trans_lt hr'
    have k2 := (hbox j).isInvertible_normalDeriv hζ (hζz ▸ hr)
    rw [hζz] at k2
    obtain ⟨a, ha⟩ := ht.2 z z.2
    obtain ⟨c, hc⟩ := hgt z z.2
    have k3 : tangentVector (P.frame 0) ((moved R.addition C.curve
        (frameSection α J C.curve C.frame C.function ())).map z.1) 1 = ((1 : ℝ), (0 : Space)) := by
      simp [tangentVector]
      rfl
    have k4 := k2.injective (ha.trans (k3.symm.trans hc.symm))
    obtain rfl : a = c := congrArg Prod.fst k4
    have k5 := congrArg Prod.snd k4
    rw [mfderiv_mul_eq] at k5
    exact k1.trans (add_left_cancel ((add_comm _ _).trans ((add_assoc _ _ _).symm.trans k5))).symm

/-- **The equation given by a nonnegative multiple** of the field `v` is positive on the
translation. -/
theorem squareForm_translation_pos {K : SobolevField (R.current k).isFramedCurve.isSurfaceField}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    (hK : ∀ᵐ z ∂(surfaceMetric (R.current k).isFramedCurve.isSurfaceField).volume,
      (weakJet (R.current k).isFramedCurve.isSurfaceField K z).1 = t z) {χ : ℝ → Y → ℝ}
    (hχ : IsTestField univ χ) (hχ0 : ∀ t y, 0 ≤ χ t y) :
    let C := (R.current k).toNormalGraph hα hJ hX
    (∃ z ∈ C.curve.interior, 0 < χ (C.map z).1 (C.map z).2 ∧ ∀ b, curveDeriv (moved R.addition
      C.curve (frameSection α J C.curve C.frame C.function ())) z b ≠ (1, 0)) →
    0 < squareForm (R.current k).isFramedCurve.isSurfaceField
      (graphEquation C fun t y => χ t y • imQ (v y)) K := by
  intro C h
  have hR := hP.isReebFrame
  have hY := (R.current k).isFramedCurve.isSurfaceField
  obtain ⟨A, hA, hA'⟩ : ∃ A : (R.current k).curve.Domain → ℍ[ℝ] →L[ℝ] ℂ,
      ContinuousOn A (R.current k).curve.interior ∧ ∀ z ∈ (R.current k).curve.interior,
        ∀ H, graphEquation C H z = A z (H (C.map z).1 (C.map z).2) :=
    let ⟨A, hA, hA'⟩ := exists_graphEquation_eq C hR.contMDiff hR.dotProduct_self
    ⟨A, hA, fun z hz => (hA' z hz).1⟩
  let H (t : ℝ) (y : Y) : ℍ[ℝ] := χ t y • imQ (v y)
  let g (z : surface (R.current k).curve) : ℂ := graphEquation C H z.1
  have h1 : Continuous fun z : surface (R.current k).curve => C.map z.1 :=
    C.contMDiffOn_map.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  have h2 : Continuous g := by
    have k1 : Continuous fun p : ℝ × Y => H p.1 p.2 :=
      hχ.1.continuous.smul (imQCLM.continuous.comp (hR.contMDiff.continuous.comp continuous_snd))
    refine ((hA.comp_continuous continuous_subtype_val fun z => z.2).clm_apply
      (k1.comp h1)).congr fun z => (hA' z z.2 H).symm
  have h3 : HasCompactSupport g := by
    have k1 : IsCompact {z ∈ (R.current k).curve.interior | C.map z ∈ tsupport _} :=
      C.isCompact_setOf_map_mem hR.contMDiff hχ.2.1
    refine .intro ((IsInducing.subtypeVal.isCompact_preimage_iff fun z hz => ⟨⟨z, hz.1⟩, rfl⟩).2 k1)
      fun z hz => (hA' z z.2 H).trans ?_
    have k2 : χ (C.map z.1).1 (C.map z.1).2 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => χ p.1 p.2) fun k2 => hz ⟨z.2, k2⟩
    exact (congrArg (A z.1) ((congrArg (· • _) k2).trans (zero_smul _ _))).trans (map_zero _)
  have h4 : MemLp g 2 (surfaceMetric hY).volume := h2.memLp_of_hasCompactSupport h3
  have h5 : squareForm hY (graphEquation C H) K =
      ∫ z : surface (R.current k).curve, ⟪g z, t z⟫ ∂(surfaceMetric hY).volume := by
    have k1 : squareVector hY (graphEquation C H) = h4.toLp g := dif_pos h4
    refine (congrArg (⟪·, _⟫) k1).trans ((L2.inner_def _ _).trans (integral_congr_ae ?_))
    filter_upwards [h4.coeFn_toLp, hK] with z k1 k2
    exact congrArg₂ (⟪·, ·⟫) k1 k2
  refine h5 ▸ ?_
  obtain ⟨z₀, hz₀, hχz, hb⟩ := h
  have h6 : Continuous fun z : surface (R.current k).curve => t z :=
    ht.1.comp_continuous continuous_subtype_val fun z => z.2
  have h7 (z : surface (R.current k).curve) := (ht.2 z z.2).imp fun a ha =>
    inner_graphEquation_translation C z.2 (hR.dotProduct_self _) χ ha
  refine (h2.inner h6).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := ⟨z₀, hz₀⟩) ?_
    (fun z => ?_) ?_
  · exact h3.mono fun z hz h0 => hz ((congrArg (⟪·, t z⟫) h0).trans (inner_zero_left _))
  · obtain ⟨a, x, hx, -, hxz⟩ := h7 z
    exact hxz ▸ mul_nonneg hx (hχ0 _ _)
  · obtain ⟨a, x, hx, hxb, hxz⟩ := h7 ⟨z₀, hz₀⟩
    refine hxz.trans_ne (mul_ne_zero (fun h0 => ?_) hχz.ne')
    obtain ⟨b, hb'⟩ := hxb h0
    exact hb b hb'

end SeibergWitten.VortexSurface
