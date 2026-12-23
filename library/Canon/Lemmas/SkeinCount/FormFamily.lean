/-
Lemmas only: smooth families of symplectic forms.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.Integral.ParametricContinuity
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Smooth families of symplectic forms

* `SymplecticForm.isSmoothForm_family`: the form on the product with the line.
* `SkeinsOnBranes.NodalMap.exists_area_le`: the area of a map is bounded for nearby forms.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The form of a smooth family of symplectic forms on the product with the line is smooth. -/
theorem isSmoothForm_family {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    (hσ : ∀ s x, ContDiffAt ℝ ∞
      (fun q : ℝ × E => Manifold.localTwoForm 𝓘(ℝ, E) X (σ q.1).toFun x q.2)
      (s, extChartAt 𝓘(ℝ, E) x x)) :
    Manifold.IsSmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) fun p : ℝ × X =>
      ((σ p.1).toFun p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun p => ?_
  have h := ((ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ)
    (ContinuousLinearMap.snd ℝ ℝ E)).contDiff.contDiffAt.comp _ (hσ p.1 p.2)).contDiffWithinAt
      (s := range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)))
  have hp : extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p p = (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) := by
    rw [extChartAt_prod]
    rfl
  rw [← hp] at h
  have heq : ∀ z ∈ (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p).target,
      Manifold.formInChartB (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p (fun p : ℝ × X =>
        ((σ p.1).toFun p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E)) z =
      (Manifold.localTwoForm 𝓘(ℝ, E) X (σ z.1).toFun p.2 z.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ ℝ E) := fun z hz => by
    rw [extChartAt_prod] at hz
    have hz2 := (extChartAt 𝓘(ℝ, E) p.2).map_target hz.2
    have hd := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓘(ℝ, E))
      (by rwa [extChartAt_source] at hz2)
    rw [(extChartAt 𝓘(ℝ, E) p.2).right_inv hz.2] at hd
    ext v
    show (σ z.1).toFun _ _ = (σ z.1).toFun _ _
    rw [hd]
    refine congrArg _ (funext fun i => ?_)
    have hw : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p).symm z =
        (z.1, (extChartAt 𝓘(ℝ, E) p.2).symm z.2) := by
      rw [extChartAt_prod]
      rfl
    have ht := tangentCoordChange_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (p := p)
      (q := (z.1, (extChartAt 𝓘(ℝ, E) p.2).symm z.2))
      (z := (z.1, (extChartAt 𝓘(ℝ, E) p.2).symm z.2)) ⟨⟨trivial, trivial⟩, trivial, trivial⟩
      ⟨hz2, mem_extChartAt_source _⟩
    rw [hw]
    exact congrArg Prod.snd (DFunLike.congr_fun ht (v i))
  refine h.congr_of_eventuallyEq ?_ (heq _ (mem_extChartAt_target p))
  filter_upwards [extChartAt_target_mem_nhdsWithin p] with z hz
  exact heq z hz

end SymplecticForm

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The area of a map is bounded for the forms of a smooth family at nearby times. -/
theorem NodalMap.exists_area_le {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    (hσ : ∀ s x, ContDiffAt ℝ ∞
      (fun q : ℝ × E => Manifold.localTwoForm 𝓘(ℝ, E) X (σ q.1).toFun x q.2)
      (s, extChartAt 𝓘(ℝ, E) x x)) (u : NodalMap E X) (s₀ : ℝ) :
    ∃ C, ∀ᶠ s in 𝓝 s₀, u.area (σ s) ≤ C := by
  have : Fact (s₀ - 1 < s₀ + 1) := ⟨by linarith⟩
  have hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      fun p : Icc (s₀ - 1) (s₀ + 1) × u.carrier => ((p.1 : ℝ), u.toFun p.2) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk (u.contMDiff_toFun.comp contMDiff_snd)
  have hc := Manifold.continuous_integral_pullback_slice finrank_euclideanSpace_fin.symm
    u.orientation ((SymplecticForm.isSmoothForm_family hσ).pullback hg)
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [Icc_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)] with s hs
  refine le_of_eq_of_le ?_ (hC ⟨⟨s, hs⟩, mem_univ _, rfl⟩)
  refine congrArg (Manifold.integral (𝓡∂ 2) u.orientation) (funext fun y => ?_)
  ext v
  rw [Manifold.pullback_apply, Manifold.pullback_apply]
  refine congrArg ((σ s).toFun (u.toFun y)) (funext fun i => ?_)
  have h₁ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ)
      (fun p : Icc (s₀ - 1) (s₀ + 1) × u.carrier => (p.1 : ℝ)) (⟨s, hs⟩, y) :=
    ((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_fst).mdifferentiable (by simp) _
  have h₂ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, E)
      (fun p : Icc (s₀ - 1) (s₀ + 1) × u.carrier => u.toFun p.2) (⟨s, hs⟩, y) :=
    (u.contMDiff_toFun.comp contMDiff_snd).mdifferentiable (by simp) _
  refine Eq.trans ?_ (congrArg Prod.snd (DFunLike.congr_fun (mfderiv_prodMk h₁ h₂).symm _))
  exact mfderiv_comp_apply y h₂ (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (v i)

end SkeinsOnBranes

end
