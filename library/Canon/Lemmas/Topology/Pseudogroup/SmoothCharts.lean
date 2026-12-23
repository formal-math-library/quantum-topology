import Canon.Lemmas.Topology.Pseudogroup.Leaves
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Plaques of smooth charts

* `Topology.Pseudogroup.plaques_immersed_of_contMDiffOn`: the plaques of a chart of a product
  model that is continuously differentiable in both directions are immersions, with derivative
  continuous on the chart.
-/

namespace Topology.Pseudogroup

open scoped _root_.Manifold _root_.Topology ContDiff
open Bundle

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ V H} [ChartedSpace H M] [IsManifold I 1 M]
  {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The plaques of a continuously differentiable chart with continuously differentiable inverse are
immersed and their derivative is continuous on the chart. -/
theorem plaques_immersed_of_contMDiffOn {φ : OpenPartialHomeomorph M (E × N)}
    (hφ : ContMDiffOn I 𝓘(ℝ, E × N) 1 φ φ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, E × N) I 1 φ.symm φ.target) :
    (∀ p ∈ φ.target, MDifferentiableAt 𝓘(ℝ, E) I (fun u => φ.symm (u, p.2)) p.1 ∧
        Function.Injective (mfderiv 𝓘(ℝ, E) I (fun u => φ.symm (u, p.2)) p.1)) ∧
      ContinuousOn
        (fun q : (E × N) × E =>
          tangentMap 𝓘(ℝ, E) I (fun u => φ.symm (u, q.1.2)) ⟨q.1.1, q.2⟩)
        (φ.target ×ˢ Set.univ) := by
  have hsymm : ∀ p ∈ φ.target, MDifferentiableAt 𝓘(ℝ, E × N) I φ.symm p := fun p hp =>
    (hψ.contMDiffAt (φ.open_target.mem_nhds hp)).mdifferentiableAt one_ne_zero
  have hj : ∀ (u : E) (y : N),
      HasFDerivAt (fun u : E => (u, y)) (ContinuousLinearMap.inl ℝ E N) u :=
    fun u y => hasFDerivAt_prodMk_left u y
  have hplaque : ∀ p ∈ φ.target, mfderiv 𝓘(ℝ, E) I (fun u => φ.symm (u, p.2)) p.1 =
      (mfderiv 𝓘(ℝ, E × N) I φ.symm p).comp (ContinuousLinearMap.inl ℝ E N) := by
    intro p hp
    refine (mfderiv_comp p.1 (hsymm p hp) (hj p.1 p.2).differentiableAt.mdifferentiableAt).trans ?_
    rw [mfderiv_eq_fderiv, (hj p.1 p.2).fderiv]
    rfl
  refine ⟨fun p hp => ⟨(hsymm p hp).comp p.1 (hj p.1 p.2).differentiableAt.mdifferentiableAt, ?_⟩,
    ?_⟩
  · rw [hplaque p hp]
    have hinv : (mfderiv I 𝓘(ℝ, E × N) φ (φ.symm p)).comp (mfderiv 𝓘(ℝ, E × N) I φ.symm p) =
        ContinuousLinearMap.id ℝ (E × N) := by
      have hφ' : MDifferentiableAt I 𝓘(ℝ, E × N) φ (φ.symm p) :=
        (hφ.contMDiffAt (φ.open_source.mem_nhds (φ.map_target hp))).mdifferentiableAt one_ne_zero
      exact (mfderiv_comp p hφ' (hsymm p hp)).symm.trans ((Filter.EventuallyEq.mfderiv_eq (f := id)
        (Filter.eventually_of_mem (φ.open_target.mem_nhds hp) fun q hq => φ.right_inv hq)).trans
        mfderiv_id)
    intro v w hvw
    have h1 := DFunLike.congr_fun hinv ((v, 0) : E × N)
    have h2 := DFunLike.congr_fun hinv ((w, 0) : E × N)
    have h3 : ((v, 0) : E × N) = (w, 0) :=
      h1.symm.trans ((congrArg (mfderiv I 𝓘(ℝ, E × N) φ (φ.symm p)) hvw).trans h2)
    exact congrArg Prod.fst h3
  · have hs : ContinuousOn (tangentMap 𝓘(ℝ, E × N) I φ.symm)
        (TotalSpace.proj ⁻¹' φ.target) := by
      refine (hψ.continuousOn_tangentMapWithin le_rfl φ.open_target.uniqueMDiffOn).congr
        fun q hq => ?_
      exact (tangentMapWithin_eq_tangentMap (φ.open_target.uniqueMDiffOn q.1 hq)
        (hsymm _ hq)).symm
    have hlift : Continuous fun q : (E × N) × E =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E × N)).symm (q.1, ((q.2, 0) : E × N)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E × N)).symm.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    refine (hs.comp hlift.continuousOn fun q hq => hq.1).congr fun q hq => ?_
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm, tangentMap]
    rw [hplaque q.1 hq.1]
    rfl

end Topology.Pseudogroup
