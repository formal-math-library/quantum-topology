/-
The paths of the data of a balanced diagram are tamed and closed under scaling.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.Sutured.GenericPaths

/-!
# The paths of a balanced diagram

The nearly symmetric paths of the data of a balanced diagram are tamed for its two tori, and with
each of them every path scaled towards the complex structure belongs to the data.

## Main results

* `Sutured.SurfaceFloerData.isTamedPath`: the paths are tamed.
* `Sutured.SurfaceFloerData.scaledPath_mem_paths`: scaled paths are paths of the data.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}

/-- The paths of the data are tamed for the two tori. -/
theorem isTamedPath (hJ : J ∈ T.paths) :
    IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := T.exists_isNearlySymmetric
  exact isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
    D.isCurveFamily_upper
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp) hVT hJ.1.1

/-- A path scaled towards the complex structure is a path of the data. -/
theorem scaledPath_mem_paths (hJ : J ∈ T.paths) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Scaling.scaledPath (fun _ _ => t) J ∈ T.paths := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := T.exists_isNearlySymmetric
  refine ⟨nearlySymmetricPaths_structures.symm.subset
    (Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hJ.1.1 contMDiffOn_const
      fun _ _ _ => ht), fun s => funext fun z => ?_⟩
  exact congrArg (fun A => Scaling.scaleToI t (Scaling.modelMap A)) (congrFun (hJ.2 s) z)

end Sutured.SurfaceFloerData
