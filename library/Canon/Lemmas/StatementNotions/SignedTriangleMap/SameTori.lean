/-
Systems of orientations that the identity carries from one pair of tori to the same pair.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems

/-!
# Systems for the tori of a diagram

Let two tori be those of a diagram of positive genus.  For the complex structure the image under the
identity of every system of orientations of these tori is a system of the diagram.

## Main results

* `StatementNotions.exists_isImageOrientation_id`: the image.
-/

open scoped Manifold ContDiff
open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace StatementNotions

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {or : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram or}

/-- **The image** of a system under the identity is a system of the diagram. -/
theorem exists_isImageOrientation_id (hg : 0 < D.genus) {𝒥 : Set D.StructurePath}
    {Tα Tβ : Set D.SymProduct} (hα : Tα = torus (range ∘ D.lower))
    (hβ : Tβ = torus (range ∘ D.upper)) (hJ : complexStructurePath D.SymProduct ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) :
    ∃ o' : D.Orientations, IsImageOrientation
      (Diffeomorph.refl 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct ∞)
      (complexStructurePath D.SymProduct) (complexStructurePath D.SymProduct) o o' := by
  subst hα hβ
  obtain ⟨o', ho'⟩ := exists_system_of_complexStructure hg
    (restrictPaths o (singleton_subset_iff.2 hJ))
  exact ⟨o', isImageOrientation_refl_of_sign_eq hJ
    (AnalyticBridge.data D (by omega)).isPath_complexStructurePath fun x y φ r b => ho' φ r b⟩

end StatementNotions

end
