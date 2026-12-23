/-
Maps of a supermanifold with complex functions to a manifold as morphisms of ringed spaces.
-/
import Canon.Lemmas.FurtherTheory.StolzTeichner.OrdinaryManifold
import Canon.Lemmas.Published5.ComplexSupermanifold
import Canon.Supergeometry.EuclideanLine.Map

/-!
# Complex functions and maps to a manifold

A manifold with its smooth complex functions is a supermanifold.  The morphisms to it of a
supermanifold with complex functions, which are morphisms of ringed spaces, are given by the
pullback of the global real functions.

* `Supermanifold.MapToManifold.ofHom_bijective`
-/

open FurtherTheory Published5.ComplexSupermanifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.MapToManifold

variable {p : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin p)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] [T2Space X] [SecondCountableTopology X]
  {S : Supermanifold.{u} ℂ}

/-- The map to a manifold of a morphism to the manifold with its smooth complex functions. -/
def ofHom (h : Hom S (forget (CSManifold.ofManifold p X))) :
    MapToManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) X S where
  pullback := h.onGlobal.toAlgHom.comp (CSManifold.ofRealHom p X)
  parity_pullback f := (h.onGlobal.map_parity (CSManifold.ofRealHom p X f)).symm

/-- **Maps of a supermanifold to a manifold are morphisms of ringed spaces**: for complex functions
they are the morphisms to the manifold with its sheaf of smooth complex functions. -/
theorem ofHom_bijective :
    Function.Bijective (ofHom : Hom S (forget (CSManifold.ofManifold p X)) → _) := by
  obtain ⟨M, rfl⟩ := exists_forget_eq S
  have h : Function.Bijective fun φ : M.SmoothMap 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) X =>
      (⟨φ.pullback, φ.parity_pullback⟩ : MapToManifold _ X (forget M)) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun φ => ⟨φ.pullback, φ.parity_pullback⟩, fun _ => rfl, fun _ => rfl⟩
  exact h.comp (CSManifold.Hom.bijective_toSmoothMap.comp (homEquiv M _).symm.bijective)

end Supermanifold.MapToManifold
