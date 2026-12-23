/-
The skein module of the first handlebody of a Heegaard splitting has exactly one module structure
over the skein algebra of the Heegaard surface with the values of the action through the collar.
-/
import Canon.Lemmas.WRT.SkeinOperator

/-!
# The module structure of the skein module of a handlebody

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  The action through the
collar of the skeins of the thickened surface on the skein module of the first handlebody is
unital and multiplicative, and it is the only bilinear map with its values on framed links.

* `WRT.HeegaardSplitting.existsUnique_moduleCollarAction`: exactly one linear map from the skein
  algebra of `F` to the endomorphisms of the skein module of the first handlebody sends the unit
  to the identity, products to composites, and the classes of a framed link of the thickened
  surface and of a framed link of the handlebody off the collar to the class of their union
  through the collar.
-/

open scoped Manifold ContDiff
open Skein

namespace WRT

namespace HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- **The module structure through the collar exists and is unique.**  Exactly one linear map
from the skein algebra of the surface to the endomorphisms of the skein module of the first
handlebody sends the unit to the identity and products to composites, and sends the classes of
a framed link `L₁` of the thickened surface and of a framed link `L₂` of the interior of the
handlebody that does not meet the collar to the class of every framed link whose set of points
is the union of `L₂` with the image of `L₁` under the collar.  The values on framed links alone
determine the map. -/
theorem existsUnique_moduleCollarAction [T2Space F] (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! act : SkeinAlgebra oF R A →ₗ[R] Module.End R (SkeinModule s.lowerOrientation R A),
      (act 1 = 1 ∧ ∀ x y : SkeinAlgebra oF R A, act (x * y) = act x * act y) ∧
        ∀ (L₁ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ K : FramedLink (𝓡 3) s.lower),
          Disjoint (Set.range s.collar) (L₂ : Set s.lower) →
          (K : Set s.lower) = s.collar '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set s.lower) →
            act (SkeinModule.mk (thickenedOrientation oF) R A L₁)
              (SkeinModule.mk s.lowerOrientation R A L₂) =
                SkeinModule.mk s.lowerOrientation R A K :=
  ⟨BHMVSpace.collarAction s R A,
    ⟨⟨LinearMap.ext (s.collarAction_one R A),
      fun x y => LinearMap.ext (s.collarAction_mul R A x y)⟩,
      s.isCollarAction_collarAction R A⟩,
    fun _ h => (s.existsUnique_collarAction R A).unique h.2 (s.isCollarAction_collarAction R A)⟩

end HeegaardSplitting

end WRT
