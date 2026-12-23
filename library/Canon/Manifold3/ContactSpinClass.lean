/-
The spin-c structure of a contact structure on a three-manifold.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Manifold3.Contact

/-!
# The spin-c structure of a contact structure

The cooriented plane field `ξ = ker α` determines up to homotopy a field without zeros transverse
to it, for instance the Reeb field, and thus a spin-c structure, whose first Chern class is the
Euler class of `ξ`.

## Main definition

* `Manifold3.IsContactSpinClass o α s`: `s` is the structure `s_ξ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The class `s` is the *canonical spin-c structure* `s_ξ` of the contact structure `ξ = ker α`
of the oriented manifold `(M, o)`: the form is a positive contact form and `s` is the class of a
continuous field on which it is positive.

See more: standard textbooks
Convention: spin-c structures are classes of fields without zeros, `det` being the plane bundle orthogonal to the field; so `c₁(s_ξ)` is the Euler class of `ξ` oriented by `dα`, and the fields positive on `α` form a convex set, so the class is unique. -/
def IsContactSpinClass (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : Prop :=
  IsContactForm o α ∧
    ∃ (u : ∀ x : M, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      (∀ x, 0 < α x (fun _ => u x)) ∧ Manifold.VectorFieldClass.mk u hu = s

end Manifold3
