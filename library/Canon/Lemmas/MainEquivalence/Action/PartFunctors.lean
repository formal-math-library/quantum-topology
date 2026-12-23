import Canon.Lemmas.MainEquivalence.Action.Localisation
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The functor of orthogonal parts

Orthogonal parts with respect to a triangulated subcategory of a linear triangulated category form a
linear functor.

## Main results

* `CategoryTheory.Triangulated.IsLocalisation.linear`
-/

open CategoryTheory Limits

namespace CategoryTheory.Triangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Orthogonal parts are linear.** -/
theorem IsLocalisation.linear {T : ObjectProperty D} [T.IsTriangulated] {ℓ : D ⥤ D} {u : 𝟭 D ⟶ ℓ}
    (hu : IsLocalisation T u) (R : Type*) [Semiring R] [CategoryTheory.Linear R D] :
    ℓ.Linear R where
  map_smul {X Y} f r := by
    refine (trW_le_isLocal _ (hu.trW_app X) _ (hu.rightOrthogonal_obj Y)).1 ?_
    have h (g : X ⟶ Y) : u.app X ≫ ℓ.map g = g ≫ u.app Y := (u.naturality g).symm
    change u.app X ≫ ℓ.map (r • f) = u.app X ≫ (r • ℓ.map f)
    rw [h, Linear.smul_comp, Linear.comp_smul, h]

end CategoryTheory.Triangulated
