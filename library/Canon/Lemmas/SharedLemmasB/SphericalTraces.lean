/-
The scalar trace and the trace in the endomorphisms of the unit object of a spherical category.
-/
import Canon.Lemmas.StateSum.Bridge
import Canon.TensorCat.SphericalTrace

/-!
# The two traces of an additive spherical category

In a spherical category the trace of an endomorphism is an endomorphism of the unit object. In an
additive spherical category over a field these are the scalars, and the trace from which the state
sum is built takes its values in the field.

* `SharedLemmasB.SphericalTraces.sphericalTrace_eq_iff`: the two traces are the same scalar.
* `SharedLemmasB.SphericalTraces.sphericalTrace_eq_smul_id`: the trace with values in the
  endomorphisms of the unit object is the other one times the identity.
-/

namespace SharedLemmasB.SphericalTraces

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- In an additive spherical category over `k` the trace of an endomorphism as an endomorphism of
the unit object is its trace with values in `k` times the identity. -/
theorem sphericalTrace_eq_smul_id {X : C} (f : X ⟶ X) :
    TensorCat.sphericalTrace f = StateSum.sphericalTrace k X f • 𝟙 (𝟙_ C) :=
  ((StateSum.sphericalTrace_smul_id k f).trans (IsSpherical.leftTrace_eq_rightTrace f)).symm

variable {k} in
/-- In an additive spherical category over `k` the trace of an endomorphism with values in `k` is
the scalar `c` exactly when its trace as an endomorphism of the unit object is `c` times the
identity. -/
theorem sphericalTrace_eq_iff {X : C} (f : X ⟶ X) (c : k) :
    StateSum.sphericalTrace k X f = c ↔ TensorCat.sphericalTrace f = c • 𝟙 (𝟙_ C) := by
  rw [sphericalTrace_eq_smul_id k f]
  exact (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1.eq_iff.symm

end SharedLemmasB.SphericalTraces
