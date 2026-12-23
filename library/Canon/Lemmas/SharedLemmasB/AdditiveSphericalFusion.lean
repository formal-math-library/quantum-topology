import Canon.TensorCat.Spherical.Additive
import Canon.TensorCat.SphericalFusion

/-!
# Spherical fusion categories among the additive spherical categories

An additive spherical category is a spherical category that is linear over a field, with
finite-dimensional morphism spaces, and with no endomorphisms of the unit object but the scalars.
The spherical fusion categories are the ones among them that are also multifusion categories.

## Main results

* `SharedLemmasB.AdditiveSphericalFusion.isSphericalFusion_iff`: spherical fusion categories are
  the additive spherical multifusion categories.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace SharedLemmasB.AdditiveSphericalFusion

/-- **Spherical fusion categories are additive spherical categories.**  A pivotal category over a
field is a spherical fusion category exactly when it is a multifusion category and an additive
spherical category. -/
theorem isSphericalFusion_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] :
    IsSphericalFusion k C ↔ IsMultifusion k C ∧ IsAdditiveSphericalCategory k C :=
  ⟨fun h => ⟨h.toIsMultifusion, h.toIsSpherical, h.unit_end, IsLocallyFinite.finite_hom⟩,
    fun ⟨h, h1, h2, _⟩ => { h, h1 with unit_end := h2 }⟩

end SharedLemmasB.AdditiveSphericalFusion
