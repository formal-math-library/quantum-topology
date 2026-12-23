import Canon.Bridge.Proofs.TensorCat.Pivotal

/-!
# Spherical categories: the two definitions agree

Pivotal and spherical categories are defined twice, by `CategoryTheory.PivotalCategoryB` and
`CategoryTheory.IsSpherical`, and by `Canon.PivotalCategory` and `Canon.IsSpherical`. The left
trace of one definition is the right trace of the other. Pivotal structures of the two kinds
correspond to each other, and a pivotal category is spherical in one sense exactly when it is
spherical in the other.

## Main results

* `SharedLemmasB.Spherical.pivotalEquiv`: the pivotal structures of the two kinds are the same data.
* `SharedLemmasB.Spherical.pivotalEquiv_eq_iff`: two pivotal structures correspond exactly when their
  isomorphisms `X ≅ Xᘁᘁ` are the same.
* `SharedLemmasB.Spherical.isSpherical_iff`: for corresponding pivotal structures the two notions of
  a spherical category agree.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace SharedLemmasB.Spherical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- The two kinds of pivotal structures on a right rigid monoidal category are the same data: the
pivotal isomorphisms `X ≅ Xᘁᘁ` are kept. -/
def pivotalEquiv : PivotalCategoryB C ≃ Canon.PivotalCategory C where
  toFun _ := PivotalCategoryB.toOther C
  invFun P :=
    { pivotalIso := P.pivotalIso
      pivotalIso_naturality := P.pivotalIso_naturality
      pivotalIso_tensor := P.pivotalIso_tensor }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two kinds of pivotal structures correspond when they have the same isomorphisms. -/
theorem pivotalEquiv_eq_iff (P : PivotalCategoryB C) (P' : Canon.PivotalCategory C) :
    pivotalEquiv C P = P' ↔ ∀ X : C, P.pivotalIso X = P'.pivotalIso X :=
  ⟨fun h _ => h ▸ rfl, fun h => PivotalCategoryB.other_ext h⟩

/-- A pivotal category is spherical in the sense of `Canon.IsSpherical` exactly when it is
spherical in the sense of `CategoryTheory.IsSpherical`. -/
theorem isSpherical_iff (P : PivotalCategoryB C) :
    @Canon.IsSpherical C _ _ _ (pivotalEquiv C P) ↔ IsSpherical C :=
  ⟨fun h => ⟨fun f => (h.trace_eq f).symm⟩, fun _ => IsSpherical.toOther⟩

end SharedLemmasB.Spherical
