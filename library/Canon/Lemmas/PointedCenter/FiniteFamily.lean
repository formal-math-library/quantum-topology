import Canon.Lemmas.PointedCenter.OfPointed
import Mathlib.GroupTheory.OrderOfElement

/-!
# Restriction of a group family along a homomorphism of groups

A group family in a linear monoidal category indexed by a group `G` restricts along a
homomorphism of groups `H →* G` to a group family indexed by `H`
(`PointedCenter.GroupFamily.comap`).  In particular the family of the objects with a tensor
inverse restricts to every finite subgroup of the group of their classes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace PointedCenter

universe w w' v u u₁

namespace GroupFamily

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [Group G] {H : Type w'} [Group H]

/-- The restriction of a group family along a homomorphism of groups. -/
def comap (P : GroupFamily k D G) (φ : H →* G) : GroupFamily k D H where
  obj h := P.obj (φ h)
  mulIso a b := P.mulIso (φ a) (φ b) ≪≫ eqToIso (congrArg P.obj (map_mul φ a b).symm)
  unitIso := P.unitIso ≪≫ eqToIso (congrArg P.obj (map_one φ).symm)
  exists_smul a f := P.exists_smul (φ a) f
  id_ne_zero a := P.id_ne_zero (φ a)

end GroupFamily

end PointedCenter
