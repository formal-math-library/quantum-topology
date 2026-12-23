/-
The twist of the quotient of a braided pivotal category by a tensor ideal.
-/
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal

/-!
# The twist of the quotient of a braided pivotal category by a tensor ideal

Let `I` be a tensor ideal of a linear braided pivotal category `C`. The quotient `I.Quotient` is
again braided and pivotal, with the images of the braidings, duals and pivotal isomorphisms of
`C`. The quotient functor carries the Drinfeld morphism of an object to the Drinfeld morphism of
its image (`TensorIdeal.quotientFunctor_map_drinfeldMorphism`), so that the twist of the quotient
is the automorphism induced by the twist of `C`
(`TensorIdeal.Quotient.natIsoId_pivotalTwist`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C) [BraidedCategory C] [RightRigidCategory C]

/-- The quotient functor of a tensor ideal carries the Drinfeld morphism of an object to the
Drinfeld morphism of its image. -/
theorem quotientFunctor_map_drinfeldMorphism (X : C) :
    I.quotientFunctor.map (TensorCat.drinfeldMorphism X) =
      TensorCat.drinfeldMorphism (I.quotientFunctor.obj X) := by
  simp only [TensorCat.drinfeldMorphism, Functor.map_comp]
  rfl

/-- The twist of the quotient of a braided pivotal category by a tensor ideal is induced by the
twist of the original category. -/
theorem Quotient.natIsoId_pivotalTwist [PivotalCategoryB C] :
    Quotient.natIsoId I (TensorCat.pivotalTwist C
      pivotalIso pivotalIso_naturality) = TensorCat.pivotalTwist I.Quotient
      pivotalIso pivotalIso_naturality := by
  ext ⟨X⟩
  change I.quotientFunctor.map ((PivotalCategoryB.pivotalIso X).hom ≫
      inv (TensorCat.drinfeldMorphism X)) =
    (PivotalCategoryB.pivotalIso (I.quotientFunctor.obj X)).hom ≫
      inv (TensorCat.drinfeldMorphism (I.quotientFunctor.obj X))
  rw [Functor.map_comp, Functor.map_inv, IsIso.eq_comp_inv, Category.assoc,
    ← quotientFunctor_map_drinfeldMorphism, IsIso.inv_hom_id, Category.comp_id]
  rfl

end TensorIdeal

end CategoryTheory
