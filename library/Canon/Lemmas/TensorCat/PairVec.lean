/-
Pairs of finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.PairCategory
import Canon.Lemmas.TensorCat.VecTensor

/-!
# Pairs of finite-dimensional vector spaces

For a field `k`, the category `Discrete WalkingPair ⥤ FGModuleCat k` of pairs of
finite-dimensional vector spaces, with Mathlib's componentwise structures, is the direct sum
of the category of finite-dimensional vector spaces with itself. This file lists, in
Mathlib's terms alone, the properties that make it a multifusion category that is not a
fusion category:

* its morphism spaces are finite dimensional (`TensorCat.pairFGModuleCat_finite_hom`);
* every object is reached from zero by finitely many extensions by simple objects
  (`TensorCat.pairFGModuleCat_induction_simple_extension`) and is a finite direct sum of
  simple objects (`TensorCat.pairFGModuleCat_exists_bicone_simple`);
* it has enough projectives and, up to isomorphism, two simple objects
  (`TensorCat.pairFGModuleCat_enoughProjectives`, `TensorCat.pairFGModuleCat_finite_simples`);
* it is rigid (`TensorCat.pairFGModuleCat_nonempty_rigidCategory`);
* the scalars act faithfully on its unit object, but the unit object has an endomorphism
  that is not a scalar and is not simple (`TensorCat.pairFGModuleCat_unit_end_injective`,
  `TensorCat.pairFGModuleCat_unit_end_not_surjective`,
  `TensorCat.pairFGModuleCat_not_simple_unit`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable {k : Type u} [Field k]

/-- The morphisms between two pairs of finite-dimensional vector spaces form a
finite-dimensional vector space. -/
theorem pairFGModuleCat_finite_hom (F G : Discrete WalkingPair ⥤ FGModuleCat.{u} k) :
    Module.Finite k (F ⟶ G) :=
  pair_finite_hom k (fun _ _ => inferInstance) F G

/-- Induction over pairs of finite-dimensional vector spaces along extensions by simple
objects: a property that holds for zero objects and passes from a subobject to the whole
object when the quotient is simple holds for every pair. -/
theorem pairFGModuleCat_induction_simple_extension
    {Q : (Discrete WalkingPair ⥤ FGModuleCat.{u} k) → Prop}
    (zero : ∀ F : Discrete WalkingPair ⥤ FGModuleCat.{u} k, IsZero F → Q F)
    (step : ∀ {F G H : Discrete WalkingPair ⥤ FGModuleCat.{u} k} (i : F ⟶ G) (p : G ⟶ H)
      (w : i ≫ p = 0), Mono i → Nonempty (IsColimit (CokernelCofork.ofπ p w)) → Q F →
      Simple H → Q G)
    (F : Discrete WalkingPair ⥤ FGModuleCat.{u} k) : Q F :=
  pair_induction_simple_extension
    (fun _ zero step X => fgModuleCat_induction_simple_extension zero step X) zero step F

/-- Every pair of finite-dimensional vector spaces is a finite direct sum of simple
objects. -/
theorem pairFGModuleCat_exists_bicone_simple (F : Discrete WalkingPair ⥤ FGModuleCat.{u} k) :
    ∃ (n : ℕ) (S : Fin n → Discrete WalkingPair ⥤ FGModuleCat.{u} k) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (F ≅ b.pt) :=
  pair_exists_bicone_simple F (fgModuleCat_exists_bicone_simple _)
    (fgModuleCat_exists_bicone_simple _)

/-- The category of pairs of finite-dimensional vector spaces has enough projectives. -/
theorem pairFGModuleCat_enoughProjectives :
    EnoughProjectives (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  haveI := fgModuleCat_enoughProjectives (k := k)
  pair_enoughProjectives

/-- Up to isomorphism the category of pairs of finite-dimensional vector spaces has finitely
many simple objects: the pairs `(k, 0)` and `(0, k)`. -/
theorem pairFGModuleCat_finite_simples :
    ∃ (n : ℕ) (S : Fin n → Discrete WalkingPair ⥤ FGModuleCat.{u} k),
      (∀ i, Simple (S i)) ∧
        ∀ F : Discrete WalkingPair ⥤ FGModuleCat.{u} k, Simple F → ∃ i, Nonempty (F ≅ S i) :=
  pair_finite_simples fgModuleCat_finite_simples

/-- The category of pairs of finite-dimensional vector spaces is rigid. -/
theorem pairFGModuleCat_nonempty_rigidCategory :
    Nonempty (RigidCategory (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) :=
  pair_nonempty_rigidCategory fgModuleCat_nonempty_rigidCategory

/-- The scalars act faithfully on the unit object of the category of pairs of
finite-dimensional vector spaces. -/
theorem pairFGModuleCat_unit_end_injective :
    Function.Injective
      (algebraMap k (End (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k)))) :=
  pair_unit_end_injective k (fgModuleCat_id_unit_ne_zero k)

/-- The unit object of the category of pairs of finite-dimensional vector spaces has an
endomorphism that is not a scalar. -/
theorem pairFGModuleCat_unit_end_not_surjective :
    ¬ Function.Surjective
      (algebraMap k (End (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k)))) :=
  pair_unit_end_not_surjective k (fgModuleCat_id_unit_ne_zero k)

/-- The unit object of the category of pairs of finite-dimensional vector spaces is not
simple. -/
theorem pairFGModuleCat_not_simple_unit :
    ¬ Simple (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) :=
  pair_not_simple_unit

end TensorCat
