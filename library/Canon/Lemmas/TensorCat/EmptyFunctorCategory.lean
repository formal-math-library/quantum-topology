import Canon.Lemmas.TensorCat.PairCategory
import Canon.Lemmas.TensorCat.Vec
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Simple

/-!
# The monoidal category with only zero morphisms

The functors from the empty category to the finite-dimensional vector spaces over a field `k`
form a `k`-linear monoidal category in which every morphism is zero. It is rigid, every object is
zero, and every endomorphism of the unit object is a scalar, in more than one way.

## Main results

* `TensorCat.emptyFunctor_isZero`, `TensorCat.emptyFunctor_nonempty_rigidCategory`,
  `TensorCat.emptyFunctor_exists_bicone`, `TensorCat.emptyFunctor_unit_end_surjective`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable {k : Type u} [Field k]

/-- Between two functors from the empty category there is one morphism. -/
instance emptyFunctor_subsingleton_hom (X Y : Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => NatTrans.ext (funext fun j => j.as.elim)⟩

/-- Every functor from the empty category is a zero object. -/
theorem emptyFunctor_isZero (X : Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (Subsingleton.elim _ _)

/-- The functors from the empty category are rigid: every object is its own dual. -/
theorem emptyFunctor_nonempty_rigidCategory :
    Nonempty (RigidCategory (Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k)) := by
  let p : ∀ X : Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k, ExactPairing X X := fun X =>
    { coevaluation' := 0
      evaluation' := 0
      coevaluation_evaluation' := Subsingleton.elim _ _
      evaluation_coevaluation' := Subsingleton.elim _ _ }
  exact ⟨@RigidCategory.mk _ _ _
    (@RightRigidCategory.mk _ _ _ fun X => @HasRightDual.mk _ _ _ X X (p X))
    (@LeftRigidCategory.mk _ _ _ fun X => @HasLeftDual.mk _ _ _ X X (p X))⟩

/-- Every functor from the empty category is the direct sum of no simple objects. -/
theorem emptyFunctor_exists_bicone (X : Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k) :
    ∃ (n : ℕ) (S : Fin n → (Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k)) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  ⟨0, Fin.elim0,
    { pt := X, π := fun i => i.elim0, ι := fun i => i.elim0, ι_π := fun i => i.elim0 },
    fun i => i.elim0,
    ⟨⟨⟨fun _ => 0, fun _ j => j.as.elim0, fun _ _ _ => Subsingleton.elim _ _⟩,
      ⟨fun _ => 0, fun _ j => j.as.elim0, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩,
    ⟨Iso.refl _⟩⟩

/-- The scalars map onto the endomorphisms of the unit object. -/
theorem emptyFunctor_unit_end_surjective :
    Function.Surjective
      (algebraMap k (End (𝟙_ (Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k)))) :=
  fun _ => ⟨0, (emptyFunctor_subsingleton_hom _ _).elim _ _⟩

end TensorCat
