import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.Subfactor.EvenPartPowers
import Canon.Lemmas.TensorCat.FullSubcategory
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Objects with duals in a class of objects

In a monoidal category, an object has its duals in a class `K` of objects when it has a right
dual and a left dual that belong to `K`. The objects with duals in `K` contain the unit object
and are closed under tensor products, finite direct sums and direct summands when `K` is. So if
an object `G` has its duals in such a class, so has every direct summand of a finite direct sum
of tensor powers of `G`, and a full monoidal subcategory all of whose objects have their duals
in it is rigid.

## Main definitions and results

* `Subfactor.HasDualsIn K`: the objects with a right and a left dual in the class `K`.
* `Subfactor.hasDualsIn_of_summandOfPowers`: if `G` has its duals in `K`, so has every direct
  summand of a finite direct sum of tensor powers of `G`.
* `Subfactor.nonempty_rigidCategory_fullSubcategory`: a full monoidal subcategory whose objects
  have their duals in it is rigid.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace Subfactor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object has its duals in the class `K` when it has a right dual and a left dual that both
belong to `K`: there are exact pairings of `X` with an object of `K` on its right and with an
object of `K` on its left. -/
def HasDualsIn (K : ObjectProperty C) : ObjectProperty C := fun X =>
  (∃ Y, K Y ∧ Nonempty (ExactPairing X Y)) ∧ ∃ Y, K Y ∧ Nonempty (ExactPairing Y X)

variable (K : ObjectProperty C)

/-- The unit object has its duals in every class that contains it. -/
theorem hasDualsIn_unit (h : K (𝟙_ C)) : HasDualsIn K (𝟙_ C) :=
  ⟨⟨𝟙_ C, h, ⟨inferInstance⟩⟩, ⟨𝟙_ C, h, ⟨inferInstance⟩⟩⟩

/-- The tensor product of two objects with duals in a class closed under tensor products has
its duals in the class: they are the tensor products of the duals in the opposite order. -/
theorem hasDualsIn_tensor [K.IsMonoidal] {X X' : C} (hX : HasDualsIn K X)
    (hX' : HasDualsIn K X') : HasDualsIn K (X ⊗ X') := by
  obtain ⟨⟨Y, hY, ⟨p⟩⟩, ⟨Z, hZ, ⟨q⟩⟩⟩ := hX
  obtain ⟨⟨Y', hY', ⟨p'⟩⟩, ⟨Z', hZ', ⟨q'⟩⟩⟩ := hX'
  exact ⟨⟨Y' ⊗ Y, K.prop_tensor hY' hY, ⟨inferInstance⟩⟩,
    ⟨Z' ⊗ Z, K.prop_tensor hZ' hZ, ⟨inferInstance⟩⟩⟩

/-- Every tensor power of an object with duals in a class closed under tensor products has its
duals in the class. -/
theorem hasDualsIn_pow [K.IsMonoidal] {G : C} (hG : HasDualsIn K G) (a : ℕ) :
    HasDualsIn K ((fun Y : C => G ⊗ Y)^[a] (𝟙_ C)) := by
  induction a with
  | zero => exact hasDualsIn_unit K K.prop_unit
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact hasDualsIn_tensor K hG ih

/-- A retract of an object with duals in a class stable under retracts has its duals in the
class, when idempotents split: the duals are cut out of the duals of the object by the mates of
the idempotent. -/
theorem hasDualsIn_of_retract [K.IsStableUnderRetracts] [IsIdempotentComplete C] {X Z : C}
    (r : Retract X Z) (hZ : HasDualsIn K Z) : HasDualsIn K X := by
  obtain ⟨⟨W, hW, ⟨p⟩⟩, ⟨W', hW', ⟨q⟩⟩⟩ := hZ
  constructor
  · let _ : HasRightDual Z := ⟨W⟩
    have he : ((r.r ≫ r.i)ᘁ) ≫ ((r.r ≫ r.i)ᘁ) = (r.r ≫ r.i)ᘁ := by
      rw [← comp_rightAdjointMate, Category.assoc, r.retract_assoc]
    obtain ⟨y, i', r', h1, h2⟩ := IsIdempotentComplete.idempotents_split _ _ he
    obtain ⟨ex⟩ := ExactPairing.nonempty_of_retract r.i r.r i' r' r.retract h1
      (by rw [h2]; exact rightAdjointMate_comp_evaluation _)
    exact ⟨y, K.prop_of_retract ⟨i', r', h1⟩ hW, ⟨ex⟩⟩
  · let _ : HasLeftDual Z := ⟨W'⟩
    have he : (ᘁ(r.r ≫ r.i)) ≫ (ᘁ(r.r ≫ r.i)) = ᘁ(r.r ≫ r.i) := by
      rw [← comp_leftAdjointMate, Category.assoc, r.retract_assoc]
    obtain ⟨y, i', r', h1, h2⟩ := IsIdempotentComplete.idempotents_split _ _ he
    obtain ⟨ex⟩ := ExactPairing.nonempty_of_retract i' r' r.i r.r h1 r.retract
      (by rw [h2]; exact (leftAdjointMate_comp_evaluation _).symm)
    exact ⟨y, K.prop_of_retract ⟨i', r', h1⟩ hW', ⟨ex⟩⟩

variable [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- A finite direct sum of objects with duals in a class closed under finite products has its
duals in the class: they are the direct sums of the duals. -/
theorem hasDualsIn_biproduct [K.IsClosedUnderFiniteProducts] {J : Type} [Fintype J] (Z : J → C)
    (hZ : ∀ j, HasDualsIn K (Z j)) : HasDualsIn K (⨁ Z) := by
  choose W hW p using fun j => (hZ j).1
  choose W' hW' q using fun j => (hZ j).2
  constructor
  · let _ : ∀ j, ExactPairing (Z j) (W j) := fun j => (p j).some
    exact ⟨⨁ W, K.prop_of_isLimit_fan (biproduct.isLimit W) hW,
      PrTensorLemmas.nonempty_exactPairing_biproduct Z W⟩
  · let _ : ∀ j, ExactPairing (W' j) (Z j) := fun j => (q j).some
    exact ⟨⨁ W', K.prop_of_isLimit_fan (biproduct.isLimit W') hW',
      PrTensorLemmas.nonempty_exactPairing_biproduct W' Z⟩

/-- If `G` has its duals in a class `K` closed under tensor products, finite products and
retracts, and idempotents split, then every direct summand of a finite direct sum of tensor
powers of `G` has its duals in `K`. -/
theorem hasDualsIn_of_summandOfPowers [K.IsMonoidal] [K.IsClosedUnderFiniteProducts]
    [K.IsStableUnderRetracts] [IsIdempotentComplete C] {G : C} (hG : HasDualsIn K G) {X : C}
    (hX : SummandOfPowers G X) : HasDualsIn K X := by
  obtain ⟨ι, _, a, ⟨r⟩⟩ := hX
  exact hasDualsIn_of_retract K r (hasDualsIn_biproduct K _ fun i => hasDualsIn_pow K hG (a i))

omit [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] in
/-- A full monoidal subcategory in which every object has its duals is rigid. -/
theorem nonempty_rigidCategory_fullSubcategory [K.IsMonoidal] (h : ∀ X : C, K X → HasDualsIn K X) :
    Nonempty (RigidCategory K.FullSubcategory) := by
  choose Y hY p using fun X : K.FullSubcategory => (h X.obj X.property).1
  choose Y' hY' q using fun X : K.FullSubcategory => (h X.obj X.property).2
  exact ⟨{
    rightDual := fun X =>
      { rightDual := ⟨Y X, hY X⟩
        exact :=
          let _ : ExactPairing X.obj (Y X) := (p X).some
          K.exactPairingFullSubcategory X ⟨Y X, hY X⟩ }
    leftDual := fun X =>
      { leftDual := ⟨Y' X, hY' X⟩
        exact :=
          let _ : ExactPairing (Y' X) X.obj := (q X).some
          K.exactPairingFullSubcategory ⟨Y' X, hY' X⟩ X } }⟩

end Subfactor
