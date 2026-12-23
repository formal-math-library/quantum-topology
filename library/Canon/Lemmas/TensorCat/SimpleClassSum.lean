import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Sums over the classes of simple objects, on a system of representatives

A family of simple objects that are pairwise non-isomorphic and contain an isomorphic copy of
every simple object is a system of representatives of `TensorCat.SimpleClass C`.  Sums over
the classes can then be computed on the family.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

namespace SimpleClass

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A family of simple objects, pairwise non-isomorphic and containing an isomorphic copy of
every simple object, is in bijection with the isomorphism classes of simple objects. -/
noncomputable def equivOfComplete {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) : ι ≃ SimpleClass C :=
  Equiv.ofBijective (fun i => mk (S i))
    ⟨fun i j h => hinj i j ((mk_eq_mk_iff _ _).1 h), fun a => by
      obtain ⟨i, ⟨e⟩⟩ := hsurj a.out inferInstance
      exact ⟨i, by rw [← mk_out a]; exact ((mk_eq_mk_iff _ _).2 ⟨e⟩).symm⟩⟩

/-- The bijection of `equivOfComplete` sends an index to the class of its object. -/
theorem equivOfComplete_apply {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (i : ι) :
    equivOfComplete S hinj hsurj i = mk (S i) := rfl

/-- With a finite system of representatives there are finitely many classes of simple
objects. -/
theorem finite_of_complete {ι : Type*} [Finite ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) : Finite (SimpleClass C) :=
  Finite.of_equiv ι (equivOfComplete S hinj hsurj)

/-- The number of classes of simple objects is the size of a system of representatives. -/
theorem card_eq_of_complete {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    Nat.card (SimpleClass C) = Nat.card ι :=
  (Nat.card_congr (equivOfComplete S hinj hsurj)).symm

/-- A sum over the classes of simple objects is the sum, over a finite system of
representatives, of the values at the classes of the representatives. -/
theorem finsum_eq_sum_of_complete {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (f : SimpleClass C → M) :
    ∑ᶠ a : SimpleClass C, f a = ∑ i, f (mk (S i)) := by
  rw [← finsum_comp_equiv (equivOfComplete S hinj hsurj), finsum_eq_sum_of_fintype]
  rfl

/-- A sum over the classes of simple objects of a function of the chosen representative that
takes equal values on isomorphic simple objects is the sum of its values on a finite system
of representatives. -/
theorem finsum_out_eq_sum_of_complete {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (g : C → M)
    (hg : ∀ X Y : C, Simple X → Simple Y → Nonempty (X ≅ Y) → g X = g Y) :
    ∑ᶠ a : SimpleClass C, g a.out = ∑ i, g (S i) := by
  rw [finsum_eq_sum_of_complete S hinj hsurj]
  exact Finset.sum_congr rfl fun i _ =>
    hg _ _ inferInstance inferInstance (nonempty_out_mk_iso (S i))

end SimpleClass

end TensorCat
