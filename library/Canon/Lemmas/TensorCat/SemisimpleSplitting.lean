/-
Semisimplicity and finite length from splitting off simple summands.
-/
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Splitting off simple summands

Lemmas about `TensorCat.IsSemisimpleObject` and `TensorCat.HasFiniteLength` in a preadditive
category:

* a zero object is semisimple;
* the point of a binary biproduct bicone of a simple object and a semisimple object is
  semisimple;
* if a natural-number measure of objects drops whenever a simple subobject that is a direct
  summand is divided out, and every non-zero object has such a subobject, then every object
  is semisimple and has finite length.

The last lemma is the induction behind the semisimplicity of the finite-dimensional
representations of a finite group in good characteristic.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A zero object is semisimple: it is the biproduct of the empty family. -/
theorem isSemisimpleObject_of_isZero {X : C} (h : IsZero X) : IsSemisimpleObject X :=
  .of_bicone (exists_bicone_simple_of_isZero h)

/-- Adjoining a simple direct summand to a semisimple object gives a semisimple object: if `b`
is a binary biproduct bicone of a simple object `A` and a semisimple object `B`, then the
point of `b` is semisimple. -/
theorem isSemisimpleObject_of_binaryBicone {A B : C} (b : BinaryBicone A B) (hb : b.IsBilimit)
    (hA : Simple A) (hB : IsSemisimpleObject B) : IsSemisimpleObject b.pt :=
  .of_binaryBicone b hb (.of_bicone (exists_bicone_simple_of_simple A)) hB

/-- Splitting off simple summands. Let `d` assign a natural number to each object, and suppose
that every non-zero object `X` receives a split monomorphism from a simple object whose
cokernel has a smaller value of `d` than `X`. Then every object is semisimple and has finite
length. -/
theorem isSemisimpleObject_and_hasFiniteLength_of_splitting (d : C → ℕ)
    (h : ∀ X : C, ¬ IsZero X → ∃ (S : C) (i : S ⟶ X) (c : CokernelCofork i),
      Simple S ∧ IsSplitMono i ∧ Nonempty (IsColimit c) ∧ d c.pt < d X) (X : C) :
    IsSemisimpleObject X ∧ HasFiniteLength X := by
  induction hn : d X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hX : IsZero X
    · exact ⟨isSemisimpleObject_of_isZero hX, HasFiniteLength.zero X hX⟩
    · obtain ⟨S, i, c, hS, hi, ⟨hc⟩, hd⟩ := h X hX
      obtain ⟨hss, hfl⟩ := ih (d c.pt) (hn ▸ hd) c.pt rfl
      let b := binaryBiconeOfIsSplitMonoOfCokernel hc
      have hb : b.IsBilimit := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel hc
      refine ⟨isSemisimpleObject_of_binaryBicone b hb hS hss, ?_⟩
      have hmono : Mono b.inr := mono_of_mono_fac b.inr_snd
      exact HasFiniteLength.step b.inr b.fst b.inr_fst hmono
        ⟨b.isColimitInrCokernelCofork hb.isColimit⟩ hfl hS

end TensorCat
