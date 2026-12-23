import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Category.TensorPower
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Braid group representations on tensor powers

In a braided monoidal category the braid group `B_n` acts on the tensor power `X^⊗n` by
automorphisms, each Artin generator acting by the braiding of two neighbouring factors. In a
linear category it thereby acts linearly on the morphisms from `X^⊗n` into any object.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of the two leading factors `X` of `X ⊗ (X ⊗ Y)`, conjugated by the associator. -/
def headBraiding (X Y : C) : X ⊗ X ⊗ Y ≅ X ⊗ X ⊗ Y :=
  (α_ X X Y).symm ≪≫ whiskerRightIso (β_ X X) Y ≪≫ α_ X X Y

theorem headBraiding_naturality (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ X ◁ f ≫ (headBraiding X Y').hom = (headBraiding X Y).hom ≫ X ◁ X ◁ f := by
  simp only [headBraiding, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    associator_inv_naturality_right_assoc]
  rw [← associator_naturality_right]
  rw [← whisker_exchange_assoc]

theorem headBraiding_yangBaxter (X Y : C) :
    (headBraiding X (X ⊗ Y)).hom ≫ X ◁ (headBraiding X Y).hom ≫ (headBraiding X (X ⊗ Y)).hom =
      X ◁ (headBraiding X Y).hom ≫ (headBraiding X (X ⊗ Y)).hom ≫
        X ◁ (headBraiding X Y).hom := by
  calc _ = 𝟙 _ ⊗≫ ((β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ▷ Y ⊗≫ 𝟙 _ := by
        simp [headBraiding, monoidalComp]
    _ = _ := by
        rw [BraidedCategory.yang_baxter']
        simp [headBraiding, monoidalComp]

/-- The automorphism of `X^⊗n` that braids the factors in the positions `i` and `i + 1`, counted
from `0` at the outer end of the bracketing; it is the identity for `i + 1 ≥ n`. -/
def tensorPowBraiding (X : C) : ∀ n _i : ℕ, Aut (tensorPow X n)
  | 0, _ => 1
  | n + 1, 0 => match n with
    | 0 => 1
    | m + 1 => headBraiding X (tensorPow X m)
  | n + 1, i + 1 => whiskerLeftIso X (tensorPowBraiding X n i)

theorem tensorPowBraiding_comm (X : C) : ∀ {n i j : ℕ}, i + 2 ≤ j → j + 1 < n →
    tensorPowBraiding X n i * tensorPowBraiding X n j =
      tensorPowBraiding X n j * tensorPowBraiding X n i
  | n + 2, 0, j + 2, _, _ => by
    ext
    exact headBraiding_naturality X _
  | n + 1, i + 1, j + 1, h, h' => by
    have := congrArg ((tensorLeft X).mapAut _)
      (tensorPowBraiding_comm X (n := n) (i := i) (j := j) (by omega) (by omega))
    simp only [map_mul] at this
    exact this
  | 1, 0, j + 2, _, h => by omega
  | 0, i, j, _, h => by omega

theorem tensorPowBraiding_braid (X : C) : ∀ {n i : ℕ}, i + 2 < n →
    tensorPowBraiding X n i * tensorPowBraiding X n (i + 1) * tensorPowBraiding X n i =
      tensorPowBraiding X n (i + 1) * tensorPowBraiding X n i * tensorPowBraiding X n (i + 1)
  | n + 3, 0, _ => by
    ext
    exact headBraiding_yangBaxter X _
  | n + 1, i + 1, h => by
    have := congrArg ((tensorLeft X).mapAut _)
      (tensorPowBraiding_braid X (n := n) (i := i) (by omega))
    simp only [map_mul] at this
    exact this
  | 0, _, h => by omega
  | 1, 0, h => by omega
  | 2, 0, h => by omega

/-- The representation of the braid group `B_n` by automorphisms of `X^⊗n`: the generator `σ i`
acts as the braiding `c_{X,X}` on the factors in the positions `i` and `i + 1`, with the identity
on the others.


-/
def tensorPowBraidRep (X : C) (n : ℕ) : BraidGroup n →* Aut (tensorPow X n) :=
  BraidGroup.lift (fun i => tensorPowBraiding X n i)
    (fun _ j h => tensorPowBraiding_comm X h (by omega))
    (fun i j h => by rw [← h]; exact tensorPowBraiding_braid X (by omega))

section Linear

variable (k : Type*) [Semiring k] [Preadditive C] [Linear k C]

/-- The linear representation of the braid group `B_n` on the morphisms from `X^⊗n` into `s`: a
braid acts by composing with the inverse of the automorphism by which it acts on `X^⊗n`.


-/
def homBraidRep (X : C) (n : ℕ) (s : C) : Representation k (BraidGroup n) (tensorPow X n ⟶ s) where
  toFun b := Linear.leftComp k s (tensorPowBraidRep X n b).inv
  map_one' := by
    ext f
    simp only [map_one]
    exact Category.id_comp f
  map_mul' a b := by
    ext f
    simp only [map_mul]
    exact Category.assoc _ _ _

end Linear

end Canon
