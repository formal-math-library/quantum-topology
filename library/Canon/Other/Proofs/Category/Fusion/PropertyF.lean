import Canon.Other.Proofs.Category.BraidRepresentation
import Mathlib.CategoryTheory.Simple
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Finite braid group images and property F

A braided category has finite braid group images when all the representations of braid groups on
tensor powers have finite image. A linear one has property F when the representations on the
morphisms from tensor powers into simple objects do; for semisimple categories the two agree.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A braided category has finite braid group images when, for all objects `X` and all numbers
`n` of strands, the image of the braid group `B_n` in the automorphisms of `X^⊗n` is a finite
group; equivalently, each of these actions factors through a finite group.


-/
def HasFiniteBraidGroupImages : Prop :=
  ∀ (X : C) (n : ℕ), Finite (tensorPowBraidRep X n).range

/-- A braided linear category has property F when, for every object `X`, every number `n` of
strands and every simple object `s`, the representation of `B_n` on the morphisms from `X^⊗n`
into `s` has finite image.


-/
def HasPropertyF (k : Type*) [Semiring k] [Preadditive C] [Linear k C] : Prop :=
  ∀ (X : C) (n : ℕ) (s : C), Simple s → (Set.range (homBraidRep k X n s)).Finite

end Canon
