import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fin.VecNotation

/-!
# Counting for the Asaeda–Haagerup pair: the objects and the hypotheses

The key lemma for index `(5 + √17) / 2` (Asaeda–Haagerup, Lemma 3) is proved by counting
dimensions of spaces of morphisms in a linear monoidal category with a generator `G` (the bimodule
`M` over `N` and `N`) and an object `S` with `S ⊗ S ≅ 𝟙`. This file holds the objects and the
hypotheses of that count.

## Main definitions

* `CategoryTheory.AsaedaHaagerupCount.nine`: the nine objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S,
  Y S`, the vertices of the first colour of the first graph of the Asaeda–Haagerup pair.
* `CategoryTheory.AsaedaHaagerupCount.six`: the six induced objects, the vertices of the first
  colour of the second graph.
* `CategoryTheory.AsaedaHaagerupCount.TemperleyLieb`: the decompositions of the first three
  tensor powers of `G`.
* `CategoryTheory.AsaedaHaagerupCount.Bounds`: the dimensions of the spaces of morphisms between
  words in `G` and `S` that a model supplies: seventeen upper bounds and one non-zero
  morphism.
* `CategoryTheory.AsaedaHaagerupCount.Nine`: the nine objects are orthonormal.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v' u' v u

namespace CategoryTheory.AsaedaHaagerupCount

/-! ### The numbers that a model supplies -/

section Bounds

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The dimensions of the spaces of morphisms between words in two objects `G` and `S` of a
linear monoidal category that the counting argument for index `(5 + √17) / 2` starts from:
upper bounds for seventeen pairs of words, the numbers of the Asaeda–Haagerup fusion rules, and
one non-zero morphism from `S G S G` to `G S` (hypothesis 5) of Lemma 3 of Asaeda and
Haagerup). -/
structure Bounds (G S : C) : Prop where
  hom_unit_G : finrank k (𝟙_ C ⟶ G) ≤ 1
  hom_G_G : finrank k (G ⟶ G) ≤ 2
  hom_GG_GG : finrank k (G ⊗ G ⟶ G ⊗ G) ≤ 14
  hom_GGG_GG : finrank k ((G ⊗ G) ⊗ G ⟶ G ⊗ G) ≤ 42
  hom_GGG_GGG : finrank k ((G ⊗ G) ⊗ G ⟶ (G ⊗ G) ⊗ G) ≤ 133
  hom_G_SG : finrank k (G ⟶ S ⊗ G) = 0
  hom_G_GS : finrank k (G ⟶ G ⊗ S) = 0
  hom_G_SGS : finrank k (G ⟶ S ⊗ (G ⊗ S)) ≤ 1
  hom_SG_GS : finrank k (S ⊗ G ⟶ G ⊗ S) ≤ 1
  hom_GG_SG : finrank k (G ⊗ G ⟶ S ⊗ G) = 0
  hom_GG_GS : finrank k (G ⊗ G ⟶ G ⊗ S) = 0
  hom_GG_SGS : finrank k (G ⊗ G ⟶ S ⊗ (G ⊗ S)) ≤ 2
  hom_GG_SGG : finrank k (G ⊗ G ⟶ S ⊗ (G ⊗ G)) = 0
  hom_GSG_GS : finrank k (G ⊗ (S ⊗ G) ⟶ G ⊗ S) ≤ 2
  hom_SGS_GSG : finrank k (S ⊗ (G ⊗ S) ⟶ G ⊗ (S ⊗ G)) ≤ 1
  hom_GSG_GG : finrank k (G ⊗ (S ⊗ G) ⟶ G ⊗ G) = 0
  hom_GSG_SGG : finrank k (G ⊗ (S ⊗ G) ⟶ S ⊗ (G ⊗ G)) ≤ 5
  ne_zero : ∃ f : (S ⊗ G) ⊗ (S ⊗ G) ⟶ G ⊗ S, f ≠ 0

end Bounds

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [HasBinaryBiproducts D]

/-! ### The objects and the numbers -/

/-- The nine objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S`: the vertices
`∗, b, d, d̃, b̃, ∗̃, f, h, h̃` of the first graph of the Asaeda–Haagerup pair. -/
def nine (S Y Z R : C) : Fin 9 → C :=
  ![𝟙_ C, Y, Z, S ⊗ Z, S ⊗ Y, S, R, S ⊗ (Y ⊗ S), Y ⊗ S]

/-- The six induced objects `I 𝟙, c, e, I (S Y), I S, c'`: the vertices `a, c, e, g, ã, c̃` of
the second graph of the Asaeda–Haagerup pair (numbers `1, 3, 5, 7, 9, 11`). -/
def six (I : C ⥤ D) (S Y : C) (c e c' : D) : Fin 6 → D :=
  ![I.obj (𝟙_ C), c, e, I.obj (S ⊗ Y), I.obj S, c']

/-! ### The hypotheses -/

variable (k) in
/-- The Temperley–Lieb part of the structure: `G ≅ 𝟙 ⊞ Y`, `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`,
`Z ⊗ Y ≅ Y ⊞ Z ⊞ V`, `Y ⊗ Z ≅ Y ⊞ Z ⊞ V'`, where `𝟙`, `Y`, `Z` have one-dimensional
endomorphisms and no non-zero morphisms between two of them or to `V`, `V'`, and `V`, `V'` have
endomorphism spaces of dimension at most `2`. -/
structure TemperleyLieb (K : ObjectProperty C) (G Y Z V V' : C) : Prop where
  prop_Y : K Y
  prop_Z : K Z
  prop_V : K V
  prop_V' : K V'
  gen : Nonempty (G ≅ 𝟙_ C ⊞ Y)
  sq : Nonempty (Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ Z)
  right : Nonempty (Z ⊗ Y ≅ (Y ⊞ Z) ⊞ V)
  left : Nonempty (Y ⊗ Z ≅ (Y ⊞ Z) ⊞ V')
  orth : ∀ a b : Fin 3, finrank k (![𝟙_ C, Y, Z] a ⟶ ![𝟙_ C, Y, Z] b) = if a = b then 1 else 0
  hom_V : ∀ a : Fin 3, finrank k (![𝟙_ C, Y, Z] a ⟶ V) = 0
  hom_V' : ∀ a : Fin 3, finrank k (![𝟙_ C, Y, Z] a ⟶ V') = 0
  end_V : finrank k (V ⟶ V) ≤ 2
  end_V' : finrank k (V' ⟶ V') ≤ 2

variable (k) in
/-- The nine objects: `Y ⊗ (S ⊗ Y) ≅ S ⊗ (Y ⊗ S) ⊞ R`, `S ⊗ (Z ⊗ S) ≅ Z`, and the nine have
one-dimensional endomorphisms and no non-zero morphisms between two of them. -/
structure Nine (K : ObjectProperty C) (S Y Z R : C) : Prop where
  prop_R : K R
  split : Nonempty (Y ⊗ (S ⊗ Y) ≅ (S ⊗ (Y ⊗ S)) ⊞ R)
  conj : Nonempty (S ⊗ (Z ⊗ S) ≅ Z)
  orth : ∀ a b, finrank k (nine S Y Z R a ⟶ nine S Y Z R b) = if a = b then 1 else 0

end CategoryTheory.AsaedaHaagerupCount
