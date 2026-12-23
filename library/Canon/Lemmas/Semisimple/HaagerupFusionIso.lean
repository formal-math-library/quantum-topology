import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Retract
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basic

/-!
# The fusion rules of the Haagerup subfactor: products with the generator

In a monoidal preadditive category with binary direct sums let `G`, `S`, `Y` be objects with
`G ≅ 𝟙 ⊞ Y`, `S ⊗ S ⊗ S ≅ 𝟙`, `S ⊗ Y ≅ Y ⊗ S ⊗ S` and `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ S ⊗ Y ⊞ S ⊗ S ⊗ Y`
(`CategoryTheory.HaagerupCount.Rules`). This file computes the tensor products of the six
objects `S^g`, `S^g ⊗ Y` with `G` on both sides, as explicit direct sums of the six objects.

## Main definitions

* `CategoryTheory.HaagerupCount.pow3`, `CategoryTheory.HaagerupCount.six`: the powers of `S` and
  the six objects.
* `CategoryTheory.HaagerupCount.Rules`: the fusion rules.
* `CategoryTheory.HaagerupCount.leftMatrix`: the multiplicities in the products `G ⊗ B v`.

## Main statements

* `CategoryTheory.HaagerupCount.Rules.pow3_tensor`, `Rules.tensor_pow3`: `S^a ⊗ S^b ≅ S^(a + b)`
  and `Y ⊗ S^g ≅ S^(-g) ⊗ Y`.
* `Rules.pow3_tensor_gen`, `Rules.pow3_tensor_tensor_gen`, `Rules.gen_tensor_pow3`,
  `Rules.gen_tensor_pow3_tensor`: the products of the six objects with `G`.
* `Rules.nonempty_retract_gen`, `Rules.nonempty_retract_square`,
  `Rules.nonempty_retract_tensor_square`: three retracts.
-/

open CategoryTheory Limits MonoidalCategory

universe v u

namespace CategoryTheory.HaagerupCount

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C]

/-- The powers `𝟙`, `S`, `S ⊗ S` of an object `S`, indexed by `Fin 3`. -/
def pow3 (S : C) : Fin 3 → C := ![𝟙_ C, S, S ⊗ S]

/-- The six objects `S^g` (left summand) and `S^g ⊗ Y` (right summand), `g : Fin 3`. -/
def six (S Y : C) : Fin 3 ⊕ Fin 3 → C := Sum.elim (pow3 S) fun g => pow3 S g ⊗ Y

/-- The fusion rules of the even part of the Haagerup subfactor, for the generator `G`, the
invertible object `S` of order three and the object `Y`: `G ≅ 𝟙 ⊞ Y`, `S ⊗ S ⊗ S ≅ 𝟙`,
`S ⊗ Y ≅ Y ⊗ S ⊗ S` and `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ S ⊗ Y ⊞ S ⊗ S ⊗ Y`. -/
structure Rules (G S Y : C) : Prop where
  /-- `G ≅ 𝟙 ⊞ Y`. -/
  gen : Nonempty (G ≅ 𝟙_ C ⊞ Y)
  /-- `S ⊗ S ⊗ S ≅ 𝟙`. -/
  cube : Nonempty (S ⊗ (S ⊗ S) ≅ 𝟙_ C)
  /-- `S ⊗ Y ≅ Y ⊗ S ⊗ S`. -/
  comm : Nonempty (S ⊗ Y ≅ Y ⊗ (S ⊗ S))
  /-- `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ S ⊗ Y ⊞ S ⊗ S ⊗ Y`. -/
  square : Nonempty (Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ ((S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y)))

/-- The matrix of the multiplicities of the six objects in the products `G ⊗ B v`:
`G ⊗ S^g ≅ S^g ⊞ S^{-g} ⊗ Y` and `G ⊗ S^g ⊗ Y ≅ S^{-g} ⊞ S^g ⊗ Y ⊞ ⨁_h S^h ⊗ Y`. -/
def leftMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℕ :=
  Matrix.fromBlocks 1 (Matrix.of fun i j => if i = -j then 1 else 0)
    (Matrix.of fun i j => if i = -j then 1 else 0) (1 + Matrix.of fun _ _ => 1)

/-- Tensoring on the left distributes over a binary direct sum. -/
noncomputable def whiskerLeftBiprodIso (X A B : C) : X ⊗ (A ⊞ B) ≅ X ⊗ A ⊞ X ⊗ B :=
  haveI : PreservesBinaryBiproduct A B (tensorLeft X) :=
    preservesBinaryBiproduct_of_preservesBiproduct _ A B
  (tensorLeft X).mapBiprod A B

/-- Tensoring on the right distributes over a binary direct sum. -/
noncomputable def biprodWhiskerRightIso (A B X : C) : (A ⊞ B) ⊗ X ≅ A ⊗ X ⊞ B ⊗ X :=
  haveI : PreservesBinaryBiproduct A B (tensorRight X) :=
    preservesBinaryBiproduct_of_preservesBiproduct _ A B
  (tensorRight X).mapBiprod A B

namespace Rules

variable {G S Y : C} (h : Rules G S Y)

include h

omit [MonoidalPreadditive C] in
/-- `S^a ⊗ S^b ≅ S^(a + b)`. -/
theorem pow3_tensor (a b : Fin 3) : Nonempty (pow3 S a ⊗ pow3 S b ≅ pow3 S (a + b)) := by
  obtain ⟨c⟩ := h.cube
  fin_cases a <;> fin_cases b
  · exact ⟨λ_ (𝟙_ C)⟩
  · exact ⟨λ_ S⟩
  · exact ⟨λ_ (S ⊗ S)⟩
  · exact ⟨ρ_ S⟩
  · exact ⟨Iso.refl (S ⊗ S)⟩
  · exact ⟨c⟩
  · exact ⟨ρ_ (S ⊗ S)⟩
  · exact ⟨α_ S S S ≪≫ c⟩
  · exact ⟨α_ S S (S ⊗ S) ≪≫ whiskerLeftIso S c ≪≫ ρ_ S⟩

omit [MonoidalPreadditive C] in
/-- `S^(-a)` is a left inverse of `S^a`. -/
theorem pow3_neg_tensor (a : Fin 3) : Nonempty (pow3 S (-a) ⊗ pow3 S a ≅ 𝟙_ C) := by
  have key := h.pow3_tensor (-a) a
  rw [neg_add_cancel] at key
  exact key

omit [MonoidalPreadditive C] in
/-- `S^(-a)` is a right inverse of `S^a`. -/
theorem pow3_tensor_neg (a : Fin 3) : Nonempty (pow3 S a ⊗ pow3 S (-a) ≅ 𝟙_ C) := by
  have key := h.pow3_tensor a (-a)
  rw [add_neg_cancel] at key
  exact key

omit [MonoidalPreadditive C] in
/-- `Y ⊗ S^g ≅ S^(-g) ⊗ Y`. -/
theorem tensor_pow3 (g : Fin 3) : Nonempty (Y ⊗ pow3 S g ≅ pow3 S (-g) ⊗ Y) := by
  obtain ⟨c⟩ := h.comm
  obtain ⟨s⟩ : Nonempty ((S ⊗ S) ⊗ (S ⊗ S) ≅ S) := h.pow3_tensor 2 2
  fin_cases g
  · exact ⟨ρ_ Y ≪≫ (λ_ Y).symm⟩
  · exact ⟨(whiskerLeftIso Y s).symm ≪≫ (α_ Y (S ⊗ S) (S ⊗ S)).symm ≪≫
      whiskerRightIso c.symm (S ⊗ S) ≪≫ α_ S Y (S ⊗ S) ≪≫ whiskerLeftIso S c.symm ≪≫
        (α_ S S Y).symm⟩
  · exact ⟨c.symm⟩

/-- `X ⊗ G ≅ X ⊞ X ⊗ Y` for every object `X`. -/
theorem tensor_gen (X : C) : Nonempty (X ⊗ G ≅ X ⊞ X ⊗ Y) := by
  obtain ⟨e⟩ := h.gen
  exact ⟨whiskerLeftIso X e ≪≫ whiskerLeftBiprodIso X (𝟙_ C) Y ≪≫
    biprod.mapIso (ρ_ X) (Iso.refl (X ⊗ Y))⟩

/-- `G ⊗ X ≅ X ⊞ Y ⊗ X` for every object `X`. -/
theorem gen_tensor (X : C) : Nonempty (G ⊗ X ≅ X ⊞ Y ⊗ X) := by
  obtain ⟨e⟩ := h.gen
  exact ⟨whiskerRightIso e X ≪≫ biprodWhiskerRightIso (𝟙_ C) Y X ≪≫
    biprod.mapIso (λ_ X) (Iso.refl (Y ⊗ X))⟩

/-- `X ⊗ (Y ⊗ Y) ≅ X ⊞ X ⊗ Y ⊞ (X ⊗ S) ⊗ Y ⊞ (X ⊗ S ⊗ S) ⊗ Y` for every object `X`. -/
theorem tensor_square (X : C) :
    Nonempty (X ⊗ (Y ⊗ Y) ≅ (X ⊞ X ⊗ Y) ⊞ ((X ⊗ S) ⊗ Y ⊞ (X ⊗ (S ⊗ S)) ⊗ Y)) := by
  obtain ⟨e⟩ := h.square
  exact ⟨whiskerLeftIso X e ≪≫
    whiskerLeftBiprodIso X (𝟙_ C ⊞ Y) ((S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y)) ≪≫
    biprod.mapIso
      (whiskerLeftBiprodIso X (𝟙_ C) Y ≪≫ biprod.mapIso (ρ_ X) (Iso.refl (X ⊗ Y)))
      (whiskerLeftBiprodIso X (S ⊗ Y) ((S ⊗ S) ⊗ Y) ≪≫
        biprod.mapIso (α_ X S Y).symm (α_ X (S ⊗ S) Y).symm)⟩

/-- `S^g ⊗ (Y ⊗ Y) ≅ S^g ⊞ S^g ⊗ Y ⊞ S^(g+1) ⊗ Y ⊞ S^(g+2) ⊗ Y`. -/
theorem pow3_tensor_square (g : Fin 3) :
    Nonempty (pow3 S g ⊗ (Y ⊗ Y) ≅
      (pow3 S g ⊞ pow3 S g ⊗ Y) ⊞ (pow3 S (g + 1) ⊗ Y ⊞ pow3 S (g + 2) ⊗ Y)) := by
  obtain ⟨e⟩ := h.tensor_square (pow3 S g)
  obtain ⟨p₁⟩ : Nonempty (pow3 S g ⊗ S ≅ pow3 S (g + 1)) := h.pow3_tensor g 1
  obtain ⟨p₂⟩ : Nonempty (pow3 S g ⊗ (S ⊗ S) ≅ pow3 S (g + 2)) := h.pow3_tensor g 2
  exact ⟨e ≪≫ biprod.mapIso (Iso.refl _)
    (biprod.mapIso (whiskerRightIso p₁ Y) (whiskerRightIso p₂ Y))⟩

/-- `S^g ⊗ G ≅ S^g ⊞ S^g ⊗ Y`. -/
theorem pow3_tensor_gen (g : Fin 3) :
    Nonempty (pow3 S g ⊗ G ≅ pow3 S g ⊞ pow3 S g ⊗ Y) :=
  h.tensor_gen (pow3 S g)

/-- `(S^g ⊗ Y) ⊗ G ≅ S^g ⊗ Y ⊞ S^g ⊞ S^g ⊗ Y ⊞ S^(g+1) ⊗ Y ⊞ S^(g+2) ⊗ Y`. -/
theorem pow3_tensor_tensor_gen (g : Fin 3) :
    Nonempty ((pow3 S g ⊗ Y) ⊗ G ≅ (pow3 S g ⊗ Y) ⊞
      ((pow3 S g ⊞ pow3 S g ⊗ Y) ⊞ (pow3 S (g + 1) ⊗ Y ⊞ pow3 S (g + 2) ⊗ Y))) := by
  obtain ⟨e⟩ := h.tensor_gen (pow3 S g ⊗ Y)
  obtain ⟨q⟩ := h.pow3_tensor_square g
  exact ⟨e ≪≫ biprod.mapIso (Iso.refl _) (α_ (pow3 S g) Y Y ≪≫ q)⟩

/-- `G ⊗ S^g ≅ S^g ⊞ S^(-g) ⊗ Y`. -/
theorem gen_tensor_pow3 (g : Fin 3) :
    Nonempty (G ⊗ pow3 S g ≅ pow3 S g ⊞ pow3 S (-g) ⊗ Y) := by
  obtain ⟨e⟩ := h.gen_tensor (pow3 S g)
  obtain ⟨t⟩ := h.tensor_pow3 g
  exact ⟨e ≪≫ biprod.mapIso (Iso.refl _) t⟩

/-- `G ⊗ (S^g ⊗ Y) ≅ S^g ⊗ Y ⊞ S^(-g) ⊞ S^(-g) ⊗ Y ⊞ S^(1-g) ⊗ Y ⊞ S^(2-g) ⊗ Y`. -/
theorem gen_tensor_pow3_tensor (g : Fin 3) :
    Nonempty (G ⊗ (pow3 S g ⊗ Y) ≅ (pow3 S g ⊗ Y) ⊞
      ((pow3 S (-g) ⊞ pow3 S (-g) ⊗ Y) ⊞ (pow3 S (1 - g) ⊗ Y ⊞ pow3 S (2 - g) ⊗ Y))) := by
  obtain ⟨e⟩ := h.gen_tensor (pow3 S g ⊗ Y)
  obtain ⟨t⟩ := h.tensor_pow3 g
  obtain ⟨q⟩ := h.pow3_tensor_square (-g)
  rw [sub_eq_neg_add 1 g, sub_eq_neg_add 2 g]
  exact ⟨e ≪≫ biprod.mapIso (Iso.refl _)
    ((α_ Y (pow3 S g) Y).symm ≪≫ whiskerRightIso t Y ≪≫ α_ (pow3 S (-g)) Y Y ≪≫ q)⟩

omit [MonoidalPreadditive C] in
/-- `Y` is a retract of `G`. -/
theorem nonempty_retract_gen : Nonempty (Retract Y G) := by
  obtain ⟨e⟩ := h.gen
  exact ⟨
    { i := biprod.inr ≫ e.inv
      r := e.hom ≫ biprod.snd
      retract := by simp }⟩

omit [MonoidalPreadditive C] in
/-- `S ⊗ Y` is a retract of `Y ⊗ Y`. -/
theorem nonempty_retract_square : Nonempty (Retract (S ⊗ Y) (Y ⊗ Y)) := by
  obtain ⟨e⟩ := h.square
  exact ⟨
    { i := biprod.inl ≫ biprod.inr ≫ e.inv
      r := e.hom ≫ biprod.snd ≫ biprod.fst
      retract := by simp }⟩

omit [MonoidalPreadditive C] in
/-- `S` is a retract of `(S ⊗ Y) ⊗ Y`. -/
theorem nonempty_retract_tensor_square : Nonempty (Retract S ((S ⊗ Y) ⊗ Y)) := by
  obtain ⟨e⟩ := h.square
  have r₀ : Retract (𝟙_ C) (Y ⊗ Y) :=
    { i := biprod.inl ≫ biprod.inl ≫ e.inv
      r := e.hom ≫ biprod.fst ≫ biprod.fst
      retract := by simp }
  exact ⟨(Retract.ofIso (ρ_ S).symm).trans
    ((r₀.map (tensorLeft S)).trans (Retract.ofIso (α_ S Y Y).symm))⟩

end Rules

end CategoryTheory.HaagerupCount
