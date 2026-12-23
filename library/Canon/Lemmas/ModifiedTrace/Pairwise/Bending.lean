/-
Bending a pair of morphisms between a tensor product and an object.
-/
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.ModifiedTrace.RibbonSystem

/-!
# Bending morphisms `a : V ⊗ W ⟶ S` and `b : S ⟶ V ⊗ W`

For two-sided duals the morphisms `a`, `b` give an endomorphism `bendPairRight a b` of `S' ⊗ V` whose
left partial trace over `S'` is the right partial trace of `a ≫ b` over `W`
(`Pivotal.leftPartialTrace_bendPairRight`) and whose right partial trace over `V` is the mate of `a`
followed by the mate of `b` (`Pivotal.rightPartialTrace_bendPairRight`). Thus a condition on the
partial traces of the endomorphisms of `S' ⊗ V` constrains the traces over an arbitrary `W`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {V W S : C} (V' W' S' : C) [ExactPairing W W'] [ExactPairing W' W] [ExactPairing S S']
  [ExactPairing S' S]

/-- The endomorphism of `S' ⊗ V` obtained from `a : V ⊗ W ⟶ S` and `b : S ⟶ V ⊗ W` by bending
the strand `W` to the right and closing `S` against `S'` between the two. -/
def bendPairRight (a : V ⊗ W ⟶ S) (b : S ⟶ V ⊗ W) : S' ⊗ V ⟶ S' ⊗ V :=
  S' ◁ ((ρ_ V).inv ≫ V ◁ η_ W W' ≫ (α_ V W W').inv ≫ a ▷ W') ≫ (α_ S' S W').inv ≫
    (ε_ S S' ≫ η_ S' S) ▷ W' ≫ (α_ S' S W').hom ≫
    S' ◁ (b ▷ W' ≫ (α_ V W W').hom ≫ V ◁ ε_ W' W ≫ (ρ_ V).hom)

/-- The left partial trace of the bent morphism over `S'` is the right partial trace of
`a ≫ b` over `W`. -/
theorem leftPartialTrace_bendPairRight (a : V ⊗ W ⟶ S) (b : S ⟶ V ⊗ W) :
    leftPartialTrace S' S (bendPairRight W' S' a b) = rightPartialTrace W W' (a ≫ b) := by
  dsimp only [leftPartialTrace, rightPartialTrace, bendPairRight]
  calc
    _ = 𝟙 _ ⊗≫ (η_ S S' ▷ V ≫
          (S ⊗ S') ◁ ((ρ_ V).inv ≫ V ◁ η_ W W' ≫ (α_ V W W').inv ≫ a ▷ W')) ⊗≫
          S ◁ ε_ S S' ▷ W' ⊗≫
          S ◁ η_ S' S ▷ W' ⊗≫
          ((S ⊗ S') ◁ (b ▷ W' ≫ (α_ V W W').hom ≫ V ◁ ε_ W' W ≫ (ρ_ V).hom) ≫
            ε_ S' S ▷ V) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ W W' ⊗≫ a ▷ W' ⊗≫ (η_ S S' ▷ S ⊗≫ S ◁ ε_ S S') ▷ W' ⊗≫
          (S ◁ η_ S' S ⊗≫ ε_ S' S ▷ S) ▷ W' ⊗≫ b ▷ W' ⊗≫ V ◁ ε_ W' W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange (ε_ S' S)]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The right partial trace of the bent morphism over `V` is the right mate of `a` followed by
the left mate of `b`, for the tensor pairings of `V ⊗ W`. -/
theorem rightPartialTrace_bendPairRight [ExactPairing V V'] [ExactPairing V' V] (a : V ⊗ W ⟶ S)
    (b : S ⟶ V ⊗ W) :
    rightPartialTrace V V' (bendPairRight W' S' a b) =
      rightMate (V ⊗ W) (W' ⊗ V') S S' a ≫ leftMate S S' (V ⊗ W) (W' ⊗ V') b := by
  dsimp only [rightPartialTrace, rightMate, leftMate, bendPairRight]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ S' ◁ η_ V V' ⊗≫ S' ◁ V ◁ η_ W W' ▷ V' ⊗≫ S' ◁ a ▷ (W' ⊗ V') ⊗≫
          ε_ S S' ▷ (W' ⊗ V') ⊗≫ η_ S' S ▷ (W' ⊗ V') ⊗≫ S' ◁ b ▷ (W' ⊗ V') ⊗≫
          S' ◁ V ◁ ε_ W' W ▷ V' ⊗≫ S' ◁ ε_ V' V ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by monoidal

/-- The endomorphism of `V ⊗ S'` obtained from `a : W ⊗ V ⟶ S` and `b : S ⟶ W ⊗ V` by bending
the strand `W` to the left and closing `S` against `S'` between the two. -/
def bendPairLeft (a : W ⊗ V ⟶ S) (b : S ⟶ W ⊗ V) : V ⊗ S' ⟶ V ⊗ S' :=
  ((λ_ V).inv ≫ η_ W' W ▷ V ≫ (α_ W' W V).hom ≫ W' ◁ a) ▷ S' ≫ (α_ W' S S').hom ≫
    W' ◁ (ε_ S' S ≫ η_ S S') ≫ (α_ W' S S').inv ≫
    (W' ◁ b ≫ (α_ W' W V).inv ≫ ε_ W W' ▷ V ≫ (λ_ V).hom) ▷ S'

/-- The right partial trace of the morphism bent to the left over `S'` is the left partial trace
of `a ≫ b` over `W`. -/
theorem rightPartialTrace_bendPairLeft (a : W ⊗ V ⟶ S) (b : S ⟶ W ⊗ V) :
    rightPartialTrace S' S (bendPairLeft W' S' a b) = leftPartialTrace W W' (a ≫ b) := by
  dsimp only [leftPartialTrace, rightPartialTrace, bendPairLeft]
  calc
    _ = 𝟙 _ ⊗≫ (V ◁ η_ S' S ≫
          ((λ_ V).inv ≫ η_ W' W ▷ V ≫ (α_ W' W V).hom ≫ W' ◁ a) ▷ (S' ⊗ S)) ⊗≫
          W' ◁ ε_ S' S ▷ S ⊗≫
          W' ◁ η_ S S' ▷ S ⊗≫
          ((W' ◁ b ≫ (α_ W' W V).inv ≫ ε_ W W' ▷ V ≫ (λ_ V).hom) ▷ (S' ⊗ S) ≫
            V ◁ ε_ S S') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ W' W ▷ V ⊗≫ W' ◁ a ⊗≫ W' ◁ (S ◁ η_ S' S ⊗≫ ε_ S' S ▷ S) ⊗≫
          W' ◁ (η_ S S' ▷ S ⊗≫ S ◁ ε_ S S') ⊗≫ W' ◁ b ⊗≫ ε_ W W' ▷ V ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (_ : (W' : C) ⊗ S ⟶ V) (ε_ S S')]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The left partial trace of the morphism bent to the left over `V` is the left mate of `a`
followed by the right mate of `b`, for the tensor pairings of `W ⊗ V`. -/
theorem leftPartialTrace_bendPairLeft [ExactPairing V V'] [ExactPairing V' V] (a : W ⊗ V ⟶ S)
    (b : S ⟶ W ⊗ V) :
    leftPartialTrace V V' (bendPairLeft W' S' a b) =
      leftMate (W ⊗ V) (V' ⊗ W') S S' a ≫ rightMate S S' (W ⊗ V) (V' ⊗ W') b := by
  dsimp only [leftPartialTrace, rightMate, leftMate, bendPairLeft]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

section Transpose

variable {A B U : C} (U' : C) [ExactPairing U U'] [ExactPairing U' U]

/-- The morphism `c : A ⊗ U ⟶ B` with the strand `U` bent up on the right. -/
def bendUp (c : A ⊗ U ⟶ B) : A ⟶ B ⊗ U' :=
  (ρ_ A).inv ≫ A ◁ η_ U U' ≫ (α_ A U U').inv ≫ c ▷ U'

/-- The morphism `e : B ⟶ A ⊗ U` with the strand `U` bent down on the right. -/
def bendDown (e : B ⟶ A ⊗ U) : B ⊗ U' ⟶ A :=
  e ▷ U' ≫ (α_ A U U').hom ≫ A ◁ ε_ U' U ≫ (ρ_ A).hom

/-- A bent morphism followed by a bent morphism is a partial trace. -/
theorem bendUp_comp_bendDown (c : A ⊗ U ⟶ B) (e : B ⟶ A ⊗ U) :
    bendUp U' c ≫ bendDown U' e = rightPartialTrace U U' (c ≫ e) := by
  dsimp only [bendUp, bendDown, rightPartialTrace]
  monoidal

/-- Closing the bent strand of the composite in the other order straightens it. -/
theorem rightPartialTrace_bendDown_comp_bendUp (c : A ⊗ U ⟶ B) (e : B ⟶ A ⊗ U) :
    rightPartialTrace U' U (bendDown U' e ≫ bendUp U' c) = e ≫ c := by
  dsimp only [bendUp, bendDown, rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (B ◁ η_ U' U ≫ e ▷ (U' ⊗ U)) ⊗≫ A ◁ ε_ U' U ▷ U ⊗≫ A ◁ η_ U U' ▷ U ⊗≫
          (c ▷ (U' ⊗ U) ≫ B ◁ ε_ U U') ⊗≫ 𝟙 _ := by
      monoidal
    _ = e ⊗≫ A ◁ (U ◁ η_ U' U ⊗≫ ε_ U' U ▷ U) ⊗≫ A ◁ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ⊗≫ c := by
      rw [whisker_exchange, ← whisker_exchange c]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

end Transpose

/-- Partial traces over strands on the two sides commute, for morphisms between the products
bracketed to the left. -/
theorem leftPartialTrace_rightPartialTrace {V V₂ W U : C} (W' U' : C) [ExactPairing W W']
    [ExactPairing W' W] [ExactPairing U U'] [ExactPairing U' U]
    (f : (W ⊗ V) ⊗ U ⟶ (W ⊗ V₂) ⊗ U) :
    leftPartialTrace W W' (rightPartialTrace U U' f) =
      rightPartialTrace U U'
        (leftPartialTrace W W' ((α_ W V U).inv ≫ f ≫ (α_ W V₂ U).hom)) := by
  simp [← ModifiedTrace.leftPartialTrace_rightPartialTrace]

end Pivotal
