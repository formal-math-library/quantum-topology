/-
Turning a vertex dressed by strands between its legs.
-/
import Canon.Lemmas.StringNet.MergeDress
import Canon.Lemmas.StringNet.SpaceRebase
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Turning a dressed vertex

A vertex of a coloured graph with strands laid between its legs and closed around the vertex
(`StringNet.dressWord`) is read from a first leg. This file shows that reading it from another
leg, which turns the first legs around the vertex to the end (`StringNet.turnList`), gives the
vertex read from the other leg and then dressed. The strand that closes around the vertex does
so through the coevaluation of the pivotal structure, and the statement is the fact that a full
turn in a pivotal category is the identity.

## Main results

* `StringNet.turnEquiv_close_joinThread`: the statement for a vertex whose legs are two words,
  with arbitrary threadings of the two words.
* `StringNet.turnList_dressWord`: turning a dressed vertex is dressing the turned vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section TurnClose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Bending the coevaluation followed by a morphism of the dual gives that morphism back. -/
theorem bendLeft_coevaluation_comp {A W : C} (G : (Aᘁ : C) ⟶ W) :
    Pivotal.bendLeft A (Aᘁ : C) (η_ A (Aᘁ : C) ≫ A ◁ G) = G := by
  rw [Pivotal.bendLeft_comp_whiskerLeft]
  have h : Pivotal.bendLeft A (Aᘁ : C) (η_ A (Aᘁ : C)) = 𝟙 _ := by
    dsimp only [Pivotal.bendLeft]
    rw [ExactPairing.coevaluation_evaluation_assoc]
    simp
  rw [h, Category.id_comp]

/-- A morphism out of `aᘁ ⊗ X` is its mate `X ⟶ a ⊗ W` followed by the evaluation of `a`. -/
theorem eq_whiskerLeft_mate_comp_evaluation {a X W : C} (Y' : (aᘁ : C) ⊗ X ⟶ W) :
    Y' = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (𝟙 _ ⊗≫ η_ a (aᘁ : C) ▷ X ⊗≫ a ◁ Y' : X ⟶ a ⊗ W) ⊗≫
      ε_ a (aᘁ : C) ▷ W ⊗≫ 𝟙 _ := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ η_ a (aᘁ : C) ▷ X ⊗≫
          (((aᘁ : C) ⊗ a) ◁ Y' ≫ ε_ a (aᘁ : C) ▷ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ η_ a (aᘁ : C) ▷ X ⊗≫
          (ε_ a (aᘁ : C) ▷ ((aᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ Y') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((aᘁ : C) ◁ η_ a (aᘁ : C) ⊗≫ ε_ a (aᘁ : C) ▷ (aᘁ : C)) ▷ X ⊗≫ Y' := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- A morphism on the strand `aᘁ` that leaves a morphism `N` may be applied before `N`, through
its mate. -/
theorem comp_whiskerRight_comp_whiskerLeft_eq_mate {a X W Z₁ Z₂ : C} (u : 𝟙_ C ⟶ Z₁ ⊗ X)
    (N : Z₁ ⟶ Z₂ ⊗ (aᘁ : C)) (Y' : (aᘁ : C) ⊗ X ⟶ W) :
    u ≫ N ▷ X ≫ (α_ Z₂ (aᘁ : C) X).hom ≫ Z₂ ◁ Y' =
      u ≫ Z₁ ◁ ((λ_ X).inv ≫ η_ a (aᘁ : C) ▷ X ≫ (α_ a (aᘁ : C) X).hom ≫ a ◁ Y') ≫
        N ▷ (a ⊗ W) ≫ (α_ Z₂ (aᘁ : C) (a ⊗ W)).hom ≫
        Z₂ ◁ ((α_ (aᘁ : C) a W).inv ≫ ε_ a (aᘁ : C) ▷ W ≫ (λ_ W).hom) := by
  symm
  calc
    _ = u ≫ (Z₁ ◁ (𝟙 _ ⊗≫ η_ a (aᘁ : C) ▷ X ⊗≫ a ◁ Y' : X ⟶ a ⊗ W) ≫ N ▷ (a ⊗ W)) ⊗≫
          Z₂ ◁ ε_ a (aᘁ : C) ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = u ≫ (N ▷ X ≫ (Z₂ ⊗ (aᘁ : C)) ◁ (𝟙 _ ⊗≫ η_ a (aᘁ : C) ▷ X ⊗≫ a ◁ Y' : X ⟶ a ⊗ W)) ⊗≫
          Z₂ ◁ ε_ a (aᘁ : C) ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = u ≫ N ▷ X ⊗≫ Z₂ ◁ (𝟙 _ ⊗≫ (aᘁ : C) ◁
          (𝟙 _ ⊗≫ η_ a (aᘁ : C) ▷ X ⊗≫ a ◁ Y' : X ⟶ a ⊗ W) ⊗≫ ε_ a (aᘁ : C) ▷ W ⊗≫ 𝟙 _ :
            (aᘁ : C) ⊗ X ⟶ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = u ≫ N ▷ X ⊗≫ Z₂ ◁ Y' ⊗≫ 𝟙 _ := by
      rw [← eq_whiskerLeft_mate_comp_evaluation]
    _ = _ := by
      monoidal

/-- A coevaluation inserted next to a strand `V`, followed by the evaluation with that strand,
is removed. -/
theorem comp_coevaluation_comp_evaluation {V T Z : C} (u : 𝟙_ C ⟶ Z ⊗ V) (q : V ⟶ T) :
    u ≫ Z ◁ ((λ_ V).inv ≫ (η_ V (Vᘁ : C) ≫ q ▷ (Vᘁ : C)) ▷ V ≫ (α_ T (Vᘁ : C) V).hom ≫
      T ◁ ε_ V (Vᘁ : C) ≫ (ρ_ T).hom) = u ≫ Z ◁ q := by
  calc
    _ = u ⊗≫ Z ◁ η_ V (Vᘁ : C) ▷ V ⊗≫
          Z ◁ (q ▷ ((Vᘁ : C) ⊗ V) ≫ T ◁ ε_ V (Vᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = u ⊗≫ Z ◁ η_ V (Vᘁ : C) ▷ V ⊗≫
          Z ◁ (V ◁ ε_ V (Vᘁ : C) ≫ q ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = u ⊗≫ Z ◁ (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ⊗≫ Z ◁ q := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

variable [PivotalCategoryB C]

/-- Turning the coevaluation followed by a morphism of the dual: the coevaluation of the
pivotal structure followed by that morphism. -/
theorem turnEquiv_coevaluation_comp {A W : C} (G : (Aᘁ : C) ⟶ W) :
    turnEquiv A W (η_ A (Aᘁ : C) ≫ A ◁ G) = pivotalCoevaluation A ≫ G ▷ A := by
  rw [turnEquiv_apply, bendLeft_coevaluation_comp]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The closed threading along two words, with the legs of the first word bent to the left:
the threading `tA` of the first word enters through its mate `R`. -/
theorem close_joinThread_eq_coevaluation_comp {a a' WA WA' WB WB' : C}
    (tA : (aᘁ : C) ⊗ WA ⟶ WA' ⊗ (a'ᘁ : C)) (tB : (a'ᘁ : C) ⊗ WB ⟶ WB' ⊗ (aᘁ : C))
    (g : (WAᘁ : C) ⟶ WB) (R : a' ⊗ (WA'ᘁ : C) ⟶ (WAᘁ : C) ⊗ a)
    (hR : η_ (WA' ⊗ (a'ᘁ : C)) (a' ⊗ (WA'ᘁ : C)) ≫ (WA' ⊗ (a'ᘁ : C)) ◁ R =
      η_ ((aᘁ : C) ⊗ WA) ((WAᘁ : C) ⊗ a) ≫ tA ▷ ((WAᘁ : C) ⊗ a)) :
    close (η_ (aᘁ : C) a) (ε_ a (aᘁ : C))
        ((ρ_ (aᘁ : C)).inv ≫ (aᘁ : C) ◁ (η_ WA (WAᘁ : C) ≫ WA ◁ g) ≫
          joinThread tA (𝟙 _) tB) =
      η_ WA' (WA'ᘁ : C) ≫ WA' ◁ (𝟙 _ ⊗≫ η_ (a'ᘁ : C) a' ▷ (WA'ᘁ : C) ⊗≫ (a'ᘁ : C) ◁ R ⊗≫
        ((a'ᘁ : C) ◁ g ≫ tB) ▷ a ⊗≫ WB' ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _) := by
  calc
    _ = η_ (aᘁ : C) a ⊗≫ (aᘁ : C) ◁ η_ WA (WAᘁ : C) ▷ a ⊗≫
          (((aᘁ : C) ⊗ WA) ◁ g ≫ tA ▷ WB) ▷ a ⊗≫ WA' ◁ tB ▷ a ⊗≫
          (WA' ⊗ WB') ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [close, joinThread]
      monoidal
    _ = η_ (aᘁ : C) a ⊗≫ (aᘁ : C) ◁ η_ WA (WAᘁ : C) ▷ a ⊗≫
          (tA ▷ (WAᘁ : C) ≫ (WA' ⊗ (a'ᘁ : C)) ◁ g) ▷ a ⊗≫ WA' ◁ tB ▷ a ⊗≫
          (WA' ⊗ WB') ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = (η_ ((aᘁ : C) ⊗ WA) ((WAᘁ : C) ⊗ a) ≫ tA ▷ ((WAᘁ : C) ⊗ a)) ⊗≫
          WA' ◁ ((a'ᘁ : C) ◁ g ≫ tB) ▷ a ⊗≫ (WA' ⊗ WB') ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.tensor_coevaluation]
      monoidal
    _ = (η_ (WA' ⊗ (a'ᘁ : C)) (a' ⊗ (WA'ᘁ : C)) ≫ (WA' ⊗ (a'ᘁ : C)) ◁ R) ⊗≫
          WA' ◁ ((a'ᘁ : C) ◁ g ≫ tB) ▷ a ⊗≫ (WA' ⊗ WB') ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [hR]
    _ = _ := by
      rw [ExactPairing.tensor_coevaluation]
      monoidal

/-- The closed threading along two words, the second word first, with the legs of the first
word turned to the end: the threading `tA` of the first word enters through its mate `L`. -/
theorem close_joinThread_eq_coevaluation_comp' {a a' WA WA' WB WB' : C}
    (tA : (aᘁ : C) ⊗ WA ⟶ WA' ⊗ (a'ᘁ : C)) (tB : (a'ᘁ : C) ⊗ WB ⟶ WB' ⊗ (aᘁ : C))
    (g : (WAᘁ : C) ⟶ WB) (L : a' ⊗ (WA'ᘁ : C) ⟶ (WAᘁ : C) ⊗ a)
    (hL : η_ (a' ⊗ (WA'ᘁ : C)) (WA' ⊗ (a'ᘁ : C)) ≫ L ▷ (WA' ⊗ (a'ᘁ : C)) =
      η_ ((WAᘁ : C) ⊗ a) ((aᘁ : C) ⊗ WA) ≫ ((WAᘁ : C) ⊗ a) ◁ tA) :
    close (η_ (a'ᘁ : C) a') (ε_ a' (a'ᘁ : C))
        ((ρ_ (a'ᘁ : C)).inv ≫ (a'ᘁ : C) ◁ (η_ (WAᘁ : C) WA ≫ g ▷ WA) ≫
          joinThread tB (𝟙 _) tA) =
      η_ (WA'ᘁ : C) WA' ≫ (𝟙 _ ⊗≫ η_ (a'ᘁ : C) a' ▷ (WA'ᘁ : C) ⊗≫ (a'ᘁ : C) ◁ L ⊗≫
        ((a'ᘁ : C) ◁ g ≫ tB) ▷ a ⊗≫ WB' ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _) ▷ WA' := by
  calc
    _ = (η_ (a'ᘁ : C) a' ⊗≫ (a'ᘁ : C) ◁ η_ (WAᘁ : C) WA ▷ a' ⊗≫ 𝟙 _ :
            𝟙_ C ⟶ ((a'ᘁ : C) ⊗ (WAᘁ : C)) ⊗ (WA ⊗ a')) ≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (WA ⊗ a') ≫ (α_ WB' (aᘁ : C) (WA ⊗ a')).hom ≫
          WB' ◁ ((α_ (aᘁ : C) WA a').inv ≫ tA ▷ a' ≫ (α_ WA' (a'ᘁ : C) a').hom ≫
            WA' ◁ ε_ a' (a'ᘁ : C) ≫ (ρ_ WA').hom) := by
      dsimp only [close, joinThread]
      monoidal
    _ = (η_ (a'ᘁ : C) a' ⊗≫ (a'ᘁ : C) ◁ η_ (WAᘁ : C) WA ▷ a' ⊗≫ 𝟙 _ :
            𝟙_ C ⟶ ((a'ᘁ : C) ⊗ (WAᘁ : C)) ⊗ (WA ⊗ a')) ≫
          ((a'ᘁ : C) ⊗ (WAᘁ : C)) ◁ ((λ_ (WA ⊗ a')).inv ≫ η_ a (aᘁ : C) ▷ (WA ⊗ a') ≫
            (α_ a (aᘁ : C) (WA ⊗ a')).hom ≫
            a ◁ ((α_ (aᘁ : C) WA a').inv ≫ tA ▷ a' ≫ (α_ WA' (a'ᘁ : C) a').hom ≫
              WA' ◁ ε_ a' (a'ᘁ : C) ≫ (ρ_ WA').hom)) ≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (a ⊗ WA') ≫ (α_ WB' (aᘁ : C) (a ⊗ WA')).hom ≫
          WB' ◁ ((α_ (aᘁ : C) a WA').inv ≫ ε_ a (aᘁ : C) ▷ WA' ≫ (λ_ WA').hom) := by
      rw [comp_whiskerRight_comp_whiskerLeft_eq_mate]
    _ = η_ (a'ᘁ : C) a' ⊗≫ (a'ᘁ : C) ◁ (η_ ((WAᘁ : C) ⊗ a) ((aᘁ : C) ⊗ WA) ≫
            ((WAᘁ : C) ⊗ a) ◁ tA) ▷ a' ⊗≫
          ((a'ᘁ : C) ⊗ (((WAᘁ : C) ⊗ a) ⊗ WA')) ◁ ε_ a' (a'ᘁ : C) ⊗≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (a ⊗ WA') ⊗≫ WB' ◁ ε_ a (aᘁ : C) ▷ WA' ⊗≫ 𝟙 _ := by
      rw [ExactPairing.tensor_coevaluation]
      monoidal
    _ = η_ (a'ᘁ : C) a' ⊗≫ (a'ᘁ : C) ◁ (η_ (a' ⊗ (WA'ᘁ : C)) (WA' ⊗ (a'ᘁ : C)) ≫
            L ▷ (WA' ⊗ (a'ᘁ : C))) ▷ a' ⊗≫
          ((a'ᘁ : C) ⊗ (((WAᘁ : C) ⊗ a) ⊗ WA')) ◁ ε_ a' (a'ᘁ : C) ⊗≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (a ⊗ WA') ⊗≫ WB' ◁ ε_ a (aᘁ : C) ▷ WA' ⊗≫ 𝟙 _ := by
      rw [hL]
    _ = (η_ (a'ᘁ : C) a' ≫ (a'ᘁ : C) ◁ ((λ_ a').inv ≫ (η_ a' (a'ᘁ : C) ≫
            (𝟙 _ ⊗≫ a' ◁ η_ (WA'ᘁ : C) WA' ⊗≫ L ▷ WA' ⊗≫ 𝟙 _ :
              a' ⟶ ((WAᘁ : C) ⊗ a) ⊗ WA') ▷ (a'ᘁ : C)) ▷ a' ≫
            (α_ (((WAᘁ : C) ⊗ a) ⊗ WA') (a'ᘁ : C) a').hom ≫
            (((WAᘁ : C) ⊗ a) ⊗ WA') ◁ ε_ a' (a'ᘁ : C) ≫ (ρ_ _).hom)) ⊗≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (a ⊗ WA') ⊗≫ WB' ◁ ε_ a (aᘁ : C) ▷ WA' ⊗≫ 𝟙 _ := by
      rw [ExactPairing.tensor_coevaluation]
      monoidal
    _ = (η_ (a'ᘁ : C) a' ≫ (a'ᘁ : C) ◁ (𝟙 _ ⊗≫ a' ◁ η_ (WA'ᘁ : C) WA' ⊗≫ L ▷ WA' ⊗≫ 𝟙 _ :
            a' ⟶ ((WAᘁ : C) ⊗ a) ⊗ WA')) ⊗≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (a ⊗ WA') ⊗≫ WB' ◁ ε_ a (aᘁ : C) ▷ WA' ⊗≫ 𝟙 _ := by
      rw [comp_coevaluation_comp_evaluation]
    _ = 𝟙 _ ⊗≫ (η_ (a'ᘁ : C) a' ▷ 𝟙_ C ≫ ((a'ᘁ : C) ⊗ a') ◁ η_ (WA'ᘁ : C) WA') ⊗≫
          (a'ᘁ : C) ◁ L ▷ WA' ⊗≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (a ⊗ WA') ⊗≫ WB' ◁ ε_ a (aᘁ : C) ▷ WA' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ (WA'ᘁ : C) WA' ≫ η_ (a'ᘁ : C) a' ▷ ((WA'ᘁ : C) ⊗ WA')) ⊗≫
          (a'ᘁ : C) ◁ L ▷ WA' ⊗≫
          ((a'ᘁ : C) ◁ g ≫ tB) ▷ (a ⊗ WA') ⊗≫ WB' ◁ ε_ a (aᘁ : C) ▷ WA' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- **Turning a dressed vertex is dressing the turned vertex.** For a vertex whose legs are the
words `WA` and `WB`, threaded by `tA` and `tB` and closed around the vertex, turning the legs of
the first word to the end gives the closed threading, by `tB` and `tA`, of the vertex with the
legs `WA` turned to the end. The loop closes around the vertex through the coevaluation of the
pivotal structure, so this is the fact that a full turn is the identity. -/
theorem turnEquiv_close_joinThread {a a' WA WA' WB WB' : C}
    (tA : (aᘁ : C) ⊗ WA ⟶ WA' ⊗ (a'ᘁ : C)) (tB : (a'ᘁ : C) ⊗ WB ⟶ WB' ⊗ (aᘁ : C))
    (ψ : 𝟙_ C ⟶ WA ⊗ WB) :
    turnEquiv WA' WB' (close (pivotalCoevaluation a) (ε_ a (aᘁ : C))
        ((ρ_ (aᘁ : C)).inv ≫ (aᘁ : C) ◁ ψ ≫ joinThread tA (𝟙 _) tB)) =
      close (pivotalCoevaluation a') (ε_ a' (a'ᘁ : C))
        ((ρ_ (a'ᘁ : C)).inv ≫ (a'ᘁ : C) ◁ turnEquiv WA WB ψ ≫ joinThread tB (𝟙 _) tA) := by
  have hA : Pivotal.MatesAgree ((aᘁ : C) ⊗ WA) ((WAᘁ : C) ⊗ a) ((aᘁ : C) ⊗ WA)
      ((((aᘁ : C) ⊗ WA)ᘁ : C)) (𝟙 _) :=
    PivotalCategoryB.matesAgree_id_tensor (PivotalCategoryB.matesAgree_id_rightDual a)
      (CenterInduction.matesAgree_id WA (WAᘁ : C))
  have hB : Pivotal.MatesAgree (WA' ⊗ (a'ᘁ : C)) (a' ⊗ (WA'ᘁ : C)) (WA' ⊗ (a'ᘁ : C))
      (((WA' ⊗ (a'ᘁ : C))ᘁ : C)) (𝟙 _) :=
    PivotalCategoryB.matesAgree_id_tensor (CenterInduction.matesAgree_id WA' (WA'ᘁ : C))
      (PivotalCategoryB.matesAgree_id_rightDual a')
  have hm : Pivotal.rightMate ((aᘁ : C) ⊗ WA) ((WAᘁ : C) ⊗ a) (WA' ⊗ (a'ᘁ : C))
        (a' ⊗ (WA'ᘁ : C)) tA =
      Pivotal.leftMate ((aᘁ : C) ⊗ WA) ((WAᘁ : C) ⊗ a) (WA' ⊗ (a'ᘁ : C))
        (a' ⊗ (WA'ᘁ : C)) tA :=
    PivotalCategoryB.matesAgree_of_matesAgree_id hA hB tA
  obtain ⟨g, rfl⟩ : ∃ g : (WAᘁ : C) ⟶ WB, ψ = η_ WA (WAᘁ : C) ≫ WA ◁ g :=
    ⟨_, (Pivotal.coevaluation_comp_whiskerLeft_bendLeft WA (WAᘁ : C) ψ).symm⟩
  have hpa : ∀ x : C, pivotalCoevaluation x = η_ (xᘁ : C) x := fun _ => rfl
  rw [turnEquiv_coevaluation_comp, hpa, hpa, hpa,
    close_joinThread_eq_coevaluation_comp tA tB g _
      (Pivotal.coevaluation_rightMate ((aᘁ : C) ⊗ WA) ((WAᘁ : C) ⊗ a) (WA' ⊗ (a'ᘁ : C))
        (a' ⊗ (WA'ᘁ : C)) tA),
    close_joinThread_eq_coevaluation_comp' tA tB g _
      (Pivotal.coevaluation_leftMate ((aᘁ : C) ⊗ WA) ((WAᘁ : C) ⊗ a) (WA' ⊗ (a'ᘁ : C))
        (a' ⊗ (WA'ᘁ : C)) tA),
    turnEquiv_coevaluation_comp, hpa, hm]

end TurnClose

section Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- Threading along the first `N` points of an orbit is threading along the first `m` points
and then along the `n` points from the point `j` that is reached after `m` steps. -/
theorem thread_eq_joinThread_of_eq {A P S : ι → C} (s : ι → ι)
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (m n N : ℕ) (i j : ι) (hj : s^[m] i = j)
    (hl : List.iterate s i N = List.iterate s i m ++ List.iterate s j n)
    (hP : P (s^[n] j) = P (s^[N] i)) :
    thread s κ N i = P i ◁ ((castIso A hl).hom ≫ (appIso A _ _).hom) ≫
      joinThread (thread s κ m i) (eqToHom (congrArg P hj)) (thread s κ n j) ≫
      (((appIso (fun j => (P j ⊗ A j) ⊗ S j) _ _).inv ≫
        (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl).inv) ⊗ₘ eqToHom hP) := by
  subst hj
  exact thread_eq_joinThread s κ m n N i hl hP

/-- A closed threading along two words, with transports between equal colours of the strands:
the transports are moved into the two threadings. -/
theorem close_joinThread_eqToHom_comp {P WA WA' P₁ P₁' WB WB' P₂ P₃ P₀ Q W : C}
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev₀ : P₀ ⊗ Q ⟶ 𝟙_ C) (tA : P ⊗ WA ⟶ WA' ⊗ P₁) (h₁ : P₁ = P₁')
    (tB : P₁' ⊗ WB ⟶ WB' ⊗ P₂) (hP : P₂ = P₃) (hQ : P₃ ⊗ Q = P₀ ⊗ Q) (h₀ : P₂ = P₀)
    (φ : 𝟙_ C ⟶ WA ⊗ WB) (w : WA' ⊗ WB' ⟶ W) :
    close cl (eqToHom hQ ≫ ev₀)
        ((ρ_ P).inv ≫ P ◁ φ ≫ joinThread tA (eqToHom h₁) tB ≫ (w ⊗ₘ eqToHom hP)) =
      close cl ev₀ ((ρ_ P).inv ≫ P ◁ φ ≫
        joinThread (tA ≫ WA' ◁ eqToHom h₁) (𝟙 _) (tB ≫ WB' ◁ eqToHom h₀)) ≫ w := by
  subst h₁ hP h₀
  have h := close_comp_tensorHom cl ev₀ ((ρ_ P).inv ≫ P ◁ φ ≫ joinThread tA (𝟙 _) tB) w (𝟙 _)
  simpa using h

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Turning the first legs of a vertex: the legs of the first word are turned around the vertex
to the end, between the identifications of the words of legs. -/
theorem turnList_apply (A : ι → C) {K K' : List ι} (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) (ψ : 𝟙_ C ⟶ listObj A K) :
    turnList A L₁ L₂ e₁ e₂ ψ =
      turnEquiv (listObj A L₁) (listObj A L₂) (ψ ≫ (castIso A e₁).hom ≫ (appIso A L₁ L₂).hom) ≫
        (appIso A L₂ L₁).inv ≫ (castIso A e₂).inv := by
  simp only [turnList, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.trans_hom, Iso.symm_hom]

/-- **Turning a dressed vertex is dressing the turned vertex.** Let the legs of a vertex be
indexed by the points `i, s i, …` of a periodic orbit, and let the vertex be dressed by strands
coloured by the duals of the objects `b j`, closed around the vertex by the coevaluation of the
pivotal structure. Turning the first `m` dressed legs around the vertex to the end gives the
dressed vertex read from the point `i'` that is reached after `m` steps. -/
theorem turnList_dressWord {A S : ι → C} (b : ι → C) (s : ι → ι)
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ ((b (s i))ᘁ : C)) (m n N N' : ℕ) (i i' : ι) (hi' : s^[m] i = i')
    (hi : s^[n] i' = i) (e₁ : List.iterate s i N = List.iterate s i m ++ List.iterate s i' n)
    (e₂ : List.iterate s i' N' = List.iterate s i' n ++ List.iterate s i m)
    (hN : ((b (s^[N] i))ᘁ : C) ⊗ b i = ((b i)ᘁ : C) ⊗ b i)
    (hN' : ((b (s^[N'] i'))ᘁ : C) ⊗ b i' = ((b i')ᘁ : C) ⊗ b i')
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i N)) :
    turnList (fun j => (((b j)ᘁ : C) ⊗ A j) ⊗ S j) _ _ e₁ e₂
        (dressWord (P := fun j => ((b j)ᘁ : C)) s κ N i (pivotalCoevaluation (b i))
          (eqToHom hN ≫ ε_ (b i) ((b i)ᘁ : C)) ψ) =
      dressWord (P := fun j => ((b j)ᘁ : C)) s κ N' i' (pivotalCoevaluation (b i'))
        (eqToHom hN' ≫ ε_ (b i') ((b i')ᘁ : C)) (turnList A _ _ e₁ e₂ ψ) := by
  have hNm : N = m + n := by
    simpa [List.length_iterate] using congrArg List.length e₁
  have hN'm : N' = n + m := by
    simpa [List.length_iterate] using congrArg List.length e₂
  have hP₁ : ((b (s^[n] i'))ᘁ : C) = ((b (s^[N] i))ᘁ : C) := by
    rw [hNm, Nat.add_comm, Function.iterate_add_apply, hi']
  have hP₂ : ((b (s^[m] i))ᘁ : C) = ((b (s^[N'] i'))ᘁ : C) := by
    rw [hN'm, Nat.add_comm, Function.iterate_add_apply, hi]
  rw [turnList_apply, turnList_apply, dressWord_eq_close, dressWord_eq_close,
    thread_eq_joinThread_of_eq (P := fun j => ((b j)ᘁ : C)) s κ m n N i i' hi' e₁ hP₁,
    thread_eq_joinThread_of_eq (P := fun j => ((b j)ᘁ : C)) s κ n m N' i' i hi e₂ hP₂,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [close_joinThread_eqToHom_comp (h₀ := congrArg (fun j => ((b j)ᘁ : C)) hi),
    close_joinThread_eqToHom_comp (h₀ := congrArg (fun j => ((b j)ᘁ : C)) hi')]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [turnEquiv_close_joinThread]

end Lists

end StringNet
