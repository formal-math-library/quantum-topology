import Canon.Lemmas.StringNet.ThreadCompose

/-!
# Contracting two dressed vertices

When an edge between two faces of a cell decomposition is erased, the two vertices of the dual
graph in these faces are contracted along the strand across the edge. This file proves that
dressing the two vertices by strands between their legs and contracting them is dressing the
contracted vertex: the strands threaded through the legs of the first vertex are joined to those
threaded through the legs of the second one.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate of a vertex `φ : 𝟙 ⟶ A ⊗ W` under a pairing `e : B ⊗ A ⟶ 𝟙` of its first leg. -/
def contractLeg {A B W : C} (e : B ⊗ A ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A ⊗ W) : B ⟶ W :=
  (ρ_ B).inv ≫ B ◁ φ ≫ (α_ B A W).inv ≫ e ▷ W ≫ (λ_ W).hom

/-- The pairing of two legs dressed by strands on both sides that contracts the three pairs of
strands from the inside to the outside. -/
def nestPairing {Pj Aj Sj Pi Ai Si : C} (e_in : Sj ⊗ Pi ⟶ 𝟙_ C) (e_A : Aj ⊗ Ai ⟶ 𝟙_ C)
    (e_out : Pj ⊗ Si ⟶ 𝟙_ C) : ((Pj ⊗ Aj) ⊗ Sj) ⊗ ((Pi ⊗ Ai) ⊗ Si) ⟶ 𝟙_ C :=
  (α_ (Pj ⊗ Aj) Sj ((Pi ⊗ Ai) ⊗ Si)).hom ≫
    (Pj ⊗ Aj) ◁ ((Sj ◁ (α_ Pi Ai Si).hom) ≫ (α_ Sj Pi (Ai ⊗ Si)).inv ≫
      e_in ▷ (Ai ⊗ Si) ≫ (λ_ (Ai ⊗ Si)).hom) ≫
    (α_ Pj Aj (Ai ⊗ Si)).hom ≫
    Pj ◁ ((α_ Aj Ai Si).inv ≫ e_A ▷ Si ≫ (λ_ Si).hom) ≫ e_out

/-- Two threadings one after the other: the strand that leaves the threading `tA` of the first
word enters the threading `tB` of the second word through `j`. -/
def joinThread {P WA WA' P' Q WB WB' Q' : C} (tA : P ⊗ WA ⟶ WA' ⊗ P') (j : P' ⟶ Q)
    (tB : Q ⊗ WB ⟶ WB' ⊗ Q') : P ⊗ (WA ⊗ WB) ⟶ (WA' ⊗ WB') ⊗ Q' :=
  (α_ P WA WB).inv ≫ tA ▷ WB ≫ (α_ WA' P' WB).hom ≫ WA' ◁ (j ▷ WB ≫ tB) ≫ (α_ WA' WB' Q').inv

/-- Contracting two dressed vertices along their first legs is dressing the contracted vertex:
the strands of the first vertex are threaded through its remaining legs, joined to the strands
of the second vertex, and these are threaded through its remaining legs. -/
theorem close_threadStep_contractLeg
    {Pi Ai Si P1 WA WA' P1e Q1 Pj Aj Sj P2 WB WB' P2e Q2 : C}
    (cl₁ : 𝟙_ C ⟶ Pi ⊗ Q1) (ev₁ : P1e ⊗ Q1 ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ Ai ⊗ WA)
    (κi : 𝟙_ C ⟶ Si ⊗ P1) (tA : P1 ⊗ WA ⟶ WA' ⊗ P1e)
    (cl₂ : 𝟙_ C ⟶ Pj ⊗ Q2) (ev₂ : P2e ⊗ Q2 ⟶ 𝟙_ C) (φ₂ : 𝟙_ C ⟶ Aj ⊗ WB)
    (κj : 𝟙_ C ⟶ Sj ⊗ P2) (tB : P2 ⊗ WB ⟶ WB' ⊗ P2e)
    (e_in : Sj ⊗ Pi ⟶ 𝟙_ C) (e_A : Aj ⊗ Ai ⟶ 𝟙_ C) (e_out : Pj ⊗ Si ⟶ 𝟙_ C) :
    close cl₂ ev₂ ((ρ_ Pj).inv ≫ Pj ◁ φ₂ ≫ threadStep κj tB) ≫
        contractLeg (nestPairing e_in e_A e_out)
          (close cl₁ ev₁ ((ρ_ Pi).inv ≫ Pi ◁ φ₁ ≫ threadStep κi tA)) ▷ WB' =
      close (cl₂ ≫ contractLeg e_out κi ▷ Q2) ev₂
        ((ρ_ P1).inv ≫ P1 ◁ (φ₂ ≫ contractLeg e_A φ₁ ▷ WB) ≫
          joinThread tA (contractLeg ev₁ (κj ≫ contractLeg e_in cl₁ ▷ P2)) tB) := by
  calc
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        ((((Pj ⊗ Aj) ⊗ Sj) ⊗ (𝟙_ C)) ◁ ((tB ▷ Q2 ⊗≫ WB' ◁ ev₂)) ≫ ((((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁ ⊗≫
        ((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ◁ φ₁) ▷ Q1 ⊗≫ (((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ⊗ Ai) ◁ κi) ▷ (WA ⊗ Q1) ⊗≫
        ((((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ⊗ Ai) ⊗ Si) ◁ tA) ▷ Q1 ⊗≫
        ((((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ⊗ Ai) ⊗ Si) ⊗ WA') ◁ ev₁ ⊗≫
        ((Pj ⊗ Aj) ◁ e_in) ▷ ((Ai ⊗ Si) ⊗ WA') ⊗≫ (Pj ◁ e_A) ▷ (Si ⊗ WA') ⊗≫
        e_out ▷ WA')) ▷ (WB' ⊗ (𝟙_ C))) ⊗≫ 𝟙 _ := by
      dsimp only [close, contractLeg, nestPairing, joinThread, threadStep, insertCorner]
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫ (((((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁ ⊗≫
        ((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ◁ φ₁) ▷ Q1 ⊗≫ (((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ⊗ Ai) ◁ κi) ▷ (WA ⊗ Q1) ⊗≫
        ((((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ⊗ Ai) ⊗ Si) ◁ tA) ▷ Q1 ⊗≫
        ((((((Pj ⊗ Aj) ⊗ Sj) ⊗ Pi) ⊗ Ai) ⊗ Si) ⊗ WA') ◁ ev₁ ⊗≫
        ((Pj ⊗ Aj) ◁ e_in) ▷ ((Ai ⊗ Si) ⊗ WA') ⊗≫ (Pj ◁ e_A) ▷ (Si ⊗ WA') ⊗≫
        e_out ▷ WA')) ▷ ((P2 ⊗ WB) ⊗ Q2) ≫ ((𝟙_ C) ⊗ WA') ◁ ((tB ▷ Q2 ⊗≫ WB' ◁ ev₂))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ⊗ (Sj ⊗ Pi)) ◁ ((φ₁ ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (Ai ◁ κi) ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ ((Ai ⊗ Si) ◁ tA) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (((Ai ⊗ Si) ⊗ WA') ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2))) ≫
        ((Pj ⊗ Aj) ◁ e_in) ▷ ((((Ai ⊗ Si) ⊗ WA') ⊗ (𝟙_ C)) ⊗ ((P2 ⊗ WB) ⊗ Q2))) ⊗≫
        (Pj ◁ e_A) ▷ ((((Si ⊗ WA') ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ e_out ▷ (((WA' ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ◁ e_in) ▷ ((𝟙_ C) ⊗ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2)) ≫
        ((Pj ⊗ Aj) ⊗ (𝟙_ C)) ◁ ((φ₁ ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (Ai ◁ κi) ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ ((Ai ⊗ Si) ◁ tA) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (((Ai ⊗ Si) ⊗ WA') ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2)))) ⊗≫
        (Pj ◁ e_A) ▷ ((((Si ⊗ WA') ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ e_out ▷ (((WA' ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ φ₁) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ (Aj ⊗ Ai)) ◁ ((κi ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (Si ◁ tA) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ ((Si ⊗ WA') ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2))) ≫
        (Pj ◁ e_A) ▷ (((Si ⊗ WA') ⊗ (𝟙_ C)) ⊗ ((P2 ⊗ WB) ⊗ Q2))) ⊗≫
        e_out ▷ (((WA' ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ φ₁) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ◁ e_A) ▷ ((𝟙_ C) ⊗ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2)) ≫
        (Pj ⊗ (𝟙_ C)) ◁ ((κi ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (Si ◁ tA) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ ((Si ⊗ WA') ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2)))) ⊗≫
        e_out ▷ (((WA' ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ φ₁) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (Pj ◁ e_A) ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (Pj ◁ κi) ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ ((Pj ⊗ Si) ◁ ((tA ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2))) ≫ e_out ▷ ((WA' ⊗ (𝟙_ C)) ⊗ ((P2 ⊗ WB) ⊗ Q2))) ⊗≫
        (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ Aj) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        (((Pj ⊗ Aj) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        ((Pj ⊗ Aj) ◁ φ₁) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (Pj ◁ e_A) ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (Pj ◁ κi) ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (e_out ▷ ((P1 ⊗ WA) ⊗ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2)) ≫ (𝟙_ C) ◁ ((tA ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2)))) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ ((Pj ⊗ (𝟙_ C)) ◁ (((Aj ◁ κj) ▷ (WB ⊗ Q2) ⊗≫
        ((Aj ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ (Aj ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (Aj ◁ φ₁) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ e_A ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2))) ≫ ((Pj ◁ κi ⊗≫
        e_out ▷ P1)) ▷ ((𝟙_ C) ⊗ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2))) ⊗≫ tA ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ (((Pj ◁ κi ⊗≫ e_out ▷ P1)) ▷ ((Aj ⊗ (𝟙_ C)) ⊗ (WB ⊗ Q2)) ≫
        ((𝟙_ C) ⊗ P1) ◁ (((Aj ◁ κj) ▷ (WB ⊗ Q2) ⊗≫ ((Aj ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        (Aj ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (Aj ◁ φ₁) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        e_A ▷ ((((WA ⊗ Q1) ⊗ P2) ⊗ WB) ⊗ Q2)))) ⊗≫ tA ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ (Pj ◁ κi) ▷ ((Aj ⊗ WB) ⊗ Q2) ⊗≫
        e_out ▷ (((P1 ⊗ Aj) ⊗ WB) ⊗ Q2) ⊗≫ (((P1 ⊗ Aj) ⊗ (𝟙_ C)) ◁ ((κj ▷ (WB ⊗ Q2) ⊗≫
        (Sj ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ e_in ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2))) ≫ (((P1 ⊗ Aj) ◁ φ₁ ⊗≫
        (P1 ◁ e_A) ▷ WA)) ▷ ((𝟙_ C) ⊗ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2))) ⊗≫ tA ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ (Pj ◁ κi) ▷ ((Aj ⊗ WB) ⊗ Q2) ⊗≫
        e_out ▷ (((P1 ⊗ Aj) ⊗ WB) ⊗ Q2) ⊗≫ ((((P1 ⊗ Aj) ◁ φ₁ ⊗≫
        (P1 ◁ e_A) ▷ WA)) ▷ ((𝟙_ C) ⊗ (WB ⊗ Q2)) ≫ ((P1 ⊗ (𝟙_ C)) ⊗ WA) ◁ ((κj ▷ (WB ⊗ Q2) ⊗≫
        (Sj ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ e_in ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2)))) ⊗≫
        tA ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫
        (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ (Pj ◁ κi) ▷ ((Aj ⊗ WB) ⊗ Q2) ⊗≫
        e_out ▷ (((P1 ⊗ Aj) ⊗ WB) ⊗ Q2) ⊗≫ ((P1 ⊗ Aj) ◁ φ₁) ▷ (WB ⊗ Q2) ⊗≫
        (P1 ◁ e_A) ▷ ((WA ⊗ WB) ⊗ Q2) ⊗≫ ((P1 ⊗ WA) ◁ ((κj ▷ (WB ⊗ Q2) ⊗≫
        (Sj ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ e_in ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2))) ≫
        tA ▷ ((𝟙_ C) ⊗ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2))) ⊗≫ (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (Pj ◁ φ₂) ▷ Q2 ⊗≫ (Pj ◁ κi) ▷ ((Aj ⊗ WB) ⊗ Q2) ⊗≫
        e_out ▷ (((P1 ⊗ Aj) ⊗ WB) ⊗ Q2) ⊗≫ ((P1 ⊗ Aj) ◁ φ₁) ▷ (WB ⊗ Q2) ⊗≫
        (P1 ◁ e_A) ▷ ((WA ⊗ WB) ⊗ Q2) ⊗≫ (tA ▷ ((𝟙_ C) ⊗ (WB ⊗ Q2)) ≫
        (WA' ⊗ P1e) ◁ ((κj ▷ (WB ⊗ Q2) ⊗≫ (Sj ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        e_in ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2)))) ⊗≫ (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ tB) ▷ Q2 ⊗≫
        (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ ((Pj ⊗ (𝟙_ C)) ◁ (φ₂ ▷ Q2) ≫ ((Pj ◁ κi ⊗≫ e_out ▷ P1)) ▷ ((Aj ⊗ WB) ⊗ Q2)) ⊗≫
        ((P1 ⊗ Aj) ◁ φ₁) ▷ (WB ⊗ Q2) ⊗≫ (P1 ◁ e_A) ▷ ((WA ⊗ WB) ⊗ Q2) ⊗≫ tA ▷ (WB ⊗ Q2) ⊗≫
        ((WA' ⊗ P1e) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫ (((WA' ⊗ P1e) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        ((WA' ⊗ P1e) ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₂ ⊗≫ (((Pj ◁ κi ⊗≫ e_out ▷ P1)) ▷ ((𝟙_ C) ⊗ Q2) ≫ ((𝟙_ C) ⊗ P1) ◁ (φ₂ ▷ Q2)) ⊗≫
        ((P1 ⊗ Aj) ◁ φ₁) ▷ (WB ⊗ Q2) ⊗≫ (P1 ◁ e_A) ▷ ((WA ⊗ WB) ⊗ Q2) ⊗≫ tA ▷ (WB ⊗ Q2) ⊗≫
        ((WA' ⊗ P1e) ◁ κj) ▷ (WB ⊗ Q2) ⊗≫ (((WA' ⊗ P1e) ⊗ Sj) ◁ cl₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        ((WA' ⊗ P1e) ◁ e_in) ▷ (((Q1 ⊗ P2) ⊗ WB) ⊗ Q2) ⊗≫ (WA' ◁ ev₁) ▷ ((P2 ⊗ WB) ⊗ Q2) ⊗≫
        (WA' ◁ tB) ▷ Q2 ⊗≫ (WA' ⊗ WB') ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [close, contractLeg, nestPairing, joinThread, threadStep, insertCorner]
      monoidal


end StringNet
