/-
Vertices surrounded by a strand, and the contraction of their legs.
-/
import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.StringNet.EdgeContract

/-!
# Legs between two strands

A strand coloured by `A` runs around the vertices of a graph and between their legs.  So every leg
`X` stands between the dual strand on its left and the strand on its right.

## Main definitions

* `StringNet.ringSplit`: the strand is led between two legs.
* `StringNet.ringWord`: the strand is led between the legs of a word.
* `StringNet.ringVertex`: a vertex with a strand around it.

## Main results

* `StringNet.ringSplit_join`, `StringNet.ringSplit_cap`: two legs between strands are joined.
* `StringNet.ringWord_append`: the strand around the product of two words.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The strand `A` around two legs `X` and `Y` is led between them. -/
def ringSplit (A X Y : C) :
    ((Aᘁ : C) ⊗ (X ⊗ Y)) ⊗ A ⟶ (((Aᘁ : C) ⊗ X) ⊗ A) ⊗ (((Aᘁ : C) ⊗ Y) ⊗ A) :=
  (α_ (Aᘁ : C) X Y).inv ▷ A ≫ (α_ ((Aᘁ : C) ⊗ X) Y A).hom ≫
    ((Aᘁ : C) ⊗ X) ◁ insertCorner (η_ A (Aᘁ : C)) (Y ⊗ A) ≫
      (α_ ((Aᘁ : C) ⊗ X) A ((Aᘁ : C) ⊗ (Y ⊗ A))).inv ≫
        (((Aᘁ : C) ⊗ X) ⊗ A) ◁ (α_ (Aᘁ : C) Y A).inv

/-- The strand between two legs and a morphism on the second one. -/
theorem ringSplit_comp_whiskerLeft (A X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ringSplit A X Y ≫ (((Aᘁ : C) ⊗ X) ⊗ A) ◁ ((Aᘁ : C) ◁ g) ▷ A =
      ((Aᘁ : C) ◁ X ◁ g) ▷ A ≫ ringSplit A X Y' := by
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ X) ◁ (η_ A (Aᘁ : C) ▷ (Y ⊗ A) ≫ (A ⊗ (Aᘁ : C)) ◁ (g ▷ A)) ⊗≫ 𝟙 _ := by
      dsimp only [ringSplit, insertCorner]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [ringSplit, insertCorner]
      monoidal

/-- The strand between two legs and a morphism on the first one. -/
theorem whiskerRight_comp_ringSplit (A : C) {X X' : C} (Y : C) (f : X ⟶ X') :
    ((Aᘁ : C) ◁ f ▷ Y) ▷ A ≫ ringSplit A X' Y =
      ringSplit A X Y ≫ (((Aᘁ : C) ◁ f) ▷ A) ▷ (((Aᘁ : C) ⊗ Y) ⊗ A) := by
  calc
    _ = 𝟙 _ ⊗≫ (((Aᘁ : C) ◁ f) ▷ (𝟙_ C ⊗ (Y ⊗ A)) ≫
        ((Aᘁ : C) ⊗ X') ◁ (η_ A (Aᘁ : C) ▷ (Y ⊗ A))) ⊗≫ 𝟙 _ := by
      dsimp only [ringSplit, insertCorner]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [ringSplit, insertCorner]
      monoidal

/-- The strand may be led between three legs in either order. -/
theorem ringSplit_assoc (A X Y Z : C) :
    ringSplit A X (Y ⊗ Z) ≫ (((Aᘁ : C) ⊗ X) ⊗ A) ◁ ringSplit A Y Z =
      ((Aᘁ : C) ◁ (α_ X Y Z).inv) ▷ A ≫ ringSplit A (X ⊗ Y) Z ≫
        ringSplit A X Y ▷ (((Aᘁ : C) ⊗ Z) ⊗ A) ≫ (α_ _ _ _).hom := by
  let g : Y ⊗ (Z ⊗ A) ⟶ Y ⊗ ((A ⊗ (Aᘁ : C)) ⊗ (Z ⊗ A)) :=
    𝟙 _ ⊗≫ Y ◁ η_ A (Aᘁ : C) ▷ (Z ⊗ A)
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ X) ◁ (η_ A (Aᘁ : C) ▷ (Y ⊗ (Z ⊗ A)) ≫ (A ⊗ (Aᘁ : C)) ◁ g) ⊗≫
        𝟙 _ := by
      dsimp only [ringSplit, insertCorner, g]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [ringSplit, insertCorner, g]
      monoidal

/-- A strand around nothing may be cut off. -/
theorem ringSplit_unit (A Y : C) :
    ringSplit A (𝟙_ C) Y ≫ ((ρ_ _).hom ▷ A ≫ ε_ A (Aᘁ : C)) ▷ (((Aᘁ : C) ⊗ Y) ⊗ A) ≫ (λ_ _).hom =
      ((Aᘁ : C) ◁ (λ_ Y).hom) ▷ A := by
  have h := ExactPairing.coevaluation_evaluation A (Aᘁ : C)
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷
        (Y ⊗ A) ⊗≫ 𝟙 _ := by
      dsimp only [ringSplit, insertCorner]
      monoidal
    _ = _ := by
      rw [h]
      monoidal

section Word

omit [RightRigidCategory C] in
private theorem append_aux {X Y Y' Z Z' R : C} (r : R ⟶ X ⊗ Y) (f : Y ⟶ Y') (g : Z ⟶ Z') :
    r ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ (f ⊗ₘ g) ≫ (α_ X Y' Z').inv = (r ≫ X ◁ f) ⊗ₘ g := by
  rw [tensorHom_def, tensorHom_def]
  simp

variable {D : Type t} (L : D → C)

/-- The strand `A` around a word is led between its legs. -/
def ringWord (A : C) : ∀ w : List D,
    ((Aᘁ : C) ⊗ listObj L w) ⊗ A ⟶ listObj (fun d => ((Aᘁ : C) ⊗ L d) ⊗ A) w
  | [] => (ρ_ _).hom ▷ A ≫ ε_ A (Aᘁ : C)
  | d :: w => ringSplit A (L d) (listObj L w) ≫ (((Aᘁ : C) ⊗ L d) ⊗ A) ◁ ringWord A w

/-- The strand around the product of two words. -/
theorem ringWord_append (A : C) (a : List D) : ∀ w : List D,
    ringWord L A (w ++ a) ≫ (appIso (fun d => ((Aᘁ : C) ⊗ L d) ⊗ A) w a).hom =
      ((Aᘁ : C) ◁ (appIso L w a).hom) ▷ A ≫ ringSplit A (listObj L w) (listObj L a) ≫
        (ringWord L A w ⊗ₘ ringWord L A a)
  | [] => by
    have h := ringSplit_unit A (listObj L a)
    rw [appIso_nil_hom, appIso_nil_hom, Iso.comp_inv_eq]
    change ringWord L A a = _
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [leftUnitor_naturality]
    change _ = _ ≫ _ ≫ ((ρ_ _).hom ▷ A ≫ ε_ A (Aᘁ : C)) ▷ _ ≫ _
    rw [reassoc_of% h, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  | d :: w => by
    have h := ringSplit_assoc A (L d) (listObj L w) (listObj L a)
    change (ringSplit A (L d) (listObj L (w ++ a)) ≫ _ ◁ ringWord L A (w ++ a)) ≫
      _ ◁ (appIso (fun d => ((Aᘁ : C) ⊗ L d) ⊗ A) w a).hom ≫ (α_ _ _ _).inv = _
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ringWord_append A a w,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% ringSplit_comp_whiskerLeft,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h, append_aux, appIso_cons_hom,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rfl

/-- Strands threaded through the legs of a vertex and closed around it. -/
theorem thread_close_eq_ringWord {ι : Type t} (L : ι → C) (A : C) (s : ι → ι) :
    ∀ (n : ℕ) (i : ι),
      thread (A := L) (P := fun _ => (Aᘁ : C)) (S := fun _ => A) s (fun _ => η_ A (Aᘁ : C)) n i ▷
        A ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom =
      ringWord L A (List.iterate s i n)
  | 0, i => by
    change ((ρ_ (Aᘁ : C)).hom ≫ (λ_ (Aᘁ : C)).inv) ▷ A ≫ (α_ (𝟙_ C) (Aᘁ : C) A).hom ≫
      𝟙_ C ◁ ε_ A (Aᘁ : C) ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (Aᘁ : C)).hom ▷ A ≫ ε_ A (Aᘁ : C)
    rw [← unitors_equal, leftUnitor_naturality]
    monoidal
  | n + 1, i => by
    let T := thread (A := L) (P := fun _ => (Aᘁ : C)) (S := fun _ => A) s
      (fun _ => η_ A (Aᘁ : C)) n (s i)
    change threadStep (η_ A (Aᘁ : C)) T ▷ A ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom =
      ringSplit A (L i) (listObj L (List.iterate s (s i) n)) ≫ _ ◁ ringWord L A _
    rw [← thread_close_eq_ringWord L A s n (s i)]
    change _ = _ ≫ _ ◁ (T ▷ A ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom)
    dsimp only [threadStep, ringSplit, insertCorner]
    monoidal

end Word

variable [PivotalCategoryB C]

/-- A vertex with a strand around it. -/
def ringVertex (A : C) {W : C} (φ : 𝟙_ C ⟶ W) : 𝟙_ C ⟶ ((Aᘁ : C) ⊗ W) ⊗ A :=
  pivotalCoevaluation A ≫ ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ φ) ▷ A

/-- A morphism on the legs of a vertex with a strand around it. -/
@[reassoc]
theorem ringVertex_comp_whiskerRight (A : C) {W W' : C} (φ : 𝟙_ C ⟶ W) (g : W ⟶ W') :
    ringVertex A φ ≫ ((Aᘁ : C) ◁ g) ▷ A = ringVertex A (φ ≫ g) := by
  simp [ringVertex]

/-- The strand around the legs of a vertex does not depend on how their word is written. -/
theorem ringVertex_comp_ringWord_castIso {D : Type t} (L : D → C) (A : C) {w w' : List D}
    (φ : 𝟙_ C ⟶ listObj L w) (h : w = w') :
    ringVertex A φ ≫ ringWord L A w ≫ (castIso (fun d => ((Aᘁ : C) ⊗ L d) ⊗ A) h).hom =
      ringVertex A (φ ≫ (castIso L h).hom) ≫ ringWord L A w' := by
  subst h
  simp

/-- A vertex with a strand around it is joined to a leg between two strands: the strands become one
strand around the leg and the new vertex. -/
theorem ringSplit_join (A : C) {X Y W : C} (e : X ⊗ Y ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ Y ⊗ W) :
    contractLeg (nestPairing (pivotalEvaluation A) e (ε_ A (Aᘁ : C)))
        (ringVertex A φ ≫ ringSplit A Y W) = ((Aᘁ : C) ◁ contractLeg e φ) ▷ A := by
  have h := ExactPairing.coevaluation_evaluation A (Aᘁ : C)
  have h' := contractLeg_pivotalEvaluation_pivotalCoevaluation A
  let ψ : A ⟶ Y ⊗ ((A ⊗ (Aᘁ : C)) ⊗ (W ⊗ A)) :=
    𝟙 _ ⊗≫ φ ▷ A ⊗≫ Y ◁ η_ A (Aᘁ : C) ▷ (W ⊗ A)
  calc
    _ = 𝟙 _ ⊗≫ (((Aᘁ : C) ⊗ X) ⊗ A) ◁ pivotalCoevaluation A ⊗≫
        ((((Aᘁ : C) ⊗ X) ⊗ (A ⊗ (Aᘁ : C))) ◁ ψ ≫
          (((Aᘁ : C) ⊗ X) ◁ pivotalEvaluation A) ▷ _) ⊗≫
        (Aᘁ : C) ◁ e ▷ ((A ⊗ (Aᘁ : C)) ⊗ (W ⊗ A)) ⊗≫
          ε_ A (Aᘁ : C) ▷ ((Aᘁ : C) ⊗ (W ⊗ A)) ⊗≫ 𝟙 _ := by
      dsimp only [ringSplit, insertCorner, nestPairing, ψ, contractLeg, ringVertex]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ X) ◁ contractLeg (pivotalEvaluation A) (pivotalCoevaluation A) ⊗≫
        ((Aᘁ : C) ⊗ X) ◁ φ ▷ A ⊗≫
        ((((Aᘁ : C) ⊗ X) ⊗ Y) ◁ (η_ A (Aᘁ : C) ▷ (W ⊗ A)) ≫
          (𝟙 _ ⊗≫ (Aᘁ : C) ◁ e ⊗≫ 𝟙 (Aᘁ : C)) ▷ _) ⊗≫
          ε_ A (Aᘁ : C) ▷ ((Aᘁ : C) ⊗ (W ⊗ A)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [ψ, contractLeg]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ X) ◁ φ ▷ A ⊗≫ (Aᘁ : C) ◁ e ▷ (W ⊗ A) ⊗≫
        ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷ (W ⊗ A) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange, h']
      monoidal
    _ = _ := by
      rw [h]
      dsimp only [contractLeg]
      monoidal

/-- Two neighbouring legs with strands around them are joined: between them a loop is left. -/
theorem ringSplit_cap (A : C) {X Y : C} (Z : C) (e : X ⊗ Y ⟶ 𝟙_ C) :
    ringSplit A X (Y ⊗ Z) ≫ (((Aᘁ : C) ⊗ X) ⊗ A) ◁ ringSplit A Y Z ≫ (α_ _ _ _).inv ≫
        nestPairing (pivotalEvaluation A) e (ε_ A (Aᘁ : C)) ▷ (((Aᘁ : C) ⊗ Z) ⊗ A) ≫ (λ_ _).hom =
      𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ X) ◁ (η_ A (Aᘁ : C) ≫ pivotalEvaluation A) ▷ (Y ⊗ Z ⊗ A) ⊗≫
        ((Aᘁ : C) ◁ ((α_ _ _ _).inv ≫ e ▷ Z ≫ (λ_ _).hom)) ▷ A := by
  have h := ExactPairing.coevaluation_evaluation A (Aᘁ : C)
  let f : ((Aᘁ : C) ⊗ X) ⊗ ((A ⊗ (Aᘁ : C)) ⊗ Y) ⟶ (Aᘁ : C) :=
    ((Aᘁ : C) ⊗ X) ◁ pivotalEvaluation A ▷ Y ⊗≫ (Aᘁ : C) ◁ e ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ X) ◁ η_ A (Aᘁ : C) ▷ ((Y ⊗ Z) ⊗ A) ⊗≫
        ((((Aᘁ : C) ⊗ X) ⊗ ((A ⊗ (Aᘁ : C)) ⊗ Y)) ◁ (η_ A (Aᘁ : C) ▷ (Z ⊗ A)) ≫
          f ▷ ((A ⊗ (Aᘁ : C)) ⊗ (Z ⊗ A))) ⊗≫ ε_ A (Aᘁ : C) ▷ ((Aᘁ : C) ⊗ (Z ⊗ A)) ⊗≫ 𝟙 _ := by
      dsimp only [ringSplit, insertCorner, nestPairing, f]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ X) ◁ (η_ A (Aᘁ : C) ≫ pivotalEvaluation A) ▷ (Y ⊗ Z ⊗ A) ⊗≫
        (Aᘁ : C) ◁ e ▷ (Z ⊗ A) ⊗≫
        ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷ (Z ⊗ A) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [f]
      monoidal
    _ = _ := by
      rw [h]
      monoidal

end StringNet
