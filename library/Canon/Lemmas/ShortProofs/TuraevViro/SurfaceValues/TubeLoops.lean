/-
Loops threaded through the word of two vertices glued along a circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleResolution

/-!
# Loops threaded through two vertices glued along a circle

The 2-cell made from two discs has the word `A ⊗ (K ⊗ (B ⊗ K'))`.  Loops threaded through this
word, followed by morphisms on the two strands of the new edge, are the loops around the two
vertices that were glued, when the morphisms on the new edge are the evaluations of the loops
next to it and the strand is the nested cup of the three strands.

## Main definitions

* `tubeTail`, `mergedClose`: the loops threaded through the word of the new 2-cell.
* `tubeCrossing`: the crossing of three strands.

## Main results

* `mergedClose_crossCup`: the morphisms on the new edge, bent, move to the cup of the strand.
* `mergedClose_crossCup_nestCup`: the loops around the two vertices that were glued.
-/

universe w v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P Q S P₂ : C} [ExactPairing Q P]
  [ExactPairing S P₂]

/-- The loops threaded from the first end of the new edge: across it, through the legs `B` by
`tB` and across the new edge again, with `θ` and `θ'` on the new edge. -/
def tubeTail {B B' K K' J J' : C} (tB : P₂ ⊗ B ⟶ B' ⊗ P₂) (θ : (P ⊗ K) ⊗ S ⟶ J)
    (θ' : (P₂ ⊗ K') ⊗ Q ⟶ J') : P ⊗ (K ⊗ (B ⊗ K')) ⟶ (J ⊗ (B' ⊗ J')) ⊗ P :=
  P ◁ K ◁ B ◁ (ρ_ K').inv ≫
    threadStep (η_ S P₂)
      (joinThread tB (𝟙 P₂) (threadStep (η_ Q P) ((ρ_ P).hom ≫ (λ_ P).inv))) ≫
    (θ ⊗ₘ B' ◁ ((ρ_ ((P₂ ⊗ K') ⊗ Q)).hom ≫ θ')) ▷ P

/-- The vertex `F` of the new 2-cell with the loops threaded through its whole word and closed
around it. -/
def mergedClose {A A' B B' K K' J J' : C} (cl₁ : 𝟙_ C ⟶ P ⊗ Q) (tA : P ⊗ A ⟶ A' ⊗ P)
    (tB : P₂ ⊗ B ⟶ B' ⊗ P₂) (θ : (P ⊗ K) ⊗ S ⟶ J) (θ' : (P₂ ⊗ K') ⊗ Q ⟶ J')
    (F : 𝟙_ C ⟶ A ⊗ (K ⊗ (B ⊗ K'))) : 𝟙_ C ⟶ A' ⊗ (J ⊗ (B' ⊗ J')) :=
  close cl₁ (ε_ Q P) ((ρ_ P).inv ≫ P ◁ F ≫ joinThread tA (𝟙 P) (tubeTail tB θ θ'))

/-- Morphisms on the strand of the new edge before the loops are morphisms after them. -/
theorem tubeTail_comp {B B' K K' L L' J J' : C} (tB : P₂ ⊗ B ⟶ B' ⊗ P₂) (g : K ⟶ L)
    (g' : K' ⟶ L') (θ : (P ⊗ L) ⊗ S ⟶ J) (θ' : (P₂ ⊗ L') ⊗ Q ⟶ J') :
    P ◁ (g ⊗ₘ B ◁ g') ≫ tubeTail tB θ θ' =
      tubeTail tB ((P ◁ g) ▷ S ≫ θ) ((P₂ ◁ g') ▷ Q ≫ θ') := by
  have h₁ : P₂ ◁ B ◁ g' ▷ (𝟙_ C) ≫
      joinThread tB (𝟙 P₂) (threadStep (η_ Q P) ((ρ_ P).hom ≫ (λ_ P).inv)) =
      joinThread tB (𝟙 P₂) (threadStep (η_ Q P) ((ρ_ P).hom ≫ (λ_ P).inv)) ≫
        (B' ◁ ((P₂ ◁ g') ▷ Q ▷ (𝟙_ C))) ▷ P := by
    calc
      _ = 𝟙 _ ⊗≫ ((P₂ ⊗ B) ◁ g' ≫ tB ▷ L') ⊗≫ B' ◁ (P₂ ⊗ L') ◁ η_ Q P ⊗≫ 𝟙 _ := by
        dsimp only [joinThread, threadStep, insertCorner]
        monoidal
      _ = 𝟙 _ ⊗≫ tB ▷ K' ⊗≫ B' ◁ ((P₂ ◁ g') ▷ (𝟙_ C) ≫ (P₂ ⊗ L') ◁ η_ Q P) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [← whisker_exchange]
        dsimp only [joinThread, threadStep, insertCorner]
        monoidal
  have h₂ := threadStep_natural_leg (P := P) (η_ S P₂) g (B ◁ g' ▷ (𝟙_ C))
    (B' ◁ ((P₂ ◁ g') ▷ Q ▷ (𝟙_ C)))
    (joinThread tB (𝟙 P₂) (threadStep (η_ Q P) ((ρ_ P).hom ≫ (λ_ P).inv)))
    (joinThread tB (𝟙 P₂) (threadStep (η_ Q P) ((ρ_ P).hom ≫ (λ_ P).inv))) h₁
  have h₀ : P ◁ (g ⊗ₘ B ◁ g') ≫ P ◁ L ◁ B ◁ (ρ_ L').inv =
      P ◁ K ◁ B ◁ (ρ_ K').inv ≫ P ◁ (g ⊗ₘ B ◁ g' ▷ (𝟙_ C)) := by
    rw [tensorHom_def', tensorHom_def']
    monoidal
  have h₃ : ((P ◁ g) ▷ S ⊗ₘ B' ◁ ((P₂ ◁ g') ▷ Q ▷ (𝟙_ C))) ≫
      (θ ⊗ₘ B' ◁ ((ρ_ ((P₂ ⊗ L') ⊗ Q)).hom ≫ θ')) =
      ((P ◁ g) ▷ S ≫ θ) ⊗ₘ B' ◁ ((ρ_ ((P₂ ⊗ K') ⊗ Q)).hom ≫ (P₂ ◁ g') ▷ Q ≫ θ') := by
    rw [tensorHom_comp_tensorHom, ← MonoidalCategory.whiskerLeft_comp,
      rightUnitor_naturality_assoc]
  dsimp only [tubeTail]
  rw [reassoc_of% h₀, reassoc_of% h₂, ← comp_whiskerRight, h₃]

/-- With the evaluations on the new edge the loops are the loop through the second word. -/
theorem tubeTail_unbendVertex {B B' J J' : C} (tB : P₂ ⊗ B ⟶ B' ⊗ P₂) :
    tubeTail tB (unbendVertex (P := P) (Q := Q) (S := S) (P₂ := P₂) J)
        (unbendVertex (P := P₂) (Q := S) (S := Q) (P₂ := P) J') =
      𝟙 _ ⊗≫ ε_ Q P ▷ ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ (J' ⊗ P))) ⊗≫ J ◁ tB ▷ (S ⊗ (J' ⊗ P)) ⊗≫
        (J ⊗ B') ◁ ε_ S P₂ ▷ (J' ⊗ P) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (P ⊗ (Q ⊗ (J ⊗ P₂))) ◁ η_ S P₂ ▷ (B ⊗ (S ⊗ (J' ⊗ P))) ⊗≫
          ((((P ⊗ (Q ⊗ (J ⊗ P₂))) ⊗ S)) ◁ (tB ▷ (S ⊗ (J' ⊗ P)) ⊗≫
              B' ◁ (P₂ ⊗ (S ⊗ (J' ⊗ P))) ◁ η_ Q P ⊗≫
              B' ◁ (ε_ S P₂ ▷ (J' ⊗ (P ⊗ Q))) ▷ P ⊗≫ (B' ⊗ J') ◁ ε_ Q P ▷ P ⊗≫
              𝟙 ((B' ⊗ J') ⊗ P)) ≫
            unbendVertex J ▷ ((B' ⊗ J') ⊗ P)) ⊗≫ 𝟙 _ := by
      dsimp only [tubeTail, joinThread, threadStep, insertCorner, unbendVertex]
      rw [tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ ((P ⊗ (Q ⊗ (J ⊗ P₂))) ◁ η_ S P₂ ≫
            (α_ (P ⊗ (Q ⊗ (J ⊗ P₂))) S P₂).inv ≫ unbendVertex J ▷ P₂) ▷
              (B ⊗ (S ⊗ (J' ⊗ P))) ⊗≫
          J ◁ tB ▷ (S ⊗ (J' ⊗ P)) ⊗≫
          (J ⊗ B') ◁ ((P₂ ⊗ S) ◁ (J' ◁ (P ◁ η_ Q P)) ≫
            ε_ S P₂ ▷ (J' ⊗ (P ⊗ (Q ⊗ P)))) ⊗≫
          (J ⊗ (B' ⊗ J')) ◁ ε_ Q P ▷ P ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ ((P ⊗ Q) ◁ (J ◁ (P₂ ◁ η_ S P₂)) ≫
            ε_ Q P ▷ (J ⊗ (P₂ ⊗ (S ⊗ P₂)))) ▷ (B ⊗ (S ⊗ (J' ⊗ P))) ⊗≫
          (J ◁ ε_ S P₂ ▷ P₂) ▷ (B ⊗ (S ⊗ (J' ⊗ P))) ⊗≫
          J ◁ tB ▷ (S ⊗ (J' ⊗ P)) ⊗≫
          (J ⊗ B') ◁ ε_ S P₂ ▷ (J' ⊗ P) ⊗≫
          (J ⊗ (B' ⊗ J')) ◁ (P ◁ η_ Q P ⊗≫ ε_ Q P ▷ P) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [unbendVertex]
      monoidal
    _ = 𝟙 _ ⊗≫ ε_ Q P ▷ ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ (J' ⊗ P))) ⊗≫
          (J ◁ (P₂ ◁ η_ S P₂ ⊗≫ ε_ S P₂ ▷ P₂)) ▷ (B ⊗ (S ⊗ (J' ⊗ P))) ⊗≫
          J ◁ tB ▷ (S ⊗ (J' ⊗ P)) ⊗≫
          (J ⊗ B') ◁ ε_ S P₂ ▷ (J' ⊗ P) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ExactPairing.coevaluation_evaluation'']
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- Morphisms on the new edge, bent, move to the cup of the strand of the new edge. -/
theorem mergedClose_crossCup {Z A A' B B' K K' J J' : C} (cl₁ : 𝟙_ C ⟶ P ⊗ Q)
    (tA : P ⊗ A ⟶ A' ⊗ P) (tB : P₂ ⊗ B ⟶ B' ⊗ P₂) (θ : (P ⊗ K) ⊗ S ⟶ J)
    (θ' : (P₂ ⊗ K') ⊗ Q ⟶ J') (cK : K ⊗ Z ⟶ Z ⊗ K)
    (cX : (Q ⊗ (J ⊗ P₂)) ⊗ Z ⟶ Z ⊗ (Q ⊗ (J ⊗ P₂)))
    (hX : bendVertex (Q := Q) (P₂ := P₂) θ ▷ Z ≫ cX = cK ≫ Z ◁ bendVertex θ) (R : Z ⟶ A)
    (cup : 𝟙_ C ⟶ K ⊗ K') (v : 𝟙_ C ⟶ Z ⊗ B) :
    mergedClose cl₁ tA tB θ θ' (crossCup cK R cup v) =
      mergedClose cl₁ tA tB (unbendVertex (P := P) (Q := Q) (S := S) (P₂ := P₂) J)
        (unbendVertex (P := P₂) (Q := S) (S := Q) (P₂ := P) J')
        (crossCup cX R (cup ≫ (bendVertex θ ⊗ₘ
          bendVertex (P := P₂) (Q := S) (S := Q) (P₂ := P) θ')) v) := by
  have key : ∀ (g : K ⊗ (B ⊗ K') ⟶
        (Q ⊗ (J ⊗ P₂)) ⊗ (B ⊗ (S ⊗ (J' ⊗ P)))) (t : P ⊗ ((Q ⊗ (J ⊗ P₂)) ⊗ (B ⊗ (S ⊗ (J' ⊗ P)))) ⟶
          (J ⊗ (B' ⊗ J')) ⊗ P),
      P ◁ (A ◁ g) ≫ joinThread tA (𝟙 P) t = joinThread tA (𝟙 P) (P ◁ g ≫ t) := by
    intro g t
    calc
      _ = 𝟙 _ ⊗≫ ((P ⊗ A) ◁ g ≫ tA ▷ ((Q ⊗ (J ⊗ P₂)) ⊗ (B ⊗ (S ⊗ (J' ⊗ P))))) ⊗≫
            A' ◁ t ⊗≫ 𝟙 _ := by
        dsimp only [joinThread]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        dsimp only [joinThread]
        monoidal
  rw [← crossCup_comp cK cX _ _ hX]
  dsimp only [mergedClose]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, key, tubeTail_comp,
    whiskerLeft_bendVertex_whiskerRight_comp_unbendVertex,
    whiskerLeft_bendVertex_whiskerRight_comp_unbendVertex]

/-- The crossing of the three strands `Q`, `J`, `P₂` with a leg `Z`, one after the other. -/
def tubeCrossing {Z J : C} (cQ : Q ⊗ Z ⟶ Z ⊗ Q) (cJ : J ⊗ Z ⟶ Z ⊗ J)
    (cP₂ : P₂ ⊗ Z ⟶ Z ⊗ P₂) : (Q ⊗ (J ⊗ P₂)) ⊗ Z ⟶ Z ⊗ (Q ⊗ (J ⊗ P₂)) :=
  (α_ Q (J ⊗ P₂) Z).hom ≫
    Q ◁ ((α_ J P₂ Z).hom ≫ J ◁ cP₂ ≫ (α_ J Z P₂).inv ≫ cJ ▷ P₂ ≫ (α_ Z J P₂).hom) ≫
    (α_ Q Z (J ⊗ P₂)).inv ≫ cQ ▷ (J ⊗ P₂) ≫ (α_ Z Q (J ⊗ P₂)).hom

/-- **The loops around two glued vertices.** With the nested cup on the new edge the loops
threaded through the word of the new 2-cell are the loops around the two vertices that were
glued. -/
theorem mergedClose_crossCup_nestCup {Z A A' B B' J J' : C} (cl₁ : 𝟙_ C ⟶ P ⊗ Q)
    (cl₂ : 𝟙_ C ⟶ P₂ ⊗ S) (tA : P ⊗ A ⟶ A' ⊗ P) (tB : P₂ ⊗ B ⟶ B' ⊗ P₂)
    (cQ : Q ⊗ Z ⟶ Z ⊗ Q) (cJ : J ⊗ Z ⟶ Z ⊗ J) (cP₂ : P₂ ⊗ Z ⟶ Z ⊗ P₂) (cP : Z ⊗ P ⟶ P ⊗ Z)
    (hP : cl₁ ▷ Z ≫ (α_ P Q Z).hom ≫ P ◁ cQ =
      (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ cl₁ ≫ (α_ Z P Q).inv ≫ cP ▷ Q ≫ (α_ P Z Q).hom)
    (R : Z ⟶ A) (cupJ : 𝟙_ C ⟶ J ⊗ J') (v : 𝟙_ C ⟶ Z ⊗ B) :
    mergedClose cl₁ tA tB (unbendVertex (P := P) (Q := Q) (S := S) (P₂ := P₂) J)
        (unbendVertex (P := P₂) (Q := S) (S := Q) (P₂ := P) J')
        (crossCup (tubeCrossing cQ cJ cP₂) R (nestCup cupJ cl₂) v) =
      crossCup cJ (crossClose cP cl₁ (ε_ Q P) tA R) cupJ
        (close cl₂ (ε_ S P₂) ((ρ_ P₂).inv ≫ P₂ ◁ v ≫ (α_ P₂ Z B).inv ≫ cP₂ ▷ B ≫
          (α_ Z P₂ B).hom ≫ Z ◁ tB ≫ (α_ Z B' P₂).inv)) := by
  -- the strands inside the cup of `Q` and `P`, up to the crossing of `Q`
  let inner : 𝟙_ C ⟶ Z ⊗ ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J')) :=
    cupJ ⊗≫ J ◁ cl₂ ▷ J' ⊗≫ (J ⊗ P₂) ◁ v ▷ (S ⊗ J') ⊗≫
      J ◁ cP₂ ▷ (B ⊗ (S ⊗ J')) ⊗≫ cJ ▷ ((P₂ ⊗ B) ⊗ (S ⊗ J')) ⊗≫ 𝟙 _
  -- the loop through the second word
  let second : (J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J') ⟶ J ⊗ (B' ⊗ J') :=
    𝟙 _ ⊗≫ J ◁ tB ▷ (S ⊗ J') ⊗≫ (J ⊗ B') ◁ ε_ S P₂ ▷ J' ⊗≫ 𝟙 _
  have hin : inner ≫ Z ◁ second =
      cupJ ⊗≫ J ◁ close cl₂ (ε_ S P₂) ((ρ_ P₂).inv ≫ P₂ ◁ v ≫ (α_ P₂ Z B).inv ≫ cP₂ ▷ B ≫
          (α_ Z P₂ B).hom ≫ Z ◁ tB ≫ (α_ Z B' P₂).inv) ▷ J' ⊗≫
        cJ ▷ (B' ⊗ J') ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ cupJ ⊗≫ J ◁ cl₂ ▷ J' ⊗≫ (J ⊗ P₂) ◁ v ▷ (S ⊗ J') ⊗≫
          J ◁ cP₂ ▷ (B ⊗ (S ⊗ J')) ⊗≫
            (cJ ▷ ((P₂ ⊗ B) ⊗ (S ⊗ J')) ≫
              (Z ⊗ J) ◁ (tB ▷ (S ⊗ J') ⊗≫ B' ◁ ε_ S P₂ ▷ J' ⊗≫ 𝟙 (B' ⊗ J'))) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [← whisker_exchange]
        dsimp only [close]
        monoidal
  dsimp only [mergedClose]
  rw [tubeTail_unbendVertex]
  calc
    _ = 𝟙 _ ⊗≫ cl₁ ⊗≫ P ◁ η_ Q P ▷ Q ⊗≫ (P ⊗ Q) ◁ inner ▷ (P ⊗ Q) ⊗≫
          ((P ◁ cQ ⊗≫ (P ◁ R) ▷ Q ⊗≫ tA ▷ Q ⊗≫ A' ◁ ε_ Q P ⊗≫ 𝟙 A') ▷
              ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J')) ⊗≫ A' ◁ second) ▷ (P ⊗ Q) ⊗≫
          (A' ⊗ (J ⊗ (B' ⊗ J'))) ◁ ε_ Q P ⊗≫ 𝟙 _ := by
      dsimp only [close, crossCup, nestCup, tubeCrossing, joinThread, insertCorner]
      monoidal
    _ = 𝟙 _ ⊗≫ cl₁ ⊗≫ P ◁ η_ Q P ▷ Q ⊗≫
          (((P ⊗ Q) ◁ inner ⊗≫
            (P ◁ cQ ⊗≫ (P ◁ R) ▷ Q ⊗≫ tA ▷ Q ⊗≫ A' ◁ ε_ Q P ⊗≫ 𝟙 A') ▷
              ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J')) ⊗≫ A' ◁ second) ▷ (P ⊗ Q) ≫
            (A' ⊗ (J ⊗ (B' ⊗ J'))) ◁ ε_ Q P) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ cl₁ ⊗≫ P ◁ (η_ Q P ▷ Q ⊗≫ Q ◁ ε_ Q P) ⊗≫
          ((P ⊗ Q) ◁ inner ⊗≫
            (P ◁ cQ ⊗≫ (P ◁ R) ▷ Q ⊗≫ tA ▷ Q ⊗≫ A' ◁ ε_ Q P ⊗≫ 𝟙 A') ▷
              ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J')) ⊗≫ A' ◁ second) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (cl₁ ▷ (𝟙_ C) ≫ (P ⊗ Q) ◁ inner) ⊗≫
          (((P ◁ cQ ⊗≫ (P ◁ R) ▷ Q ⊗≫ tA ▷ Q ⊗≫ A' ◁ ε_ Q P ⊗≫ 𝟙 A') ▷
              ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J'))) ≫ A' ◁ second) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal
    _ = 𝟙 _ ⊗≫ inner ⊗≫ ((cl₁ ▷ Z ≫ (α_ P Q Z).hom ≫ P ◁ cQ) ▷
            ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J')) ⊗≫
          ((P ◁ R) ▷ Q ⊗≫ tA ▷ Q ⊗≫ A' ◁ ε_ Q P ⊗≫ 𝟙 A') ▷ ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J'))) ⊗≫
          A' ◁ second ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ inner ⊗≫
          ((Z ◁ cl₁ ⊗≫ cP ▷ Q ⊗≫ (P ◁ R) ▷ Q ⊗≫ tA ▷ Q ⊗≫ A' ◁ ε_ Q P ⊗≫ 𝟙 A') ▷
              ((J ⊗ (P₂ ⊗ B)) ⊗ (S ⊗ J')) ≫ A' ◁ second) ⊗≫ 𝟙 _ := by
      rw [hP]
      monoidal
    _ = 𝟙 _ ⊗≫ (inner ≫ Z ◁ second) ⊗≫
          (Z ◁ cl₁ ⊗≫ cP ▷ Q ⊗≫ (P ◁ R) ▷ Q ⊗≫ tA ▷ Q ⊗≫ A' ◁ ε_ Q P ⊗≫ 𝟙 A') ▷
              (J ⊗ (B' ⊗ J')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [hin]
      dsimp only [crossCup, crossClose]
      monoidal

end ShortProofs.TuraevViroExtended
