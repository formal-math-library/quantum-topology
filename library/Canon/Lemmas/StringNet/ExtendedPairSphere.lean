import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedSpace
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.LoopSphere
import Canon.Lemmas.TensorCat.EndScalar
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# The sphere with two marked points coloured by any objects of the centre

On the sphere with one vertex whose two faces are embedded discs coloured by the objects `y 0`
and `y 1` of the Drinfeld centre, every cup `u : 𝟙 ⟶ y 1 ⊗ y 0` that is a morphism of the
centre gives a value to every coloured graph: the cup, the two vertices and the evaluation of
the strand. A loop around the vertex crosses the two strands from the marked points by their
half-braidings, so it slides off the cup, and it closes to the partial trace by sphericity.

## Main results

* `StringNet.SlidesOff`: a cup that commutes with the half-braidings of its two legs.
* `StringNet.exists_extendedClosed_cupValue`: the value of graphs for such a cup factors
  through the relations that fill the vertex in.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

section Calculus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A cup between the underlying objects of two objects of the centre under which every strand
slides: it is crossed by the half-braidings of both legs in turn. -/
def SlidesOff (y₀ y₁ : Center C) (u : 𝟙_ C ⟶ y₁.1 ⊗ y₀.1) : Prop :=
  ∀ P : C, u ▷ P ≫ (α_ y₁.1 y₀.1 P).hom ≫ y₁.1 ◁ (y₀.2.β P).hom ≫ (α_ y₁.1 P y₀.1).inv ≫
      (y₁.2.β P).hom ▷ y₀.1 ≫ (α_ P y₁.1 y₀.1).hom =
    (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ u

variable [RightRigidCategory C]

/-- The value of two vertices with a cup: the cup, the two vertices and the evaluation of the
strand between them. -/
def cupValue {H₀ H₁ Z : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀) (g₀ : H₀ ⟶ Z) (g₁ : H₁ ⟶ (Zᘁ : C)) :
    𝟙_ C ⟶ 𝟙_ C :=
  u ≫ (g₁ ⊗ₘ g₀) ≫ ε_ Z (Zᘁ : C)

/-- A morphism on the strand may be absorbed at either end. -/
theorem cupValue_slide {H₀ H₁ Z Z' : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀) (g₀ : H₀ ⟶ Z)
    (g₁ : H₁ ⟶ (Z'ᘁ : C)) (g : Z ⟶ Z') :
    cupValue u g₀ (g₁ ≫ gᘁ) = cupValue u (g₀ ≫ g) g₁ := by
  unfold cupValue
  congr 1
  calc ((g₁ ≫ gᘁ) ⊗ₘ g₀) ≫ ε_ Z (Zᘁ : C)
      = (g₁ ⊗ₘ g₀) ≫ gᘁ ▷ Z ≫ ε_ Z (Zᘁ : C) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (g₁ ⊗ₘ g₀) ≫ (Z'ᘁ : C) ◁ g ≫ ε_ Z' (Z'ᘁ : C) := by
        rw [rightAdjointMate_comp_evaluation]
    _ = (g₁ ⊗ₘ (g₀ ≫ g)) ≫ ε_ Z' (Z'ᘁ : C) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The value does not change when the colour of the strand is replaced by an equal one. -/
theorem cupValue_eqToHom {H₀ H₁ Z Z' : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀) (g₀ : H₀ ⟶ Z)
    (g₁ : H₁ ⟶ (Zᘁ : C)) (h : Z = Z') :
    cupValue u (g₀ ≫ eqToHom h) (g₁ ≫ eqToHom (h ▸ rfl : (Zᘁ : C) = (Z'ᘁ : C))) =
      cupValue u g₀ g₁ := by
  subst h
  simp

variable [PivotalCategoryB C]

/-- The half of a loop coloured `A` in a disc: it is created around the vertex `g` and crosses
the strand `H` from the marked point by `c`. -/
def crossWrap {A H Z : C} (c : H ⊗ (Aᘁ : C) ⟶ (Aᘁ : C) ⊗ H) (g : H ⟶ Z) :
    H ⟶ ((Aᘁ : C) ⊗ Z) ⊗ A :=
  (ρ_ H).inv ≫ H ◁ pivotalCoevaluation A ≫ (α_ H (Aᘁ : C) A).inv ≫ (c ≫ (Aᘁ : C) ◁ g) ▷ A

/-- A vertex with one leg, with a loop around it that crosses the incoming strand. -/
theorem crossClose_threadStep_eq_crossWrap {A H Z : C} (c : H ⊗ (Aᘁ : C) ⟶ (Aᘁ : C) ⊗ H)
    (ψ : H ⟶ Z ⊗ 𝟙_ C) :
    crossClose c (pivotalCoevaluation A) (ε_ A (Aᘁ : C))
        (threadStep (η_ A (Aᘁ : C)) ((ρ_ (Aᘁ : C)).hom ≫ (λ_ (Aᘁ : C)).inv)) ψ =
      crossWrap c (ψ ≫ (ρ_ Z).hom) ≫ (ρ_ (((Aᘁ : C) ⊗ Z) ⊗ A)).inv := by
  dsimp only [crossClose, crossWrap, threadStep, insertCorner]
  calc
    _ = 𝟙 _ ⊗≫ H ◁ pivotalCoevaluation A ⊗≫ c ▷ A ⊗≫ (Aᘁ : C) ◁ ψ ▷ A ⊗≫
          ((Aᘁ : C) ⊗ Z) ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The two halves of a loop meet where it crosses the edge: the value of the two vertices
with the halves of the loop, one after the other. -/
theorem cupValue_crossWrap {A H₀ H₁ Z : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀)
    (c₀ : H₀ ⊗ (Aᘁ : C) ⟶ (Aᘁ : C) ⊗ H₀) (c₁ : H₁ ⊗ (Aᘁ : C) ⟶ (Aᘁ : C) ⊗ H₁)
    (g₀ : H₀ ⟶ Z) (g₁ : H₁ ⟶ (Zᘁ : C)) (φ₀ : (Aᘁ : C) ⊗ Z ⟶ (Aᘁ : C) ⊗ Z)
    (φ₁ : (Aᘁ : C) ⊗ (Zᘁ : C) ⟶ (Aᘁ : C) ⊗ (Zᘁ : C)) :
    cupValue u (crossWrap c₀ g₀ ≫ φ₀ ▷ A) (crossWrap c₁ g₁ ≫ φ₁ ▷ A ≫ negConv A Z A) =
      𝟙 _ ⊗≫ u ⊗≫ H₁ ◁ (H₀ ◁ pivotalCoevaluation A) ⊗≫
        H₁ ◁ ((c₀ ≫ (Aᘁ : C) ◁ g₀ ≫ φ₀) ▷ A) ⊗≫
        ((c₁ ≫ (Aᘁ : C) ◁ g₁ ≫ φ₁) ▷ (Z ⊗ A)) ⊗≫ (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫
        ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
  have hzz : pivotalCoevaluation A ▷ (Aᘁ : C) ≫ (α_ (Aᘁ : C) A (Aᘁ : C)).hom ≫
      (Aᘁ : C) ◁ pivotalEvaluation A = (λ_ (Aᘁ : C)).hom ≫ (ρ_ (Aᘁ : C)).inv :=
    @ExactPairing.evaluation_coevaluation' C _ _ _ _ (PivotalCategoryB.leftDualPairing A)
  have hneg : cupValue u (crossWrap c₀ g₀ ≫ φ₀ ▷ A)
      (crossWrap c₁ g₁ ≫ φ₁ ▷ A ≫ negConv A Z A) =
      u ≫ ((crossWrap c₁ g₁ ≫ φ₁ ▷ A) ⊗ₘ (crossWrap c₀ g₀ ≫ φ₀ ▷ A)) ≫ negPairing A Z A := by
    rw [← negConv_whiskerRight_comp_evaluation, cupValue, ← tensorHom_id (negConv A Z A),
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]
  rw [hneg, negPairing_eq, MonoidalCategory.tensorHom_def]
  dsimp only [crossWrap]
  calc
    _ = 𝟙 _ ⊗≫ u ⊗≫ H₁ ◁ (pivotalCoevaluation A ▷ H₀) ⊗≫
          ((c₁ ≫ (Aᘁ : C) ◁ g₁ ≫ φ₁) ▷ (A ⊗ H₀) ≫ ((Aᘁ : C) ⊗ (Zᘁ : C)) ◁
            (𝟙 (A ⊗ H₀) ⊗≫ A ◁ (H₀ ◁ pivotalCoevaluation A ⊗≫ (c₀ ≫ (Aᘁ : C) ◁ g₀ ≫ φ₀) ▷ A) ⊗≫
              pivotalEvaluation A ▷ (Z ⊗ A) ⊗≫ 𝟙 (Z ⊗ A))) ⊗≫
          (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ u ⊗≫ H₁ ◁ (pivotalCoevaluation A ▷ H₀) ⊗≫
          ((H₁ ⊗ (Aᘁ : C)) ◁
            (𝟙 (A ⊗ H₀) ⊗≫ A ◁ (H₀ ◁ pivotalCoevaluation A ⊗≫ (c₀ ≫ (Aᘁ : C) ◁ g₀ ≫ φ₀) ▷ A) ⊗≫
              pivotalEvaluation A ▷ (Z ⊗ A) ⊗≫ 𝟙 (Z ⊗ A)) ≫
            (c₁ ≫ (Aᘁ : C) ◁ g₁ ≫ φ₁) ▷ (Z ⊗ A)) ⊗≫
          (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ u ⊗≫ H₁ ◁ (𝟙 H₀ ⊗≫ (pivotalCoevaluation A ▷ H₀ ≫ ((Aᘁ : C) ⊗ A) ◁
              (𝟙 H₀ ⊗≫ H₀ ◁ pivotalCoevaluation A ⊗≫ (c₀ ≫ (Aᘁ : C) ◁ g₀ ≫ φ₀) ▷ A ⊗≫
                𝟙 ((Aᘁ : C) ⊗ (Z ⊗ A)))) ⊗≫
            (Aᘁ : C) ◁ pivotalEvaluation A ▷ (Z ⊗ A) ⊗≫ 𝟙 ((Aᘁ : C) ⊗ (Z ⊗ A))) ⊗≫
          (c₁ ≫ (Aᘁ : C) ◁ g₁ ≫ φ₁) ▷ (Z ⊗ A) ⊗≫
          (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ u ⊗≫ H₁ ◁ (H₀ ◁ pivotalCoevaluation A ⊗≫
            (c₀ ≫ (Aᘁ : C) ◁ g₀ ≫ φ₀) ▷ A ⊗≫
            (pivotalCoevaluation A ▷ (Aᘁ : C) ≫ (α_ (Aᘁ : C) A (Aᘁ : C)).hom ≫
              (Aᘁ : C) ◁ pivotalEvaluation A) ▷ (Z ⊗ A) ⊗≫ 𝟙 ((Aᘁ : C) ⊗ (Z ⊗ A))) ⊗≫
          (c₁ ≫ (Aᘁ : C) ◁ g₁ ≫ φ₁) ▷ (Z ⊗ A) ⊗≫
          (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [hzz]
      monoidal

/-- A closed loop coloured `A` on the right of a coupon on a closed graph is, in a spherical
category, the partial trace of the coupon on that graph. -/
theorem pivotalCoevaluation_loop_eq_traceLeft [IsSpherical C] {A L K : C} (v : 𝟙_ C ⟶ L ⊗ K)
    (e : L ⊗ K ⟶ 𝟙_ C) (φ : (Aᘁ : C) ⊗ L ⟶ (Aᘁ : C) ⊗ L) :
    pivotalCoevaluation A ≫ ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ v ≫ (α_ _ _ _).inv ≫ φ ▷ K ≫
        (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ e ≫ (ρ_ (Aᘁ : C)).hom) ▷ A ≫ ε_ A (Aᘁ : C) =
      v ≫ traceLeft A L φ ▷ K ≫ e := by
  generalize hM : (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ v ≫ (α_ _ _ _).inv ≫ φ ▷ K ≫
      (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ e ≫ (ρ_ (Aᘁ : C)).hom = M
  let f : A ⟶ A := 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ (M ▷ A) ⊗≫ A ◁ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _
  have hl : PivotalCategoryB.leftTrace f =
      pivotalCoevaluation A ≫ M ▷ A ≫ ε_ A (Aᘁ : C) := by
    dsimp only [f, PivotalCategoryB.leftTrace, pivotalCoevaluation]
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫
            (Aᘁ : C) ◁ (PivotalCategoryB.pivotalIso A).inv) ⊗≫
            (Aᘁ : C) ◁ η_ A (Aᘁ : C) ▷ A ⊗≫
            (((Aᘁ : C) ⊗ A) ◁ (M ▷ A ≫ ε_ A (Aᘁ : C)) ≫ ε_ A (Aᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫
            (Aᘁ : C) ◁ (PivotalCategoryB.pivotalIso A).inv) ⊗≫
            ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷ A ⊗≫
            M ▷ A ⊗≫ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  have hr : PivotalCategoryB.rightTrace f =
      η_ A (Aᘁ : C) ≫ A ◁ M ≫ pivotalEvaluation A := by
    dsimp only [f, PivotalCategoryB.rightTrace, pivotalEvaluation]
    rw [comp_whiskerRight, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ A (Aᘁ : C) ≫ η_ A (Aᘁ : C) ▷ (A ⊗ (Aᘁ : C))) ⊗≫
            A ◁ (M ▷ A) ▷ (Aᘁ : C) ⊗≫ A ◁ (ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫
            ((PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : C) ≫
              ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ⊗≫
            A ◁ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ≫ M ▷ (A ⊗ (Aᘁ : C))) ⊗≫
            A ◁ (ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫
            ((PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : C) ≫
              ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ⊗≫ A ◁ (M ▷ 𝟙_ C ≫ (Aᘁ : C) ◁ η_ A (Aᘁ : C)) ⊗≫
            A ◁ (ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫
            ((PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : C) ≫
              ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ⊗≫ A ◁ M ⊗≫
            A ◁ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫
            ((PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : C) ≫
              ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  rw [← hl, IsSpherical.leftTrace_eq_rightTrace f, hr, ← hM]
  dsimp only [traceLeft]
  calc
    _ = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ▷ 𝟙_ C ≫ (A ⊗ (Aᘁ : C)) ◁ v) ⊗≫ A ◁ (φ ▷ K) ⊗≫
          ((A ⊗ (Aᘁ : C)) ◁ e ≫ pivotalEvaluation A ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ v ≫ η_ A (Aᘁ : C) ▷ (L ⊗ K)) ⊗≫ A ◁ (φ ▷ K) ⊗≫
          (pivotalEvaluation A ▷ (L ⊗ K) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η_ A (Aᘁ : C)), whisker_exchange (pivotalEvaluation A)]
    _ = _ := by
      monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A strand that crosses both legs of a cup slides off it. -/
theorem SlidesOff.eq {y₀ y₁ : Center C} {u : 𝟙_ C ⟶ y₁.1 ⊗ y₀.1} (hu : SlidesOff y₀ y₁ u)
    (P : C) :
    𝟙 _ ⊗≫ u ▷ P ⊗≫ y₁.1 ◁ (y₀.2.β P).hom ⊗≫ (y₁.2.β P).hom ▷ y₀.1 ⊗≫ 𝟙 _ =
      (𝟙 P ⊗≫ P ◁ u ⊗≫ 𝟙 (P ⊗ (y₁.1 ⊗ y₀.1)) : P ⟶ P ⊗ (y₁.1 ⊗ y₀.1)) :=
  calc
    _ = (λ_ P).inv ≫ (u ▷ P ≫ (α_ y₁.1 y₀.1 P).hom ≫ y₁.1 ◁ (y₀.2.β P).hom ≫
          (α_ y₁.1 P y₀.1).inv ≫ (y₁.2.β P).hom ▷ y₀.1 ≫ (α_ P y₁.1 y₀.1).hom) := by
      monoidal
    _ = _ := by
      rw [hu P]
      monoidal

/-- A loop around a cup that slides, joined to the strand in the second face, is the partial
trace of the coupon. -/
theorem cupValue_loop_second [IsSpherical C] {y₀ y₁ : Center C}
    {u : 𝟙_ C ⟶ y₁.1 ⊗ y₀.1} (hu : SlidesOff y₀ y₁ u) {A Z : C} (g₀ : y₀.1 ⟶ Z)
    (g₁ : y₁.1 ⟶ (Zᘁ : C)) (φ : (Aᘁ : C) ⊗ (Zᘁ : C) ⟶ (Aᘁ : C) ⊗ (Zᘁ : C)) :
    cupValue u (crossWrap (y₀.2.β (Aᘁ : C)).hom g₀)
        (crossWrap (y₁.2.β (Aᘁ : C)).hom g₁ ≫ φ ▷ A ≫ negConv A Z A) =
      cupValue u g₀ (g₁ ≫ traceLeft A (Zᘁ : C) φ) := by
  have h1 : crossWrap (y₀.2.β (Aᘁ : C)).hom g₀ =
      crossWrap (y₀.2.β (Aᘁ : C)).hom g₀ ≫ (𝟙 ((Aᘁ : C) ⊗ Z)) ▷ A := by simp
  rw [h1, cupValue_crossWrap]
  have h2 := pivotalCoevaluation_loop_eq_traceLeft (u ≫ (g₁ ⊗ₘ g₀)) (ε_ Z (Zᘁ : C)) φ
  have h3 : cupValue u g₀ (g₁ ≫ traceLeft A (Zᘁ : C) φ) =
      (u ≫ (g₁ ⊗ₘ g₀)) ≫ traceLeft A (Zᘁ : C) φ ▷ Z ≫ ε_ Z (Zᘁ : C) := by
    rw [Category.assoc, ← tensorHom_id (traceLeft A (Zᘁ : C) φ), tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
    rfl
  rw [h3, ← h2, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (u ▷ 𝟙_ C ≫ (y₁.1 ⊗ y₀.1) ◁ pivotalCoevaluation A) ⊗≫
          y₁.1 ◁ (y₀.2.β (Aᘁ : C)).hom ▷ A ⊗≫
          ((y₁.1 ⊗ (Aᘁ : C)) ◁ (g₀ ▷ A) ≫ (y₁.2.β (Aᘁ : C)).hom ▷ (Z ⊗ A)) ⊗≫
          (((Aᘁ : C) ◁ g₁ ≫ φ) ▷ (Z ⊗ A)) ⊗≫ (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫
          ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ pivotalCoevaluation A ≫ u ▷ ((Aᘁ : C) ⊗ A)) ⊗≫
          y₁.1 ◁ (y₀.2.β (Aᘁ : C)).hom ▷ A ⊗≫
          ((y₁.2.β (Aᘁ : C)).hom ▷ (y₀.1 ⊗ A) ≫ ((Aᘁ : C) ⊗ y₁.1) ◁ (g₀ ▷ A)) ⊗≫
          (((Aᘁ : C) ◁ g₁ ≫ φ) ▷ (Z ⊗ A)) ⊗≫ (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫
          ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange u, whisker_exchange (y₁.2.β (Aᘁ : C)).hom (g₀ ▷ A)]
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation A ⊗≫
          (𝟙 (Aᘁ : C) ⊗≫ u ▷ (Aᘁ : C) ⊗≫ y₁.1 ◁ (y₀.2.β (Aᘁ : C)).hom ⊗≫
            (y₁.2.β (Aᘁ : C)).hom ▷ y₀.1 ⊗≫ 𝟙 ((Aᘁ : C) ⊗ (y₁.1 ⊗ y₀.1))) ▷ A ⊗≫
          (Aᘁ : C) ◁ (y₁.1 ◁ g₀ ≫ g₁ ▷ Z) ▷ A ⊗≫ φ ▷ (Z ⊗ A) ⊗≫
          (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [hu.eq, whisker_exchange]
      monoidal

/-- A loop around a cup that slides, joined to the strand in the first face, is the partial
trace of the coupon. -/
theorem cupValue_loop_first [IsSpherical C] {y₀ y₁ : Center C}
    {u : 𝟙_ C ⟶ y₁.1 ⊗ y₀.1} (hu : SlidesOff y₀ y₁ u) {A Z : C} (g₀ : y₀.1 ⟶ Z)
    (g₁ : y₁.1 ⟶ (Zᘁ : C)) (φ : (Aᘁ : C) ⊗ Z ⟶ (Aᘁ : C) ⊗ Z) :
    cupValue u (crossWrap (y₀.2.β (Aᘁ : C)).hom g₀ ≫ φ ▷ A)
        (crossWrap (y₁.2.β (Aᘁ : C)).hom g₁ ≫ negConv A Z A) =
      cupValue u (g₀ ≫ traceLeft A Z φ) g₁ := by
  have hβ : y₁.1 ◁ φ ≫ (α_ y₁.1 (Aᘁ : C) Z).inv ≫ (y₁.2.β (Aᘁ : C)).hom ▷ Z =
      (α_ y₁.1 (Aᘁ : C) Z).inv ≫ (y₁.2.β (Aᘁ : C)).hom ▷ Z ≫ (α_ (Aᘁ : C) y₁.1 Z).hom ≫
        (Aᘁ : C) ◁ (y₁.2.β Z).hom ≫ (α_ (Aᘁ : C) Z y₁.1).inv ≫ φ ▷ y₁.1 ≫
        (α_ (Aᘁ : C) Z y₁.1).hom ≫ (Aᘁ : C) ◁ (y₁.2.β Z).inv ≫
        (α_ (Aᘁ : C) y₁.1 Z).inv := by
    have h := y₁.2.naturality φ
    rw [y₁.2.monoidal] at h
    simp only [Category.assoc] at h
    rw [← reassoc_of% h]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  have h1 : crossWrap (y₁.2.β (Aᘁ : C)).hom g₁ ≫ negConv A Z A =
      crossWrap (y₁.2.β (Aᘁ : C)).hom g₁ ≫ (𝟙 ((Aᘁ : C) ⊗ (Zᘁ : C))) ▷ A ≫ negConv A Z A := by
    simp
  rw [h1, cupValue_crossWrap]
  have h2 := pivotalCoevaluation_loop_eq_traceLeft (u ≫ y₁.1 ◁ g₀ ≫ (y₁.2.β Z).hom)
    ((y₁.2.β Z).inv ≫ g₁ ▷ Z ≫ ε_ Z (Zᘁ : C)) φ
  have h3 : cupValue u (g₀ ≫ traceLeft A Z φ) g₁ =
      (u ≫ y₁.1 ◁ g₀ ≫ (y₁.2.β Z).hom) ≫ traceLeft A Z φ ▷ y₁.1 ≫
        ((y₁.2.β Z).inv ≫ g₁ ▷ Z ≫ ε_ Z (Zᘁ : C)) := by
    rw [cupValue, tensorHom_def', MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← y₁.2.naturality_assoc, Iso.hom_inv_id_assoc]
  rw [h3, ← h2]
  calc
    _ = 𝟙 _ ⊗≫ (u ▷ 𝟙_ C ≫ (y₁.1 ⊗ y₀.1) ◁ pivotalCoevaluation A) ⊗≫
          y₁.1 ◁ (y₀.2.β (Aᘁ : C)).hom ▷ A ⊗≫ y₁.1 ◁ ((Aᘁ : C) ◁ g₀) ▷ A ⊗≫
          (y₁.1 ◁ φ ≫ (α_ y₁.1 (Aᘁ : C) Z).inv ≫ (y₁.2.β (Aᘁ : C)).hom ▷ Z) ▷ A ⊗≫
          (Aᘁ : C) ◁ (g₁ ▷ Z) ▷ A ⊗≫ (Aᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ A ⊗≫
          ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ pivotalCoevaluation A ≫ u ▷ ((Aᘁ : C) ⊗ A)) ⊗≫
          y₁.1 ◁ (y₀.2.β (Aᘁ : C)).hom ▷ A ⊗≫
          ((y₁.1 ⊗ (Aᘁ : C)) ◁ g₀ ≫ (y₁.2.β (Aᘁ : C)).hom ▷ Z) ▷ A ⊗≫
          (Aᘁ : C) ◁ (y₁.2.β Z).hom ▷ A ⊗≫ φ ▷ (y₁.1 ⊗ A) ⊗≫
          (Aᘁ : C) ◁ ((y₁.2.β Z).inv ≫ g₁ ▷ Z ≫ ε_ Z (Zᘁ : C)) ▷ A ⊗≫
          ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange u, hβ]
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation A ⊗≫
          (𝟙 (Aᘁ : C) ⊗≫ u ▷ (Aᘁ : C) ⊗≫ y₁.1 ◁ (y₀.2.β (Aᘁ : C)).hom ⊗≫
            (y₁.2.β (Aᘁ : C)).hom ▷ y₀.1 ⊗≫ 𝟙 ((Aᘁ : C) ⊗ (y₁.1 ⊗ y₀.1))) ▷ A ⊗≫
          (Aᘁ : C) ◁ (y₁.1 ◁ g₀ ≫ (y₁.2.β Z).hom) ▷ A ⊗≫ φ ▷ (y₁.1 ⊗ A) ⊗≫
          (Aᘁ : C) ◁ ((y₁.2.β Z).inv ≫ g₁ ▷ Z ≫ ε_ Z (Zᘁ : C)) ▷ A ⊗≫
          ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (y₁.2.β (Aᘁ : C)).hom g₀]
      monoidal
    _ = _ := by
      rw [hu.eq]
      monoidal

end Calculus

section Sphere

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (y : Fin 2 → Center C)

/-- The vertex in the face `f` of the sphere with two marked points as a morphism to the only
leg of the face. -/
noncomputable def legVertex {X : Fin 1 → C} (f : Fin 2)
    (ψ : (y f).1 ⟶ boundaryWord loopSphere loopSphereOrientation id X f) :
    (y f).1 ⟶ leg loopSphere loopSphereOrientation X f :=
  ψ ≫ eqToHom (congrArg (listObj (leg loopSphere loopSphereOrientation X))
    (walk_loopSphere f)) ≫ (ρ_ _).hom

/-- The value of a coloured graph on the sphere with two marked points, for a cup between their
colours. -/
noncomputable def graphCupValue (u : 𝟙_ C ⟶ (y 1).1 ⊗ (y 0).1) (X : Fin 1 → C)
    (ψ : ∀ f : Fin 2, (y f).1 ⟶ boundaryWord loopSphere loopSphereOrientation id X f) :
    𝟙_ C ⟶ 𝟙_ C :=
  cupValue u (Z := X 0) (legVertex y 0 (ψ 0)) (legVertex y 1 (ψ 1))

omit [RightRigidCategory C] in
/-- A morphism on the legs of a face of the sphere is that morphism on the only leg. -/
theorem legVertex_listMap {ι : Type t} {H : C} {P Q : ι → C} (G : ∀ d, P d ⟶ Q d) (f : ι)
    (L : List ι) (h : L = [f]) (ψ : H ⟶ listObj P L) :
    (ψ ≫ listMap G L) ≫ eqToHom (congrArg (listObj Q) h) ≫ (ρ_ (Q f)).hom =
      (ψ ≫ eqToHom (congrArg (listObj P) h) ≫ (ρ_ (P f)).hom) ≫ G f := by
  subst h
  dsimp only [listMap, listObj]
  simp

variable [PivotalCategoryB C]

/-- The vertex of a disc with one side with a loop coloured `B` around its marked point, after
morphisms on the only leg: the half of the loop followed by the morphisms. -/
theorem crossClose_thread_one {ι : Type t} {A L : ι → C} (B : C) (s : ι → ι)
    (G : ∀ i, ((Bᘁ : C) ⊗ A i) ⊗ B ⟶ L i) (n : ℕ) (hn : n = 1) (i : ι) {H : C}
    (c : H ⊗ (Bᘁ : C) ⟶ (Bᘁ : C) ⊗ H) (h : ((Bᘁ : C) ⊗ B) = ((Bᘁ : C) ⊗ B))
    (hL : List.iterate s i n = [i]) (ψ : H ⟶ listObj A (List.iterate s i n)) :
    (crossClose c (pivotalCoevaluation B) (eqToHom h ≫ ε_ B (Bᘁ : C))
          (thread (A := A) (P := fun _ => (Bᘁ : C)) (S := fun _ => B) s
            (fun _ => η_ B (Bᘁ : C)) n i) ψ ≫
        listMap G (List.iterate s i n)) ≫
        eqToHom (congrArg (listObj L) hL) ≫ (ρ_ (L i)).hom =
      crossWrap c (ψ ≫ eqToHom (congrArg (listObj A) hL) ≫ (ρ_ (A i)).hom) ≫ G i := by
  rw [legVertex_listMap G i _ hL]
  congr 1
  subst hn
  have h1 : thread (A := A) (P := fun _ => (Bᘁ : C)) (S := fun _ => B) s
      (fun _ => η_ B (Bᘁ : C)) 1 i =
      threadStep (η_ B (Bᘁ : C)) ((ρ_ (Bᘁ : C)).hom ≫ (λ_ (Bᘁ : C)).inv) := rfl
  rw [eqToHom_refl, Category.id_comp, h1]
  erw [crossClose_threadStep_eq_crossWrap (Z := A i) c ψ]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The vertex with a loop around the marked point in a face of the sphere with two marked
points, followed by a coupon and the identification of the leg. -/
theorem legVertex_discCornerDress (B : C) (X : Fin 1 → C) (f : Fin 2)
    (Θ : ∀ d : Fin 2, ((Bᘁ : C) ⊗ leg loopSphere loopSphereOrientation X d) ⊗ B ⟶
      ((Bᘁ : C) ⊗ leg loopSphere loopSphereOrientation X d) ⊗ B)
    (ψ : (y f).1 ⟶ boundaryWord loopSphere loopSphereOrientation id X f) :
    legVertex y f (discCornerDress loopSphereOrientation id (fun _ : Fin 1 => B)
        (fun _ => η_ B (Bᘁ : C)) X f (some (y f)) ψ ≫
      listMap Θ (walk loopSphere (id f)) ≫
      listMap (loopConv loopSphereOrientation (fun _ : Fin 1 => B) X) (walk loopSphere (id f))) =
    crossWrap ((y f).2.β (Bᘁ : C)).hom (legVertex y f ψ) ≫ Θ f ≫
      loopConv loopSphereOrientation (fun _ : Fin 1 => B) X f := by
  rw [← listMap_comp]
  exact crossClose_thread_one B _ (fun d => Θ d ≫ loopConv loopSphereOrientation (fun _ : Fin 1 => B) X d) _
    (minimalPeriod_loopSphere f) f _ rfl (walk_loopSphere f) ψ

omit [PivotalCategoryB C] in
/-- The colour of the edge of the sphere with a loop coloured `B` around the vertex. -/
theorem loopColour_loopSphere (B : C) (X : Fin 1 → C) :
    loopColour loopSphereOrientation (fun _ : Fin 1 => B) X 0 = ((Bᘁ : C) ⊗ X 0) ⊗ B :=
  rfl

/-- **A loop around the vertex of the sphere with two marked points.** Joined to the strand by
a coupon it has the value of the partial trace of the coupon, for a cup under which strands
slide. -/
theorem graphCupValue_discCornerDress [IsSpherical C] {u : 𝟙_ C ⟶ (y 1).1 ⊗ (y 0).1}
    (hu : SlidesOff (y 0) (y 1) u) (a : Fin 1 → C) (X : Fin 1 → C)
    (ψ : ∀ f : Fin 2, (y f).1 ⟶ boundaryWord loopSphere loopSphereOrientation id X f)
    (d₀ : Fin 2)
    (φ : (a (loopSphere.vert d₀))ᘁ ⊗ leg loopSphere loopSphereOrientation X d₀ ⟶
      (a (loopSphere.vert d₀))ᘁ ⊗ leg loopSphere loopSphereOrientation X d₀) :
    graphCupValue y u (loopColour loopSphereOrientation a X) (fun f =>
        discCornerDress loopSphereOrientation id a
            (fun d => η_ (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _)
            X f (some (y f)) (ψ f) ≫
          listMap (couponAt loopSphereOrientation a X d₀ φ) (walk loopSphere (id f)) ≫
          listMap (loopConv loopSphereOrientation a X) (walk loopSphere (id f))) =
      graphCupValue y u X fun f => ψ f ≫ listMap (legAt loopSphereOrientation X d₀
        (traceLeft (a (loopSphere.vert d₀)) _ φ)) (walk loopSphere (id f)) := by
  obtain ⟨B, rfl⟩ : ∃ B, a = fun _ => B :=
    ⟨a 0, funext fun v => congrArg a (Subsingleton.elim v 0)⟩
  have hleg : ∀ (G : ∀ d, leg loopSphere loopSphereOrientation X d ⟶
      leg loopSphere loopSphereOrientation X d) (f : Fin 2),
      legVertex y f (ψ f ≫ listMap G (walk loopSphere (id f))) = legVertex y f (ψ f) ≫ G f :=
    fun G f => legVertex_listMap G f _ (walk_loopSphere f) (ψ f)
  have hdef : ∀ (G : ∀ d, leg loopSphere loopSphereOrientation X d ⟶
      leg loopSphere loopSphereOrientation X d) ,
      graphCupValue y u X (fun f => ψ f ≫ listMap G (walk loopSphere (id f))) =
        cupValue u (Z := X 0) (legVertex y 0 (ψ 0) ≫ G 0) (legVertex y 1 (ψ 1) ≫ G 1) := by
    intro G
    exact congrArg₂ (fun g h => cupValue u (Z := X 0) g h) (hleg G 0) (hleg G 1)
  rw [hdef]
  dsimp only [graphCupValue]
  erw [legVertex_discCornerDress y B X 0 _ (ψ 0), legVertex_discCornerDress y B X 1 _ (ψ 1)]
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hc1 : loopConv loopSphereOrientation (fun _ : Fin 1 => B) X 1 = negConv B (X 0) B :=
    Category.comp_id _
  revert φ
  revert d₀
  refine Fin.forall_fin_two.2 ⟨fun φ => ?_, fun φ => ?_⟩
  · rw [couponAt_self, couponAt_of_ne _ _ _ h01]
    rw [legAt_self, legAt_of_ne _ _ h01]
    erw [Category.id_comp, Category.comp_id, Category.comp_id]
    erw [hc1]
    exact cupValue_loop_first hu _ _ φ
  · rw [couponAt_self, couponAt_of_ne _ _ _ h01.symm]
    rw [legAt_self, legAt_of_ne _ _ h01.symm]
    erw [Category.id_comp, Category.comp_id, Category.comp_id]
    erw [hc1]
    exact cupValue_loop_second hu _ _ φ

end Sphere

section Functional

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C]

omit [IsSpherical C] [MonoidalLinear k C] [Linear k C] [PivotalCategoryB C] in
/-- The value is additive in the vertex on the right of the cup. -/
theorem cupValue_add_left {H₀ H₁ Z : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀) (g g' : H₀ ⟶ Z)
    (g₁ : H₁ ⟶ (Zᘁ : C)) :
    cupValue u (g + g') g₁ = cupValue u g g₁ + cupValue u g' g₁ := by
  simp only [cupValue, MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add]

omit [IsSpherical C] [MonoidalLinear k C] [Linear k C] [PivotalCategoryB C] in
/-- The value is additive in the vertex on the left of the cup. -/
theorem cupValue_add_right {H₀ H₁ Z : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀) (g₀ : H₀ ⟶ Z)
    (g g' : H₁ ⟶ (Zᘁ : C)) :
    cupValue u g₀ (g + g') = cupValue u g₀ g + cupValue u g₀ g' := by
  simp only [cupValue, MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add]

omit [IsSpherical C] [PivotalCategoryB C] in
/-- The value is homogeneous in the vertex on the right of the cup. -/
theorem cupValue_smul_left {H₀ H₁ Z : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀) (c : k) (g : H₀ ⟶ Z)
    (g₁ : H₁ ⟶ (Zᘁ : C)) :
    cupValue u (c • g) g₁ = c • cupValue u g g₁ := by
  simp only [cupValue, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

omit [IsSpherical C] [PivotalCategoryB C] in
/-- The value is homogeneous in the vertex on the left of the cup. -/
theorem cupValue_smul_right {H₀ H₁ Z : C} (u : 𝟙_ C ⟶ H₁ ⊗ H₀) (c : k) (g₀ : H₀ ⟶ Z)
    (g : H₁ ⟶ (Zᘁ : C)) :
    cupValue u g₀ (c • g) = c • cupValue u g₀ g := by
  simp only [cupValue, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]

omit [IsSpherical C] [PivotalCategoryB C] in
/-- The value of graphs is linear on the space of the sphere with two marked points without the
vertex. -/
theorem exists_extendedSpace_cupValue (y : Fin 2 → Center C)
    (u : 𝟙_ C ⟶ (y 1).1 ⊗ (y 0).1) :
    ∃ L : extendedSpace k C loopSphere loopSphereOrientation id (fun f => some (y f)) →ₗ[k]
        (𝟙_ C ⟶ 𝟙_ C),
      ∀ (X : Fin 1 → C)
        (ψ : ∀ f : Fin 2, (y f).1 ⟶ boundaryWord loopSphere loopSphereOrientation id X f),
        L (extendedMk k loopSphere loopSphereOrientation id (fun f => some (y f)) X ψ) =
          graphCupValue y u X ψ := by
  refine ⟨extendedLift (fun X ψ => graphCupValue y u X ψ) ?_ ?_ ?_,
    fun X ψ => extendedLift_mk (Y := fun f => some (y f)) _ _ _ _ X ψ⟩
  · intro X ψ ψ₁ ψ₂ f h hf
    revert h hf
    revert f
    refine Fin.forall_fin_two.2 ⟨fun h hf => ?_, fun h hf => ?_⟩
    · dsimp only [graphCupValue]
      rw [hf, (h 1 (by decide)).1, (h 1 (by decide)).2]
      exact (congrArg (cupValue u (Z := X 0) · _) (Preadditive.add_comp _ _ _ _ _ _)).trans
        (cupValue_add_left u _ _ _)
    · dsimp only [graphCupValue]
      rw [hf, (h 0 (by decide)).1, (h 0 (by decide)).2]
      exact (congrArg (cupValue u (Z := X 0) _) (Preadditive.add_comp _ _ _ _ _ _)).trans
        (cupValue_add_right u _ _ _)
  · intro X ψ ψ₁ f c h hf
    revert h hf
    revert f
    refine Fin.forall_fin_two.2 ⟨fun h hf => ?_, fun h hf => ?_⟩
    · dsimp only [graphCupValue]
      rw [hf, h 1 (by decide)]
      exact (congrArg (cupValue u (Z := X 0) · _) (Linear.smul_comp _ _ _ _ _ _)).trans
        (cupValue_smul_left k u c _ _)
    · dsimp only [graphCupValue]
      rw [hf, h 0 (by decide)]
      exact (congrArg (cupValue u (Z := X 0) _) (Linear.smul_comp _ _ _ _ _ _)).trans
        (cupValue_smul_right k u c _ _)
  · intro X X' g ψ
    have key : ∀ {P Q : Fin 2 → C} (G : ∀ d, P d ⟶ Q d) (f : Fin 2)
        (χ : (y f).1 ⟶ listObj P (walk loopSphere (id f))),
        (χ ≫ listMap G (walk loopSphere (id f))) ≫
            eqToHom (congrArg (listObj Q) (walk_loopSphere f)) ≫ (ρ_ (Q f)).hom =
          (χ ≫ eqToHom (congrArg (listObj P) (walk_loopSphere f)) ≫ (ρ_ (P f)).hom) ≫ G f :=
      fun G f χ => legVertex_listMap G f _ (walk_loopSphere f) χ
    dsimp only [graphCupValue, legVertex]
    erw [key _ 0 (ψ 0), key _ 1 (ψ 1), key _ 0 (ψ 0), key _ 1 (ψ 1)]
    erw [Category.comp_id, Category.comp_id]
    exact cupValue_slide u _ _ (g 0)

/-- On the sphere with two marked points the value of graphs for a cup under which strands
slide is a linear map out of the space with the vertex filled in. -/
theorem exists_extendedClosed_cupValue (y : Fin 2 → Center C)
    {u : 𝟙_ C ⟶ (y 1).1 ⊗ (y 0).1} (hu : SlidesOff (y 0) (y 1) u) :
    ∃ Φ : (extendedSpace k C loopSphere loopSphereOrientation id (fun f => some (y f)) ⧸
        extendedCrossRelations k C loopSphere loopSphereOrientation id fun f => some (y f))
          →ₗ[k] (𝟙_ C ⟶ 𝟙_ C),
      ∀ (X : Fin 1 → C)
        (ψ : ∀ f : Fin 2, (y f).1 ⟶ boundaryWord loopSphere loopSphereOrientation id X f),
        Φ (Submodule.Quotient.mk
            (extendedMk k loopSphere loopSphereOrientation id (fun f => some (y f)) X ψ)) =
          graphCupValue y u X ψ := by
  obtain ⟨L, hL⟩ := exists_extendedSpace_cupValue k y u
  refine ⟨(extendedCrossRelations k C loopSphere loopSphereOrientation id
    fun f => some (y f)).liftQ L ?_, fun X ψ => hL X ψ⟩
  rw [extendedCrossRelations_eq_span, Submodule.span_le]
  rintro x ⟨A, ⟨X, ψ⟩, d₀, φ, -, rfl⟩
  refine LinearMap.mem_ker.2 ?_
  rw [loopContraction, map_sub, sub_eq_zero]
  exact (hL _ _).trans ((graphCupValue_discCornerDress y hu _ X ψ d₀ φ).trans (hL _ _).symm)

/-- A morphism of the centre from the unit object to a product is a cup under which strands
slide. -/
theorem slidesOff_of_hom {C : Type u} [Category.{v} C] [MonoidalCategory C] {y₀ y₁ : Center C}
    (e : 𝟙_ (Center C) ⟶ y₁ ⊗ y₀) : SlidesOff y₀ y₁ e.f := by
  intro P
  have h := e.comm P
  exact h.trans (Category.assoc _ _ _)

/-- **A marked point and its dual.** On the sphere with two marked points coloured by the dual
of an object `y` of the centre and by `y`, a linear map out of the space with the vertex filled
in takes the dimension of `y` as a value. -/
theorem exists_extendedClosed_dualPair_eq_dim {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] (y : DrinfeldCenter C) :
    ∃ (Φ : (extendedSpace k C loopSphere loopSphereOrientation id
          (fun f => some ((![(yᘁ : DrinfeldCenter C), y] : Fin 2 → Center C) f)) ⧸
        extendedCrossRelations k C loopSphere loopSphereOrientation id
          fun f => some ((![(yᘁ : DrinfeldCenter C), y] : Fin 2 → Center C) f)) →ₗ[k]
            (𝟙_ C ⟶ 𝟙_ C)) (x : _), Φ x = PivotalCategoryB.dim ((DrinfeldCenter.forget C).obj y) := by
  let ys : Fin 2 → Center C := ![(yᘁ : DrinfeldCenter C), y]
  let e : 𝟙_ (Center C) ⟶ ys 1 ⊗ ys 0 := η_ y (yᘁ : DrinfeldCenter C)
  obtain ⟨Φ, hΦ⟩ := exists_extendedClosed_cupValue k ys (slidesOff_of_hom e)
  let X : Fin 1 → C := fun _ => (((DrinfeldCenter.forget C).obj y)ᘁ : C)
  let G : ∀ f : Fin 2, (ys f).1 ⟶ leg loopSphere loopSphereOrientation X f :=
    Fin.cons (α := fun f => (ys f).1 ⟶ leg loopSphere loopSphereOrientation X f)
      (𝟙 _) (Fin.cons (α := fun f => (ys (Fin.succ f)).1 ⟶
        leg loopSphere loopSphereOrientation X (Fin.succ f))
        (PivotalCategoryB.pivotalIso ((DrinfeldCenter.forget C).obj y)).hom (fun i => i.elim0))
  let ψ : ∀ f : Fin 2, (ys f).1 ⟶ boundaryWord loopSphere loopSphereOrientation id X f := fun f =>
    G f ≫ (ρ_ _).inv ≫ eqToHom (congrArg (listObj (leg loopSphere loopSphereOrientation X))
      (walk_loopSphere f)).symm
  refine ⟨Φ, Submodule.Quotient.mk
    (extendedMk k loopSphere loopSphereOrientation id (fun f => some (ys f)) X ψ),
    (hΦ X ψ).trans ?_⟩
  have hv : ∀ f, legVertex ys f (ψ f) = G f := fun f => by
    dsimp only [legVertex, ψ]
    simp
  dsimp only [graphCupValue]
  rw [hv, hv, PivotalCategoryB.dim, IsSpherical.leftTrace_eq_rightTrace]
  change cupValue e.f (𝟙 _) (PivotalCategoryB.pivotalIso _).hom = _
  dsimp only [cupValue, PivotalCategoryB.rightTrace]
  erw [Category.id_comp, tensorHom_id]
  rfl

end Functional

end StringNet
