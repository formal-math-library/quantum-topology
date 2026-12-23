import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closing a strand in the Drinfeld centre

Graphical identities behind the averaging map that turns morphisms of `C` between underlying
objects of the centre into morphisms of the centre: conjugation by a half-braiding, closing the
new strand by an isomorphism with its double dual, and the behaviour of both under a change of
the strand. No compatibility of these isomorphisms with the tensor product is needed; with those
of a pivotal structure the closed strand is the partial trace.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace DrinfeldCenter

variable {X Y : DrinfeldCenter C}

/-- Conjugation of a morphism of underlying objects by the half-braidings at `W`. -/
def conjBraiding (f : X.1 ⟶ Y.1) (W : C) : X.1 ⊗ W ⟶ Y.1 ⊗ W :=
  (X.2.β W).hom ≫ W ◁ f ≫ (Y.2.β W).inv

/-- Conjugation by the half-braidings is natural in the strand. -/
theorem conjBraiding_naturality (f : X.1 ⟶ Y.1) {W W' : C} (h : W ⟶ W') :
    X.1 ◁ h ≫ conjBraiding f W' = conjBraiding f W ≫ Y.1 ◁ h := by
  have hY : h ▷ Y.1 ≫ (Y.2.β W').inv = (Y.2.β W).inv ≫ Y.1 ◁ h := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Y.2.naturality h).symm
  simp only [conjBraiding, Category.assoc]
  rw [X.2.naturality_assoc, ← whisker_exchange_assoc, hY]

/-- Conjugation leaves a morphism of the centre as it is. -/
theorem conjBraiding_of_hom (f : X ⟶ Y) (W : C) : conjBraiding f.f W = f.f ▷ W := by
  rw [conjBraiding, ← Category.assoc, ← f.comm W, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Conjugation commutes with composition by morphisms of the centre on both sides. -/
theorem conjBraiding_comp {X' Y' : DrinfeldCenter C} (g : X' ⟶ X) (f : X.1 ⟶ Y.1)
    (h : Y ⟶ Y') (W : C) :
    conjBraiding (g.f ≫ f ≫ h.f) W = g.f ▷ W ≫ conjBraiding f W ≫ h.f ▷ W := by
  have hh : W ◁ h.f ≫ (Y'.2.β W).inv = (Y.2.β W).inv ≫ h.f ▷ W := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (h.comm W).symm
  simp only [conjBraiding, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← g.comm_assoc W, hh]

end DrinfeldCenter

section Closing

variable [RightRigidCategory C]

/-- The evaluation `U ⊗ Uᘁ ⟶ 𝟙_ C` given by an isomorphism of `U` with its double dual. -/
def evalVia {U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) : U ⊗ (Uᘁ : C) ⟶ 𝟙_ C :=
  ψ.hom ▷ (Uᘁ : C) ≫ ε_ (Uᘁ : C) (Uᘁ)ᘁ

/-- The coevaluation `𝟙_ C ⟶ Uᘁ ⊗ U` given by an isomorphism of `U` with its double dual. -/
def coevalVia {U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) : 𝟙_ C ⟶ (Uᘁ : C) ⊗ U :=
  η_ (Uᘁ : C) (Uᘁ)ᘁ ≫ (Uᘁ : C) ◁ ψ.inv

/-- Closing up the strand `U` on the right through an isomorphism of `U` with its double dual. -/
def loopVia {A B U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) (f : A ⊗ U ⟶ B ⊗ U) : A ⟶ B :=
  (ρ_ A).inv ≫ A ◁ η_ U (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).inv ≫ f ▷ (Uᘁ : C) ≫
    (α_ B U (Uᘁ : C)).hom ≫ B ◁ evalVia ψ ≫ (ρ_ B).hom

/-- With a pivotal isomorphism the closed strand is the partial trace. -/
theorem loopVia_pivotalIso [PivotalCategory C] {A B U : C} (f : A ⊗ U ⟶ B ⊗ U) :
    loopVia (PivotalCategory.pivotalIso U) f = rightPartialTrace U f :=
  rfl

/-- The zigzag identity for `coevalVia` and `evalVia`. -/
theorem evalVia_zigzag {U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) :
    U ◁ coevalVia ψ ⊗≫ evalVia ψ ▷ U = (ρ_ U).hom ≫ (λ_ U).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (U ◁ η_ (Uᘁ : C) (Uᘁ)ᘁ) ⊗≫
        ((U ⊗ (Uᘁ : C)) ◁ ψ.inv ≫ evalVia ψ ▷ U) ⊗≫ 𝟙 _ := by
      dsimp only [coevalVia]; monoidal
    _ = 𝟙 _ ⊗≫ (U ◁ η_ (Uᘁ : C) (Uᘁ)ᘁ) ⊗≫ evalVia ψ ▷ ((Uᘁ)ᘁ : C) ⊗≫
        ψ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (U ◁ η_ (Uᘁ : C) (Uᘁ)ᘁ ≫ ψ.hom ▷ ((Uᘁ : C) ⊗ ((Uᘁ)ᘁ : C))) ⊗≫
        ε_ (Uᘁ : C) (Uᘁ)ᘁ ▷ ((Uᘁ)ᘁ : C) ⊗≫ ψ.inv ⊗≫ 𝟙 _ := by
      dsimp only [evalVia]; monoidal
    _ = 𝟙 _ ⊗≫ ψ.hom ⊗≫
        (((Uᘁ)ᘁ : C) ◁ η_ (Uᘁ : C) (Uᘁ)ᘁ ⊗≫ ε_ (Uᘁ : C) (Uᘁ)ᘁ ▷ ((Uᘁ)ᘁ : C)) ⊗≫
        ψ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (ψ.hom ≫ ψ.inv) ⊗≫ 𝟙 _ := by
      rw [coevaluation_evaluation'']; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

variable {A B : C}

/-- A closed strand is natural in what stays open. -/
theorem loopVia_naturality {A' B' U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) (a : A' ⟶ A)
    (f : A ⊗ U ⟶ B ⊗ U) (b : B ⟶ B') :
    loopVia ψ (a ▷ U ≫ f ≫ b ▷ U) = a ≫ loopVia ψ f ≫ b := by
  calc
    _ = 𝟙 _ ⊗≫ (A' ◁ η_ U (Uᘁ : C) ≫ a ▷ (U ⊗ (Uᘁ : C))) ⊗≫ f ▷ (Uᘁ : C) ⊗≫
        (b ▷ (U ⊗ (Uᘁ : C)) ≫ B' ◁ evalVia ψ) ⊗≫ 𝟙 _ := by
      rw [loopVia]; monoidal
    _ = _ := by
      rw [whisker_exchange a, ← whisker_exchange b, loopVia]; monoidal

/-- Closing an untouched strand multiplies by the left trace of the isomorphism with the
double dual. -/
theorem loopVia_whiskerRight {U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) (f : A ⟶ B) :
    loopVia ψ (f ▷ U) = f ≫ (ρ_ B).inv ≫ B ◁ leftQuantumTrace ψ.hom ≫ (ρ_ B).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ η_ U (Uᘁ : C) ≫ f ▷ (U ⊗ (Uᘁ : C))) ⊗≫ B ◁ evalVia ψ ⊗≫ 𝟙 _ := by
      rw [loopVia]; monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [leftQuantumTrace, evalVia]
      monoidal

variable {U V J : C}

/-- The mate `Jᘁ ⊗ V ⟶ Uᘁ` of a morphism `V ⊗ U ⟶ J`. -/
def mateProj (p : V ⊗ U ⟶ J) : (Jᘁ : C) ⊗ V ⟶ (Uᘁ : C) :=
  𝟙 _ ⊗≫ ((Jᘁ : C) ⊗ V) ◁ η_ U (Uᘁ : C) ⊗≫ (Jᘁ : C) ◁ p ▷ (Uᘁ : C) ⊗≫
    ε_ J (Jᘁ : C) ▷ (Uᘁ : C) ⊗≫ 𝟙 _

/-- The mate `Uᘁ ⟶ Jᘁ ⊗ V` of a morphism `J ⟶ V ⊗ U`. -/
def mateIncl (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (ψU : U ≅ ((Uᘁ)ᘁ : C)) (q : J ⟶ V ⊗ U) : (Uᘁ : C) ⟶
    (Jᘁ : C) ⊗ V :=
  𝟙 _ ⊗≫ coevalVia ψJ ▷ (Uᘁ : C) ⊗≫ (Jᘁ : C) ◁ q ▷ (Uᘁ : C) ⊗≫
    ((Jᘁ : C) ⊗ V) ◁ evalVia ψU ⊗≫ 𝟙 _

/-- The inverse of `mateProj`. -/
def unmateProj (g : (Jᘁ : C) ⊗ V ⟶ (Uᘁ : C)) : V ⊗ U ⟶ J :=
  𝟙 _ ⊗≫ η_ J (Jᘁ : C) ▷ (V ⊗ U) ⊗≫ J ◁ g ▷ U ⊗≫ J ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 _

/-- `unmateProj` is a right inverse of `mateProj`. -/
theorem mateProj_unmateProj (g : (Jᘁ : C) ⊗ V ⟶ (Uᘁ : C)) : mateProj (unmateProj g) = g := by
  calc
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ (V ◁ η_ U (Uᘁ : C) ⊗≫
          η_ J (Jᘁ : C) ▷ (V ⊗ U ⊗ (Uᘁ : C))) ⊗≫
        (Jᘁ : C) ◁ J ◁ (g ▷ (U ⊗ (Uᘁ : C)) ⊗≫ ε_ U (Uᘁ : C) ▷ (Uᘁ : C)) ⊗≫
        ε_ J (Jᘁ : C) ▷ (Uᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [mateProj, unmateProj]; monoidal
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ (𝟙_ C ◁ V ◁ η_ U (Uᘁ : C) ≫
          η_ J (Jᘁ : C) ▷ (V ⊗ U ⊗ (Uᘁ : C))) ⊗≫
        (Jᘁ : C) ◁ J ◁ (g ▷ (U ⊗ (Uᘁ : C)) ⊗≫ ε_ U (Uᘁ : C) ▷ (Uᘁ : C)) ⊗≫
        ε_ J (Jᘁ : C) ▷ (Uᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ η_ J (Jᘁ : C) ▷ V ⊗≫
        (Jᘁ : C) ◁ J ◁ (((Jᘁ : C) ⊗ V) ◁ η_ U (Uᘁ : C) ≫ g ▷ (U ⊗ (Uᘁ : C))) ⊗≫
        (Jᘁ : C) ◁ J ◁ ε_ U (Uᘁ : C) ▷ (Uᘁ : C) ⊗≫
        ε_ J (Jᘁ : C) ▷ (Uᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ η_ J (Jᘁ : C) ▷ V ⊗≫ (Jᘁ : C) ◁ J ◁ g ⊗≫
        (Jᘁ : C) ◁ J ◁ ((Uᘁ : C) ◁ η_ U (Uᘁ : C) ⊗≫ ε_ U (Uᘁ : C) ▷ (Uᘁ : C)) ⊗≫
        ε_ J (Jᘁ : C) ▷ (Uᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ η_ J (Jᘁ : C) ▷ V ⊗≫
        (((Jᘁ : C) ⊗ J) ◁ g ≫ ε_ J (Jᘁ : C) ▷ (Uᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ ((Jᘁ : C) ◁ η_ J (Jᘁ : C) ⊗≫ ε_ J (Jᘁ : C) ▷ (Jᘁ : C)) ▷ V ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- A morphism after the coevaluation of `U` is its mate after the coevaluation of `J`. -/
theorem whiskerLeft_coev_eq_mateProj (p : V ⊗ U ⟶ J) :
    V ◁ η_ U (Uᘁ : C) ⊗≫ p ▷ (Uᘁ : C) =
      𝟙 _ ⊗≫ η_ J (Jᘁ : C) ▷ V ⊗≫ J ◁ mateProj p := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (η_ J (Jᘁ : C) ▷ (V ⊗ 𝟙_ C) ≫
          (J ⊗ (Jᘁ : C)) ◁ V ◁ η_ U (Uᘁ : C)) ⊗≫
        (J ⊗ (Jᘁ : C)) ◁ p ▷ (Uᘁ : C) ⊗≫ J ◁ ε_ J (Jᘁ : C) ▷ (Uᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [mateProj]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ U (Uᘁ : C) ⊗≫
        (η_ J (Jᘁ : C) ▷ (V ⊗ U) ≫ (J ⊗ (Jᘁ : C)) ◁ p) ▷ (Uᘁ : C) ⊗≫
        J ◁ ε_ J (Jᘁ : C) ▷ (Uᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ U (Uᘁ : C) ⊗≫ p ▷ (Uᘁ : C) ⊗≫
        (η_ J (Jᘁ : C) ▷ J ⊗≫ J ◁ ε_ J (Jᘁ : C)) ▷ (Uᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- A morphism before the evaluation of `U` is its mate before the evaluation of `J`. -/
theorem whiskerRight_ev_eq_mateIncl (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (ψU : U ≅ ((Uᘁ)ᘁ : C))
    (q : J ⟶ V ⊗ U) :
    q ▷ (Uᘁ : C) ⊗≫ V ◁ evalVia ψU =
      J ◁ mateIncl ψJ ψU q ⊗≫ evalVia ψJ ▷ V ⊗≫ 𝟙 (V ⊗ 𝟙_ C) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ J ◁ coevalVia ψJ ▷ (Uᘁ : C) ⊗≫ (J ⊗ (Jᘁ : C)) ◁ q ▷ (Uᘁ : C) ⊗≫
        ((J ⊗ (Jᘁ : C)) ◁ V ◁ evalVia ψU ≫ evalVia ψJ ▷ (V ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      dsimp only [mateIncl]; monoidal
    _ = 𝟙 _ ⊗≫ J ◁ coevalVia ψJ ▷ (Uᘁ : C) ⊗≫
        ((J ⊗ (Jᘁ : C)) ◁ q ≫ evalVia ψJ ▷ (V ⊗ U)) ▷ (Uᘁ : C) ⊗≫
        V ◁ evalVia ψU ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (J ◁ coevalVia ψJ ⊗≫ evalVia ψJ ▷ J) ▷ (Uᘁ : C) ⊗≫
        q ▷ (Uᘁ : C) ⊗≫ V ◁ evalVia ψU ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [evalVia_zigzag]; monoidal

/-- A morphism `M` on the strands `Jᘁ ⊗ V` placed inside a loop of `J` through `K`. -/
def insertLoop (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (K : A ⊗ J ⟶ B ⊗ J) (M : (Jᘁ : C) ⊗ V ⟶
    (Jᘁ : C) ⊗ V) : A ⊗ V ⟶ B ⊗ V :=
  𝟙 _ ⊗≫ A ◁ η_ J (Jᘁ : C) ▷ V ⊗≫ K ▷ ((Jᘁ : C) ⊗ V) ⊗≫ (B ⊗ J) ◁ M ⊗≫
    B ◁ evalVia ψJ ▷ V ⊗≫ 𝟙 _

/-- A loop with nothing inserted is the closed strand next to `V`. -/
theorem insertLoop_id (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (K : A ⊗ J ⟶ B ⊗ J) :
    insertLoop ψJ K (𝟙 ((Jᘁ : C) ⊗ V)) = loopVia ψJ K ▷ V := by
  dsimp only [insertLoop, loopVia]; monoidal

/-- The loop of `U` round a morphism that passes through `J` is the loop of `J` with the mates
inserted. -/
theorem loopVia_eq_insertLoop (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (ψU : U ≅ ((Uᘁ)ᘁ : C)) (p : V ⊗ U ⟶ J)
    (K : A ⊗ J ⟶ B ⊗ J) (q : J ⟶ V ⊗ U) :
    loopVia ψU ((α_ _ _ _).hom ≫ (A ◁ p ≫ K ≫ B ◁ q) ≫ (α_ _ _ _).inv) =
      insertLoop ψJ K (mateProj p ≫ mateIncl ψJ ψU q) := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (V ◁ η_ U (Uᘁ : C) ⊗≫ p ▷ (Uᘁ : C)) ⊗≫ K ▷ (Uᘁ : C) ⊗≫
        B ◁ (q ▷ (Uᘁ : C) ⊗≫ V ◁ evalVia ψU) ⊗≫ 𝟙 _ := by
      rw [loopVia]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ J (Jᘁ : C) ▷ V ⊗≫
        ((A ⊗ J) ◁ mateProj p ≫ K ▷ (Uᘁ : C)) ⊗≫
        (B ⊗ J) ◁ mateIncl ψJ ψU q ⊗≫ B ◁ evalVia ψJ ▷ V ⊗≫ 𝟙 _ := by
      rw [whiskerLeft_coev_eq_mateProj, whiskerRight_ev_eq_mateIncl ψJ ψU]; monoidal
    _ = _ := by
      rw [whisker_exchange]; dsimp only [insertLoop]; monoidal

/-- The closed composite of the two mates is the right trace of the composite of the morphisms. -/
theorem closed_mateIncl_mateProj (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (ψU : U ≅ ((Uᘁ)ᘁ : C)) (p : V ⊗ U ⟶ J)
    (q : J ⟶ V ⊗ U) :
    coevalVia ψU ≫ (mateIncl ψJ ψU q ≫ mateProj p) ▷ U ≫ ε_ U (Uᘁ : C) =
      rightQuantumTrace (ψJ.inv ≫ q ≫ p) := by
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ coevalVia ψU ≫ coevalVia ψJ ▷ ((Uᘁ : C) ⊗ U)) ⊗≫
        (Jᘁ : C) ◁ q ▷ ((Uᘁ : C) ⊗ U) ⊗≫ ((Jᘁ : C) ⊗ V) ◁ evalVia ψU ▷ U ⊗≫
        ((Jᘁ : C) ⊗ V) ◁ η_ U (Uᘁ : C) ▷ U ⊗≫ (Jᘁ : C) ◁ p ▷ ((Uᘁ : C) ⊗ U) ⊗≫
        (ε_ J (Jᘁ : C) ▷ ((Uᘁ : C) ⊗ U) ≫ (𝟙_ C) ◁ ε_ U (Uᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [mateIncl, mateProj]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψJ ⊗≫
        (Jᘁ : C) ◁ (J ◁ coevalVia ψU ≫ q ▷ ((Uᘁ : C) ⊗ U)) ⊗≫
        ((Jᘁ : C) ⊗ V) ◁ evalVia ψU ▷ U ⊗≫ ((Jᘁ : C) ⊗ V) ◁ η_ U (Uᘁ : C) ▷ U ⊗≫
        (Jᘁ : C) ◁ (p ▷ ((Uᘁ : C) ⊗ U) ≫ J ◁ ε_ U (Uᘁ : C)) ⊗≫
        ε_ J (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (f := ε_ J (Jᘁ : C))]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψJ ⊗≫ (Jᘁ : C) ◁ q ⊗≫
        ((Jᘁ : C) ⊗ V) ◁ (U ◁ coevalVia ψU ⊗≫ evalVia ψU ▷ U) ⊗≫
        ((Jᘁ : C) ⊗ V) ◁ (η_ U (Uᘁ : C) ▷ U ⊗≫ U ◁ ε_ U (Uᘁ : C)) ⊗≫
        (Jᘁ : C) ◁ p ⊗≫ ε_ J (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (f := p)]; monoidal
    _ = _ := by
      rw [evalVia_zigzag, evaluation_coevaluation'']
      dsimp only [rightQuantumTrace, coevalVia]; monoidal

namespace DrinfeldCenter

/-- The loop of `U` round a conjugation at `V ⊗ U` is the conjugation at `V` of the loop round
the conjugation at `U`. -/
theorem loopVia_conjBraiding_tensor {X Y : DrinfeldCenter C} (f : X.1 ⟶ Y.1) (V : C) {U : C}
    (ψ : U ≅ ((Uᘁ)ᘁ : C)) :
    loopVia ψ ((α_ _ _ _).hom ≫ conjBraiding f (V ⊗ U) ≫ (α_ _ _ _).inv) =
      conjBraiding (loopVia ψ (conjBraiding f U)) V := by
  have hi : (Y.2.β (V ⊗ U)).inv =
      𝟙 _ ⊗≫ V ◁ (Y.2.β U).inv ⊗≫ (Y.2.β V).inv ▷ U ⊗≫ 𝟙 _ := by
    rw [← cancel_epi (Y.2.β (V ⊗ U)).hom, Iso.hom_inv_id, Y.2.monoidal]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (Y.2.β V).hom ▷ U ⊗≫ V ◁ ((Y.2.β U).hom ≫ (Y.2.β U).inv) ⊗≫
          (Y.2.β V).inv ▷ U ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((Y.2.β V).hom ≫ (Y.2.β V).inv) ▷ U ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ ((X.1 ⊗ V) ◁ η_ U (Uᘁ : C) ≫ (X.2.β V).hom ▷ (U ⊗ (Uᘁ : C))) ⊗≫
        V ◁ ((X.2.β U).hom ≫ U ◁ f ≫ (Y.2.β U).inv) ▷ (Uᘁ : C) ⊗≫
        ((Y.2.β V).inv ▷ (U ⊗ (Uᘁ : C)) ≫ (Y.1 ⊗ V) ◁ evalVia ψ) ⊗≫ 𝟙 _ := by
      dsimp only [loopVia]
      rw [conjBraiding, X.2.monoidal, hi]
      monoidal
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange (f := (Y.2.β V).inv)]
      dsimp only [conjBraiding, loopVia]; monoidal

end DrinfeldCenter

end Closing

end Canon
