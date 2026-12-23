import Canon.Lemmas.Pivotal.Mates
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Ring

/-!
# A quarter turn of a crossing inside two cables

Two cables `S` are split as `A ⊗ P` and `C ⊗ Q` at the bottom and as `A ⊗ C` and `P ⊗ Q` at the
top, and the inner parts cross. The cup state of such a morphism followed by a crossing of the
second cable with the dual cable is, when the double braidings are scalars on the cables, a
multiple of the state of the opposite inner crossing followed by the opposite crossing. This is an
isotopy: the inner part slides through the cup.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace QuiverSeries.RibbonSkein

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two split cables whose inner parts are acted on by `f`. -/
def innerPart (A P R Q : C) (f : P ⊗ R ⟶ R ⊗ P) : (A ⊗ P) ⊗ (R ⊗ Q) ⟶ (A ⊗ R) ⊗ (P ⊗ Q) :=
  𝟙 _ ⊗≫ A ◁ f ▷ Q ⊗≫ 𝟙 _

/-- The morphism `g` of two cables with a cup on the right end of the second one. -/
def cupState (S S' : C) [ExactPairing S S'] (g : S ⊗ S ⟶ S ⊗ S) : S ⟶ S ⊗ (S ⊗ S') :=
  (ρ_ S).inv ≫ S ◁ η_ S S' ≫ (α_ S S S').inv ≫ g ▷ S' ≫ (α_ S S S').hom

section Braided

variable [BraidedCategory C]

/-- The crossed strand after the cup of two parallel strands slides to an inverse crossing. -/
theorem coevaluation_tensor_braiding (R R' Q Q' : C) [ExactPairing R R'] [ExactPairing Q Q'] :
    η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫ R ◁ (β_ Q (Q' ⊗ R')).hom =
      η_ R R' ⊗≫ R ◁ R' ◁ (η_ Q Q' ≫ (β_ Q Q').hom) ⊗≫ R ◁ (β_ Q' R').inv ▷ Q ⊗≫
        𝟙 (R ⊗ ((Q' ⊗ R') ⊗ Q)) := by
  have hw : ∀ w : 𝟙_ C ⟶ Q' ⊗ Q,
      𝟙 (𝟙_ C ⊗ R') ⊗≫ w ▷ R' ⊗≫ Q' ◁ (β_ Q R').hom ⊗≫ 𝟙 (Q' ⊗ (R' ⊗ Q)) =
      (λ_ R').hom ≫ (ρ_ R').inv ≫ R' ◁ w ⊗≫ (β_ Q' R').inv ▷ Q ⊗≫ 𝟙 (Q' ⊗ (R' ⊗ Q)) := by
    intro w
    have h := braiding_naturality_left w R'
    rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
    calc
      _ = 𝟙 _ ⊗≫ (w ▷ R' ≫ (α_ Q' Q R').hom ≫ Q' ◁ (β_ Q R').hom ≫ (α_ Q' R' Q).inv ≫
            (β_ Q' R').hom ▷ Q ≫ (α_ R' Q' Q).hom) ⊗≫ (β_ Q' R').inv ▷ Q ⊗≫ 𝟙 _ := by
        have e : (β_ Q' R').hom ▷ Q ≫ (β_ Q' R').inv ▷ Q = 𝟙 _ := by
          rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
        calc
          _ = 𝟙 _ ⊗≫ w ▷ R' ⊗≫ Q' ◁ (β_ Q R').hom ⊗≫
                ((β_ Q' R').hom ▷ Q ≫ (β_ Q' R').inv ▷ Q) ⊗≫ 𝟙 _ := by rw [e]; monoidal
          _ = _ := by monoidal
      _ = _ := by rw [h]; monoidal
  rw [ExactPairing.tensor_coevaluation, braiding_tensor_right_hom]
  calc
    _ = η_ R R' ⊗≫ R ◁ (𝟙 (𝟙_ C ⊗ R') ⊗≫ (η_ Q Q' ≫ (β_ Q Q').hom) ▷ R' ⊗≫ Q' ◁ (β_ Q R').hom ⊗≫
          𝟙 (Q' ⊗ (R' ⊗ Q))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [hw]; monoidal

/-- A strand passes a cup and stops before the last strand of a second one. -/
theorem whiskerLeft_cups_comp_braiding (P R R' Q Q' : C) (u : 𝟙_ C ⟶ R ⊗ R')
    (w : 𝟙_ C ⟶ Q' ⊗ Q) :
    𝟙 P ⊗≫ P ◁ (u ⊗≫ R ◁ R' ◁ w) ⊗≫ (β_ P (R ⊗ (R' ⊗ Q'))).hom ▷ Q ⊗≫
        𝟙 ((R ⊗ (R' ⊗ Q')) ⊗ (P ⊗ Q)) =
      𝟙 P ⊗≫ (u ⊗≫ R ◁ R' ◁ w) ▷ P ⊗≫ (R ⊗ (R' ⊗ Q')) ◁ (β_ P Q).inv ⊗≫ 𝟙 _ := by
  have h := braiding_naturality_right P (u ⊗≫ R ◁ R' ◁ w)
  rw [braiding_tensorUnit_right] at h
  have hs : (β_ P (R ⊗ (R' ⊗ (Q' ⊗ Q)))).hom = 𝟙 _ ⊗≫ (β_ P ((R ⊗ (R' ⊗ Q')) ⊗ Q)).hom ⊗≫ 𝟙 _ := by
    have hn := braiding_naturality_right P ((α_ R (R' ⊗ Q') Q).hom ≫ R ◁ (α_ R' Q' Q).hom)
    rw [← cancel_epi (P ◁ ((α_ R (R' ⊗ Q') Q).hom ≫ R ◁ (α_ R' Q' Q).hom)), hn]
    monoidal
  rw [hs, braiding_tensor_right_hom] at h
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (u ⊗≫ R ◁ R' ◁ w) ⊗≫ (β_ P (R ⊗ (R' ⊗ Q'))).hom ▷ Q ⊗≫
          (R ⊗ (R' ⊗ Q')) ◁ ((β_ P Q).hom ≫ (β_ P Q).inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ (u ⊗≫ R ◁ R' ◁ w) ≫ (𝟙 _ ⊗≫ ((α_ P (R ⊗ (R' ⊗ Q')) Q).inv ≫
          (β_ P (R ⊗ (R' ⊗ Q'))).hom ▷ Q ≫ (α_ (R ⊗ (R' ⊗ Q')) P Q).hom ≫
          (R ⊗ (R' ⊗ Q')) ◁ (β_ P Q).hom ≫ (α_ (R ⊗ (R' ⊗ Q')) Q P).inv) ⊗≫
          𝟙 ((R ⊗ (R' ⊗ (Q' ⊗ Q))) ⊗ P))) ⊗≫
          (R ⊗ (R' ⊗ Q')) ◁ (β_ P Q).inv ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [h]; monoidal

/-- **The quarter turn of the inner parts, positive crossings.** -/
theorem turn_crossing (P R R' Q Q' : C) [ExactPairing R R'] [ExactPairing Q Q'] :
    𝟙 P ⊗≫ P ◁ η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫ (β_ P R).hom ▷ (Q ⊗ (Q' ⊗ R')) ⊗≫
        R ◁ (β_ (P ⊗ Q) (Q' ⊗ R')).hom =
      𝟙 P ⊗≫ (η_ R R' ⊗≫ R ◁ R' ◁ (η_ Q Q' ≫ (β_ Q Q').hom)) ▷ P ⊗≫
        R ◁ ((β_ Q' R').inv ⊗ₘ (β_ P Q).inv) := by
  have hmid : 𝟙 (P ⊗ (R ⊗ (R' ⊗ Q'))) ⊗≫ P ◁ R ◁ (β_ Q' R').inv ⊗≫ (β_ P R).hom ▷ (Q' ⊗ R') ⊗≫
      R ◁ (β_ P (Q' ⊗ R')).hom ⊗≫ 𝟙 ((R ⊗ (Q' ⊗ R')) ⊗ P) =
      (β_ P (R ⊗ (R' ⊗ Q'))).hom ≫ (R ◁ (β_ Q' R').inv) ▷ P := by
    rw [← braiding_naturality_right, braiding_tensor_right_hom P R (Q' ⊗ R'),
      braiding_tensor_right_hom P Q' R']
    monoidal
  rw [braiding_tensor_left_hom]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫
          ((β_ P R).hom ▷ (Q ⊗ (Q' ⊗ R')) ≫ (R ⊗ P) ◁ (β_ Q (Q' ⊗ R')).hom) ⊗≫
          R ◁ (β_ P (Q' ⊗ R')).hom ▷ Q ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫ R ◁ (β_ Q (Q' ⊗ R')).hom) ⊗≫
          (β_ P R).hom ▷ ((Q' ⊗ R') ⊗ Q) ⊗≫ R ◁ (β_ P (Q' ⊗ R')).hom ▷ Q ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (η_ R R' ⊗≫ R ◁ R' ◁ (η_ Q Q' ≫ (β_ Q Q').hom)) ⊗≫
          (𝟙 (P ⊗ (R ⊗ (R' ⊗ Q'))) ⊗≫ P ◁ R ◁ (β_ Q' R').inv ⊗≫ (β_ P R).hom ▷ (Q' ⊗ R') ⊗≫
            R ◁ (β_ P (Q' ⊗ R')).hom ⊗≫ 𝟙 ((R ⊗ (Q' ⊗ R')) ⊗ P)) ▷ Q ⊗≫ 𝟙 _ := by
      rw [coevaluation_tensor_braiding]; monoidal
    _ = (𝟙 P ⊗≫ P ◁ (η_ R R' ⊗≫ R ◁ R' ◁ (η_ Q Q' ≫ (β_ Q Q').hom)) ⊗≫
          (β_ P (R ⊗ (R' ⊗ Q'))).hom ▷ Q ⊗≫ 𝟙 ((R ⊗ (R' ⊗ Q')) ⊗ (P ⊗ Q))) ⊗≫
            R ◁ (β_ Q' R').inv ▷ (P ⊗ Q) ⊗≫ 𝟙 _ := by
      rw [hmid]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ R R' ⊗≫ R ◁ R' ◁ (η_ Q Q' ≫ (β_ Q Q').hom)) ▷ P ⊗≫
          R ◁ ((R' ⊗ Q') ◁ (β_ P Q).inv ≫ (β_ Q' R').inv ▷ (P ⊗ Q)) := by
      rw [whiskerLeft_cups_comp_braiding]; monoidal
    _ = _ := by rw [tensorHom_def']

/-- The quarter turn with negative crossings. -/
theorem turn_crossing_inv (P R R' Q Q' : C) [ExactPairing R R'] [ExactPairing Q Q'] :
    𝟙 P ⊗≫ P ◁ η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫ (β_ R P).inv ▷ (Q ⊗ (Q' ⊗ R')) ⊗≫
        R ◁ (β_ (Q' ⊗ R') (P ⊗ Q)).inv =
      𝟙 P ⊗≫ (η_ R R' ⊗≫ R ◁ R' ◁ (η_ Q Q' ≫ (β_ Q' Q).inv)) ▷ P ⊗≫
        R ◁ ((β_ R' Q').hom ⊗ₘ (β_ Q P).hom) := by
  exact @turn_crossing C _ _ (reverseBraiding C) P R R' Q Q' _ _

omit [BraidedCategory C] in
/-- The cup state of two split cables followed by a crossing of the second cable with the dual. -/
theorem cupState_innerPart_comp {S S' A P R R' Q Q' : C} [ExactPairing S S'] [ExactPairing R R']
    [ExactPairing Q Q'] (i₁ : S ⟶ A ⊗ P) (i₂ : S ⟶ R ⊗ Q) (p₁ : A ⊗ R ⟶ S) (p₂ : P ⊗ Q ⟶ S)
    (f : P ⊗ R ⟶ R ⊗ P) (b : ∀ U V : C, U ⊗ V ⟶ V ⊗ U)
    (hb : ∀ {U U' V V' : C} (f : U ⟶ U') (g : V ⟶ V'), (f ⊗ₘ g) ≫ b U' V' = b U V ≫ (g ⊗ₘ f)) :
    cupState S S' ((i₁ ⊗ₘ i₂) ≫ innerPart A P R Q f ≫ (p₁ ⊗ₘ p₂)) ≫ S ◁ b S S' =
      i₁ ⊗≫ A ◁ (𝟙 P ⊗≫ P ◁ η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫ f ▷ (Q ⊗ (Q' ⊗ R')) ⊗≫
          R ◁ b (P ⊗ Q) (Q' ⊗ R')) ⊗≫
        (p₁ ⊗ₘ (Pivotal.rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂ ⊗ₘ p₂)) := by
  dsimp only [cupState, innerPart]
  calc
    _ = 𝟙 _ ⊗≫ (S ◁ (η_ S S' ≫ i₂ ▷ S') ≫ i₁ ▷ ((R ⊗ Q) ⊗ S')) ⊗≫ A ◁ (f ▷ (Q ⊗ S')) ⊗≫
          (p₁ ▷ ((P ⊗ Q) ⊗ S') ≫ S ◁ (p₂ ▷ S' ≫ b S S')) := by
      rw [MonoidalCategory.tensorHom_def' i₁, MonoidalCategory.tensorHom_def p₁]
      monoidal
    _ = 𝟙 _ ⊗≫ i₁ ▷ 𝟙_ C ⊗≫ (A ⊗ P) ◁ η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫
          A ◁ ((P ⊗ R) ◁ (Q ◁ Pivotal.rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂) ≫ f ▷ (Q ⊗ S')) ⊗≫
          (A ⊗ R) ◁ (p₂ ▷ S' ≫ b S S') ⊗≫ p₁ ▷ (S' ⊗ S) := by
      rw [← whisker_exchange p₁, ← Pivotal.coevaluation_rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂,
        whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ i₁ ▷ 𝟙_ C ⊗≫ (A ⊗ P) ◁ η_ (R ⊗ Q) (Q' ⊗ R') ⊗≫ A ◁ f ▷ (Q ⊗ (Q' ⊗ R')) ⊗≫
          (A ⊗ R) ◁ ((p₂ ⊗ₘ Pivotal.rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂) ≫ b S S') ⊗≫
            p₁ ▷ (S' ⊗ S) := by
      rw [whisker_exchange, MonoidalCategory.tensorHom_def']
      monoidal
    _ = _ := by
      rw [hb]
      simp only [MonoidalCategory.tensorHom_def']
      monoidal

end Braided

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {K : Type w} [Field K] [Linear K C]
  [MonoidalLinear K C] [BraidedCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- A scalar double braiding exchanges the two crossings. -/
theorem braiding_comp_eq_smul {U V W : C} (g : U ⊗ V ⟶ W) {c : K}
    (h : (β_ U V).hom ≫ (β_ V U).hom ≫ g = c • g) :
    (β_ V U).hom ≫ g = c • ((β_ U V).inv ≫ g) := by
  rw [← cancel_epi (β_ U V).hom, h, Linear.comp_smul, Iso.hom_inv_id_assoc]

/-- **A quarter turn exchanges the signs of the inner crossing and of the crossing with the dual
cable**, up to a scalar. -/
theorem cupState_innerPart_turn {S S' A P R R' Q Q' : C} [ExactPairing S S'] [ExactPairing R R']
    [ExactPairing Q Q'] (i₁ : S ⟶ A ⊗ P) (i₂ : S ⟶ R ⊗ Q) (p₁ : A ⊗ R ⟶ S) (p₂ : P ⊗ Q ⟶ S)
    {t c₁ c₂ : K} (ht : η_ Q Q' ≫ (β_ Q' Q).inv = t • (η_ Q Q' ≫ (β_ Q Q').hom))
    (h₁ : (β_ Q' R').hom ≫ (β_ R' Q').hom ≫ Pivotal.rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂ =
      c₁ • Pivotal.rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂)
    (h₂ : (β_ P Q).hom ≫ (β_ Q P).hom ≫ p₂ = c₂ • p₂) :
    cupState S S' ((i₁ ⊗ₘ i₂) ≫ innerPart A P R Q (β_ R P).inv ≫ (p₁ ⊗ₘ p₂)) ≫
        S ◁ (β_ S' S).inv =
      (t * c₁ * c₂) • (cupState S S'
        ((i₁ ⊗ₘ i₂) ≫ innerPart A P R Q (β_ P R).hom ≫ (p₁ ⊗ₘ p₂)) ≫ S ◁ (β_ S S').hom) := by
  rw [cupState_innerPart_comp (R' := R') (Q' := Q') i₁ i₂ p₁ p₂ _ (fun U V => (β_ V U).inv)
      (fun f g => by simp),
    cupState_innerPart_comp (R' := R') (Q' := Q') i₁ i₂ p₁ p₂ _ (fun U V => (β_ U V).hom)
      (fun f g => by simp), turn_crossing, turn_crossing_inv, ht]
  have key : ∀ (x : 𝟙_ C ⟶ Q' ⊗ Q) (y : R' ⊗ Q' ⟶ Q' ⊗ R') (z : Q ⊗ P ⟶ P ⊗ Q),
      i₁ ⊗≫ A ◁ (𝟙 P ⊗≫ (η_ R R' ⊗≫ R ◁ R' ◁ x) ▷ P ⊗≫ R ◁ (y ⊗ₘ z)) ⊗≫
          (p₁ ⊗ₘ (Pivotal.rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂ ⊗ₘ p₂)) =
        i₁ ⊗≫ A ◁ (𝟙 P ⊗≫ (η_ R R' ⊗≫ R ◁ R' ◁ x) ▷ P) ⊗≫
          (p₁ ⊗ₘ ((y ≫ Pivotal.rightMate S S' (R ⊗ Q) (Q' ⊗ R') i₂) ⊗ₘ (z ≫ p₂))) := by
    intro x y z
    rw [← tensorHom_comp_tensorHom]
    simp only [MonoidalCategory.tensorHom_def']
    monoidal
  rw [key, key, braiding_comp_eq_smul _ h₁, braiding_comp_eq_smul _ h₂]
  simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul, MonoidalCategory.tensorHom_def]
  congr 1
  ring

end Linear

end QuiverSeries.RibbonSkein
