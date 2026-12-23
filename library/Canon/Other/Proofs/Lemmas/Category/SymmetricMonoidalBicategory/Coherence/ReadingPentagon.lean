import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LastVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.PentagonPasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ReadingCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorLeftThree

/-!
# The pentagon of rebracketed readings

The five rebracketings of the readings of four factors make a pentagon over the pentagonator, by
the equation (SM1) and the naturality of the pentagonator in its last variable.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory

universe w v u

section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- A rebracketing of readings as an equation of pastings. -/
theorem rebracketIso_hom {x y z L M M' N : B} (Kz : tensorObj z L ⟶ M) (Ky : tensorObj y M ⟶ M')
    (Kx : tensorObj x M' ⟶ N) :
    (rebracketIso Kz Ky Kx).hom =
      𝟙 (tensorHom (associator x y z).hom (𝟙 L) ≫ (associator x (tensorObj y z) L).hom ≫
          tensorHom (𝟙 x) ((associator y z L).hom ≫ tensorHom (𝟙 y) Kz ≫ Ky) ≫ Kx) ⊗≫
        tensorHom (associator x y z).hom (𝟙 L) ◁ (associator x (tensorObj y z) L).hom ◁
          (comp₃TensorLeft x (associator y z L).hom (tensorHom (𝟙 y) Kz) Ky).inv ▷ Kx ⊗≫
        (pentagonator x y z L).hom ▷
          (tensorHom (𝟙 x) (tensorHom (𝟙 y) Kz) ≫ tensorHom (𝟙 x) Ky ≫ Kx) ⊗≫
        (associator (tensorObj x y) z L).hom ◁
          (associatorNatThird x y Kz).inv ▷ (tensorHom (𝟙 x) Ky ≫ Kx) ⊗≫
        𝟙 ((associator (tensorObj x y) z L).hom ≫ tensorHom (𝟙 (tensorObj x y)) Kz ≫
          (associator x y M).hom ≫ tensorHom (𝟙 x) Ky ≫ Kx) := by
  dsimp only [rebracketIso]
  generalize comp₃TensorLeft x (associator y z L).hom (tensorHom (𝟙 y) Kz) Ky = δ
  generalize pentagonator x y z L = π
  generalize associatorNatThird x y Kz = ν
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, bicategoricalIso,
    BicategoricalCoherence.iso]
  bicategory

end

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a b c d L M₁ M₂ M₃ N : M}

/-- A rebracketing with a factor in front is made of its steps, each with that factor in front. -/
theorem tensorHom₂_rebracketIso (a : M) (Kd : tensorObj d L ⟶ M₁) (Kc : tensorObj c M₁ ⟶ M₂)
    (Kb : tensorObj b M₂ ⟶ M₃) :
 (compTensorLeft a (tensorHom (associator b c d).hom (𝟙 L))
        ((associator b (tensorObj c d) L).hom ≫
          tensorHom (𝟙 b) ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc) ≫ Kb)).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (rebracketIso Kd Kc Kb).hom =
      tensorHom (𝟙 a) (tensorHom (associator b c d).hom (𝟙 L)) ◁
          (comp₃TensorLeft a (associator b (tensorObj c d) L).hom
          (tensorHom (𝟙 b) ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc)) Kb).inv ⊗≫
        tensorHom (𝟙 a) (tensorHom (associator b c d).hom (𝟙 L)) ◁
          tensorHom (𝟙 a) (associator b (tensorObj c d) L).hom ◁ (tensorHom₂ (𝟙 (𝟙 a))
            (comp₃TensorLeft b (associator c d L).hom (tensorHom (𝟙 c) Kd) Kc).inv ≫
          (comp₃TensorLeft a (tensorHom (𝟙 b) (associator c d L).hom)
            (tensorHom (𝟙 b) (tensorHom (𝟙 c) Kd)) (tensorHom (𝟙 b) Kc)).inv) ▷ tensorHom
                (𝟙 a) Kb ⊗≫
        (𝟙 (tensorHom (𝟙 a) (tensorHom (associator b c d).hom (𝟙 L)) ≫
            tensorHom (𝟙 a) (associator b (tensorObj c d) L).hom ≫
            tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator c d L).hom) ≫
            tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 c) Kd))) ⊗≫
          ((comp₃TensorLeft a (tensorHom (associator b c d).hom (𝟙 L))
              (associator b (tensorObj c d) L).hom (tensorHom (𝟙 b) (associator c d L).hom)).hom ≫
            tensorHom₂ (𝟙 (𝟙 a)) (pentagonator b c d L).hom ≫
            (compTensorLeft a (associator (tensorObj b c) d L).hom
              (associator b c (tensorObj d L)).hom).inv) ▷ tensorHom (𝟙 a)
                  (tensorHom (𝟙 b) (tensorHom (𝟙 c) Kd)) ⊗≫
          tensorHom (𝟙 a) (associator (tensorObj b c) d L).hom ◁
              ((compTensorLeft a (associator b c (tensorObj d L)).hom
              (tensorHom (𝟙 b) (tensorHom (𝟙 c) Kd))).hom ≫
            tensorHom₂ (𝟙 (𝟙 a)) (associatorNatThird b c Kd).inv ≫
            (compTensorLeft a (tensorHom (𝟙 (tensorObj b c)) Kd) (associator b c M₁).hom).inv) ⊗≫
          𝟙 (tensorHom (𝟙 a) (associator (tensorObj b c) d L).hom ≫
            tensorHom (𝟙 a) (tensorHom (𝟙 (tensorObj b c)) Kd) ≫
            tensorHom (𝟙 a) (associator b c M₁).hom)) ▷
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) Kc) ≫ tensorHom (𝟙 a) Kb) ⊗≫
        tensorHom (𝟙 a) (associator (tensorObj b c) d L).hom ◁
          tensorHom (𝟙 a) (tensorHom (𝟙 (tensorObj b c)) Kd) ◁
            (comp₃TensorLeft a (associator b c M₁).hom (tensorHom (𝟙 b) Kc) Kb).hom ⊗≫
              (comp₃TensorLeft a (associator (tensorObj b c) d L).hom
                (tensorHom (𝟙 (tensorObj b c)) Kd)
          ((associator b c M₁).hom ≫ tensorHom (𝟙 b) Kc ≫ Kb)).hom := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring a
  have h₁ := map_rebracket F (tensorHom (associator b c d).hom (𝟙 L))
    (associator b (tensorObj c d) L).hom
    (comp₃TensorLeft b (associator c d L).hom (tensorHom (𝟙 c) Kd) Kc).inv
    (q₁ := (associator (tensorObj b c) d L).hom) (q₂ := tensorHom (𝟙 (tensorObj b c)) Kd)
    (q₃ := (associator b c M₁).hom)
    (tensorHom (associator b c d).hom (𝟙 L) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      (pentagonator b c d L).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (associatorNatThird b c Kd).inv) Kb
  erw [map_rebracket_core F (pentagonator b c d L).hom (associatorNatThird b c Kd).inv] at h₁
  have hF : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
      F.mapComp f g = (compTensorLeft a f g).symm := fun f g => by
    rw [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  simp only [← comp₃TensorLeft_eq_map₃Iso, F] at h₁
  simp only [F] at hF
  simp only [hF, Iso.symm_hom, Iso.symm_inv] at h₁
  have h₂ : (rebracketIso Kd Kc Kb).hom =
      tensorHom (associator b c d).hom (𝟙 L) ◁ (associator b (tensorObj c d) L).hom ◁
          ((comp₃TensorLeft b (associator c d L).hom (tensorHom (𝟙 c) Kd) Kc).inv ▷ Kb ≫
            (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (tensorHom (associator b c d).hom (𝟙 L) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
          (pentagonator b c d L).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (associatorNatThird b c Kd).inv) ▷ (tensorHom (𝟙 b) Kc ≫ Kb) ≫
        (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom := by
    rw [rebracketIso_hom]
    generalize comp₃TensorLeft b (associator c d L).hom (tensorHom (𝟙 c) Kd) Kc = δb
    generalize pentagonator b c d L = π
    generalize associatorNatThird b c Kd = ν
    bicategory
  rw [h₂]
  exact h₁

/-- The five rebracketings of the readings of four factors make a pentagon. -/
theorem rebracketIso_pentagon (Kd : tensorObj d L ⟶ M₁) (Kc : tensorObj c M₁ ⟶ M₂)
    (Kb : tensorObj b M₂ ⟶ M₃) (Ka : tensorObj a M₃ ⟶ N) :
    𝟙 ((tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 L) ≫
          tensorHom (associator a (tensorObj b c) d).hom (𝟙 L) ≫
          tensorHom (tensorHom (𝟙 a) (associator b c d).hom) (𝟙 L)) ≫
        (associator a (tensorObj b (tensorObj c d)) L).hom ≫
        tensorHom (𝟙 a) ((associator b (tensorObj c d) L).hom ≫
          tensorHom (𝟙 b) ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc) ≫ Kb) ≫ Ka) ⊗≫
      tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 L) ◁
        tensorHom (associator a (tensorObj b c) d).hom (𝟙 L) ◁
        (associatorNatSecond a (associator b c d).hom L).hom ▷
          (tensorHom (𝟙 a) ((associator b (tensorObj c d) L).hom ≫
            tensorHom (𝟙 b) ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc) ≫ Kb) ≫ Ka) ⊗≫
      tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 L) ◁
        tensorHom (associator a (tensorObj b c) d).hom (𝟙 L) ◁
        (associator a (tensorObj (tensorObj b c) d) L).hom ◁
          ((compTensorLeft a (tensorHom (associator b c d).hom (𝟙 L))
              ((associator b (tensorObj c d) L).hom ≫
                tensorHom (𝟙 b) ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc) ≫ Kb)).hom ≫
            tensorHom₂ (𝟙 (𝟙 a)) (rebracketIso Kd Kc Kb).hom) ▷ Ka ⊗≫
      tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 L) ◁
        (rebracketIso Kd ((associator b c M₁).hom ≫ tensorHom (𝟙 b) Kc ≫ Kb) Ka).hom ⊗≫
      (associatorNatFirst (associator a b c).hom d L).hom ▷
        (tensorHom (𝟙 (tensorObj a (tensorObj b c))) Kd ≫ (associator a (tensorObj b c) M₁).hom ≫
          tensorHom (𝟙 a) ((associator b c M₁).hom ≫ tensorHom (𝟙 b) Kc ≫ Kb) ≫ Ka) ⊗≫
      (associator (tensorObj (tensorObj a b) c) d L).hom ◁
        (interchange (associator a b c).hom Kd).hom ▷
        ((associator a (tensorObj b c) M₁).hom ≫
          tensorHom (𝟙 a) ((associator b c M₁).hom ≫ tensorHom (𝟙 b) Kc ≫ Kb) ≫ Ka) ⊗≫
      (associator (tensorObj (tensorObj a b) c) d L).hom ◁
        tensorHom (𝟙 (tensorObj (tensorObj a b) c)) Kd ◁ (rebracketIso Kc Kb Ka).hom ⊗≫
      𝟙 ((associator (tensorObj (tensorObj a b) c) d L).hom ≫
        tensorHom (𝟙 (tensorObj (tensorObj a b) c)) Kd ≫
        (associator (tensorObj a b) c M₁).hom ≫ tensorHom (𝟙 (tensorObj a b)) Kc ≫
        (associator a b M₂).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) =
    𝟙 _ ⊗≫ ((comp₃TensorRight (tensorHom (associator a b c).hom (𝟙 d))
          (associator a (tensorObj b c) d).hom
          (tensorHom (𝟙 a) (associator b c d).hom) L).hom ≫
        tensorHom₂ (pentagonator a b c d).hom (𝟙 (𝟙 L)) ≫
        (compTensorRight (associator (tensorObj a b) c d).hom
          (associator a b (tensorObj c d)).hom L).inv) ▷
        ((associator a (tensorObj b (tensorObj c d)) L).hom ≫
          tensorHom (𝟙 a) ((associator b (tensorObj c d) L).hom ≫
            tensorHom (𝟙 b) ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc) ≫ Kb) ≫ Ka) ⊗≫
      tensorHom (associator (tensorObj a b) c d).hom (𝟙 L) ◁
        (rebracketIso ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc) Kb Ka).hom ⊗≫
      (rebracketIso Kd Kc ((associator a b M₂).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka)).hom ⊗≫ 𝟙 _ := by
  have five := SymmetricMonoidalBicategory.sm1 a b c d L
  simp only [SM1] at five
  simp only [rebracketIso_hom Kd _ Ka, rebracketIso_hom Kc Kb Ka, rebracketIso_hom _ Kb Ka,
    rebracketIso_hom Kd Kc ((associator a b M₂).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka)]
  exact pentagon_rebracket (D := (comp₃TensorLeft a _ _ _).symm)
    (D' := (comp₃TensorLeft a _ _ _).symm) (V := (comp₃TensorLeft a _ _ _).symm) (K := Ka)
    (hX := tensorHom₂_rebracketIso a Kd Kc Kb) (five := five)
    (nat := pentagonator_natural_last' a b c Kd)
    (three := associatorNatThird_inv_comp₃ a b (associator c d L).hom (tensorHom (𝟙 c) Kd) Kc)

end Canon.SymmetricMonoidalBicategoryData
