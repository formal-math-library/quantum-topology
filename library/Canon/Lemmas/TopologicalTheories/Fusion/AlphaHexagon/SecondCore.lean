/-
The core of the second hexagon law of alpha induction.
-/
import Canon.Lemmas.Bicategory.MateSquare

/-!
# The core of the second hexagon law

Let `ω` be a square whose composite with two joins is pasted from conjugate pentagons, a
commutation and a shuffle cell `Ψ`. Its mate, placed between the same conjugates and the
commutation, gives back `Ψ`.

* `FarTopology.Fusion.core_mate_shuffle`: the statement over plain cells.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The mate of a square fixed by a shuffle gives back the shuffle.** -/
theorem core_mate_shuffle {o o₁ o₂ o₃ o₄ o₅ o₆ : B} {P : o ⟶ o₁} {Hb : o₁ ⟶ o₂}
    {J₁ : o ⟶ o₃} {J₂ : o₃ ⟶ o₁} {As : o₃ ⟶ o} {tw : o₃ ⟶ o₄} {J' : o₄ ⟶ o₂}
    {X : o ⟶ o₅} {dA : o₄ ⟶ o₅} {dJ : o₅ ⟶ o₄} {Hc : o₂ ⟶ o₆} {E : o₅ ⟶ o₆}
    (conA : J₁ ≫ J₂ ≅ P) (K : tw ≫ J' ≅ J₂ ≫ Hb) (Ψ : X ≫ E ≅ P ≫ Hb ≫ Hc)
    (conD : (dJ ≫ J') ≫ Hc ≅ E) (ηd : 𝟙 o₄ ≅ dA ≫ dJ) (η : 𝟙 o₃ ≅ As ≫ J₁)
    (ε : J₁ ≫ As ≅ 𝟙 o) (ω : tw ≫ dA ≅ As ≫ X)
    (tri : rightZigzag η.hom ε.hom = (ρ_ J₁).hom ≫ (λ_ J₁).inv)
    (hω : ω.hom ▷ E =
      𝟙 _ ⊗≫ tw ◁ (dA ◁ conD.inv) ⊗≫ (tw ◁ ηd.inv) ▷ (J' ≫ Hc) ⊗≫ K.hom ▷ Hc ⊗≫
        η.hom ▷ (J₂ ≫ Hb ≫ Hc) ⊗≫ As ◁ conA.hom ▷ (Hb ≫ Hc) ⊗≫ As ◁ Ψ.inv ⊗≫
        𝟙 ((As ≫ X) ≫ E)) :
    𝟙 (P ≫ Hb ≫ Hc) ⊗≫ conA.inv ▷ (Hb ≫ Hc) ⊗≫ J₁ ◁ (K.inv ▷ Hc) ⊗≫
        (mateSquare ηd ε ω.symm).hom ▷ (J' ≫ Hc) ⊗≫ X ◁ conD.hom ⊗≫ 𝟙 (X ≫ E) =
      Ψ.inv := by
  rw [rightZigzag] at tri
  simp only [mateSquare, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ conA.inv ▷ (Hb ≫ Hc) ⊗≫ J₁ ◁ (K.inv ▷ Hc) ⊗≫
          J₁ ◁ (tw ◁ ηd.hom) ▷ (J' ≫ Hc) ⊗≫
          J₁ ◁ (ω.hom ▷ ((dJ ≫ J') ≫ Hc)) ⊗≫
          (ε.hom ▷ (X ≫ (dJ ≫ J') ≫ Hc) ≫ 𝟙 o ◁ (X ◁ conD.hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ conA.inv ▷ (Hb ≫ Hc) ⊗≫ J₁ ◁ (K.inv ▷ Hc) ⊗≫
          J₁ ◁ (tw ◁ ηd.hom) ▷ (J' ≫ Hc) ⊗≫
          J₁ ◁ (ω.hom ▷ ((dJ ≫ J') ≫ Hc) ≫ (As ≫ X) ◁ conD.hom) ⊗≫
          ε.hom ▷ (X ≫ E) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ conA.inv ▷ (Hb ≫ Hc) ⊗≫ J₁ ◁ (K.inv ▷ Hc) ⊗≫
          J₁ ◁ (tw ◁ ηd.hom) ▷ (J' ≫ Hc) ⊗≫ J₁ ◁ (tw ≫ dA) ◁ conD.hom ⊗≫
          J₁ ◁ (ω.hom ▷ E) ⊗≫ ε.hom ▷ (X ≫ E) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ conA.inv ▷ (Hb ≫ Hc) ⊗≫ J₁ ◁ (K.inv ▷ Hc) ⊗≫
          J₁ ◁ (tw ◁ ηd.hom) ▷ (J' ≫ Hc) ⊗≫
          J₁ ◁ tw ◁ dA ◁ (conD.hom ≫ conD.inv) ⊗≫
          (J₁ ◁ (tw ◁ ηd.inv) ▷ (J' ≫ Hc)) ⊗≫ J₁ ◁ (K.hom ▷ Hc) ⊗≫
          J₁ ◁ η.hom ▷ (J₂ ≫ Hb ≫ Hc) ⊗≫ (J₁ ≫ As) ◁ conA.hom ▷ (Hb ≫ Hc) ⊗≫
          ((J₁ ≫ As) ◁ Ψ.inv ≫ ε.hom ▷ (X ≫ E)) ⊗≫ 𝟙 _ := by
      rw [hω]; bicategory
    _ = 𝟙 _ ⊗≫ conA.inv ▷ (Hb ≫ Hc) ⊗≫ J₁ ◁ (K.inv ▷ Hc) ⊗≫
          J₁ ◁ (tw ◁ (ηd.hom ≫ ηd.inv)) ▷ (J' ≫ Hc) ⊗≫ J₁ ◁ (K.hom ▷ Hc) ⊗≫
          J₁ ◁ η.hom ▷ (J₂ ≫ Hb ≫ Hc) ⊗≫
          ((J₁ ≫ As) ◁ (conA.hom ▷ (Hb ≫ Hc)) ≫ ε.hom ▷ (P ≫ Hb ≫ Hc)) ⊗≫ Ψ.inv := by
      rw [Iso.hom_inv_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ conA.inv ▷ (Hb ≫ Hc) ⊗≫
          J₁ ◁ ((K.inv ≫ K.hom) ▷ Hc) ⊗≫
          (J₁ ◁ η.hom ⊗≫ ε.hom ▷ J₁) ▷ (J₂ ≫ Hb ≫ Hc) ⊗≫ conA.hom ▷ (Hb ≫ Hc) ⊗≫ Ψ.inv := by
      rw [Iso.hom_inv_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (conA.inv ≫ conA.hom) ▷ (Hb ≫ Hc) ⊗≫ Ψ.inv := by
      rw [Iso.inv_hom_id, tri]; bicategory
    _ = Ψ.inv := by
      rw [Iso.inv_hom_id]; bicategory

end FarTopology.Fusion
