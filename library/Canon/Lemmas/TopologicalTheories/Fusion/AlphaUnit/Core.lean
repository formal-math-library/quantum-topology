/-
The middle unit law of a join against its two triangles, over plain cells.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The unit law of inverse associativities, over plain cells

Two inverse associativities followed by an associator and a unitor are cancelled either by the
middle triangle or by the pentagonator and the left triangle. The two cancellations agree when
the forward cells satisfy the unit equation of an action.

* `FarTopology.Fusion.core_joinUnit`: the statement.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ : Q}

/-- A square against inverse 1-morphisms, once its counit is applied, is the forward square. -/
abbrev IsCounitSquare {a b a' b' : Q} {z : a ⟶ a'} {j : a' ⟶ a} {z' : b ⟶ b'} {j' : b' ⟶ b}
    {x : a ⟶ b} {y : a' ⟶ b'} (ε : j ≫ z ≅ 𝟙 a') (ε' : j' ≫ z' ≅ 𝟙 b')
    (n : x ≫ z' ≅ z ≫ y) (m : y ≫ j' ≅ j ≫ x) : Prop :=
  m.inv ▷ z' ⊗≫ y ◁ ε'.hom ⊗≫ 𝟙 y = 𝟙 ((j ≫ x) ≫ z') ⊗≫ j ◁ n.hom ⊗≫ ε.hom ▷ y ⊗≫ 𝟙 y

/-- **The unit law of inverse associativities.** -/
theorem core_joinUnit {X : o₀ ⟶ o₁} {U : o₁ ⟶ o₀} {Ja : o₁ ⟶ o₂} {za : o₂ ⟶ o₁}
    {Jb : o₂ ⟶ o₃} {zb : o₃ ⟶ o₂} {W₁ : o₃ ⟶ o₄} {W₁' : o₄ ⟶ o₃} {W₂ : o₄ ⟶ o₅}
    {Z : o₅ ⟶ o₀} {Jz : o₀ ⟶ o₅} {sA : o₄ ⟶ o₆} {sJ : o₆ ⟶ o₄} {sB : o₆ ⟶ o₁}
    {sBJ : o₁ ⟶ o₆} {L : o₆ ⟶ o₀} {R : o₂ ⟶ o₀} {V : o₃ ⟶ o₅}
    (εu : X ≫ U ≅ 𝟙 o₀) (εa : Ja ≫ za ≅ 𝟙 o₁) (εb : Jb ≫ zb ≅ 𝟙 o₂) (εz : Jz ≫ Z ≅ 𝟙 o₀)
    (ε₁ : W₁' ≫ W₁ ≅ 𝟙 o₄) (εs : sJ ≫ sA ≅ 𝟙 o₆) (εB : sBJ ≫ sB ≅ 𝟙 o₁)
    (π : W₁ ≫ sA ≫ sB ≅ zb ≫ za) (K : (sBJ ≫ sJ) ≫ W₁' ≅ Ja ≫ Jb)
    (mid : W₁ ≫ W₂ ≅ V) (nV : V ≫ Z ≅ zb ≫ R) (μ : R ≅ za ≫ U) (nL : W₂ ≫ Z ≅ sA ≫ L)
    (lam : L ≅ sB ≫ U) (mR : R ≫ Jz ≅ Jb ≫ V) (mL : L ≫ Jz ≅ sJ ≫ W₂)
    (hR : IsCounitSquare εb εz nV mR) (hL : IsCounitSquare εs εz nL mL)
    (hK : K.inv ▷ (W₁ ≫ sA ≫ sB) ⊗≫ ((sBJ ≫ sJ) ◁ ε₁.hom) ▷ (sA ≫ sB) ⊗≫
        (sBJ ◁ εs.hom) ▷ sB ⊗≫ εB.hom =
      (Ja ≫ Jb) ◁ π.hom ⊗≫ Ja ◁ εb.hom ▷ za ⊗≫ εa.hom)
    (hprism : 𝟙 ((W₁ ≫ W₂) ≫ Z) ⊗≫ W₁ ◁ (nL.hom ≫ sA ◁ lam.hom) ⊗≫ π.hom ▷ U ⊗≫
        𝟙 (zb ≫ za ≫ U) =
      𝟙 ((W₁ ≫ W₂) ≫ Z) ⊗≫ mid.hom ▷ Z ⊗≫ nV.hom ⊗≫ zb ◁ μ.hom)
    (hZ : ∀ {f g : o₀ ⟶ o₅} (p q : f ⟶ g), p ▷ Z = q ▷ Z → p = q) :
    𝟙 (X ≫ Ja ≫ Jb ≫ W₁ ≫ W₂) ⊗≫ (X ≫ Ja ≫ Jb) ◁ mid.hom ⊗≫ (X ≫ Ja) ◁ mR.inv ⊗≫
        ((X ≫ Ja) ◁ μ.hom ⊗≫ X ◁ εa.hom ▷ U ⊗≫ εu.hom) ▷ Jz ⊗≫ 𝟙 Jz =
      𝟙 (X ≫ Ja ≫ Jb ≫ W₁ ≫ W₂) ⊗≫ (X ◁ K.inv) ▷ (W₁ ≫ W₂) ⊗≫
        (X ≫ sBJ ≫ sJ) ◁ ε₁.hom ▷ W₂ ⊗≫ (X ≫ sBJ) ◁ mL.inv ⊗≫
        ((X ≫ sBJ) ◁ lam.hom ⊗≫ X ◁ εB.hom ▷ U ⊗≫ εu.hom) ▷ Jz ⊗≫ 𝟙 Jz := by
  refine hZ _ _ ?_
  rw [← cancel_mono εz.hom]
  calc
    _ = 𝟙 _ ⊗≫ (X ≫ Ja ≫ Jb) ◁ mid.hom ▷ Z ⊗≫ (X ≫ Ja) ◁ mR.inv ▷ Z ⊗≫
          ((((X ≫ Ja) ◁ μ.hom ⊗≫ X ◁ εa.hom ▷ U ⊗≫ εu.hom) ▷ (Jz ≫ Z)) ≫
            𝟙 o₀ ◁ εz.hom) ⊗≫ 𝟙 (𝟙 o₀) := by bicategory
    _ = 𝟙 _ ⊗≫ (X ≫ Ja ≫ Jb) ◁ mid.hom ▷ Z ⊗≫
          (X ≫ Ja) ◁ (mR.inv ▷ Z ⊗≫ R ◁ εz.hom ⊗≫ 𝟙 R) ⊗≫
          ((X ≫ Ja) ◁ μ.hom ⊗≫ X ◁ εa.hom ▷ U ⊗≫ εu.hom) ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (X ≫ Ja ≫ Jb) ◁ mid.hom ▷ Z ⊗≫ (X ≫ Ja ≫ Jb) ◁ nV.hom ⊗≫
          (X ≫ Ja) ◁ (εb.hom ▷ R ≫ 𝟙 o₂ ◁ μ.hom) ⊗≫
          X ◁ εa.hom ▷ U ⊗≫ εu.hom ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [hR]; bicategory
    _ = 𝟙 _ ⊗≫ (X ≫ Ja ≫ Jb) ◁ (𝟙 ((W₁ ≫ W₂) ≫ Z) ⊗≫ mid.hom ▷ Z ⊗≫ nV.hom ⊗≫
            zb ◁ μ.hom) ⊗≫
          (X ≫ Ja) ◁ εb.hom ▷ (za ≫ U) ⊗≫
          X ◁ εa.hom ▷ U ⊗≫ εu.hom ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (X ≫ Ja ≫ Jb) ◁ W₁ ◁ (nL.hom ≫ sA ◁ lam.hom) ⊗≫
          X ◁ ((Ja ≫ Jb) ◁ π.hom ⊗≫ Ja ◁ εb.hom ▷ za ⊗≫ εa.hom) ▷ U ⊗≫
          εu.hom ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [← hprism]; bicategory
    _ = 𝟙 _ ⊗≫ X ◁ ((Ja ≫ Jb) ◁ (W₁ ◁ (nL.hom ≫ sA ◁ lam.hom)) ≫
            K.inv ▷ (W₁ ≫ sA ≫ sB ≫ U)) ⊗≫
          X ◁ ((sBJ ≫ sJ) ◁ ε₁.hom ▷ (sA ≫ sB ≫ U)) ⊗≫
          (X ≫ sBJ) ◁ εs.hom ▷ (sB ≫ U) ⊗≫ X ◁ εB.hom ▷ U ⊗≫
          εu.hom ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [← hK]; bicategory
    _ = 𝟙 _ ⊗≫ X ◁ K.inv ▷ (W₁ ≫ W₂ ≫ Z) ⊗≫
          X ◁ ((sBJ ≫ sJ) ◁ ((W₁' ≫ W₁) ◁ (nL.hom ≫ sA ◁ lam.hom) ≫
            ε₁.hom ▷ (sA ≫ sB ≫ U))) ⊗≫
          (X ≫ sBJ) ◁ εs.hom ▷ (sB ≫ U) ⊗≫ X ◁ εB.hom ▷ U ⊗≫
          εu.hom ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ X ◁ K.inv ▷ (W₁ ≫ W₂ ≫ Z) ⊗≫ (X ≫ sBJ ≫ sJ) ◁ ε₁.hom ▷ (W₂ ≫ Z) ⊗≫
          (X ≫ sBJ ≫ sJ) ◁ nL.hom ⊗≫
          (X ≫ sBJ) ◁ ((sJ ≫ sA) ◁ lam.hom ≫ εs.hom ▷ (sB ≫ U)) ⊗≫ X ◁ εB.hom ▷ U ⊗≫
          εu.hom ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ X ◁ K.inv ▷ (W₁ ≫ W₂ ≫ Z) ⊗≫ (X ≫ sBJ ≫ sJ) ◁ ε₁.hom ▷ (W₂ ≫ Z) ⊗≫
          (X ≫ sBJ) ◁ (𝟙 ((sJ ≫ W₂) ≫ Z) ⊗≫ sJ ◁ nL.hom ⊗≫ εs.hom ▷ L ⊗≫ 𝟙 L) ⊗≫
          ((X ≫ sBJ) ◁ lam.hom ⊗≫ X ◁ εB.hom ▷ U ⊗≫ εu.hom) ⊗≫ 𝟙 (𝟙 o₀) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ X ◁ K.inv ▷ (W₁ ≫ W₂ ≫ Z) ⊗≫ (X ≫ sBJ ≫ sJ) ◁ ε₁.hom ▷ (W₂ ≫ Z) ⊗≫
          (X ≫ sBJ) ◁ mL.inv ▷ Z ⊗≫
          (((X ≫ sBJ) ≫ L) ◁ εz.hom ≫
            ((X ≫ sBJ) ◁ lam.hom ⊗≫ X ◁ εB.hom ▷ U ⊗≫ εu.hom) ▷ 𝟙 o₀) ⊗≫
          𝟙 (𝟙 o₀) := by
      rw [← hL]; bicategory
    _ = _ := by
      rw [whisker_exchange]; bicategory

end FarTopology.Fusion
