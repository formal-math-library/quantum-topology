import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square

/-!
# Conjugating a contraction through three steps

A path inserting, exchanging and removing, read step by step behind a common 1-morphism, is the
contraction it slides to.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- A contraction is the slides followed by the crossed contraction. -/
theorem pathContraction_eq {x y y₁ : B} {C : x ⟶ y} {C₁ : x ⟶ y₁} {Q : y ⟶ y₁} {W : y₁ ⟶ y}
    {V₁ V : y ⟶ x} {R X : y ⟶ y} (Sh : C₁ ≅ C ≫ Q) (Ev : V₁ ≅ R ≫ V)
    (pc : C ≫ X ≫ V ≅ 𝟙 x) (ν : X ≅ Q ≫ W ≫ R) (tail : C₁ ≫ W ≫ V₁ ⟶ 𝟙 x)
    (hpc : pc.hom = 𝟙 _ ⊗≫ C ◁ ν.hom ▷ V ⊗≫ Sh.inv ▷ ((W ≫ R) ≫ V) ⊗≫
      C₁ ◁ W ◁ Ev.inv ⊗≫ tail)
    {κ : C₁ ≫ W ≫ V₁ ≫ 𝟙 x ⟶ 𝟙 x} (hκ : κ = 𝟙 _ ⊗≫ tail) :
    κ = 𝟙 _ ⊗≫ Sh.hom ▷ (W ≫ V₁) ⊗≫ (C ≫ Q ≫ W) ◁ Ev.hom ⊗≫ C ◁ ν.inv ▷ V ⊗≫ pc.hom := by
  rw [hκ, hpc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ Sh.hom ▷ (W ≫ V₁) ⊗≫ (C ≫ Q ≫ W) ◁ Ev.hom ⊗≫
          C ◁ (ν.inv ≫ ν.hom) ▷ V ⊗≫ (Sh.inv ▷ (W ≫ R ≫ V) ≫ C₁ ◁ W ◁ Ev.inv) ⊗≫ tail := by
      bicategory
    _ = 𝟙 _ ⊗≫ Sh.hom ▷ (W ≫ V₁) ⊗≫ (C ≫ Q ≫ W) ◁ (Ev.hom ≫ Ev.inv) ⊗≫
          Sh.inv ▷ (W ≫ V₁) ⊗≫ tail := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (Sh.hom ≫ Sh.inv) ▷ (W ≫ V₁) ⊗≫ tail := by
      rw [Iso.hom_inv_id Ev]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A square natural to a square of identities is that square conjugated. -/
theorem square_eq_of_natural {x y : B} {u : x ⟶ y} {f : x ⟶ x} {g g₁ : y ⟶ y}
    (nat : BicatSquare u u f g) (ι : f ≅ 𝟙 x) (T : g ≅ g₁) (t : g ≅ 𝟙 y) {t₁ : g₁ ≅ 𝟙 y}
    (ht : t = T ≪≫ t₁)
    (h : BicatSquare.IsNatural nat
      (BicatSquare.changeSides (Iso.refl _) t₁.symm (BicatSquare.idSides u)) ι.hom T.hom) :
    nat = whiskerRightIso ι u ≪≫ λ_ u ≪≫ (ρ_ u).symm ≪≫ whiskerLeftIso u t.symm := by
  subst ht
  ext
  rw [← cancel_mono (u ◁ T.hom)]
  simp only [BicatSquare.IsNatural] at h
  rw [← h]
  simp [whiskerLeftIso, whiskerRightIso]

/-- Three steps behind a common 1-morphism, conjugated, leave the units at the end. -/
theorem cancelPath_conj {o x y y₁ : B} {E : o ⟶ o} {P : o ⟶ x} {C : x ⟶ y} {C₁ : x ⟶ y₁}
    {Q : y ⟶ y₁} {W : y₁ ⟶ y} {V₁ V : y ⟶ x} {R X T T₀ : y ⟶ y} {I₁ I₃ : x ⟶ x}
    {Q' : y ⟶ y₁} {R' : y ⟶ y} (Sh : C₁ ≅ C ≫ Q) (Ev : V₁ ≅ R ≫ V) (pc : C ≫ X ≫ V ≅ 𝟙 x)
    (ν : X ≅ Q ≫ W ≫ R) (ι₁ : I₁ ≅ 𝟙 x) (ι₃ : I₃ ≅ 𝟙 x) (t : T ≅ 𝟙 y) (t₀ : T₀ ≅ 𝟙 y)
    (q : Q ≅ Q') (j : R ≅ R') (m : ((T ≫ Q') ≫ W) ≫ R' ≅ X ≫ T₀)
    (S₁ : C₁ ≅ I₁ ≫ C ≫ Q')
    (hS₁ : S₁ = Sh ≪≫ whiskerLeftIso C q ≪≫ (λ_ _).symm ≪≫ whiskerRightIso ι₁.symm _)
    (S₂ : W ≅ W) (hS₂ : S₂ = Iso.refl W)
    (S₃ : V₁ ≅ R' ≫ V ≫ I₃)
    (hS₃ : S₃ = Ev ≪≫ whiskerRightIso j V ≪≫
      whiskerLeftIso R' ((ρ_ V).symm ≪≫ whiskerLeftIso V ι₃.symm))
    (nat : (𝟙 x ≫ I₁) ≫ C ≅ C ≫ T)
    (hnat : nat = whiskerRightIso (λ_ _ ≪≫ ι₁) C ≪≫ λ_ C ≪≫ (ρ_ C).symm ≪≫
      whiskerLeftIso C t.symm)
    (natE : T₀ ≫ V ≅ V ≫ 𝟙 x)
    (hnatE : natE = whiskerRightIso t₀ V ≪≫ λ_ V ≪≫ (ρ_ V).symm)
    (hm : (λ_ _).symm ≪≫ whiskerRightIso t.symm _ ≪≫
        whiskerLeftIso T (whiskerRightIso q (W ≫ R) ≪≫ whiskerLeftIso Q' (whiskerLeftIso W j)) ≪≫
        (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ m ≪≫ whiskerLeftIso X t₀ ≪≫ ρ_ X = ν.symm)
    (κ : C₁ ≫ W ≫ V₁ ≫ 𝟙 x ≅ 𝟙 x)
    (hκ : κ.hom = 𝟙 _ ⊗≫ Sh.hom ▷ (W ≫ V₁) ⊗≫ (C ≫ Q ≫ W) ◁ Ev.hom ⊗≫
      C ◁ ν.inv ▷ V ⊗≫ pc.hom) :
    ((α_ (E ≫ P ≫ 𝟙 x) C₁ (W ≫ V₁ ≫ 𝟙 x)).symm ≪≫
        whiskerRightIso (whiskerLeftIso (E ≫ P ≫ 𝟙 x) S₁ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ E (P ≫ 𝟙 x) I₁ ≪≫ whiskerLeftIso E (α_ P (𝟙 x) I₁)) _ ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso E
            (α_ _ _ _ ≪≫ whiskerLeftIso P nat ≪≫ (α_ P C T).symm)) Q' ≪≫
          (α_ E ((P ≫ C) ≫ T) Q' ≪≫ whiskerLeftIso E (α_ (P ≫ C) T Q'))) _ ≪≫
        (α_ _ W _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _ S₂ ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso E (α_ (P ≫ C) (T ≫ Q') W))) _ ≪≫
        (α_ _ V₁ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _ S₃ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso E (α_ (P ≫ C) ((T ≫ Q') ≫ W) R')) _ ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso (whiskerLeftIso E (whiskerLeftIso (P ≫ C) m)) V ≪≫
            (α_ _ _ _ ≪≫ whiskerLeftIso E (α_ _ _ _ ≪≫
              whiskerLeftIso (P ≫ C) (α_ _ _ _ ≪≫ whiskerLeftIso X natE ≪≫ (α_ _ _ _).symm) ≪≫
              (α_ _ _ _).symm ≪≫
              whiskerRightIso (α_ P C _ ≪≫ whiskerLeftIso P pc ≪≫ ρ_ P) (𝟙 x)))) I₃ ≪≫
          (α_ E (P ≫ 𝟙 x) I₃ ≪≫ whiskerLeftIso E (α_ P (𝟙 x) I₃))) _ ≪≫
        ρ_ _).symm ≪≫ whiskerLeftIso (E ≫ P ≫ 𝟙 x) κ ≪≫ ρ_ _ =
      whiskerLeftIso E (whiskerLeftIso P (λ_ I₃ ≪≫ ι₃)) := by
  have hν := congrArg Iso.hom hm
  dsimp [whiskerLeftIso, whiskerRightIso] at hν
  subst hS₁ hS₂ hS₃ hnat hnatE
  ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, Iso.trans_hom]
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [hκ, ← hν]
  calc
    _ = 𝟙 _ ⊗≫ (E ≫ P) ◁ Sh.hom ▷ (W ≫ V₁) ⊗≫
          (E ≫ P ≫ C ≫ Q ≫ W) ◁ Ev.hom ⊗≫
          (E ≫ P ≫ C) ◁ t.inv ▷ (Q ≫ W ≫ R ≫ V) ⊗≫
          (E ≫ P ≫ C ≫ T) ◁ q.hom ▷ (W ≫ R ≫ V) ⊗≫
          (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ j.hom ▷ V ⊗≫
          (E ≫ P ≫ C) ◁ m.hom ▷ V ⊗≫
          (E ≫ P ≫ C ≫ X) ◁ t₀.hom ▷ V ⊗≫
          (E ≫ P) ◁ pc.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (E ≫ P) ◁ Sh.hom ▷ (W ≫ V₁) ⊗≫
          (E ≫ P ≫ C) ◁ ((Q ≫ W) ◁ Ev.hom ≫ (𝟙 Q ⊗≫ t.inv ▷ Q ≫ T ◁ q.hom) ▷ W ▷ (R ≫ V)) ⊗≫
          (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ j.hom ▷ V ⊗≫
          (E ≫ P ≫ C) ◁ m.hom ▷ V ⊗≫
          (E ≫ P ≫ C ≫ X) ◁ t₀.hom ▷ V ⊗≫
          (E ≫ P) ◁ pc.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (E ≫ P) ◁ Sh.hom ▷ (W ≫ V₁) ⊗≫
          (E ≫ P ≫ C) ◁ (t.inv ▷ Q ≫ T ◁ q.hom) ▷ (W ≫ V₁) ⊗≫
          (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ Ev.hom ⊗≫
          (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ j.hom ▷ V ⊗≫
          (E ≫ P ≫ C) ◁ m.hom ▷ V ⊗≫
          (E ≫ P ≫ C ≫ X) ◁ t₀.hom ▷ V ⊗≫
          (E ≫ P) ◁ pc.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (E ≫ P) ◁ Sh.hom ▷ (W ≫ V₁) ⊗≫
          (E ≫ P ≫ C) ◁ q.hom ▷ (W ≫ V₁) ⊗≫
          (E ≫ P) ◁ (ι₁.inv ≫ ι₁.hom) ▷ (C ≫ Q' ≫ W ≫ V₁) ⊗≫
          (E ≫ P ≫ C) ◁ t.inv ▷ (Q' ≫ W ≫ V₁) ⊗≫
          (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ Ev.hom ⊗≫
          (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ j.hom ▷ V ⊗≫
          (((E ≫ P) ◁ (𝟙 (C ≫ ((T ≫ Q') ≫ W) ≫ R' ≫ V) ⊗≫ C ◁ m.hom ▷ V ⊗≫
              (C ≫ X) ◁ t₀.hom ▷ V ⊗≫ pc.hom)) ▷ 𝟙 x ≫
            ((E ≫ P) ≫ 𝟙 x) ◁ ι₃.inv) ⊗≫
          (E ≫ P) ◁ ι₃.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange t.inv q.hom, Iso.inv_hom_id]
      calc
        _ = 𝟙 _ ⊗≫ (E ≫ P) ◁ Sh.hom ▷ (W ≫ V₁) ⊗≫
              (E ≫ P ≫ C) ◁ q.hom ▷ (W ≫ V₁) ⊗≫
              (E ≫ P ≫ C) ◁ t.inv ▷ (Q' ≫ W ≫ V₁) ⊗≫
              (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ Ev.hom ⊗≫
              (E ≫ P ≫ C ≫ T ≫ Q' ≫ W) ◁ j.hom ▷ V ⊗≫
              (E ≫ P) ◁ (𝟙 (C ≫ ((T ≫ Q') ≫ W) ≫ R' ≫ V) ⊗≫ C ◁ m.hom ▷ V ⊗≫
                (C ≫ X) ◁ t₀.hom ▷ V ⊗≫ pc.hom) ⊗≫
              (E ≫ P) ◁ (ι₃.inv ≫ ι₃.hom) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

end Canon
