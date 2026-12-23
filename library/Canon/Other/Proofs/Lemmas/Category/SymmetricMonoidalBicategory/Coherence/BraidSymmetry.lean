import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# Symmetries of the braid relation of three factors

The braid relation of three factors can be built from either hexagonator, by (SM5). So it
becomes its mate along the cancellation of opposite exchanges when the last two or the first two
factors are exchanged; this follows from the naturality of the braiding at the syllepsis.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

open HomFunctor in
/-- The braiding squares with two opposite braidings cancel. -/
theorem braidingNat_syllepsis (a b c : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (braidingNat (𝟙 a) (braiding b c)) (braidingNat (𝟙 a) (braiding c b)))
      (BicatSquare.idSides (braiding a (tensorObj b c)))
      ((WeakInverse.tensorLeft a (braidingInverse b c)).unit).inv
      (cancelTensorRight (syllepsis b c).symm a).hom := by
  have h₁ := BicatSquare.isNatural_changeSides
    ((braidingNat (𝟙 a) (braiding b c)).comp (braidingNat (𝟙 a) (braiding c b)))
    (Iso.refl _) (compTensorRight (braiding b c) (braiding c b) a)
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.braidingNat_natural (𝟙 (𝟙 a)) (syllepsis b c).inv
  have h₃ : BicatSquare.IsNatural (braidingNat (𝟙 a) (𝟙 (tensorObj b c)))
      (BicatSquare.idSides (braiding a (tensorObj b c))) (tensorId a (tensorObj b c)).hom
      (tensorId (tensorObj b c) a).hom := by
    have h := congrArg Iso.hom (isTransformation.braidingNat_id (B := M) a (tensorObj b c))
    simp only [BicatSquare.IsNatural]
    simpa using h.symm
  convert h₁.trans ((SwapWord.braidingNat_id_comp (a := a) (braiding b c) (braiding c b)).trans
    (h₂.trans h₃)) using 1
  · simp
  · simp
    erw [tensorHom₂_id, Category.id_comp, ← tensor.map₂_comp_assoc]

/-- The braid relation of three factors with the last two exchanged is a mate of the braid
relation. -/
theorem braidTriple_swap_snd (a b c : M) :
    ((braidTriple a b c).hom ▷ swapHead c b a ⊗≫
        tensorHom (𝟙 a) (braiding b c) ◁ (braidTriple a c b).hom ⊗≫
        ((WeakInverse.tensorLeft a (braidingInverse b c)).unit).inv ▷
          (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ⊗≫
        𝟙 (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c))) =
      𝟙 _ ⊗≫ (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ◁
          (swapHeadInvolution b c a).hom ⊗≫
        𝟙 (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) := by
  have key := braidingNat_syllepsis a b c
  have z := isZigzag_equivalence (associator b c a)
  generalize (WeakInverse.tensorLeft a (braidingInverse b c)).unit = κ at key ⊢
  generalize hρ : cancelTensorRight (syllepsis b c).symm a = ρ at key
  simp only [BicatSquare.IsNatural] at key
  simp only [IsZigzag] at z
  dsimp [whiskerLeftIso, whiskerRightIso] at key z
  dsimp [braidTriple, whiskerLeftIso, whiskerRightIso]
  have key' : (braidingNat (𝟙 a) (braiding b c)).inv ▷ tensorHom (braiding c b) (𝟙 a) ⊗≫
      tensorHom (𝟙 a) (braiding b c) ◁ (braidingNat (𝟙 a) (braiding c b)).inv ⊗≫
      κ.inv ▷ braiding a (tensorObj b c) ⊗≫ 𝟙 (braiding a (tensorObj b c)) =
      𝟙 _ ⊗≫ braiding a (tensorObj b c) ◁ ρ.hom ⊗≫ 𝟙 (braiding a (tensorObj b c)) := calc
    _ = 𝟙 _ ⊗≫ (braidingNat (𝟙 a) (braiding b c)).inv ▷ tensorHom (braiding c b) (𝟙 a) ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁ (braidingNat (𝟙 a) (braiding c b)).inv ⊗≫
          (κ.inv ▷ braiding a (tensorObj b c) ≫ (λ_ (braiding a (tensorObj b c))).hom ≫
            (ρ_ (braiding a (tensorObj b c))).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (braidingNat (𝟙 a) (braiding b c)).inv ▷ tensorHom (braiding c b) (𝟙 a) ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁ ((braidingNat (𝟙 a) (braiding c b)).inv ≫
            (braidingNat (𝟙 a) (braiding c b)).hom) ⊗≫
          (braidingNat (𝟙 a) (braiding b c)).hom ▷ tensorHom (braiding c b) (𝟙 a) ⊗≫
          braiding a (tensorObj b c) ◁ ρ.hom ⊗≫ 𝟙 _ := by rw [key]; bicategory
    _ = 𝟙 _ ⊗≫ ((braidingNat (𝟙 a) (braiding b c)).inv ≫
            (braidingNat (𝟙 a) (braiding b c)).hom) ▷ tensorHom (braiding c b) (𝟙 a) ⊗≫
          braiding a (tensorObj b c) ◁ ρ.hom ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (hexagonExchange a b c).hom ▷ (swapHead b c a ≫ swapHead c b a) ⊗≫
          braiding a (tensorObj b c) ◁ (associator b c a).unit.inv ▷
            (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom ≫ swapHead c b a) ⊗≫
          (braidingNat (𝟙 a) (braiding b c)).inv ▷ ((associator c b a).hom ≫ swapHead c b a) ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁
            (((hexagonExchange a c b).inv ≫ (hexagonExchange a c b).hom) ▷ swapHead c b a) ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁ braiding a (tensorObj c b) ◁
            (associator c b a).unit.inv ▷
              (tensorHom (braiding c b) (𝟙 a) ≫ (associator b c a).hom) ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁
            (braidingNat (𝟙 a) (braiding c b)).inv ▷ (associator b c a).hom ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁ tensorHom (𝟙 a) (braiding c b) ◁
            (hexagonExchange a b c).inv ⊗≫
          κ.inv ▷
            (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (hexagonExchange a b c).hom ▷ (swapHead b c a ≫ swapHead c b a) ⊗≫
          braiding a (tensorObj b c) ◁ (associator b c a).unit.inv ▷
            (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom ≫ swapHead c b a) ⊗≫
          ((braidingNat (𝟙 a) (braiding b c)).inv ▷
              (((associator c b a).hom ≫ (associator c b a).inv) ≫
                tensorHom (braiding c b) (𝟙 a) ≫ (associator b c a).hom) ≫
            (tensorHom (𝟙 a) (braiding b c) ≫ braiding a (tensorObj c b)) ◁
              (associator c b a).unit.inv ▷
                (tensorHom (braiding c b) (𝟙 a) ≫ (associator b c a).hom)) ⊗≫
          tensorHom (𝟙 a) (braiding b c) ◁
            (braidingNat (𝟙 a) (braiding c b)).inv ▷ (associator b c a).hom ⊗≫
          ((tensorHom (𝟙 a) (braiding b c) ≫ tensorHom (𝟙 a) (braiding c b)) ◁
              (hexagonExchange a b c).inv ≫
            κ.inv ▷
              (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c))) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (hexagonExchange a b c).hom ▷ (swapHead b c a ≫ swapHead c b a) ⊗≫
          braiding a (tensorObj b c) ◁ ((associator b c a).unit.inv ▷
            (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom ≫ swapHead c b a) ⊗≫
            tensorHom (braiding b c) (𝟙 a) ◁ (associator c b a).unit.inv ▷
                (tensorHom (braiding c b) (𝟙 a) ≫ (associator b c a).hom)) ⊗≫
          ((braidingNat (𝟙 a) (braiding b c)).inv ▷ tensorHom (braiding c b) (𝟙 a) ⊗≫
            tensorHom (𝟙 a) (braiding b c) ◁ (braidingNat (𝟙 a) (braiding c b)).inv ⊗≫
            κ.inv ▷
              braiding a (tensorObj b c) ⊗≫ 𝟙 (braiding a (tensorObj b c))) ▷
            (associator b c a).hom ⊗≫
          (hexagonExchange a b c).inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange (f := tensorHom (𝟙 a) (braiding b c) ≫ _)]
      bicategory
    _ = 𝟙 _ ⊗≫ (hexagonExchange a b c).hom ▷ (swapHead b c a ≫ swapHead c b a) ⊗≫
          braiding a (tensorObj b c) ◁ ((associator b c a).unit.inv ▷
            (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom ≫ swapHead c b a) ⊗≫
            tensorHom (braiding b c) (𝟙 a) ◁ (associator c b a).unit.inv ▷
                (tensorHom (braiding c b) (𝟙 a) ≫ (associator b c a).hom) ⊗≫
            ρ.hom ▷ (associator b c a).hom ⊗≫
            𝟙 (associator b c a).hom) ⊗≫
          (hexagonExchange a b c).inv ⊗≫ 𝟙 _ := by
      rw [key']; bicategory
    _ = 𝟙 _ ⊗≫ ((hexagonExchange a b c).hom ▷ (swapHead b c a ≫ swapHead c b a) ≫
          (braiding a (tensorObj b c) ≫ (associator b c a).hom) ◁
            (swapHeadInvolution b c a).hom) ⊗≫
          (hexagonExchange a b c).inv ⊗≫ 𝟙 _ := by
      rw [swapHeadInvolution_eq, cancelIso₃, hρ]
      dsimp [whiskerLeftIso, whiskerRightIso]
      symm
      calc
        _ = 𝟙 _ ⊗≫ (hexagonExchange a b c).hom ▷ (swapHead b c a ≫ swapHead c b a) ⊗≫
              braiding a (tensorObj b c) ◁
                (((associator b c a).hom ≫ (associator b c a).inv) ◁
                  (tensorHom (braiding b c) (𝟙 a) ◁ (associator c b a).unit.inv ▷
                    (tensorHom (braiding c b) (𝟙 a) ≫ (associator b c a).hom) ⊗≫
                    ρ.hom ▷ (associator b c a).hom ⊗≫ 𝟙 (associator b c a).hom) ⊗≫
                  ((α_ _ _ _).hom ≫ (associator b c a).hom ◁ (associator b c a).counit.hom ≫
                    (ρ_ _).hom)) ⊗≫
              (hexagonExchange a b c).inv ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (hexagonExchange a b c).hom ▷ (swapHead b c a ≫ swapHead c b a) ⊗≫
              braiding a (tensorObj b c) ◁
                ((((associator b c a).hom ≫ (associator b c a).inv) ◁
                  (tensorHom (braiding b c) (𝟙 a) ◁ (associator c b a).unit.inv ▷
                    (tensorHom (braiding c b) (𝟙 a) ≫ (associator b c a).hom) ⊗≫
                    ρ.hom ▷ (associator b c a).hom ⊗≫ 𝟙 (associator b c a).hom)) ≫
                  (associator b c a).unit.inv ▷ (associator b c a).hom) ⊗≫
              (hexagonExchange a b c).inv ⊗≫ 𝟙 _ := by rw [← z]; bicategory
        _ = _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ◁
            (swapHeadInvolution b c a).hom ⊗≫
          ((hexagonExchange a b c).hom ≫ (hexagonExchange a b c).inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory


open HomFunctor in
/-- The braiding squares with two opposite braidings in the first variable cancel. -/
theorem braidingNat_syllepsis_fst (a b c : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (braidingNat (braiding a b) (𝟙 c)) (braidingNat (braiding b a) (𝟙 c)))
      (BicatSquare.idSides (braiding (tensorObj a b) c))
      (cancelTensorRight (syllepsis a b).symm c).hom
      ((WeakInverse.tensorLeft c (braidingInverse a b)).unit).inv := by
  have h₁ := BicatSquare.isNatural_changeSides
    ((braidingNat (braiding a b) (𝟙 c)).comp (braidingNat (braiding b a) (𝟙 c)))
    (tensorComp (braiding a b) (𝟙 c) (braiding b a) (𝟙 c))
    (tensorComp (𝟙 c) (braiding a b) (𝟙 c) (braiding b a))
  rw [← isTransformation.braidingNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.braidingNat_natural (syllepsis a b).inv (λ_ (𝟙 c)).hom
  have h₃ : BicatSquare.IsNatural (braidingNat (𝟙 (tensorObj a b)) (𝟙 c))
      (BicatSquare.idSides (braiding (tensorObj a b) c)) (tensorId (tensorObj a b) c).hom
      (tensorId c (tensorObj a b)).hom := by
    have h := congrArg Iso.hom (isTransformation.braidingNat_id (B := M) (tensorObj a b) c)
    simp only [BicatSquare.IsNatural]
    simpa using h.symm
  convert h₁.trans (h₂.trans h₃) using 1
  · simp
    erw [← tensor.map₂_comp_assoc]
    simp
  · simp
    erw [← tensor.map₂_comp_assoc]
    simp

/-- An exchange of the last two of three factors followed by an exchange at the front braids the
product of the first two with the last. -/
def swapHeadShift {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
    (a b c : M) :
    tensorHom (𝟙 a) (braiding b c) ≫ swapHead a c b ≅
      (associator a b c).inv ≫ braiding (tensorObj a b) c :=
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (hexagonatorShift a b c).symm

/-- The braid relation of three factors from the other hexagonator. -/
theorem braidTriple_eq (a b c : M) :
    (braidTriple a b c).hom = 𝟙 _ ⊗≫ swapHead a b c ◁ (swapHeadShift b a c).hom ⊗≫
      (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
        (associator b a c).unit.inv ▷ braiding (tensorObj b a) c ⊗≫
      (associator a b c).inv ◁ (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
      (swapHeadShift a b c).inv ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
      𝟙 (tensorHom (𝟙 a) (braiding b c) ≫ swapHead a c b ≫ tensorHom (𝟙 c) (braiding a b)) := by
  have h := SymmetricMonoidalBicategory.sm5 a b c
  simp only [SM5] at h
  have z := isZigzag_equivalence_inv (associator a b c)
  simp only [IsZigzag] at z
  dsimp [whiskerLeftIso, whiskerRightIso] at z
  dsimp [braidTriple, hexagonExchange, swapHeadShift, whiskerLeftIso, whiskerRightIso] at h ⊢
  generalize hexagonatorShift a b c = σ at h ⊢
  generalize hτ : hexagonatorShift b a c = τ
  calc
    _ = 𝟙 _ ⊗≫ (associator a b c).inv ◁ (hexagonatorForward a b c).inv ▷
            ((associator b c a).inv ≫ tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom) ⊗≫
          ((associator a b c).counit.hom ▷ (braiding a (tensorObj b c) ≫ (associator b c a).hom ≫
              (associator b c a).inv ≫ tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom) ≫
            𝟙 _ ◁ (𝟙 _ ⊗≫ braiding a (tensorObj b c) ◁
                (associator b c a).unit.inv ▷
                  (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom) ⊗≫
              (braidingNat (𝟙 a) (braiding b c)).inv ▷ (associator c b a).hom ⊗≫
              tensorHom (𝟙 a) (braiding b c) ◁ (associator a c b).counit.inv ▷
                (braiding a (tensorObj c b) ≫ (associator c b a).hom) ⊗≫
              tensorHom (𝟙 a) (braiding b c) ◁ (associator a c b).inv ◁
                (hexagonatorForward a c b).hom ⊗≫
              𝟙 (tensorHom (𝟙 a) (braiding b c) ≫ (associator a c b).inv ≫
                tensorHom (braiding a c) (𝟙 b) ≫ (associator c a b).hom ≫
                tensorHom (𝟙 c) (braiding a b)))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (associator a b c).inv ◁ (𝟙 (tensorHom (braiding a b) (𝟙 c) ≫
              (associator b a c).hom ≫ tensorHom (𝟙 b) (braiding a c) ≫
              (associator b c a).inv ≫ tensorHom (braiding b c) (𝟙 a) ≫
              (associator c b a).hom) ⊗≫ (hexagonatorForward a b c).inv ▷
              ((associator b c a).inv ≫ tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom) ⊗≫
            (associator a b c).hom ◁ braiding a (tensorObj b c) ◁
              (associator b c a).unit.inv ▷
                (tensorHom (braiding b c) (𝟙 a) ≫ (associator c b a).hom) ⊗≫
            (associator a b c).hom ◁
              (braidingNat (𝟙 a) (braiding b c)).inv ▷ (associator c b a).hom ⊗≫
            (associator a b c).hom ◁ tensorHom (𝟙 a) (braiding b c) ◁
              (associator a c b).counit.inv ▷
                (braiding a (tensorObj c b) ≫ (associator c b a).hom) ⊗≫
            (associator a b c).hom ◁ tensorHom (𝟙 a) (braiding b c) ◁ (associator a c b).inv ◁
              (hexagonatorForward a c b).hom ⊗≫
            𝟙 ((associator a b c).hom ≫ tensorHom (𝟙 a) (braiding b c) ≫
              (associator a c b).inv ≫ tensorHom (braiding a c) (𝟙 b) ≫
              (associator c a b).hom ≫ tensorHom (𝟙 c) (braiding a b))) ⊗≫
          (associator a b c).counit.hom ▷ (tensorHom (𝟙 a) (braiding b c) ≫
              (associator a c b).inv ≫ tensorHom (braiding a c) (𝟙 b) ≫
              (associator c a b).hom ≫ tensorHom (𝟙 c) (braiding a b)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η := (associator a b c).counit.hom)]; bicategory
    _ = 𝟙 _ ⊗≫ (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            ((associator b a c).hom ◁
              (hexagonatorReverse b a c).inv ▷ (associator c b a).hom) ⊗≫
          ((associator a b c).inv ≫ tensorHom (braiding a b) (𝟙 c)) ◁
            ((associator b a c).unit.inv ▷
                (braiding (tensorObj b a) c ≫ (associator c b a).inv ≫ (associator c b a).hom) ≫
              𝟙 _ ◁ braiding (tensorObj b a) c ◁ (associator c b a).counit.hom) ⊗≫
          (associator a b c).inv ◁ (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
          (associator a b c).inv ◁ (associator a b c).unit.hom ▷
            (braiding (tensorObj a b) c ≫ tensorHom (𝟙 c) (braiding a b)) ⊗≫
          (((associator a b c).inv ≫ (associator a b c).hom) ◁
              σ.hom ▷ tensorHom (𝟙 c) (braiding a b) ≫
            (associator a b c).counit.hom ▷ (((tensorHom (𝟙 a) (braiding b c) ≫
                (associator a c b).inv ≫ tensorHom (braiding a c) (𝟙 b)) ≫
              (associator c a b).hom) ≫ tensorHom (𝟙 c) (braiding a b))) ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            (associator b a c).hom ◁
              ((hexagonatorReverse b a c).inv ▷ (associator c b a).hom ⊗≫
                (associator b a c).inv ◁ braiding (tensorObj b a) c ◁
                  (associator c b a).counit.hom) ⊗≫
          (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            (associator b a c).unit.inv ▷ braiding (tensorObj b a) c ⊗≫
          (associator a b c).inv ◁ (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
          ((associator a b c).inv ◁ (associator a b c).unit.hom ⊗≫
            ((associator a b c).counit.hom ▷ (associator a b c).inv ≫
              (λ_ (associator a b c).inv).hom)) ▷
            (braiding (tensorObj a b) c ≫ tensorHom (𝟙 c) (braiding a b)) ⊗≫
          σ.hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (θ := _ ▷ _), ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            (associator b a c).hom ◁
              ((hexagonatorReverse b a c).inv ▷ (associator c b a).hom ⊗≫
                (associator b a c).inv ◁ braiding (tensorObj b a) c ◁
                  (associator c b a).counit.hom) ⊗≫
          (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            (associator b a c).unit.inv ▷ braiding (tensorObj b a) c ⊗≫
          (associator a b c).inv ◁ (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
          ((associator a b c).inv ◁ ((associator a b c).unit.hom ≫
            (associator a b c).unit.inv)) ▷
            (braiding (tensorObj a b) c ≫ tensorHom (𝟙 c) (braiding a b)) ⊗≫
          σ.hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫ 𝟙 _ := by
      rw [z]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      have e : τ.inv = 𝟙 _ ⊗≫
          (hexagonatorReverse b a c).inv ▷ (associator c b a).hom ⊗≫
          (associator b a c).inv ◁ braiding (tensorObj b a) c ◁
            (associator c b a).counit.hom ⊗≫ 𝟙 _ := by
        simp [← hτ, bicategoricalComp, bicategoricalIsoComp]
      rw [e]; bicategory

/-- The braid relation of three factors with the first two exchanged is a mate of the braid
relation. -/
theorem braidTriple_swap_fst (a b c : M) :
    (swapHead b a c ◁ (braidTriple a b c).hom ⊗≫
        (braidTriple b a c).hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
        (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) ◁
          ((WeakInverse.tensorLeft c (braidingInverse b a)).unit).inv ⊗≫
        𝟙 (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a)) =
      𝟙 _ ⊗≫ (swapHeadInvolution b a c).hom ▷
          (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) ⊗≫
        𝟙 (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) := by
  rw [braidTriple_eq a b c, braidTriple_eq b a c, swapHeadInvolution_eq, cancelIso₃]
  have key := braidingNat_syllepsis_fst b a c
  have z := isZigzag_equivalence_inv (associator b a c)
  generalize (WeakInverse.tensorLeft c (braidingInverse b a)).unit = κ at key ⊢
  generalize cancelTensorRight (syllepsis b a).symm c = ρ at key ⊢
  generalize swapHeadShift a b c = σ
  generalize swapHeadShift b a c = τ
  simp only [BicatSquare.IsNatural] at key
  simp only [IsZigzag] at z
  dsimp [whiskerLeftIso, whiskerRightIso] at key z ⊢
  have key' : tensorHom (braiding b a) (𝟙 c) ◁ (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
      (braidingNat (braiding b a) (𝟙 c)).hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
      braiding (tensorObj b a) c ◁ κ.inv ⊗≫ 𝟙 (braiding (tensorObj b a) c) =
      𝟙 _ ⊗≫ ρ.hom ▷ braiding (tensorObj b a) c ⊗≫ 𝟙 (braiding (tensorObj b a) c) := calc
    _ = 𝟙 _ ⊗≫ (((α_ _ _ _).hom ≫
          tensorHom (braiding b a) (𝟙 c) ◁ (braidingNat (braiding a b) (𝟙 c)).hom ≫
          (α_ _ _ _).inv ≫
          (braidingNat (braiding b a) (𝟙 c)).hom ▷ tensorHom (𝟙 c) (braiding a b) ≫
          (α_ _ _ _).hom) ≫ braiding (tensorObj b a) c ◁ κ.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← key]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (swapHead b a c ≫ swapHead a b c) ◁ τ.hom ⊗≫
          swapHead b a c ◁ (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            (associator b a c).unit.inv ▷ braiding (tensorObj b a) c ⊗≫
          swapHead b a c ◁ (associator a b c).inv ◁ (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
          swapHead b a c ◁ (σ.inv ≫ σ.hom) ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
          (associator b a c).inv ◁ tensorHom (braiding b a) (𝟙 c) ◁
            (associator a b c).unit.inv ▷
              (braiding (tensorObj a b) c ≫ tensorHom (𝟙 c) (braiding a b)) ⊗≫
          (associator b a c).inv ◁
            (braidingNat (braiding b a) (𝟙 c)).hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
          (τ.inv ▷ (tensorHom (𝟙 c) (braiding b a) ≫ tensorHom (𝟙 c) (braiding a b)) ≫
            (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) ◁ κ.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (swapHead b a c ≫ swapHead a b c) ◁ τ.hom ⊗≫
          swapHead b a c ◁ (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            (associator b a c).unit.inv ▷ braiding (tensorObj b a) c ⊗≫
          (associator b a c).inv ◁ tensorHom (braiding b a) (𝟙 c) ◁
            (((associator a b c).hom ≫ (associator a b c).inv) ◁
                (braidingNat (braiding a b) (𝟙 c)).hom ≫
              (associator a b c).unit.inv ▷
                (braiding (tensorObj a b) c ≫ tensorHom (𝟙 c) (braiding a b))) ⊗≫
          (associator b a c).inv ◁
            (braidingNat (braiding b a) (𝟙 c)).hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
          ((associator b a c).inv ≫ braiding (tensorObj b a) c) ◁ κ.inv ⊗≫
          τ.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange (η := τ.inv)]; bicategory
    _ = 𝟙 _ ⊗≫ (swapHead b a c ≫ swapHead a b c) ◁ τ.hom ⊗≫
          swapHead b a c ◁ (associator a b c).inv ◁ tensorHom (braiding a b) (𝟙 c) ◁
            (associator b a c).unit.inv ▷ braiding (tensorObj b a) c ⊗≫
          (associator b a c).inv ◁ tensorHom (braiding b a) (𝟙 c) ◁
            (associator a b c).unit.inv ▷
              (tensorHom (braiding a b) (𝟙 c) ≫ braiding (tensorObj b a) c) ⊗≫
          (associator b a c).inv ◁
            (tensorHom (braiding b a) (𝟙 c) ◁ (braidingNat (braiding a b) (𝟙 c)).hom ⊗≫
              (braidingNat (braiding b a) (𝟙 c)).hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
              braiding (tensorObj b a) c ◁ κ.inv ⊗≫ 𝟙 (braiding (tensorObj b a) c)) ⊗≫
          τ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (η := (associator a b c).unit.inv)]; bicategory
    _ = 𝟙 _ ⊗≫ (swapHead b a c ≫ swapHead a b c) ◁ τ.hom ⊗≫
          (associator b a c).inv ◁ tensorHom (braiding b a) (𝟙 c) ◁
            ((((associator a b c).hom ≫ (associator a b c).inv) ◁
                tensorHom (braiding a b) (𝟙 c) ◁ (associator b a c).unit.inv ≫
              (associator a b c).unit.inv ▷ (tensorHom (braiding a b) (𝟙 c) ≫ 𝟙 _)) ▷
                braiding (tensorObj b a) c) ⊗≫
          (associator b a c).inv ◁ ρ.hom ▷ braiding (tensorObj b a) c ⊗≫
          τ.inv ⊗≫ 𝟙 _ := by
      rw [key']; bicategory
    _ = 𝟙 _ ⊗≫ (swapHead b a c ≫ swapHead a b c) ◁ τ.hom ⊗≫
          (associator b a c).inv ◁ (tensorHom (braiding b a) (𝟙 c) ◁
              (associator a b c).unit.inv ▷ (tensorHom (braiding a b) (𝟙 c) ≫
                (associator b a c).hom ≫ (associator b a c).inv) ⊗≫
            ((tensorHom (braiding b a) (𝟙 c) ≫ tensorHom (braiding a b) (𝟙 c)) ◁
                (associator b a c).unit.inv ≫ ρ.hom ▷ 𝟙 _)) ▷ braiding (tensorObj b a) c ⊗≫
          τ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (η := (associator a b c).unit.inv)]; bicategory
    _ = 𝟙 _ ⊗≫ (swapHead b a c ≫ swapHead a b c) ◁ τ.hom ⊗≫
          (associator b a c).inv ◁ (tensorHom (braiding b a) (𝟙 c) ◁
              (associator a b c).unit.inv ▷ (tensorHom (braiding a b) (𝟙 c) ≫
                (associator b a c).hom ≫ (associator b a c).inv) ⊗≫
            ρ.hom ▷ ((associator b a c).hom ≫ (associator b a c).inv)) ▷
              braiding (tensorObj b a) c ⊗≫
          ((α_ _ _ _).hom ≫ (associator b a c).inv ◁ (associator b a c).unit.inv ≫ (ρ_ _).hom) ▷
            braiding (tensorObj b a) c ⊗≫
          τ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (η := ρ.hom)]; bicategory
    _ = 𝟙 _ ⊗≫ ((swapHead b a c ≫ swapHead a b c) ◁ τ.hom ≫
          (𝟙 _ ⊗≫ (associator b a c).inv ◁ (tensorHom (braiding b a) (𝟙 c) ◁
              (associator a b c).unit.inv ▷ (tensorHom (braiding a b) (𝟙 c) ≫
                (associator b a c).hom) ⊗≫
            ρ.hom ▷ (associator b a c).hom) ⊗≫
            (associator b a c).counit.hom ⊗≫ 𝟙 (𝟙 (tensorObj b (tensorObj a c)))) ▷
              ((associator b a c).inv ≫ braiding (tensorObj b a) c)) ⊗≫
          τ.inv ⊗≫ 𝟙 _ := by
      rw [← z]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (swapHead b a c ≫ swapHead a b c) ⊗≫ (associator b a c).inv ◁
        (tensorHom (braiding b a) (𝟙 c) ◁
              (associator a b c).unit.inv ▷ (tensorHom (braiding a b) (𝟙 c) ≫
                (associator b a c).hom) ⊗≫
            ρ.hom ▷ (associator b a c).hom) ⊗≫
            (associator b a c).counit.hom ⊗≫ 𝟙 (𝟙 (tensorObj b (tensorObj a c)))) ▷
              (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) ⊗≫
          (τ.hom ≫ τ.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Canon.SymmetricMonoidalBicategoryData
