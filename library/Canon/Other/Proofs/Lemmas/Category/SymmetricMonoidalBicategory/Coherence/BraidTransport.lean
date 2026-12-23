import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Mate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidSymmetry
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeChart

/-!
# Symmetries of the braid relation between exchanges

The braid relation between exchanges is carried from that of three factors along the bracketing
with a further factor. The cancellation of exchanges to the right of a factor is carried along it
too, so the symmetries of the braid relation of three factors pass to the one between exchanges.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'}
  {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'}

/-- When one side has an inverse, naturality determines the second 2-cell by the first. -/
theorem IsNatural.right_unique {u₀ : b ⟶ a} (i : u₀ ≫ u ≅ 𝟙 b) {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ⟶ f₁} {q q' : g ⟶ g₁} (h : IsNatural s t p q)
    (h' : IsNatural s t p q') : q = q' :=
  whiskerLeft_injective_of_iso i ((cancel_epi s.hom).1 (h.symm.trans h'))

end BicatSquare

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A cancellation tensored on the left. -/
abbrev cancelTensorLeft {a b : M} (c : M) {f : a ⟶ b} {g : b ⟶ a} (p : f ≫ g ≅ 𝟙 a) :
    tensorHom (𝟙 c) f ≫ tensorHom (𝟙 c) g ≅ 𝟙 (tensorObj c a) :=
  compTensorLeft c f g ≪≫ tensorIso (Iso.refl _) p ≪≫ tensorId c a

/-- The square of the associator in its second variable respects cancellations. -/
theorem associatorNatSecond_cancel (a : M) {b b' : M} {f : b ⟶ b'} {g : b' ⟶ b}
    (p : f ≫ g ≅ 𝟙 b) (d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := (associator a b d).hom) (v := (associator a b' d).hom)
        (w := (associator a b d).hom) (associatorNatSecond a f d) (associatorNatSecond a g d))
      (BicatSquare.idSides (associator a b d).hom)
      (cancelTensorRight (cancelTensorLeft a p) d).hom
      (cancelTensorLeft a (cancelTensorRight p d)).hom := by
  have h₁ := BicatSquare.isNatural_changeSides
    ((associatorNat (𝟙 a) f (𝟙 d)).comp (associatorNat (𝟙 a) g (𝟙 d)))
    (tensorComp (tensorHom (𝟙 a) f) (𝟙 d) (tensorHom (𝟙 a) g) (𝟙 d) ≪≫
      tensorIso (tensorComp (𝟙 a) f (𝟙 a) g) (Iso.refl _))
    (tensorComp (𝟙 a) (tensorHom f (𝟙 d)) (𝟙 a) (tensorHom g (𝟙 d)) ≪≫
      tensorIso (Iso.refl _) (tensorComp f (𝟙 d) g (𝟙 d)))
  rw [← isTransformation.associatorNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.associatorNat_natural (λ_ (𝟙 a)).hom p.hom (λ_ (𝟙 d)).hom
  have h₃ := BicatSquare.isNatural_changeSides (BicatSquare.idSides (associator a b d).hom)
    (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) d).symm
    (tensorIso (Iso.refl _) (tensorId b d) ≪≫ tensorId a (tensorObj b d)).symm
  rw [← isTransformation.associatorNat_id'] at h₃
  convert h₁.trans (h₂.trans h₃.inv_cells) using 1
  · simp
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
    erw [← HomFunctor.tensorHom₂_comp, ← tensor.map₂_comp_assoc]
    simp
  · simp
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
    erw [← HomFunctor.tensorHom₂_comp, ← tensor.map₂_comp_assoc]
    simp

variable (a b c d : M)

/-- The inner square of an exchange past a further factor respects cancellations. -/
theorem exchangeSquare_cancel :
    BicatSquare.IsNatural
      (BicatSquare.comp
        ((λ_ _).symm ≪≫ whiskerRightIso (associator a b c).unit _ ≪≫ α_ _ _ _ :
          BicatSquare (associator a b c).hom (associator b a c).hom
            (tensorHom (braiding a b) (𝟙 c)) (swapHead a b c))
        ((λ_ _).symm ≪≫ whiskerRightIso (associator b a c).unit _ ≪≫ α_ _ _ _ :
          BicatSquare (associator b a c).hom (associator a b c).hom
            (tensorHom (braiding b a) (𝟙 c)) (swapHead b a c)))
      (BicatSquare.idSides (associator a b c).hom)
      (cancelTensorRight (syllepsis a b).symm c).hom (swapHeadInvolution a b c).hom := by
  have z := isZigzag_equivalence (associator a b c)
  rw [swapHeadInvolution_eq, cancelIso₃]
  generalize cancelTensorRight (syllepsis a b).symm c = ρ
  simp only [IsZigzag] at z
  simp only [BicatSquare.IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso] at z ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (braiding a b) (𝟙 c) ◁ (associator b a c).unit.hom ▷
            (tensorHom (braiding b a) (𝟙 c) ≫ (associator a b c).hom) ⊗≫
          ((associator a b c).unit.hom ▷ (tensorHom (braiding a b) (𝟙 c) ≫
              ((associator b a c).hom ≫ (associator b a c).inv) ≫
              tensorHom (braiding b a) (𝟙 c) ≫ (associator a b c).hom) ≫
            ((associator a b c).hom ≫ (associator a b c).inv) ◁
              (tensorHom (braiding a b) (𝟙 c) ◁ (associator b a c).unit.inv ▷
                  (tensorHom (braiding b a) (𝟙 c) ≫ (associator a b c).hom) ⊗≫
                ρ.hom ▷ (associator a b c).hom ⊗≫ 𝟙 (associator a b c).hom)) ⊗≫
          ((α_ _ _ _).hom ≫ (associator a b c).hom ◁ (associator a b c).counit.hom ≫
            (ρ_ _).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (braiding a b) (𝟙 c) ◁
            (((associator b a c).unit.hom ≫ (associator b a c).unit.inv) ▷
              (tensorHom (braiding b a) (𝟙 c) ≫ (associator a b c).hom)) ⊗≫
          ρ.hom ▷ (associator a b c).hom ⊗≫
          ((associator a b c).unit.hom ▷ (associator a b c).hom ≫
            ((associator a b c).unit.inv ▷ (associator a b c).hom ≫ (λ_ _).hom)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η := (associator a b c).unit.hom), ← z]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, hom_inv_whiskerRight_assoc]; bicategory

/-- Two opposite exchanges of the last two of three factors past a further factor cancel. -/
theorem chartTripleTail_involution :
    BicatSquare.IsNatural
      (BicatSquare.comp (chartTripleTail a b c d) (chartTripleTail a c b d))
      (BicatSquare.idSides (chartTriple a b c d))
      (cancelTensorRight (cancelTensorLeft a (syllepsis b c).symm) d).hom
      (cancelTensorLeft a (swapHeadInvolution b c d)).hom := by
  have k₂ := BicatSquare.isNatural_changeSides
    (BicatSquare.comp
      (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        ((λ_ _).symm ≪≫ whiskerRightIso (associator b c d).unit _ ≪≫ α_ _ _ _ :
          BicatSquare (associator b c d).hom (associator c b d).hom
            (tensorHom (braiding b c) (𝟙 d)) (swapHead b c d)))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        ((λ_ _).symm ≪≫ whiskerRightIso (associator c b d).unit _ ≪≫ α_ _ _ _ :
          BicatSquare (associator c b d).hom (associator b c d).hom
            (tensorHom (braiding c b) (𝟙 d)) (swapHead c b d))))
    (tensorComp (𝟙 a) _ (𝟙 a) _) (tensorComp (𝟙 a) _ (𝟙 a) _)
  rw [← BicatSquare.tensor_comp, BicatSquare.id_comp] at k₂
  have k₃ := k₂.trans ((BicatSquare.isNatural_id (λ_ (𝟙 a)).hom).tensor
    (exchangeSquare_cancel b c d))
  have k₄ := BicatSquare.isNatural_changeSides
    (BicatSquare.idSides (tensorHom (𝟙 a) (associator b c d).hom))
    (tensorId a (tensorObj (tensorObj b c) d)).symm (tensorId a (tensorObj b (tensorObj c d))).symm
  rw [← BicatSquare.tensor_idSides, ← BicatSquare.id_id] at k₄
  have k₅ := k₃.trans k₄.inv_cells
  have k := associatorNatSecond_cancel a (syllepsis b c).symm d
  have k₆ : BicatSquare.IsNatural _ _ _ (cancelTensorLeft a (swapHeadInvolution b c d)).hom :=
    k.paste (r := (cancelTensorLeft a (swapHeadInvolution b c d)).hom) (by
      convert k₅ using 1
      · simp
        erw [← tensor.map₂_comp_assoc]
        simp
      · simp
        erw [← tensor.map₂_comp_assoc]
        simp)
  rw [BicatSquare.comp_paste, BicatSquare.paste_idSides] at k₆
  exact k₆

/-- The braid relation between exchanges is natural to that of three factors. -/
theorem swapHeadBraid_transport :
    BicatSquare.IsNatural
      ((chartTripleHead a b c d).comp ((chartTripleTail b a c d).comp (chartTripleHead b c a d)))
      ((chartTripleTail a b c d).comp ((chartTripleHead a c b d).comp (chartTripleTail c a b d)))
      (comp₃TensorRight _ _ _ d ≪≫ tensorIso (braidTriple a b c) (Iso.refl _) ≪≫
        (comp₃TensorRight _ _ _ d).symm).hom
      (swapHeadBraid a b c d).hom := by
  have k := BicatSquare.isNatural_transport (chartTripleInverse a b c d)
    (chartTripleBraidLeft a b c d) (chartTripleBraidRight a b c d)
    (tensorIso (braidTriple a b c) (Iso.refl _))
  convert (BicatSquare.isNatural_changeSides
      ((chartTripleHead a b c d).comp ((chartTripleTail b a c d).comp (chartTripleHead b c a d)))
      (comp₃TensorRight _ _ _ d) (Iso.refl _)).trans
    (k.trans (BicatSquare.isNatural_changeSides
      ((chartTripleTail a b c d).comp ((chartTripleHead a c b d).comp (chartTripleTail c a b d)))
      (comp₃TensorRight _ _ _ d) (Iso.refl _)).inv_cells) using 1
  all_goals simp [swapHeadBraid]

/-- The braid relation between exchanges with the first two factors exchanged is a mate of the
braid relation. -/
theorem swapHeadBraid_swap_fst :
    (swapHead b a (tensorObj c d) ◁ (swapHeadBraid a b c d).hom ⊗≫
        (swapHeadBraid b a c d).hom ▷ tensorHom (𝟙 c) (swapHead a b d) ⊗≫
        (tensorHom (𝟙 b) (swapHead a c d) ≫ swapHead b c (tensorObj a d)) ◁
          (cancelTensorLeft c (swapHeadInvolution b a d)).hom ⊗≫
        𝟙 (tensorHom (𝟙 b) (swapHead a c d) ≫ swapHead b c (tensorObj a d))) =
      𝟙 _ ⊗≫ (swapHeadInvolution b a (tensorObj c d)).hom ▷
          (tensorHom (𝟙 b) (swapHead a c d) ≫ swapHead b c (tensorObj a d)) ⊗≫
        𝟙 (tensorHom (𝟙 b) (swapHead a c d) ≫ swapHead b c (tensorObj a d)) := by
  have k₀ := BicatSquare.isNatural_refl (chartTripleHead b a c d)
  have kT := BicatSquare.isNatural_refl (chartTripleTail b a c d)
  have kH := BicatSquare.isNatural_refl (chartTripleHead b c a d)
  have kC := BicatSquare.isNatural_refl (chartTripleTail c a b d)
  have K := (k₀.comp (swapHeadBraid_transport a b c d)).trans
    (((k₀.comp (BicatSquare.isNatural_comp_assoc (chartTripleTail a b c d)
        (chartTripleHead a c b d) (chartTripleTail c a b d)).inv_cells).trans
      (BicatSquare.isNatural_comp_assoc (chartTripleHead b a c d)
        ((chartTripleTail a b c d).comp (chartTripleHead a c b d))
        (chartTripleTail c a b d)).inv_cells).trans
    (((swapHeadBraid_transport b a c d).comp kC).trans
      ((BicatSquare.isNatural_comp_assoc (chartTripleTail b a c d)
        ((chartTripleHead b c a d).comp (chartTripleTail c b a d))
        (chartTripleTail c a b d)).trans
      ((kT.comp ((BicatSquare.isNatural_comp_assoc (chartTripleHead b c a d)
          (chartTripleTail c b a d) (chartTripleTail c a b d)).trans
        ((kH.comp (chartTripleTail_involution c b a d)).trans
          (BicatSquare.isNatural_comp_idSides (chartTripleHead b c a d)))))))))
  have K' := (BicatSquare.isNatural_comp_assoc (chartTripleHead b a c d)
      (chartTripleHead a b c d)
      ((chartTripleTail b a c d).comp (chartTripleHead b c a d))).inv_cells.trans
    (((chartTripleHead_involution b a c d).comp (kT.comp kH)).trans
      (BicatSquare.isNatural_idSides_comp _))
  have h₀ : swapHead b a c ◁ (braidTriple a b c).hom ⊗≫
      (braidTriple b a c).hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
      (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) ◁
        (cancelTensorLeft c (syllepsis b a).symm).hom ⊗≫
      𝟙 (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) =
    𝟙 _ ⊗≫ (swapHeadInvolution b a c).hom ▷
        (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) ⊗≫
      𝟙 (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) := by
    convert braidTriple_swap_fst a b c using 6
    all_goals simp
  have h := map₂_mate_first (SymmetricMonoidalHomomorphism.rightTensoring d)
    (braidTriple a b c) (braidTriple b a c) (swapHeadInvolution b a c)
    (cancelTensorLeft c (syllepsis b a).symm) (by
      generalize braidTriple a b c = B at h₀ ⊢
      generalize braidTriple b a c = B' at h₀ ⊢
      generalize swapHeadInvolution b a c = e at h₀ ⊢
      generalize cancelTensorLeft c (syllepsis b a).symm = n at h₀ ⊢
      calc
        _ = 𝟙 _ ⊗≫ (swapHead b a c ◁ B.hom ⊗≫ B'.hom ▷ tensorHom (𝟙 c) (braiding a b) ⊗≫
              (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a) ◁ n.hom ⊗≫
              𝟙 (tensorHom (𝟙 b) (braiding a c) ≫ swapHead b c a)) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [h₀]; bicategory)
  rw [rightTensoring_mapId, rightTensoring_mapId] at h
  generalize hβ : comp₃TensorRight (swapHead a b c) _ _ d ≪≫
    tensorIso (braidTriple a b c) (Iso.refl _) ≪≫ (comp₃TensorRight _ _ _ d).symm = β at K
  generalize hβ' : comp₃TensorRight (swapHead b a c) _ _ d ≪≫
    tensorIso (braidTriple b a c) (Iso.refl _) ≪≫ (comp₃TensorRight _ _ _ d).symm = β' at K
  generalize hν : cancelTensorRight (cancelTensorLeft c (syllepsis b a).symm) d = ν at K
  generalize he : cancelTensorRight (swapHeadInvolution b a c) d = ε at K'
  let S' := tensorHom (swapHead b a c) (𝟙 d)
  let X := tensorHom (tensorHom (𝟙 c) (braiding a b)) (𝟙 d)
  let W := tensorHom (tensorHom (𝟙 b) (braiding a c)) (𝟙 d) ≫ tensorHom (swapHead b c a) (𝟙 d)
  have h' : S' ◁ β.hom ⊗≫ β'.hom ▷ X ⊗≫ W ◁ ν.hom ⊗≫ 𝟙 W = 𝟙 _ ⊗≫ ε.hom ▷ W ⊗≫ 𝟙 W := by
    subst hβ hβ' hν he
    exact h
  generalize cancelTensorLeft c (swapHeadInvolution b a d) = ν₄ at K ⊢
  generalize swapHeadInvolution b a (tensorObj c d) = ε₄ at K' ⊢
  have e := BicatSquare.IsNatural.right_unique (chartTripleInverse b a c d).counit K
    (by
      convert K' using 1
      symm
      calc
        _ = 𝟙 _ ⊗≫ (ε.hom ▷ W) ⊗≫ 𝟙 W := by simp only [W]; bicategory
        _ = _ := by rw [← h']; simp only [S', X, W]; bicategory)
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙 (swapHead b a (tensorObj c d)) ▷
              (swapHead a b (tensorObj c d) ≫
                tensorHom (𝟙 b) (swapHead a c d) ≫ swapHead b c (tensorObj a d)) ≫
            swapHead b a (tensorObj c d) ◁ (swapHeadBraid a b c d).hom) ≫
          ((𝟙 (swapHead b a (tensorObj c d)) ▷
                  (tensorHom (𝟙 a) (swapHead b c d) ≫ swapHead a c (tensorObj b d) ≫
                    tensorHom (𝟙 c) (swapHead a b d)) ≫
                swapHead b a (tensorObj c d) ◁ (α_ _ _ _).inv) ≫
              (α_ _ _ _).inv) ≫
            ((swapHeadBraid b a c d).hom ▷ tensorHom (𝟙 c) (swapHead a b d) ≫
                (tensorHom (𝟙 b) (swapHead a c d) ≫ swapHead b c (tensorObj a d) ≫
                  tensorHom (𝟙 c) (swapHead b a d)) ◁
                  𝟙 (tensorHom (𝟙 c) (swapHead a b d))) ≫
              (α_ _ _ _).hom ≫
                𝟙 (tensorHom (𝟙 b) (swapHead a c d)) ▷
                    ((swapHead b c (tensorObj a d) ≫ tensorHom (𝟙 c) (swapHead b a d)) ≫
                      tensorHom (𝟙 c) (swapHead a b d)) ≫
                  tensorHom (𝟙 b) (swapHead a c d) ◁
                    ((α_ _ _ _).hom ≫
                      (𝟙 (swapHead b c (tensorObj a d)) ▷
                            (tensorHom (𝟙 c) (swapHead b a d) ≫
                              tensorHom (𝟙 c) (swapHead a b d)) ≫
                          swapHead b c (tensorObj a d) ◁ ν₄.hom) ≫
                        (ρ_ (swapHead b c (tensorObj a d))).hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [e]; bicategory

/-- The braid relation between exchanges with the last two factors exchanged is a mate of the
braid relation. -/
theorem swapHeadBraid_swap_snd :
    ((swapHeadBraid a b c d).hom ▷ swapHead c b (tensorObj a d) ⊗≫
        tensorHom (𝟙 a) (swapHead b c d) ◁ (swapHeadBraid a c b d).hom ⊗≫
        (cancelTensorLeft a (swapHeadInvolution b c d)).hom ▷
          (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d)) ⊗≫
        𝟙 (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d))) =
      𝟙 _ ⊗≫ (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d)) ◁
          (swapHeadInvolution b c (tensorObj a d)).hom ⊗≫
        𝟙 (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d)) := by
  have kh := BicatSquare.isNatural_refl (chartTripleHead a b c d)
  have kT := BicatSquare.isNatural_refl (chartTripleTail b a c d)
  have kC := BicatSquare.isNatural_refl (chartTripleTail a b c d)
  have kH := BicatSquare.isNatural_refl (chartTripleHead c b a d)
  have K := ((swapHeadBraid_transport a b c d).comp kH).trans
    (((BicatSquare.isNatural_comp_assoc (chartTripleTail a b c d)
        ((chartTripleHead a c b d).comp (chartTripleTail c a b d))
        (chartTripleHead c b a d)).trans
      (kC.comp (BicatSquare.isNatural_comp_assoc (chartTripleHead a c b d)
        (chartTripleTail c a b d) (chartTripleHead c b a d)))).trans
    ((kC.comp (swapHeadBraid_transport a c b d)).trans
      ((BicatSquare.isNatural_comp_assoc (chartTripleTail a b c d) (chartTripleTail a c b d)
          ((chartTripleHead a b c d).comp (chartTripleTail b a c d))).inv_cells.trans
        (((chartTripleTail_involution a b c d).comp (kh.comp kT)).trans
          (BicatSquare.isNatural_idSides_comp _)))))
  have K' := (BicatSquare.isNatural_comp_assoc (chartTripleHead a b c d)
      ((chartTripleTail b a c d).comp (chartTripleHead b c a d))
      (chartTripleHead c b a d)).trans
    ((kh.comp ((BicatSquare.isNatural_comp_assoc (chartTripleTail b a c d)
        (chartTripleHead b c a d) (chartTripleHead c b a d)).trans
      ((kT.comp (chartTripleHead_involution b c a d)).trans
        (BicatSquare.isNatural_comp_idSides (chartTripleTail b a c d))))))
  have h₀ : (braidTriple a b c).hom ▷ swapHead c b a ⊗≫
      tensorHom (𝟙 a) (braiding b c) ◁ (braidTriple a c b).hom ⊗≫
      (cancelTensorLeft a (syllepsis b c).symm).hom ▷
        (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ⊗≫
      𝟙 (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) =
    𝟙 _ ⊗≫ (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ◁
        (swapHeadInvolution b c a).hom ⊗≫
      𝟙 (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) := by
    convert braidTriple_swap_snd a b c using 6
    all_goals simp
  have h := map₂_mate_last (SymmetricMonoidalHomomorphism.rightTensoring d)
    (braidTriple a b c) (braidTriple a c b) (cancelTensorLeft a (syllepsis b c).symm)
    (swapHeadInvolution b c a) (by
      generalize braidTriple a b c = B at h₀ ⊢
      generalize braidTriple a c b = B' at h₀ ⊢
      generalize swapHeadInvolution b c a = e at h₀ ⊢
      generalize cancelTensorLeft a (syllepsis b c).symm = n at h₀ ⊢
      calc
        _ = 𝟙 _ ⊗≫ (B.hom ▷ swapHead c b a ⊗≫
              tensorHom (𝟙 a) (braiding b c) ◁ B'.hom ⊗≫
              n.hom ▷ (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c)) ⊗≫
              𝟙 (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c))) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [h₀]; bicategory)
  rw [rightTensoring_mapId, rightTensoring_mapId] at h
  generalize hβ : comp₃TensorRight (swapHead a b c) _ _ d ≪≫
    tensorIso (braidTriple a b c) (Iso.refl _) ≪≫ (comp₃TensorRight _ _ _ d).symm = β at K
  generalize hβ' : comp₃TensorRight (swapHead a c b) _ _ d ≪≫
    tensorIso (braidTriple a c b) (Iso.refl _) ≪≫ (comp₃TensorRight _ _ _ d).symm = β' at K
  generalize hν : cancelTensorRight (cancelTensorLeft a (syllepsis b c).symm) d = ν at K
  generalize he : cancelTensorRight (swapHeadInvolution b c a) d = ε at K'
  let S' := tensorHom (swapHead c b a) (𝟙 d)
  let X := tensorHom (tensorHom (𝟙 a) (braiding b c)) (𝟙 d)
  let W := tensorHom (swapHead a b c) (𝟙 d) ≫ tensorHom (tensorHom (𝟙 b) (braiding a c)) (𝟙 d)
  have h' : β.hom ▷ S' ⊗≫ X ◁ β'.hom ⊗≫ ν.hom ▷ W ⊗≫ 𝟙 W = 𝟙 _ ⊗≫ W ◁ ε.hom ⊗≫ 𝟙 W := by
    subst hβ hβ' hν he
    exact h
  generalize cancelTensorLeft a (swapHeadInvolution b c d) = ν₄ at K ⊢
  generalize swapHeadInvolution b c (tensorObj a d) = ε₄ at K' ⊢
  have e := BicatSquare.IsNatural.right_unique (chartTripleInverse a b c d).counit K
    (by
      convert K' using 1
      symm
      calc
        _ = 𝟙 _ ⊗≫ (W ◁ ε.hom) ⊗≫ 𝟙 W := by simp only [W]; bicategory
        _ = _ := by rw [← h']; simp only [S', X, W]; bicategory)
  calc
    _ = 𝟙 _ ⊗≫ (((swapHeadBraid a b c d).hom ▷ swapHead c b (tensorObj a d) ≫
            (tensorHom (𝟙 a) (swapHead b c d) ≫ swapHead a c (tensorObj b d) ≫
              tensorHom (𝟙 c) (swapHead a b d)) ◁ 𝟙 (swapHead c b (tensorObj a d))) ≫
          ((α_ _ _ _).hom ≫
              𝟙 (tensorHom (𝟙 a) (swapHead b c d)) ▷
                  ((swapHead a c (tensorObj b d) ≫ tensorHom (𝟙 c) (swapHead a b d)) ≫
                    swapHead c b (tensorObj a d)) ≫
                tensorHom (𝟙 a) (swapHead b c d) ◁ (α_ _ _ _).hom) ≫
            (𝟙 (tensorHom (𝟙 a) (swapHead b c d)) ▷
                  (swapHead a c (tensorObj b d) ≫ tensorHom (𝟙 c) (swapHead a b d) ≫
                    swapHead c b (tensorObj a d)) ≫
                tensorHom (𝟙 a) (swapHead b c d) ◁ (swapHeadBraid a c b d).hom) ≫
              (α_ _ _ _).inv ≫
                (ν₄.hom ▷ (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d)) ≫
                    𝟙 (tensorObj a (tensorObj b (tensorObj c d))) ◁
                      (𝟙 (swapHead a b (tensorObj c d)) ▷ tensorHom (𝟙 b) (swapHead a c d) ≫
                        swapHead a b (tensorObj c d) ◁ 𝟙 (tensorHom (𝟙 b) (swapHead a c d)))) ≫
                  (λ_ (swapHead a b (tensorObj c d) ≫
                    tensorHom (𝟙 b) (swapHead a c d))).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [e]; bicategory

end SymmetricMonoidalBicategoryData

end Canon
