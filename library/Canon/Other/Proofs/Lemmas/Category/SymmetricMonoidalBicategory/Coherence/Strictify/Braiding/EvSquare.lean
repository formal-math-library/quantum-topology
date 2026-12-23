import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.CoevSquare

/-!
# The braiding at an evaluation matches a slide

Read in front of a list, an evaluation beside a letter followed by the braiding with the unit is
the removal of the pair behind the letter. The naturality of the braiding at the evaluation
carries it to the two exchanges followed by the removal in front of the letter, and the matching
2-cell between the paths is the slide of the letter past the removed pair, undone.

## Main results

* `SymmetricMonoidalComputad.PathReading.exists_matches_braidingNat_ev`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B]

/-- An inserted inverse slides past a factor: the two readings are natural along the layers of
the slide, undone. -/
theorem isNatural_removal_slide {Q Q' Q₁ R' R'' R₁ R : B} {l : Q ⟶ Q'} {l' : Q' ⟶ Q}
    (η : 𝟙 Q ≅ l ≫ l') (U : R' ≌ R'') {S : Q ⟶ R'} {P : Q' ⟶ R''} (β : P ≅ l' ≫ S ≫ U.hom)
    {F : R' ⟶ R₁} {G : Q ⟶ Q₁} {S₁ : Q₁ ⟶ R₁} (σ : S ≫ F ≅ G ≫ S₁) {lam : R₁ ⟶ R} {v : Q₁ ⟶ R}
    (μ : BicatSquare v lam S₁ (𝟙 R)) {H : Q' ⟶ R} (γ : l' ≫ G ≫ v ≅ H)
    {E : BicatSquare l v G H} (hE : E.hom = 𝟙 _ ⊗≫ η.hom ▷ (G ≫ v) ⊗≫ l ◁ γ.hom) :
    IsNatural (BicatSquare.comp E μ)
      (BicatSquare.comp
        (Iso.refl _ ≪⊗≫ whiskerRightIso η (S ≫ U.hom) ≪⊗≫ whiskerLeftIso l β.symm ≪⊗≫
          Iso.refl (l ≫ P) : BicatSquare l U.hom S P)
        (equivalenceSquare U F lam))
      σ.inv
      (whiskerRightIso γ.symm (𝟙 R) ≪≫
        (BicatSquare.paste
          (whiskerRightIso β U.inv ≪⊗≫ whiskerLeftIso (l' ≫ S) U.unit.symm ≪⊗≫
            Iso.refl (l' ≫ S) : BicatSquare l' U.inv P S)
          (BicatSquare.paste (σ : BicatSquare G F S S₁) μ)).symm).hom := by
  simp only [IsNatural]
  dsimp [equivalenceSquare, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  rw [hE]
  symm
  calc
    _ = 𝟙 _ ⊗≫ G ◁ μ.hom ⊗≫ η.hom ▷ ((G ≫ v) ≫ 𝟙 R) ⊗≫
          l ◁ (γ.hom ≫ γ.inv) ▷ 𝟙 R ⊗≫ l ◁ l' ◁ G ◁ μ.inv ⊗≫ l ◁ l' ◁ σ.inv ▷ lam ⊗≫
          l ◁ l' ◁ S ◁ U.unit.hom ▷ (F ≫ lam) ⊗≫ l ◁ β.inv ▷ (U.inv ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ G ◁ μ.hom ⊗≫ (η.hom ▷ (G ≫ v ≫ 𝟙 R) ≫ (l ≫ l') ◁ (G ◁ μ.inv ⊗≫ σ.inv ▷ lam ⊗≫
          S ◁ U.unit.hom ▷ (F ≫ lam))) ⊗≫ l ◁ β.inv ▷ (U.inv ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (μ.hom ≫ μ.inv) ⊗≫ σ.inv ▷ lam ⊗≫
          S ◁ U.unit.hom ▷ (F ≫ lam) ⊗≫ η.hom ▷ (S ≫ U.hom ≫ U.inv ≫ F ≫ lam) ⊗≫
          l ◁ β.inv ▷ (U.inv ≫ F ≫ lam) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- A slide past a removed pair, read behind the bracketings, is the naturality of the braiding
at the evaluation, undone. -/
theorem isNatural_evHeadSlide (e : tensorObj a b ⟶ unit) (x z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.paste (associatorNatSecond x e z)
          (BicatSquare.tensor (BicatSquare.id (𝟙 x))
            (BicatSquare.equivalenceSquare (associator a b z) (tensorHom e (𝟙 z))
              (leftUnitor z).hom)))
        (BicatSquare.paste (swapHeadSquare x unit z) (swapUnitSquare x z)))
      (BicatSquare.comp
        (BicatSquare.paste (swapHeadSquare x (tensorObj a b) z) (pairInsertSquare x a b z).symm)
        (BicatSquare.paste (associatorNatFirst e x z)
          (BicatSquare.equivalenceSquare (associator a b (tensorObj x z))
            (tensorHom e (𝟙 (tensorObj x z))) (leftUnitor (tensorObj x z)).hom)))
      (BicatSquare.tensor (braidingNat (𝟙 x) e) (BicatSquare.id (𝟙 z))).hom
      ((ρ_ _).hom ≫ (evHeadSlide e x z).inv ≫ (α_ _ _ _).inv) := by
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste]
  refine (isNatural_swapElbowSquare e x z).paste ?_
  have h := BicatSquare.isNatural_removal_slide
    (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit
    (associator a b (tensorObj x z)) (blockExchange x a b z) (swapElbowSquare e x z)
    (swapUnitSquare x z)
    (comp₃TensorLeft x (associator a b z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom)
    (tensor_id_equivalenceSquare x (associator a b z) (tensorHom e (𝟙 z)) (leftUnitor z).hom)
  convert h using 1
  · ext
    unfold pairInsertSquare
    generalize blockExchange x a b z = β,
      (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit = η
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory
  · rw [evHeadSlide_eq]
    simp only [swapPairSquare]
    generalize blockExchange x a b z = β, swapElbowSquare e x z = σ, swapUnitSquare x z = μ,
      comp₃TensorLeft x (associator a b z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom = γ
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- An evaluation behind a letter reads as its removal tensored on the left. -/
theorem isCompatible_id_tensor_ev (x : O) (l : List O) :
    BicatSquare.IsCompatible
      (((id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of x)).tensor
        (ev obj e c)).square l)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatSecond (obj x) e (nest obj l))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
            (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l))
              (tensorHom e (𝟙 (nest obj l)))
              (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom))))
      (chartReadingIso (obj x) (obj a) (obj b) (nest obj l))
      (readingAfterIso (obj x) unit (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom) := by
  let E := BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj l))
    (tensorHom e (𝟙 (nest obj l))) (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom
  have h₁ := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 (obj x)))).tensor
    (BicatSquare.isCompatible_changeEnds
      (associatorReadingIso (obj a) (obj b) (nest obj l)).symm (Iso.refl _)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm E)).symm).changeSides (Iso.refl _)
    (Layers.evalLift obj (ElbowLayer.eval obj e c) x (Layers.single (.of (.ev l)))).symm
  rw [BicatSquare.tensor_id_changeSides, tensorIso_refl, BicatSquare.changeSides_changeSides] at h₁
  have hq : tensorIso (Iso.refl (𝟙 (obj x))) (ρ_ (evHead e (nest obj l))).symm ≪≫
        (Layers.evalLift obj (ElbowLayer.eval obj e c) x (Layers.single (.of (.ev l)))).symm =
      (ρ_ _).symm :=
    tensorIso_rightUnitor_trans_compTensorLeft (obj x) _
  erw [hq, Iso.refl_trans] at h₁
  have h := (isCompatible_id_tensor (ev obj e c) x l).trans
    (h₁.pasteLeft (associatorNatSecond (obj x) e (nest obj l)))
  have e' : BicatSquare.paste (associatorNatSecond (obj x) e (nest obj l))
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) E)) =
      BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatSecond (obj x) e (nest obj l))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) E)) := by
    rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  erw [e'] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingAfterIso, chartReadingIso, whiskerLeftIso, tensorIso_refl]

/-- An evaluation in front of a letter reads as the removal in front of it. -/
theorem isCompatible_ev_tensor_id (x : O) (l : List O) :
    BicatSquare.IsCompatible
      (((ev obj e c).tensor
        (id (G := ElbowLayer a b) (layerHom := ElbowLayer.eval obj e c) (.of x))).square l)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatFirst e (obj x) (nest obj l))
          (BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj (x :: l)))
            (tensorHom e (𝟙 (nest obj (x :: l))))
            (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l))).hom)))
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj a) (obj b)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj a) (obj b) (nest obj (x :: l))))
      (readingBesideIso unit (obj x) (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l))).hom) := by
  let E := BicatSquare.equivalenceSquare (associator (obj a) (obj b) (nest obj (x :: l)))
    (tensorHom e (𝟙 (nest obj (x :: l))))
    (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l))).hom
  have h := (isCompatible_tensor_id (ev obj e c) x l).trans
    ((BicatSquare.isCompatible_changeEnds
      (associatorReadingIso (obj a) (obj b) (nest obj (x :: l))).symm (Iso.refl _)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm E)).symm.pasteLeft
      (associatorNatFirst e (obj x) (nest obj l)))
  have ht := LayerReading.isNatural_tensorPathSquare_nil ((ev obj e c).square (x :: l))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  rw [← ht.eq_of_id] at h
  have e' : BicatSquare.paste (associatorNatFirst e (obj x) (nest obj l))
        (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm E) =
      BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatFirst e (obj x) (nest obj l)) E) := by
    rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  rw [e'] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h <;>
    ext <;> simp [readingBesideIso, whiskerLeftIso]

variable {P : ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'},
    (p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) → Prop}

/-- The naturality of the braiding of a letter at an evaluation matches the slide of the letter
past the removed pair, undone. -/
theorem exists_matches_braidingNat_ev
    (h : IsLayerCongruence (obj := obj) (hom := ElbowLayer.eval obj e c) P)
    (hsl : ∀ (x : O) (L : List O),
      P (p := Layers.cons (.swap x a (b :: L))
            (.cons (.cons a (.swap x b L)) (.single (.of (.ev (x :: L))))))
        (q := Layers.single (.cons x (.of (.ev L))))
        (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ evHeadSlide e (obj x) (nest obj L) ≪≫
          (ρ_ _).symm))
    (x : O) (l : List O) :
    ∃ m : ((((id (.of x)).tensor (ev obj e c)).comp
          (braidReading (.of x) .unit)).path l).eval obj (ElbowLayer.eval obj e c) ≅
        (((braidReading (.of x) (.tensor (.of a) (.of b))).comp
          ((ev obj e c).tensor (id (.of x)))).path l).eval obj (ElbowLayer.eval obj e c),
      P m ∧ BicatSquare.IsNatural
        ((((id (.of x)).tensor (ev obj e c)).comp (braidReading (.of x) .unit)).square l)
        (((braidReading (.of x) (.tensor (.of a) (.of b))).comp
          ((ev obj e c).tensor (id (.of x)))).square l)
        (tensorHom₂ (braidingNat (𝟙 (obj x)) e).hom (𝟙 (𝟙 (nest obj l)))) m.hom := by
  refine ⟨_, h.symm (hsl x l), ?_⟩
  have hS := ((isCompatible_id_tensor_ev (e := e) (c := c) x l).comp
    (isCompatible_braidReading_unit (G := ElbowLayer a b)
      (layerHom := ElbowLayer.eval obj e c) x l)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj (ElbowLayer.eval obj e c)
      (Layers.single (.cons x (.of (.ev l)))) (.nil _)).symm
  have hT := ((isCompatible_braidReading_pair (G := ElbowLayer a b)
      (layerHom := ElbowLayer.eval obj e c) x a b l).comp
    (isCompatible_ev_tensor_id (e := e) (c := c) x l)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj (ElbowLayer.eval obj e c)
      (.cons (.swap x a (b :: l)) (.single (.cons a (.swap x b l))))
      (Layers.single (.of (.ev (x :: l))))).symm
  refine BicatSquare.IsNatural.congr hS.symm hT.symm ?_
  have k := BicatSquare.IsNatural.comp_changeSides_left
    (isNatural_evHeadSlide e (obj x) (nest obj l))
    (e₁ := (ρ_ (tensorHom (𝟙 (obj x)) (evHead e (nest obj l)))).symm)
    (e₂ := Iso.refl _)
    (e₁' := whiskerLeftIso _ (ρ_ _).symm) (e₂' := (ρ_ (evHead e (nest obj (x :: l)))).symm)
    (C := compTensorRight _ _ (nest obj l)) (C' := compTensorRight _ _ (nest obj l))
    (E := (Layers.evalAppend obj (ElbowLayer.eval obj e c)
      (Layers.single (.cons x (.of (.ev l)))) (.nil (x :: l))).symm)
    (E' := (Layers.evalAppend obj (ElbowLayer.eval obj e c)
      (.cons (.swap x a (b :: l)) (.single (.cons a (.swap x b l))))
      (Layers.single (.of (.ev (x :: l))))).symm)
    (p' := tensorHom₂ (braidingNat (𝟙 (obj x)) e).hom (𝟙 (𝟙 (nest obj l))))
    (q' := (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
      evHeadSlide e (obj x) (nest obj l) ≪≫ (ρ_ _).symm).symm.hom) ?_ ?_
  · rw [BicatSquare.changeSides_refl] at k
    exact k
  · change (_ ≫ tensorHom₂ _ _) = (_ ≫ _ ≫ _) ≫ _
    simp [compTensorRight, tensorHom₂, ← PrelaxFunctor.map₂_comp, unitors_equal]
  · dsimp [Layers.evalAppend, Layers.eval, Layers.single, Layer.eval, ElbowLayer.eval, nest,
      whiskerLeftIso, whiskerRightIso]
    generalize evHeadSlide e (obj x) (nest obj l) = σ
    bicategory

end SymmetricMonoidalComputad.PathReading

end Canon
