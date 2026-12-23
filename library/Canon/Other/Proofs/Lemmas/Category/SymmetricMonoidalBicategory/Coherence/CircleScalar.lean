import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CircleScalarNat
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CircleSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CircleNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ScalarPassageUnit

/-!
# A circle is the action of the composite of its elbows

The reading of a circle as an action takes slides to slides, so an inserted pair passes a circle by
sliding both members past it, once the unit passes a product as it passes its factors.

## Main results

* `circleSlide_eq_scalarSlide`: slides correspond.
* `coevHeadNat_circleSlideTwice`: an inserted pair passes a circle.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- The exchanges with the product of an inserted and removed pair cancel. -/
theorem pairInsertSquare_swapPairSquare (x a b z : M) :
    (λ_ (swapHead x (tensorObj a b) z)).inv ≫
      (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.hom ▷
        swapHead x (tensorObj a b) z ≫ (α_ _ _ _).hom ≫
      tensorHom (𝟙 x) (associator a b z).hom ◁ (swapPairSquare x a b z).inv ≫ (α_ _ _ _).inv ≫
      (pairInsertSquare x a b z).hom ▷ (associator a b (tensorObj x z)).inv ≫ (α_ _ _ _).hom ≫
      swapHead x (tensorObj a b) z ◁ (associator a b (tensorObj x z)).unit.inv ≫ (ρ_ _).hom =
    𝟙 (swapHead x (tensorObj a b) z) := by
  unfold pairInsertSquare swapPairSquare
  generalize (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit = η,
    (associator a b (tensorObj x z)).unit = η', blockExchange x a b z = β
  refine Eq.trans ?_ (splitting_cancel η η' β)
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Two 1-morphisms pass a factor as their composite does. -/
theorem coevPassSquare_comp (c : unit ⟶ tensorObj a b) (e : tensorObj a b ⟶ unit) (x z : M) :
    coevPassSquare (c ≫ e) x z =
      BicatSquare.changeSides
        (compTensorLeft x (tensorHom c (𝟙 z)) (tensorHom e (𝟙 z)) ≪≫
          tensorIso (Iso.refl _) (compTensorRight c e z))
        (compTensorRight c e (tensorObj x z))
        (BicatSquare.comp (u := swapHead x unit z) (coevPassSquare c x z)
          (swapElbowSquare e x z).symm) := by
  have hn : swapHeadNat (𝟙 x) (c ≫ e) (𝟙 z) = BicatSquare.changeSides
      (tensorIso (λ_ (𝟙 x)) (tensorIso (Iso.refl (c ≫ e)) (λ_ (𝟙 z))))
      (tensorIso (Iso.refl (c ≫ e)) (tensorIso (λ_ (𝟙 x)) (λ_ (𝟙 z))))
      (swapHeadNat (𝟙 x ≫ 𝟙 x) (c ≫ e) (𝟙 z ≫ 𝟙 z)) :=
    eq_changeSides (swapHeadNat_natural (λ_ (𝟙 x)).hom (𝟙 (c ≫ e)) (λ_ (𝟙 z)).hom)
  have hc : coevPassSquare c x z = BicatSquare.changeSides (Iso.refl _)
      (tensorIso (Iso.refl c) (tensorId x z)) (swapHeadNat (𝟙 x) c (𝟙 z)) := by
    ext; simp [coevPassSquare]
  have he : (swapElbowSquare e x z).symm = BicatSquare.changeSides (Iso.refl _)
      (tensorIso (Iso.refl e) (tensorId x z)) (swapHeadNat (𝟙 x) e (𝟙 z)) := by
    ext; simp [swapElbowSquare]
  have hce : coevPassSquare (c ≫ e) x z = BicatSquare.changeSides (Iso.refl _)
      (tensorIso (Iso.refl (c ≫ e)) (tensorId x z)) (swapHeadNat (𝟙 x) (c ≫ e) (𝟙 z)) := by
    ext; simp [coevPassSquare]
  rw [hce, hn, swapHeadNat_comp, hc, he, comp_changeSides_left, comp_changeSides_right]
  simp only [BicatSquare.changeSides_changeSides]
  congr 1
  · ext
    simp
    erw [← tensor.map₂_comp, ← tensor.map₂_comp]
    simp
  · ext
    simp
    have hin : (tensor.mapComp (Prod.mkHom (𝟙 x) (𝟙 z)) (Prod.mkHom (𝟙 x) (𝟙 z))).inv ≫
          tensor.map₂ (Prod.mkHom (ρ_ (𝟙 x)).hom (ρ_ (𝟙 z)).hom) ≫ (tensorId x z).hom =
        (tensorHom (𝟙 x) (𝟙 z) ◁ (tensorId x z).hom ≫ (tensorId x z).hom ▷ 𝟙 (tensorObj x z)) ≫
          (ρ_ (𝟙 (tensorObj x z))).hom := by
      rw [Category.assoc, rightUnitor_naturality]
      erw [tensor.map₂_right_unitor (Prod.mkHom (𝟙 x) (𝟙 z))]
      simp
    have hn := HomFunctor.tensorComp_natural (𝟙 c) (tensorId x z).hom (𝟙 e) (tensorId x z).hom
    simp only [id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id] at hn
    erw [whisker_exchange_assoc, reassoc_of% hn]
    simp only [← whisker_exchange]
    erw [← tensor.map₂_comp, ← tensor.map₂_comp, ← tensor.map₂_comp]
    congr 2
    refine Prod.ext (by simp) ?_
    simpa using hin

/-- A factor slides past a circle as past the action. -/
theorem circleSlide_eq_scalarSlide (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b)
    (x z : M) :
    circleSlide e c x z ≪≫ circleScalarIso e c (tensorObj x z) =
      tensorIso (Iso.refl _) (circleScalarIso e c z) ≪≫ scalarSlide (c ≫ e) x z := by
  have hev : (evHeadSlide e x z).symm ≪≫ (α_ _ _ _).symm =
      (comp₃TensorLeft x _ _ _).symm ≪≫ (ρ_ _).symm ≪≫
        (BicatSquare.paste (swapPairSquare x a b z)
          (BicatSquare.paste (swapElbowSquare e x z) (swapUnitSquare x z))).symm := by
    rw [evHeadSlide_eq]
    simp only [Iso.trans_symm, Iso.trans_assoc, Iso.symm_symm_eq]
    simp
  have hW : (ρ_ (tensorHom (𝟙 x) (leftUnitor z).hom)).symm ≪≫ (swapUnitSquare x z).symm =
      (swapHeadLeftUnitor x z).symm := by
    simp [swapUnitSquare]
  have key := cancelMiddle_slide (leftUnitorInvSwapHead x z) (coevPassSquare c x z)
    (pairInsertSquare x a b z) (swapPairSquare x a b z) (swapElbowSquare e x z)
    (swapUnitSquare x z) (pairInsertSquare_swapPairSquare x a b z)
  rw [hW] at key
  have hscal : scalarSlide (c ≫ e) x z =
      (comp₃TensorLeft x _ _ _).symm ≪≫
      whiskerLeftIso _ (whiskerRightIso (compTensorLeft x (tensorHom c (𝟙 z)) (tensorHom e (𝟙 z))
        ≪≫ tensorIso (Iso.refl _) (compTensorRight c e z)).symm _) ≪≫
      threeLayers (leftUnitorInvSwapHead x z)
        (BicatSquare.comp (u := swapHead x unit z) (coevPassSquare c x z)
          (swapElbowSquare e x z).symm) (swapHeadLeftUnitor x z).symm ≪≫
      whiskerLeftIso _ (whiskerRightIso (compTensorRight c e (tensorObj x z)) _) := by
    rw [scalarSlide, coevPassSquare_comp, threeLayers_changeSides]
  have hω : tensorIso (Iso.refl (𝟙 x)) (circleScalarIso e c z) =
      (compTensorLeft x (coevHead c z) (evHead e z)).symm ≪≫
        whiskerRightIso (comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z))
          (associator a b z).hom).symm _ ≪≫
        whiskerLeftIso _ (comp₃TensorLeft x (associator a b z).inv (tensorHom e (𝟙 z))
          (leftUnitor z).hom).symm ≪≫
        cancelMiddle _ _ (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit _ _ ≪≫
        whiskerLeftIso _ (whiskerRightIso (compTensorLeft x (tensorHom c (𝟙 z))
          (tensorHom e (𝟙 z)) ≪≫ tensorIso (Iso.refl _) (compTensorRight c e z)) _) ≪≫
        comp₃TensorLeft x _ _ _ := by
    have h := map₂Iso_cancelMiddle
      (SymmetricMonoidalHomomorphism.leftTensoring (M := M) x) (associator a b z).unit
      (compTensorRight c e z)
      (u := (leftUnitor z).inv) (l := (leftUnitor z).hom)
    have hmc : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
        (SymmetricMonoidalHomomorphism.leftTensoring x).mapComp f g =
          (compTensorLeft x f g).symm := fun f g =>
      (Iso.ext (congrArg Iso.inv (SymmetricMonoidalHomomorphism.compTensorLeft_eq x f g))).symm
    rw [← comp₃TensorLeft_eq_map₃Iso, ← comp₃TensorLeft_eq_map₃Iso, ← comp₃TensorLeft_eq_map₃Iso]
      at h
    simp only [hmc, leftTensoring_mapId] at h
    exact h
  rw [circleSlide, hev, coevHeadSlide_eq, hω, hscal]
  simp only [circleScalarIso, slideLayers, unitInsertSquare] at key ⊢
  generalize comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z)) _ = C₁,
    comp₃TensorLeft x (associator a b z).inv _ _ = C₂,
    comp₃TensorLeft x (leftUnitor z).inv (tensorHom (c ≫ e) (𝟙 z)) _ = C₃,
    compTensorLeft x (tensorHom c (𝟙 z)) (tensorHom e (𝟙 z)) ≪≫
      tensorIso (Iso.refl _) (compTensorRight c e z) = q
  have hx : ∀ {p q r t : M} {g g' : p ⟶ q} {f f' : q ⟶ r} {P : q ⟶ t}
      {E : t ⟶ r} {C : p ⟶ t} (α : g ≅ g') (β : f ≅ f') (X : f' ≅ P ≫ E)
      (Y : g' ≫ P ≅ C),
      whiskerLeftIso g (β ≪≫ X) ≪≫ (α_ g P E).symm ≪≫ whiskerRightIso (whiskerRightIso α P ≪≫ Y) E =
        whiskerRightIso α f ≪≫ whiskerLeftIso g' β ≪≫
          (whiskerLeftIso g' X ≪≫ (α_ g' P E).symm ≪≫ whiskerRightIso Y E) := by
    intro p q r t g g' f f' P E C α β X Y
    ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ (g ◁ (β.hom ≫ X.hom) ≫ α.hom ▷ (P ≫ E)) ⊗≫ Y.hom ▷ E ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  rw [hx, key]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  ext
  simp

/-- An inserted pair passes a circle by sliding both members past it. -/
theorem coevHeadNat_circleSlideTwice (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b)
    (hU : ∀ x y z : M, UnitPassSplits x y z) (z : M) :
    coevHeadNat c (coevHead c z ≫ evHead e z) ≪≫
        whiskerLeftIso _ (circleSlideTwice e c a b z) =
      (circleHeadNat e c (coevHead c z)).symm := by
  have hA : IsCompatible (u := coevHead c z ≫ evHead e z)
      (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) (coevHead c z ≫ evHead e z)))
      (u' := scalarAt (c ≫ e) z) (v' := tensorHom (𝟙 a) (tensorHom (𝟙 b) (scalarAt (c ≫ e) z)))
      (coevHeadNat c (coevHead c z ≫ evHead e z)).symm (coevHeadNat c (scalarAt (c ≫ e) z)).symm
      (circleScalarIso e c z)
      (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (circleScalarIso e c z))) := by
    have h := coevHeadNat_natural c (circleScalarIso e c z).hom
    simp only [IsCompatible, IsNatural, Iso.symm_hom] at h ⊢
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  have h := hA.trans ((isCompatible_coevHeadNat_scalarAt (c ≫ e) c z (hU _ _ _) (hU _ _ _)).trans
    (isCompatible_paste_elbowNat e c (coevHead c z)).symm)
  have hs : ∀ x w : M, circleSlide e c x w = tensorIso (Iso.refl _) (circleScalarIso e c w) ≪≫
      scalarSlide (c ≫ e) x w ≪≫ (circleScalarIso e c (tensorObj x w)).symm := fun x w => by
    rw [← Iso.trans_assoc, ← circleSlide_eq_scalarSlide]
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hT : ∀ {x : M} {y y' : M} {g g' g'' : y ⟶ y'} (θ : g ≅ g') (θ' : g' ≅ g''),
      tensorIso (Iso.refl (𝟙 x)) (θ ≪≫ θ') =
        tensorIso (Iso.refl (𝟙 x)) θ ≪≫ tensorIso (Iso.refl (𝟙 x)) θ' := fun θ θ' => by
    ext
    change tensorHom₂ (𝟙 _) (θ.hom ≫ θ'.hom) = tensorHom₂ (𝟙 _) _ ≫ tensorHom₂ (𝟙 _) _
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have hq : circleSlideTwice e c a b z =
      tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (circleScalarIso e c z)) ≪≫
        scalarSlideTwice (c ≫ e) a b z ≪≫
          (circleScalarIso e c (tensorObj a (tensorObj b z))).symm := by
    rw [circleSlideTwice, hs, hs, scalarSlideTwice]
    generalize circleScalarIso e c z = ω₀, circleScalarIso e c (tensorObj b z) = ω₁,
      circleScalarIso e c (tensorObj a (tensorObj b z)) = ω₂
    simp only [hT, Iso.trans_assoc]
    congr 2
    rw [← Iso.trans_assoc, ← hT, Iso.symm_self_id, tensorIso_refl, Iso.refl_trans]
  simp only [IsCompatible, Iso.symm_hom] at h
  ext
  rw [Iso.trans_hom, whiskerLeftIso_hom, hq, Iso.symm_hom, ← cancel_mono (circleHeadNat e c _).hom,
    Iso.inv_hom_id, Category.assoc]
  erw [h]
  simp

end Canon.SymmetricMonoidalBicategoryData
