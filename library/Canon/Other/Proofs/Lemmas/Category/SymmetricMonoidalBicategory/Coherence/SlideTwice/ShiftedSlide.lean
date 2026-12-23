import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Letters

/-!
# An exchange slides past a shifted layer

An exchange of two letters in front of a shifted layer slides to the other side by moves of its
words and by the naturality of its elbow, when it does so past a bare elbow.

## Main results

* `ShiftedEq.slide`: the slide of an exchange past a shifted layer relates equal shifted layers.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Squares of three layers, the middle one slid past a word in front of it. -/
theorem slide_middle_left {B : Type u} [Bicategory.{w, v} B] {p₀ p q q' s s' r r' t t' : B}
    {S₀ : p ⟶ p₀} {S₁ : q ⟶ q'} {V : s ⟶ s'} {S₂ : r ⟶ r'} {S₃ : t ⟶ t'}
    {A : p ⟶ q} {A' : p₀ ⟶ q'} {T : q ⟶ s} {T' : q' ⟶ s'} {G : s ⟶ r} {G' : s' ⟶ r'}
    {X : q ⟶ r} {X' : q' ⟶ r'} {D : r ⟶ t} {D' : r' ⟶ t'} {K : p ⟶ t} {K' : p₀ ⟶ t'}
    {P : p ⟶ s} {P' : p₀ ⟶ s'} (σA : S₀ ≫ A' ≅ A ≫ S₁) (σX : S₁ ≫ X' ≅ X ≫ S₂)
    (σD : S₂ ≫ D' ≅ D ≫ S₃) (σ : S₀ ≫ K' ≅ K ≫ S₃) (j : A ≫ X ≫ D ≅ K)
    (j' : A' ≫ X' ≫ D' ≅ K') (N : P ≅ A ≫ T) (N' : P' ≅ A' ≫ T') (Tw : T ≫ G ≅ X)
    (Tw' : T' ≫ G' ≅ X') (m : S₁ ≫ T' ≅ T ≫ V) (n : V ≫ G' ≅ G ≫ S₂)
    (hσ : S₀ ◁ j'.hom ≫ σ.hom =
      (BicatSquare.paste (v := A') σA (BicatSquare.paste (v := X') σX σD)).hom ≫ j.hom ▷ S₃)
    (hm : whiskerLeftIso _ Tw' ≪≫ σX =
      (α_ _ _ _).symm ≪≫ whiskerRightIso m _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ n ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Tw _) :
    α_ S₀ P' (G' ≫ D') ≪≫ whiskerLeftIso _ (whiskerRightIso N' _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso Tw' _) ≪≫ j') ≪≫ σ ≪≫
        whiskerRightIso (whiskerRightIso N _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso Tw _) ≪≫ j).symm _ ≪≫
        (α_ P (G ≫ D) S₃ ≪≫ whiskerLeftIso _ (α_ G D S₃)) =
      ((whiskerRightIso (whiskerLeftIso _ N' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso σA _ ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso _ m ≪≫ (α_ _ _ _).symm) _ ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ (Iso.refl D'))) ≪≫
        (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).symm) ≪≫
        (whiskerRightIso N.symm _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ σD)) := by
  have hm' := congrArg Iso.hom hm
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc] at hm' hσ ⊢
  rw [reassoc_of% hσ, hom_inv_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ S₀ ◁ N'.hom ▷ (G' ≫ D') ⊗≫
        (S₀ ◁ A' ◁ Tw'.hom ≫ (α_ S₀ A' X').inv ≫ σA.hom ▷ X') ▷ D' ⊗≫ A ◁ σX.hom ▷ D' ⊗≫
        A ◁ (X ◁ σD.hom ≫ Tw.inv ▷ (D ≫ S₃)) ⊗≫ N.inv ▷ (G ≫ D ≫ S₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ S₀ ◁ N'.hom ▷ (G' ≫ D') ⊗≫ σA.hom ▷ (T' ≫ G' ≫ D') ⊗≫
        A ◁ (S₁ ◁ Tw'.hom ≫ σX.hom) ▷ D' ⊗≫ A ◁ Tw.inv ▷ (S₂ ≫ D') ⊗≫
        (A ◁ T ◁ G ◁ σD.hom ≫ (α_ A T (G ≫ D ≫ S₃)).inv ≫ N.inv ▷ (G ≫ D ≫ S₃)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange Tw.inv, associator_inv_naturality_right_assoc, whisker_exchange]
          bicategory
    _ = 𝟙 _ ⊗≫ S₀ ◁ N'.hom ▷ (G' ≫ D') ⊗≫ σA.hom ▷ (T' ≫ G' ≫ D') ⊗≫
        A ◁ m.hom ▷ (G' ≫ D') ⊗≫ A ◁ T ◁ n.hom ▷ D' ⊗≫
        A ◁ (Tw.hom ≫ Tw.inv) ▷ (S₂ ≫ D') ⊗≫
        ((A ≫ T) ◁ G ◁ σD.hom ≫ N.inv ▷ (G ≫ D ≫ S₃)) ⊗≫ 𝟙 _ := by
          rw [hm']
          bicategory
    _ = _ := by
          rw [Iso.hom_inv_id, whisker_exchange]
          bicategory

/-- Squares of three layers, the middle one slid past a word behind it. -/
theorem slide_middle_right {B : Type u} [Bicategory.{w, v} B] {p₀ p q q' s s' r r' t t' : B}
    {S₀ : p ⟶ p₀} {S₁ : q ⟶ q'} {V : s ⟶ s'} {S₂ : r ⟶ r'} {S₃ : t ⟶ t'}
    {A : p ⟶ q} {A' : p₀ ⟶ q'} {C : q ⟶ s} {C' : q' ⟶ s'} {W : s ⟶ r} {W' : s' ⟶ r'}
    {X : q ⟶ r} {X' : q' ⟶ r'} {D : r ⟶ t} {D' : r' ⟶ t'} {K : p ⟶ t} {K' : p₀ ⟶ t'}
    {R : s ⟶ t} {R' : s' ⟶ t'} (σA : S₀ ≫ A' ≅ A ≫ S₁) (σX : S₁ ≫ X' ≅ X ≫ S₂)
    (σD : S₂ ≫ D' ≅ D ≫ S₃) (σ : S₀ ≫ K' ≅ K ≫ S₃) (j : A ≫ X ≫ D ≅ K)
    (j' : A' ≫ X' ≫ D' ≅ K') (N : R ≅ W ≫ D) (N' : R' ≅ W' ≫ D') (Tw : C ≫ W ≅ X)
    (Tw' : C' ≫ W' ≅ X') (m : V ≫ W' ≅ W ≫ S₂) (n : S₁ ≫ C' ≅ C ≫ V)
    (hσ : S₀ ◁ j'.hom ≫ σ.hom =
      (BicatSquare.paste (v := A') σA (BicatSquare.paste (v := X') σX σD)).hom ≫ j.hom ▷ S₃)
    (hm : whiskerLeftIso _ Tw'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso n _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ m ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso Tw _ = σX) :
    α_ S₀ A' (C' ≫ R') ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ N' ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso Tw' _) ≪≫ j') ≪≫ σ ≪≫
        whiskerRightIso (whiskerLeftIso _ (whiskerLeftIso _ N ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso Tw _) ≪≫ j).symm _ ≪≫
        (α_ A (C ≫ R) S₃ ≪≫ whiskerLeftIso _ (α_ C R S₃)) =
      ((whiskerRightIso σA _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ N')) ≪≫
        (α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso n _ ≪≫ α_ _ _ _))) ≪≫
        (whiskerRightIso (Iso.refl A) _ ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso m _ ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso _ σD ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso N.symm _))) := by
  subst hm
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc] at hσ ⊢
  rw [reassoc_of% hσ, hom_inv_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ S₀ ◁ A' ◁ C' ◁ N'.hom ⊗≫
        (S₀ ◁ A' ◁ Tw'.hom ≫ (α_ S₀ A' X').inv ≫ σA.hom ▷ X') ▷ D' ⊗≫
        A ◁ S₁ ◁ Tw'.inv ▷ D' ⊗≫ A ◁ n.hom ▷ W' ▷ D' ⊗≫ A ◁ C ◁ m.hom ▷ D' ⊗≫
        A ◁ Tw.hom ▷ S₂ ▷ D' ⊗≫ A ◁ (X ◁ σD.hom ≫ Tw.inv ▷ (D ≫ S₃)) ⊗≫
        A ◁ C ◁ N.inv ▷ S₃ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((S₀ ≫ A') ◁ C' ◁ N'.hom ≫ σA.hom ▷ (C' ≫ W' ≫ D')) ⊗≫
        A ◁ S₁ ◁ (Tw'.hom ≫ Tw'.inv) ▷ D' ⊗≫ A ◁ n.hom ▷ W' ▷ D' ⊗≫ A ◁ C ◁ m.hom ▷ D' ⊗≫
        A ◁ (Tw.hom ≫ Tw.inv) ▷ (S₂ ≫ D') ⊗≫ A ◁ C ◁ W ◁ σD.hom ⊗≫
        A ◁ C ◁ N.inv ▷ S₃ ⊗≫ 𝟙 _ := by
          rw [whisker_exchange Tw.inv, associator_inv_naturality_right_assoc, whisker_exchange]
          bicategory
    _ = _ := by
          rw [Iso.hom_inv_id, Iso.hom_inv_id, whisker_exchange]
          bicategory

variable {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}

/-- An exchange slides past a shifted layer, given that it slides past a bare elbow. -/
theorem ShiftedEq.slide (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c) (x y : O)
    (s : ShiftedLayer a b L L') :
    ShiftedEq obj e c (((s.cons x).cons y).prependWord (.swap x y L))
      (((s.cons y).cons x).appendWord (.swap x y L'))
      ((ShiftedLayer.prependWordIso obj e c (.swap x y L) ((s.cons x).cons y)).symm ≪≫
        whiskerLeftIso _ ((ShiftedLayer.consIso obj e c y (s.cons x)).symm ≪≫
          tensorIso (Iso.refl _) (s.consIso obj e c x).symm) ≪≫
        (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (s.eval obj e c)).symm ≪≫
        whiskerRightIso (tensorIso (Iso.refl _) (s.consIso obj e c y) ≪≫
          ShiftedLayer.consIso obj e c x (s.cons y)) _ ≪≫
        ShiftedLayer.appendWordIso obj e c (.swap x y L') ((s.cons y).cons x)) := by
  cases s with
  | word w =>
    convert ShiftedEq.word (e := e) (c := c) (SwapMove.slide x y w) using 1
    have he : ∀ (z : M) {p q : M} (f : p ⟶ q),
        tensorIso (Iso.refl (𝟙 z)) (Iso.refl f) = Iso.refl _ := fun z _ _ f =>
      Iso.ext (HomFunctor.tensorHom₂_id _ _)
    simp only [ShiftedLayer.consIso, ShiftedLayer.prependWordIso, ShiftedLayer.appendWordIso,
      SwapMove.eval, Iso.refl_symm, he]
    ext
    simp
  | @ev K _ pre post =>
    obtain ⟨m, hm⟩ := hev x y K
    convert ((ShiftedEq.ev (e := e) (c := c)
        (.trans (.whiskerLeft (.swap x y L) (consTwiceMoveEv y x pre))
          (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight (.slide x y pre) _)
            (.trans (.assoc _ _ _) (.trans (.whiskerLeft _ m) (.symm (.assoc _ _ _)))))))
        (.refl (.lift y (.lift x post)))).trans
      (ShiftedEq.evTransfer (e := e) (c := c)
        (.comp (.lift x (.lift y pre)) (slideTwiceWord a b x y K)) (.swap x y K)
        (.lift y (.lift x post))).symm).trans
      (ShiftedEq.ev (.symm (consTwiceMoveEv x y pre)) (.slide x y post)) using 1
    have hi : (tensorIso (Iso.refl _) ((ShiftedLayer.ev pre post).consIso obj e c y) ≪≫
          ShiftedLayer.consIso obj e c x ((ShiftedLayer.ev pre post).cons y)) =
        ((ShiftedLayer.consIso obj e c x ((ShiftedLayer.ev pre post).cons y)).symm ≪≫
          tensorIso (Iso.refl _) ((ShiftedLayer.ev pre post).consIso obj e c y).symm).symm := by
      ext; simp
    rw [hi, consTwiceEv, consTwiceEv]
    have h := slide_middle_left
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (pre.eval obj)).symm
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (evHead e (nest obj K))).symm
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (post.eval obj)).symm
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y))
        (pre.eval obj ≫ evHead e (nest obj K) ≫ post.eval obj)).symm
      (comp₃TensorLeftTwice (obj x) (obj y) (pre.eval obj) (evHead e (nest obj K))
        (post.eval obj))
      (comp₃TensorLeftTwice (obj y) (obj x) (pre.eval obj) (evHead e (nest obj K))
        (post.eval obj))
      ((consTwiceMoveEv x y pre).eval obj) ((consTwiceMoveEv y x pre).eval obj)
      (evHeadSlideTwice obj e x y K) (evHeadSlideTwice obj e y x K) (m.eval obj)
      (evHeadNat e (swapHead (obj x) (obj y) (nest obj K)))
      (swapHeadNat_symm_paste₃ (obj x) (obj y) _ _ _) hm
    exact h
  | @coev K _ pre post =>
    obtain ⟨m, hm⟩ := hcoev x y K
    convert ((ShiftedEq.coev (e := e) (c := c) (.slide x y pre)
        (consTwiceMoveCoev y x post)).trans
      (ShiftedEq.coevTransfer (e := e) (c := c) (.lift x (.lift y pre)) (.swap x y K)
        (.comp (slideTwiceBackWord a b y x K) (.lift y (.lift x post))))).trans
      (ShiftedEq.coev (.refl (.lift x (.lift y pre)))
        (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight m _) (.trans (.assoc _ _ _)
          (.trans (.whiskerLeft _ (.slide x y post)) (.trans (.symm (.assoc _ _ _))
            (.whiskerRight (.symm (consTwiceMoveCoev x y post)) _))))))) using 1
    have hi : (tensorIso (Iso.refl _) ((ShiftedLayer.coev pre post).consIso obj e c y) ≪≫
          ShiftedLayer.consIso obj e c x ((ShiftedLayer.coev pre post).cons y)) =
        ((ShiftedLayer.consIso obj e c x ((ShiftedLayer.coev pre post).cons y)).symm ≪≫
          tensorIso (Iso.refl _) ((ShiftedLayer.coev pre post).consIso obj e c y).symm).symm := by
      ext; simp
    rw [hi, consTwiceCoev, consTwiceCoev]
    have h := slide_middle_right
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (pre.eval obj)).symm
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (coevHead c (nest obj K))).symm
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (post.eval obj)).symm
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y))
        (pre.eval obj ≫ coevHead c (nest obj K) ≫ post.eval obj)).symm
      (comp₃TensorLeftTwice (obj x) (obj y) (pre.eval obj) (coevHead c (nest obj K))
        (post.eval obj))
      (comp₃TensorLeftTwice (obj y) (obj x) (pre.eval obj) (coevHead c (nest obj K))
        (post.eval obj))
      ((consTwiceMoveCoev x y post).eval obj) ((consTwiceMoveCoev y x post).eval obj)
      (coevHeadSlideTwice obj c x y K) (coevHeadSlideTwice obj c y x K) (m.eval obj)
      (coevHeadNat c (swapHead (obj x) (obj y) (nest obj K)))
      (swapHeadNat_symm_paste₃ (obj x) (obj y) _ _ _) hm
    exact h

/-- An empty word behind a shifted layer is omitted. -/
theorem ShiftedEq.appendId (s : ShiftedLayer a b L L') :
    ShiftedEq obj e c s (s.appendWord (.id L'))
      ((ρ_ (s.eval obj e c)).symm ≪≫ s.appendWordIso obj e c (.id L')) := by
  cases s with
  | word w =>
    convert ShiftedEq.word (e := e) (c := c) (SwapMove.symm (.rightUnit w)) using 1
    ext
    simp [ShiftedLayer.appendWordIso, SwapMove.eval]
  | @ev K _ pre post =>
    convert ShiftedEq.ev (e := e) (c := c) (.refl pre) (.symm (.rightUnit post)) using 1
    ext
    simp [ShiftedLayer.appendWordIso, SwapMove.eval]
  | @coev K _ pre post =>
    convert ShiftedEq.coev (e := e) (c := c) (.refl pre) (.symm (.rightUnit post)) using 1
    ext
    simp [ShiftedLayer.appendWordIso, SwapMove.eval]

end Canon.SymmetricMonoidalBicategoryData
