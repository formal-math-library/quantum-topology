import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Braid

/-!
# Exchanges past two further factors, on the inverse bracketings

The squares of exchanges on the inverse bracketings of five factors cancel the squares on the
bracketings. So the braid relation past a further factor is natural along them.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Squares cancelled by two squares in turn cancel along the composite inverse. -/
theorem isCompatible_cancel₂ {M : Type u} [Bicategory.{w, v} M] {a a' b b' c c' : M}
    {h₀ : a ⟶ a'} {h₁ : b ⟶ b'} {h₂ : c ⟶ c'} {f : a ⟶ b} {f₀ : b ⟶ a} {g : b ⟶ c}
    {g₀ : c ⟶ b} {f' : a' ⟶ b'} {f₀' : b' ⟶ a'} {g' : b' ⟶ c'} {g₀' : c' ⟶ b'}
    {i : WeakInverse f f₀} {i' : WeakInverse f' f₀'} {j : WeakInverse g g₀}
    {j' : WeakInverse g' g₀'} {s : BicatSquare f f' h₀ h₁} {t : BicatSquare f₀ f₀' h₁ h₀}
    {s₂ : BicatSquare g g' h₁ h₂} {t₂ : BicatSquare g₀ g₀' h₂ h₁}
    (H : BicatSquare.IsCompatible (BicatSquare.paste s t) (BicatSquare.id h₀) i.unit.symm
      i'.unit.symm)
    (H₂ : BicatSquare.IsCompatible (BicatSquare.paste s₂ t₂) (BicatSquare.id h₁) j.unit.symm
      j'.unit.symm) :
    BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.paste s s₂) (BicatSquare.paste t₂ t))
      (BicatSquare.id h₀) (i.comp j).unit.symm (i'.comp j').unit.symm := by
  have k := (BicatSquare.isCompatible_paste_assoc s s₂ (BicatSquare.paste t₂ t)).trans
    ((((BicatSquare.isCompatible_paste_assoc s₂ t₂ t).symm.trans
      ((H₂.pasteRight t).trans (BicatSquare.isCompatible_id_paste t))).pasteLeft s).trans H)
  convert k using 1 <;> ext <;> simp

/-- The comparison of identities of `a ⊗ -`. -/
theorem leftTensoring_mapId (a c : M) :
    (SymmetricMonoidalHomomorphism.leftTensoring a).mapId c = tensorId a c := by
  ext
  exact (congrArg (· ≫ (tensorId a c).hom) (tensor.map₂_id _)).trans (Category.id_comp _)

/-- Tensoring on the left takes the inverse of a composite to the composite of the inverses. -/
theorem tensorLeft_comp_unit (a : M) {p q r : M} {f : p ⟶ q} {f₀ : q ⟶ p} {g : q ⟶ r}
    {g₀ : r ⟶ q} (i : WeakInverse f f₀) (j : WeakInverse g g₀) :
    ((WeakInverse.tensorLeft a i).comp (WeakInverse.tensorLeft a j)).unit ≪≫
        whiskerRightIso (compTensorLeft a f g) _ ≪≫
        whiskerLeftIso _ (compTensorLeft a g₀ f₀) =
      (WeakInverse.tensorLeft a (i.comp j)).unit := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring (M := M) a
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq, ← leftTensoring_mapId]
  change (((F.mapId p).symm ≪≫ F.map₂Iso i.unit ≪≫ F.mapComp f f₀) ≪≫
      whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso
        ((F.mapId q).symm ≪≫ F.map₂Iso j.unit ≪≫ F.mapComp g g₀) _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm) ≪≫ whiskerRightIso (F.mapComp f g).symm _ ≪≫
      whiskerLeftIso _ (F.mapComp g₀ f₀).symm =
    (F.mapId p).symm ≪≫ F.map₂Iso (i.unit ≪≫ whiskerLeftIso f ((λ_ f₀).symm ≪≫
      whiskerRightIso j.unit f₀ ≪≫ α_ g g₀ f₀) ≪≫ (α_ f g (g₀ ≫ f₀)).symm) ≪≫
      F.mapComp (f ≫ g) (g₀ ≫ f₀)
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂_comp]
  simp [BicatSquare.map₂_leftUnitor_inv, BicatSquare.map₂_associator_inv]
  congr 6
  calc
    _ = 𝟙 _ ⊗≫ ((F.mapComp f g).inv ▷ (F.map g₀ ≫ F.map f₀) ≫
          F.map (f ≫ g) ◁ (F.mapComp g₀ f₀).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The two orders of composing inverses agree. -/
theorem comp_comp_unit {M : Type u} [Bicategory.{w, v} M] {a b c d : M} {f : a ⟶ b}
    {f₀ : b ⟶ a} {g : b ⟶ c} {g₀ : c ⟶ b} {h : c ⟶ d} {h₀ : d ⟶ c} {m : b ⟶ d} {m₀ : d ⟶ b}
    (i : WeakInverse f f₀) (j : WeakInverse g g₀) (k : WeakInverse h h₀) (jk : WeakInverse m m₀)
    (p : g ≫ h ≅ m) (q : h₀ ≫ g₀ ≅ m₀)
    (H : (j.comp k).unit ≪≫ whiskerRightIso p _ ≪≫ whiskerLeftIso m q = jk.unit) :
    (i.comp jk).unit = ((i.comp j).comp k).unit ≪≫
      (whiskerRightIso (α_ f g h ≪≫ whiskerLeftIso f p) _ ≪≫
        whiskerLeftIso (f ≫ m) ((α_ h₀ g₀ f₀).symm ≪≫ whiskerRightIso q f₀)) := by
  rw [show i.comp jk = i.comp ⟨(j.comp k).unit ≪≫ whiskerRightIso p _ ≪≫ whiskerLeftIso m q,
    jk.counit⟩ by rw [H]]
  ext
  dsimp [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
  bicategory

/-- The inverse bracketing of five factors. -/
abbrev furtherChartInv (a b c d e : M) :
    tensorObj a (tensorObj b (tensorObj c (tensorObj d e))) ⟶
      tensorObj (tensorObj a (tensorObj b (tensorObj c d))) e :=
  tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator c d e).inv ≫
      (associator b (tensorObj c d) e).inv) ≫
    (associator a (tensorObj b (tensorObj c d)) e).inv

/-- The bracketing of five factors has an inverse. -/
abbrev furtherChartInverse (a b c d e : M) :
    WeakInverse (furtherChart a b c d e) (furtherChartInv a b c d e) :=
  (WeakInverse.ofEquivalence (associator a (tensorObj b (tensorObj c d)) e)).comp
    (WeakInverse.tensorLeft a (chartTripleInverse b c d e))

/-- The other inverse bracketing of five factors agrees with it. -/
abbrev furtherChartInvIso (a b c d e : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator c d e).inv) ≫
        (tensorHom (𝟙 a) (associator b (tensorObj c d) e).inv ≫
          (associator a (tensorObj b (tensorObj c d)) e).inv) ≅
      furtherChartInv a b c d e :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _) _

/-- The inverse bracketings of five factors cancel the bracketings alike. -/
theorem furtherChartInverse_unit (a b c d e : M) :
    (furtherChartInverse a b c d e).unit =
      ((chartTripleInverse a b (tensorObj c d) e).comp (WeakInverse.tensorLeft a
        (WeakInverse.tensorLeft b (.ofEquivalence (associator c d e))))).unit ≪≫
      (whiskerRightIso (furtherChartIso a b c d e) _ ≪≫
        whiskerLeftIso _ (furtherChartInvIso a b c d e)) :=
  comp_comp_unit _ _ _ _ _ _ (tensorLeft_comp_unit a _ _)

/-- The exchange of the first two of four factors, on the inverse bracketings. -/
abbrev furtherHeadInv (a b c d e : M) :
    BicatSquare (furtherChartInv a b c d e) (furtherChartInv b a c d e)
      (swapHead a b (tensorObj c (tensorObj d e)))
      (tensorHom (swapHead a b (tensorObj c d)) (𝟙 e)) :=
  (BicatSquare.changeSides (furtherChartInvIso a b c d e) (furtherChartInvIso b a c d e)
    (BicatSquare.paste (u' := tensorHom (𝟙 a) (associator b (tensorObj c d) e).inv ≫
        (associator a (tensorObj b (tensorObj c d)) e).inv)
      (swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).inv).symm
      (swapHeadChart a b (tensorObj c d) e)).symm).symm

/-- The exchange of the middle two of four factors, on the inverse bracketings. -/
abbrev furtherTailInv (a b c d e : M) :
    BicatSquare (furtherChartInv a b c d e) (furtherChartInv a c b d e)
      (tensorHom (𝟙 a) (swapHead b c (tensorObj d e)))
      (tensorHom (tensorHom (𝟙 a) (swapHead b c d)) (𝟙 e)) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadChart b c d e))
    (associatorInvNat (𝟙 a) (swapHead b c d) (𝟙 e))

/-- The exchange at the head cancels its square on the inverse bracketings. -/
theorem isCompatible_furtherHeadInv (a b c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (furtherHead a b c d e).symm (furtherHeadInv a b c d e))
      (BicatSquare.id _) (furtherChartInverse a b c d e).unit.symm
      (furtherChartInverse b a c d e).unit.symm := by
  have hN : BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).hom)
        (swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).inv))
      (BicatSquare.idSides (swapHead a b (tensorObj (tensorObj c d) e)))
      (WeakInverse.tensorLeft a
        (WeakInverse.tensorLeft b (.ofEquivalence (associator c d e)))).unit.inv
      (WeakInverse.tensorLeft b
        (WeakInverse.tensorLeft a (.ofEquivalence (associator c d e)))).unit.inv := by
    have h₁ := BicatSquare.isNatural_changeSides
      ((swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).hom).comp
        (swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).inv))
      (tensorComp (𝟙 a) (tensorHom (𝟙 b) (associator c d e).hom) (𝟙 a)
          (tensorHom (𝟙 b) (associator c d e).inv) ≪≫
        tensorIso (Iso.refl _)
          (tensorComp (𝟙 b) (associator c d e).hom (𝟙 b) (associator c d e).inv))
      (tensorComp (𝟙 b) (tensorHom (𝟙 a) (associator c d e).hom) (𝟙 b)
          (tensorHom (𝟙 a) (associator c d e).inv) ≪≫
        tensorIso (Iso.refl _)
          (tensorComp (𝟙 a) (associator c d e).hom (𝟙 a) (associator c d e).inv))
    rw [← swapHeadNat_comp] at h₁
    have h₂ := swapHeadNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom (associator c d e).unit.inv
    have h₃ := BicatSquare.isNatural_changeSides
      (BicatSquare.idSides (swapHead a b (tensorObj (tensorObj c d) e)))
      (tensorIso (Iso.refl _) (tensorId b (tensorObj (tensorObj c d) e)) ≪≫
        tensorId a (tensorObj b (tensorObj (tensorObj c d) e))).symm
      (tensorIso (Iso.refl _) (tensorId a (tensorObj (tensorObj c d) e)) ≪≫
        tensorId b (tensorObj a (tensorObj (tensorObj c d) e))).symm
    rw [← swapHeadNat_id] at h₃
    convert h₁.trans (h₂.trans h₃.inv_cells) using 1
    all_goals
      simp [unitors_equal]
      erw [← reassoc_of% (tensorHom₂_comp (B := M)), ← reassoc_of% (tensorHom₂_comp (B := M)),
        ← reassoc_of% (tensorHom₂_comp (B := M))]
      simp
      erw [← reassoc_of% (tensorHom₂_comp (B := M))]
      simp
  have hN' : BicatSquare.IsCompatible _ _ _ _ := BicatSquare.IsNatural.isCompatible_symm
    (p := (WeakInverse.tensorLeft a
        (WeakInverse.tensorLeft b (.ofEquivalence (associator c d e)))).unit.symm)
    (q := (WeakInverse.tensorLeft b
        (WeakInverse.tensorLeft a (.ofEquivalence (associator c d e)))).unit.symm) hN
  rw [BicatSquare.comp_symm] at hN'
  have hC := BicatSquare.isCompatible_paste_invertSides (chartTripleHead a b (tensorObj c d) e)
    (chartTripleInverse a b (tensorObj c d) e) (chartTripleInverse b a (tensorObj c d) e)
  have k := isCompatible_cancel₂ hC hN'
  have h₁ := isCompatible_changeSides_symm (furtherChartIso a b c d e)
    (furtherChartIso b a c d e)
    (BicatSquare.paste (chartTripleHead a b (tensorObj c d) e)
      (swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).hom).symm)
  rw [BicatSquare.paste_symm, Iso.symm_symm_eq] at h₁
  have h₂ := isCompatible_changeSides_symm (furtherChartInvIso a b c d e)
    (furtherChartInvIso b a c d e)
    (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 b) (associator c d e).inv).symm
      (swapHeadChart a b (tensorObj c d) e))
  convert (h₁.paste h₂).symm.trans k using 1
  all_goals
    rw [furtherChartInverse_unit]
    ext
    simp

/-- The exchange in the middle cancels its square on the inverse bracketings. -/
theorem isCompatible_furtherTailInv (a b c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (furtherTail a b c d e).symm (furtherTailInv a b c d e))
      (BicatSquare.id _) (furtherChartInverse a b c d e).unit.symm
      (furtherChartInverse a c b d e).unit.symm := by
  rw [BicatSquare.comp_symm, Iso.symm_symm_eq, tensor_id_left_symm, Iso.symm_symm_eq]
  refine isCompatible_cancel₂ (BicatSquare.isCompatible_paste_mate _) ?_
  have k := ((isCompatible_compTensorLeft (𝟙 a) (chartTripleHead b c d e)
    (swapHeadChart b c d e)).trans
      (((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
        (BicatSquare.isCompatible_paste_invertSides (chartTripleHead b c d e)
          (chartTripleInverse b c d e) (chartTripleInverse c b d e))).trans
        (BicatSquare.isCompatible_tensor_id _ _)))
  convert k using 1 <;> (ext; simp)

/-- The squares of the left side of the braid relation, on the inverse bracketings. -/
abbrev furtherBraidInvLeft (a b c d e : M) :
    BicatSquare (furtherChartInv a b c d e) (furtherChartInv c b a d e)
      (swapHead a b (tensorObj c (tensorObj d e)) ≫
        tensorHom (𝟙 b) (swapHead a c (tensorObj d e)) ≫
          swapHead b c (tensorObj a (tensorObj d e)))
      (tensorHom (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d) ≫
        swapHead b c (tensorObj a d)) (𝟙 e)) :=
  BicatSquare.changeSides (Iso.refl _) (comp₃TensorRight _ _ _ e)
    (BicatSquare.comp (furtherHeadInv a b c d e)
      (BicatSquare.comp (furtherTailInv b a c d e) (furtherHeadInv b c a d e)))

/-- The squares of the right side of the braid relation, on the inverse bracketings. -/
abbrev furtherBraidInvRight (a b c d e : M) :
    BicatSquare (furtherChartInv a b c d e) (furtherChartInv c b a d e)
      (tensorHom (𝟙 a) (swapHead b c (tensorObj d e)) ≫
        swapHead a c (tensorObj b (tensorObj d e)) ≫
          tensorHom (𝟙 c) (swapHead a b (tensorObj d e)))
      (tensorHom (tensorHom (𝟙 a) (swapHead b c d) ≫ swapHead a c (tensorObj b d) ≫
        tensorHom (𝟙 c) (swapHead a b d)) (𝟙 e)) :=
  BicatSquare.changeSides (Iso.refl _) (comp₃TensorRight _ _ _ e)
    (BicatSquare.comp (furtherTailInv a b c d e)
      (BicatSquare.comp (furtherHeadInv a c b d e) (furtherTailInv c a b d e)))

/-- The braid relation is natural between the inverse bracketings of five factors. -/
theorem isNatural_swapHeadBraid_furtherInv (a b c d e : M) :
    BicatSquare.IsNatural (furtherBraidInvLeft a b c d e) (furtherBraidInvRight a b c d e)
      (swapHeadBraid a b c (tensorObj d e)).hom
      (tensorIso (swapHeadBraid a b c d) (Iso.refl (𝟙 e))).hom := by
  have hl : BicatSquare.IsCompatible
      (BicatSquare.paste (furtherBraidLeft a b c d e) (furtherBraidInvLeft a b c d e))
      (BicatSquare.id _) (furtherChartInverse a b c d e).unit.symm
      (furtherChartInverse c b a d e).unit.symm := by
    have k := ((isCompatible_furtherHeadInv a b c d e).comp
      ((isCompatible_furtherTailInv b a c d e).comp
        (isCompatible_furtherHeadInv b c a d e))).changeSides
      (comp₃TensorRight _ _ _ e) (comp₃TensorRight _ _ _ e)
    rw [BicatSquare.id_comp, BicatSquare.id_comp,
      BicatSquare.IsNatural.changeSides_eq (BicatSquare.isNatural_id _), ← BicatSquare.comp_paste,
      ← BicatSquare.comp_paste, ← BicatSquare.paste_changeSides _ (Iso.refl _)] at k
    exact k
  have hr : BicatSquare.IsCompatible
      (BicatSquare.paste (furtherBraidRight a b c d e) (furtherBraidInvRight a b c d e))
      (BicatSquare.id _) (furtherChartInverse a b c d e).unit.symm
      (furtherChartInverse c b a d e).unit.symm := by
    have k := ((isCompatible_furtherTailInv a b c d e).comp
      ((isCompatible_furtherHeadInv a c b d e).comp
        (isCompatible_furtherTailInv c a b d e))).changeSides
      (comp₃TensorRight _ _ _ e) (comp₃TensorRight _ _ _ e)
    rw [BicatSquare.id_comp, BicatSquare.id_comp,
      BicatSquare.IsNatural.changeSides_eq (BicatSquare.isNatural_id _), ← BicatSquare.comp_paste,
      ← BicatSquare.comp_paste, ← BicatSquare.paste_changeSides _ (Iso.refl _)] at k
    exact k
  exact BicatSquare.IsNatural.of_paste_left (furtherChartInverse a b c d e).counit
    (isNatural_swapHeadBraid_further a b c d e)
    (BicatSquare.IsNatural.congr hl.symm hr.symm (BicatSquare.isNatural_id _))

end Canon.SymmetricMonoidalBicategoryData
