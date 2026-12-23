import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ReadingCubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Units

/-!
# Associators and unitors slide

The readings of associators and unitors commute with the slides of paths, so these sentences and
their inverses slide
by identifications of paths.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

namespace BicatSquare

/-- A square with identity sides behind one compatible with another exchanges with it. -/
theorem IsCompatible.isNatural_comp {B : Type u} [Bicategory.{w, v} B] {a a' b b' m m' : B}
    {f : a ⟶ b} {f' : a' ⟶ b'} {F : a ⟶ a'} {F' : b ⟶ b'} {Q : m ⟶ m'} {u : a ⟶ m} {u' : a' ⟶ m'}
    {v : b ⟶ m} {v' : b' ⟶ m'} {K : f ≫ v ≅ u} {K' : f' ≫ v' ≅ u'} {Sx : BicatSquare u u' F Q}
    {Sy : BicatSquare v v' F' Q} {I : f ≫ F' ≅ F ≫ f'}
    (h : IsCompatible (BicatSquare.paste (u := f) (v := f') I.symm Sy) Sx K K') :
    IsNatural (BicatSquare.comp (f := f) (g := 𝟙 m) (K ≪≫ (ρ_ u).symm) Sy)
      (BicatSquare.comp (f' := f') (g' := 𝟙 m') Sx (K' ≪≫ (ρ_ u').symm)) I.hom
      ((λ_ Q).hom ≫ (ρ_ Q).inv) := by
  simp only [IsCompatible] at h
  dsimp [IsNatural, whiskerLeftIso, whiskerRightIso] at h ⊢
  calc _ = 𝟙 _ ⊗≫ I.hom ▷ v' ⊗≫ (F ◁ K'.hom ≫ Sx.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (I.hom ≫ I.inv) ▷ v' ⊗≫ f ◁ Sy.hom ⊗≫ K.hom ▷ Q ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The square with identity sides on a 1-morphism, tensored with the identity square on another,
is the interchange. -/
theorem tensor_idSides_id {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.tensor (BicatSquare.idSides f) (BicatSquare.id g) = (interchange f g).symm := by
  ext
  simp

end BicatSquare

/-- A 2-cell which composes with a comparison of unitors to one is one. -/
theorem eq_unitor_comparison {B : Type u} [Bicategory.{w, v} B] {a b : B} {p : a ⟶ b}
    {i : 𝟙 a ≫ p ⟶ p ≫ 𝟙 b}
    (h : (λ_ (𝟙 a)).inv ▷ p ≫ (α_ _ _ _).hom ≫ 𝟙 a ◁ i ≫ (α_ _ _ _).inv ≫
      ((λ_ p).hom ≫ (ρ_ p).inv) ▷ 𝟙 b ≫ (α_ _ _ _).hom ≫ p ◁ (λ_ (𝟙 b)).hom =
      (λ_ p).hom ≫ (ρ_ p).inv) : i = (λ_ p).hom ≫ (ρ_ p).inv := by
  calc i = 𝟙 _ ⊗≫ ((λ_ (𝟙 a)).inv ▷ p ≫ (α_ _ _ _).hom ≫ 𝟙 a ◁ i ≫ (α_ _ _ _).inv ≫
        ((λ_ p).hom ≫ (ρ_ p).inv) ▷ 𝟙 b ≫ (α_ _ _ _).hom ≫ p ◁ (λ_ (𝟙 b)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [h]; bicategory

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom}
  {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}

/-- The exchange of an associator is the comparison of unitors. -/
theorem exchange_assoc (x y z : Word O) {m m' : List O} (q : Layers G m m') :
    (exchange (R.square (.assoc x y z) m) (R.square (.assoc x y z) m') q).hom =
      (λ_ (((Word.tensor x (.tensor y z)).liftLayers q).eval obj layerHom)).hom ≫ (ρ_ _).inv := by
  have hc := SymmetricMonoidalBicategoryData.isCompatible_rebracketIso
    (z.slide obj layerHom q) (y.slide obj layerHom (z.liftLayers q))
    (x.slide obj layerHom (y.liftLayers (z.liftLayers q)))
  have key : BicatSquare.IsCompatible
      (BicatSquare.paste (interchange _ (q.eval obj layerHom)).symm
        ((Word.tensor x (.tensor y z)).slide obj layerHom q))
      ((Word.tensor (.tensor x y) z).slide obj layerHom q)
      (rebracketIso (z.reading obj m) (y.reading obj (z.flatten m))
        (x.reading obj (y.flatten (z.flatten m))))
      (rebracketIso (z.reading obj m') (y.reading obj (z.flatten m'))
        (x.reading obj (y.flatten (z.flatten m')))) := by
    convert hc.changeSides
      (tensorIso (tensorIso (tensorId (x.eval obj) (y.eval obj)) (Iso.refl _) ≪≫
        tensorId _ _) (Iso.refl _)) (Iso.refl _) using 1
    · refine BicatSquare.eq_changeSides ?_
      have t₁ : BicatSquare.IsNatural
          (BicatSquare.tensor
            (associatorNat (𝟙 (x.eval obj)) (𝟙 (y.eval obj)) (𝟙 (z.eval obj)))
            (BicatSquare.id (q.eval obj layerHom)))
          (interchange _ (q.eval obj layerHom)).symm
          (tensorIso (tensorIso (tensorId (x.eval obj) (y.eval obj)) (Iso.refl _) ≪≫ tensorId _ _)
            (Iso.refl (q.eval obj layerHom))).hom
          (tensorIso (tensorIso (Iso.refl _) (tensorId (y.eval obj) (z.eval obj)) ≪≫ tensorId _ _)
            (Iso.refl (q.eval obj layerHom))).hom := by
        rw [← BicatSquare.tensor_idSides_id,
          SymmetricMonoidalBicategory.isTransformation.associatorNat_id']
        refine BicatSquare.IsNatural.tensor ?_ (BicatSquare.isNatural_refl _)
        convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells using 1 <;> simp
      refine t₁.paste (BicatSquare.IsNatural.paste
        (q := tensorHom₂ (𝟙 (𝟙 (x.eval obj)))
          (tensorIso (tensorId (y.eval obj) (z.eval obj))
            (Iso.refl (q.eval obj layerHom))).hom) ?_
        (BicatSquare.IsNatural.paste
          ((BicatSquare.isNatural_id (𝟙 (𝟙 (x.eval obj)))).tensor
            ((BicatSquare.isNatural_changeSides _ _ _).paste (BicatSquare.isNatural_refl _)))
          (by rw [HomFunctor.tensorHom₂_id]; exact BicatSquare.isNatural_refl _)))
      convert BicatSquare.IsNatural.trans
        (SymmetricMonoidalBicategory.isTransformation.associatorNat_natural (𝟙 (𝟙 (x.eval obj)))
          (tensorId (y.eval obj) (z.eval obj)).hom (𝟙 (q.eval obj layerHom)))
        (BicatSquare.isNatural_changeSides _ _ _) using 1
      · change tensorHom₂ _ (𝟙 _) = _ ≫ tensorHom₂ _ (𝟙 _)
        rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
        rfl
      · exact (Category.comp_id _).symm
    · refine BicatSquare.eq_changeSides ?_
      refine BicatSquare.IsNatural.paste
        (q := tensorHom₂ (tensorId (x.eval obj) (y.eval obj)).hom
          (𝟙 (tensorHom (𝟙 (z.eval obj)) (q.eval obj layerHom)))) ?_
        (BicatSquare.IsNatural.paste
          ((BicatSquare.isNatural_id (tensorId (x.eval obj) (y.eval obj)).hom).tensor
            (BicatSquare.isNatural_refl (z.slide obj layerHom q)))
          (BicatSquare.IsNatural.paste (BicatSquare.isNatural_changeSides _ _ _)
            (BicatSquare.isNatural_refl _)))
      convert BicatSquare.IsNatural.trans
        (SymmetricMonoidalBicategory.isTransformation.associatorNat_natural
          (tensorId (x.eval obj) (y.eval obj)).hom (𝟙 (𝟙 (z.eval obj)))
          (𝟙 (q.eval obj layerHom)))
        (BicatSquare.isNatural_changeSides _ _ _) using 1
      · change tensorHom₂ _ (𝟙 _) = _ ≫ tensorHom₂ _ (𝟙 _)
        rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
        rfl
      · rw [HomFunctor.tensorHom₂_id]
        exact (Category.comp_id _).symm
  exact (BicatSquare.IsNatural.eq_transport
    ((Word.tensor (.tensor x y) z).readingInverse obj m) key.isNatural_comp).symm

/-- An associator slides. -/
theorem slides_assoc (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) (x y z : Word O) :
    R.Slides P (.assoc x y z) := fun q => h.mem_unitor_comparison _ (exchange_assoc x y z q)

/-- The inverse of an associator slides. -/
theorem slides_assocInv (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) (x y z : Word O) :
    R.Slides P (.assocInv x y z) := by
  intro m m' q
  refine h.mem_unitor_comparison _ (eq_unitor_comparison ?_)
  have e := exchange_matches (R := R) (f := .id _)
    (g := .comp (.assoc x y z) (.assocInv x y z))
        (η := (associator (x.eval obj) (y.eval obj) (z.eval obj)).unit) (n := Iso.refl _)
    (n' := Iso.refl _) (matches_assocUnit x y z m) (matches_assocUnit x y z m') q
  rw [exchange_comp, exchange_assoc x y z] at e
  simp only [Iso.refl_hom, Iso.refl_inv, id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id] at e
  exact e.trans (exchange_id _ q)


/-- The exchange of a left unitor is the comparison of unitors. -/
theorem exchange_leftUnitor (x : Word O) {m m' : List O} (q : Layers G m m') :
    (exchange (R.square (.leftUnitor x) m) (R.square (.leftUnitor x) m') q).hom =
      (λ_ ((x.liftLayers q).eval obj layerHom)).hom ≫ (ρ_ _).inv := by
  have hc := SymmetricMonoidalBicategoryData.isCompatible_leftUnitIso
    (x.slide obj layerHom q)
  have key : BicatSquare.IsCompatible
      (BicatSquare.paste (interchange _ (q.eval obj layerHom)).symm (x.slide obj layerHom q))
      ((Word.tensor .unit x).slide obj layerHom q)
      (leftUnitIso (x.reading obj m)) (leftUnitIso (x.reading obj m')) := by
    convert hc.changeSides
      (tensorIso (tensorId (Word.eval obj (.unit : Word O)) (x.eval obj)) (Iso.refl _))
      (Iso.refl _) using 1
    · refine BicatSquare.eq_changeSides ?_
      refine BicatSquare.IsNatural.paste
        (q := (𝟙 (tensorHom (𝟙 (x.eval obj)) (q.eval obj layerHom)))) ?_
        (BicatSquare.isNatural_refl _)
      rw [← BicatSquare.tensor_idSides_id,
        SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id',
        ← HomFunctor.tensorHom₂_id]
      refine BicatSquare.IsNatural.tensor ?_ (BicatSquare.isNatural_refl _)
      convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells using 1 <;> simp
    · refine BicatSquare.eq_changeSides ?_
      exact (BicatSquare.isNatural_changeSides _ _ _).paste (BicatSquare.isNatural_refl _)
  exact (BicatSquare.IsNatural.eq_transport
    ((Word.tensor .unit x).readingInverse obj m) key.isNatural_comp).symm

/-- A left unitor slides. -/
theorem slides_leftUnitor (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) (x : Word O) :
    R.Slides P (.leftUnitor x) := fun q => h.mem_unitor_comparison _ (exchange_leftUnitor x q)

/-- The inverse of a left unitor slides. -/
theorem slides_leftUnitorInv (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) (x : Word O) :
    R.Slides P (.leftUnitorInv x) := by
  intro m m' q
  refine h.mem_unitor_comparison _ (eq_unitor_comparison ?_)
  have e := exchange_matches (R := R) (f := .id _)
    (g := .comp (.leftUnitor x) (.leftUnitorInv x)) (η := (leftUnitor (x.eval obj)).unit)
        (n := Iso.refl _)
    (n' := Iso.refl _) (matches_leftUnitorUnit x m) (matches_leftUnitorUnit x m') q
  rw [exchange_comp, exchange_leftUnitor x] at e
  simp only [Iso.refl_hom, Iso.refl_inv, id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id] at e
  exact e.trans (exchange_id _ q)


/-- The exchange of a right unitor is the comparison of unitors. -/
theorem exchange_rightUnitor (x : Word O) {m m' : List O} (q : Layers G m m') :
    (exchange (R.square (.rightUnitor x) m) (R.square (.rightUnitor x) m') q).hom =
      (λ_ (((Word.tensor x .unit).liftLayers q).eval obj layerHom)).hom ≫ (ρ_ _).inv := by
  have hc := SymmetricMonoidalBicategoryData.isCompatible_rightUnitIso
    (x.slide obj layerHom q)
  have key : BicatSquare.IsCompatible
      (BicatSquare.paste (interchange _ (q.eval obj layerHom)).symm
        ((Word.tensor x .unit).slide obj layerHom q))
      (x.slide obj layerHom q)
      (rightUnitIso (x.reading obj m)) (rightUnitIso (x.reading obj m')) := by
    convert hc using 1
    refine (BicatSquare.eq_changeSides (p := Iso.refl _) (q := Iso.refl _) ?_).trans
      (BicatSquare.changeSides_refl _)
    refine BicatSquare.IsNatural.paste
      (q := tensorHom₂ (tensorId (x.eval obj) (Word.eval obj (.unit : Word O))).hom
        (𝟙 (q.eval obj layerHom))) ?_
      (BicatSquare.IsNatural.paste (BicatSquare.isNatural_changeSides _ _ _)
        (BicatSquare.isNatural_refl _))
    rw [← BicatSquare.tensor_idSides_id,
      SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_id', Iso.refl_hom,
      ← HomFunctor.tensorHom₂_id]
    refine BicatSquare.IsNatural.tensor ?_ (BicatSquare.isNatural_refl _)
    convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells using 1 <;> simp
  exact (BicatSquare.IsNatural.eq_transport
    (x.readingInverse obj m) key.isNatural_comp).symm

/-- A right unitor slides. -/
theorem slides_rightUnitor (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) (x : Word O) :
    R.Slides P (.rightUnitor x) := fun q => h.mem_unitor_comparison _ (exchange_rightUnitor x q)

/-- The inverse of a right unitor slides. -/
theorem slides_rightUnitorInv (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (x : Word O) :
    R.Slides P (.rightUnitorInv x) := by
  intro m m' q
  refine h.mem_unitor_comparison _ (eq_unitor_comparison ?_)
  have e := exchange_matches (R := R) (f := .id _)
    (g := .comp (.rightUnitor x) (.rightUnitorInv x)) (η := (rightUnitor (x.eval obj)).unit)
        (n := Iso.refl _)
    (n' := Iso.refl _) (matches_rightUnitorUnit x m) (matches_rightUnitorUnit x m') q
  rw [exchange_comp, exchange_rightUnitor x] at e
  simp only [Iso.refl_hom, Iso.refl_inv, id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id] at e
  exact e.trans (exchange_id _ q)


end SymmetricMonoidalComputad.LayerReading

end Canon
