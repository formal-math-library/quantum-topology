import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LayerPaths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Matching

/-!
# The cells of composition match trivial moves

The associativity and unit cells of composition of sentences match the identifications of the
concatenated paths.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a a' a'' a''' b b' b'' b''' : B} {u : a ⟶ b}
  {v : a' ⟶ b'} {v' : a'' ⟶ b''} {v'' : a''' ⟶ b'''} {f f₁ f₂ : a ⟶ a'} {g g₁ g₂ : b ⟶ b'}

/-- Two changes of the sides of one square are natural along the difference of the changes. -/
theorem isNatural_changeSides_changeSides {s : BicatSquare u v f g} {i : f ≅ f₁} {i₁ : f ≅ f₂}
    {j : g ≅ g₁}
    {j₁ : g ≅ g₂} {p : f₁ ⟶ f₂} {q : g₁ ⟶ g₂} (hp : i.hom ≫ p = i₁.hom)
    (hq : j.hom ≫ q = j₁.hom) :
    IsNatural (BicatSquare.changeSides i j s) (BicatSquare.changeSides i₁ j₁ s) p q :=
  (isNatural_refl s).changeSides (by simpa using hp) (by simpa using hq)

/-- A square with identity sides composed in front changes the sides by left unitors. -/
theorem idSides_comp (s : BicatSquare u v f g) :
    BicatSquare.comp (idSides u) s = BicatSquare.changeSides (λ_ f).symm (λ_ g).symm s := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- A square with identity sides composed behind changes the sides by right unitors. -/
theorem comp_idSides (s : BicatSquare u v f g) :
    BicatSquare.comp s (idSides v) = BicatSquare.changeSides (ρ_ f).symm (ρ_ g).symm s := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- Composing squares with changed sides changes the sides of the composite. -/
theorem comp_changeSides {f' f'₁ : a' ⟶ a''} {g' g'₁ : b' ⟶ b''} (p : f ≅ f₁) (q : g ≅ g₁)
    (s : BicatSquare u v f g) (p' : f' ≅ f'₁) (q' : g' ≅ g'₁) (t : BicatSquare v v' f' g') :
    BicatSquare.comp (BicatSquare.changeSides p q s) (BicatSquare.changeSides p' q' t) =
      BicatSquare.changeSides (whiskerRightIso p f' ≪≫ whiskerLeftIso f₁ p')
        (whiskerRightIso q g' ≪≫ whiskerLeftIso g₁ q') (BicatSquare.comp s t) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ f₁ ◁ p'.inv ▷ v' ⊗≫ f₁ ◁ t.hom ⊗≫
        (f₁ ◁ (v ◁ q'.hom) ≫ p.inv ▷ (v ≫ g'₁)) ⊗≫ s.hom ▷ g'₁ ⊗≫
        u ◁ q.hom ▷ g'₁ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ p'.inv ▷ v' ⊗≫ (f₁ ◁ t.hom ≫ p.inv ▷ (v ≫ g')) ⊗≫
        ((f ≫ v) ◁ q'.hom ≫ s.hom ▷ g'₁) ⊗≫ u ◁ q.hom ▷ g'₁ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ p'.inv ▷ v' ⊗≫ p.inv ▷ (f' ≫ v') ⊗≫ f ◁ t.hom ⊗≫ s.hom ▷ g' ⊗≫
        u ◁ (g ◁ q'.hom ≫ q.hom ▷ g'₁) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Composition of squares is associative up to a change of the sides. -/
theorem comp_assoc {f' : a' ⟶ a''} {g' : b' ⟶ b''} {f'' : a'' ⟶ a'''} {g'' : b'' ⟶ b'''}
    (s : BicatSquare u v f g) (t : BicatSquare v v' f' g') (r : BicatSquare v' v'' f'' g'') :
    BicatSquare.comp s (BicatSquare.comp t r) =
      BicatSquare.changeSides (α_ f f' f'') (α_ g g' g'')
        (BicatSquare.comp (BicatSquare.comp s t) r) := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B] {a b c d : B}

/-- Tensoring on the right respects the left unitor of composition. -/
theorem compTensorRight_id_comp (f : a ⟶ b) (L : B) :
    (tensorId a L).inv ▷ tensorHom f (𝟙 L) ≫ (compTensorRight (𝟙 a) f L).hom ≫
        tensorHom₂ (λ_ f).hom (𝟙 (𝟙 L)) = (λ_ (tensorHom f (𝟙 L))).hom := by
  change _ ≫ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).hom) ≫ _ = _
  rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp, Category.comp_id]
  rw [show tensorHom₂ (λ_ f).hom (λ_ (𝟙 L)).hom =
    tensor.map₂ (λ_ (f ×ₘ 𝟙 L : (a, L) ⟶ (b, L))).hom from rfl, tensor.map₂_left_unitor]
  simp

/-- Tensoring on the right respects the right unitor of composition. -/
theorem compTensorRight_comp_id (f : a ⟶ b) (L : B) :
    tensorHom f (𝟙 L) ◁ (tensorId b L).inv ≫ (compTensorRight f (𝟙 b) L).hom ≫
        tensorHom₂ (ρ_ f).hom (𝟙 (𝟙 L)) = (ρ_ (tensorHom f (𝟙 L))).hom := by
  change _ ≫ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).hom) ≫ _ = _
  rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp, Category.comp_id,
    unitors_equal]
  rw [show tensorHom₂ (ρ_ f).hom (ρ_ (𝟙 L)).hom =
    tensor.map₂ (ρ_ (f ×ₘ 𝟙 L : (a, L) ⟶ (b, L))).hom from rfl, tensor.map₂_right_unitor]
  simp

/-- Tensoring on the right respects the associator of composition. -/
theorem compTensorRight_assoc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (L : B) :
    (compTensorRight f g L).hom ▷ tensorHom h (𝟙 L) ≫ (compTensorRight (f ≫ g) h L).hom ≫
        tensorHom₂ (α_ f g h).hom (𝟙 (𝟙 L)) =
      (α_ _ _ _).hom ≫ tensorHom f (𝟙 L) ◁ (compTensorRight g h L).hom ≫
        (compTensorRight f (g ≫ h) L).hom := by
  have h₀ := HomFunctor.tensorComp_natural (𝟙 (f ≫ g)) (λ_ (𝟙 L)).hom (𝟙 h) (𝟙 (𝟙 L))
  have h₁ := HomFunctor.tensorComp_natural (𝟙 f) (𝟙 (𝟙 L)) (𝟙 (g ≫ h)) (λ_ (𝟙 L)).hom
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.comp_id, Category.id_comp] at h₀ h₁
  change ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).hom) ▷ _ ≫
      ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).hom) ≫ _ =
    _ ≫ _ ◁ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).hom) ≫
      ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 L)).hom)
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₀, reassoc_of% h₁, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp,
    ← HomFunctor.tensorHom₂_comp]
  have hA := tensor.map₂_associator (f ×ₘ 𝟙 L : (a, L) ⟶ (b, L)) (g ×ₘ 𝟙 L) (h ×ₘ 𝟙 L)
  have hB : tensorHom₂ (α_ f g h).hom ((λ_ (𝟙 L)).hom ▷ 𝟙 L ≫ (λ_ (𝟙 L)).hom) =
      tensor.map₂ (α_ (f ×ₘ 𝟙 L : (a, L) ⟶ (b, L)) (g ×ₘ 𝟙 L) (h ×ₘ 𝟙 L)).hom ≫
        tensorHom₂ (𝟙 (f ≫ g ≫ h)) (𝟙 L ◁ (λ_ (𝟙 L)).hom ≫ (λ_ (𝟙 L)).hom) := by
    rw [show tensor.map₂ (α_ (f ×ₘ 𝟙 L : (a, L) ⟶ (b, L)) (g ×ₘ 𝟙 L) (h ×ₘ 𝟙 L)).hom =
      tensorHom₂ (α_ f g h).hom (α_ (𝟙 L) (𝟙 L) (𝟙 L)).hom from rfl,
      ← HomFunctor.tensorHom₂_comp, Category.comp_id]
    congr 1
    bicategory
  simp only [Category.comp_id, Category.id_comp] at hB ⊢
  rw [hB, hA]
  simp

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom} {x y z k : Word O}

/-- The left unitor of composition matches the identity. -/
theorem matches_idComp (f : Sentence H x y) (l : List O) :
    R.Matches (f := .comp (.id x) f) (g := f) (λ_ (f.eval obj hom)).hom l (𝟙 _) := by
  change BicatSquare.IsNatural (BicatSquare.changeSides _ _
    (BicatSquare.comp (BicatSquare.changeSides _ _ (BicatSquare.idSides (x.reading obj l)))
      (R.square f l))) (R.square f l) _ _
  have e := BicatSquare.comp_changeSides (tensorId (x.eval obj) (nest obj l)).symm
    (Iso.refl (𝟙 _)) (BicatSquare.idSides (x.reading obj l)) (Iso.refl _) (Iso.refl _)
    (R.square f l)
  rw [BicatSquare.changeSides_refl] at e
  rw [e, BicatSquare.idSides_comp, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides]
  conv => arg 2; rw [← BicatSquare.changeSides_refl (R.square f l)]
  refine BicatSquare.isNatural_changeSides_changeSides ?_ ?_
  · simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
    rw [Iso.inv_comp_eq, Category.comp_id]
    have h := compTensorRight_id_comp (f.eval obj hom) (nest obj l)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h
    exact h
  · simp [Layers.evalAppend]

/-- The right unitor of composition matches the identification of the paths. -/
theorem matches_compId (f : Sentence H x y) (l : List O) :
    R.Matches (f := .comp f (.id y)) (g := f) (ρ_ (f.eval obj hom)).hom l
      (eqToHom (congrArg (Layers.eval obj layerHom) (Layers.append_nil (R.layers f l)))) := by
  change BicatSquare.IsNatural (BicatSquare.changeSides _ _
    (BicatSquare.comp (R.square f l)
      (BicatSquare.changeSides _ _ (BicatSquare.idSides (y.reading obj l))))) (R.square f l) _ _
  have e := BicatSquare.comp_changeSides (Iso.refl _) (Iso.refl _) (R.square f l)
    (tensorId (y.eval obj) (nest obj l)).symm (Iso.refl (𝟙 _))
    (BicatSquare.idSides (y.reading obj l))
  rw [BicatSquare.changeSides_refl] at e
  rw [e, BicatSquare.comp_idSides, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides]
  conv => arg 2; rw [← BicatSquare.changeSides_refl (R.square f l)]
  refine BicatSquare.isNatural_changeSides_changeSides ?_ ?_
  · simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, id_whiskerRight, Category.id_comp, Category.assoc]
    rw [Iso.inv_comp_eq, Category.comp_id]
    have h := compTensorRight_comp_id (f.eval obj hom) (nest obj l)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h
    exact h
  · simp [← Layers.evalAppend_nil]

/-- The associator of composition matches the identification of the paths. -/
theorem matches_compAssoc (f : Sentence H x y) (g : Sentence H y z) (h : Sentence H z k)
    (l : List O) :
    R.Matches (f := .comp (.comp f g) h) (g := .comp f (.comp g h))
      (α_ (f.eval obj hom) (g.eval obj hom) (h.eval obj hom)).hom l
      (eqToHom (congrArg (Layers.eval obj layerHom) (Layers.append_assoc _ _ _))) := by
  change BicatSquare.IsNatural (BicatSquare.changeSides _ _
    (BicatSquare.comp
      (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square f l) (R.square g l)))
      (R.square h l)))
    (BicatSquare.changeSides _ _
    (BicatSquare.comp (R.square f l)
      (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square g l) (R.square h l))))) _ _
  have e₁ := BicatSquare.comp_changeSides
    (compTensorRight (f.eval obj hom) (g.eval obj hom) (nest obj l))
    (Layers.evalAppend obj layerHom (R.layers f l) (R.layers g l)).symm
    (BicatSquare.comp (R.square f l) (R.square g l)) (Iso.refl _) (Iso.refl _) (R.square h l)
  have e₂ := BicatSquare.comp_changeSides (Iso.refl _) (Iso.refl _) (R.square f l)
    (compTensorRight (g.eval obj hom) (h.eval obj hom) (nest obj l))
    (Layers.evalAppend obj layerHom (R.layers g l) (R.layers h l)).symm
    (BicatSquare.comp (R.square g l) (R.square h l))
  rw [BicatSquare.changeSides_refl] at e₁ e₂
  rw [e₁, e₂, BicatSquare.comp_assoc, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
  refine BicatSquare.isNatural_changeSides_changeSides ?_ ?_
  · simpa using compTensorRight_assoc (f.eval obj hom) (g.eval obj hom) (h.eval obj hom)
        (nest obj l)
  · simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, Category.assoc]
    have e := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (R.layers f l) (R.layers g l)
      (R.layers h l)
    rw [← cancel_mono ((Layers.evalAppend obj layerHom (R.layers f l) ((R.layers g l).append
      (R.layers h l))).hom ≫ (R.layers f l).eval obj layerHom ◁
      (Layers.evalAppend obj layerHom (R.layers g l) (R.layers h l)).hom)]
    simp only [Category.assoc]
    rw [e]
    simp

end SymmetricMonoidalComputad.LayerReading

end Canon
