import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorComposites

/-!
# The cells of the tensor product match moves

The comparison of the tensor product with identities matches the identification of empty paths.
That with composites matches the exchange of a path in the second factor past the path of a
sentence in the first, which is the 2-cell transported along the interchange.

## Main definitions

* `SymmetricMonoidalComputad.LayerReading.exchange`: the exchange of two paths.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a a₁ a₂ a₃ b b₁ b₂ b₃ : B} {u : a ⟶ b}
  {v : a₁ ⟶ b₁} {v' : a₂ ⟶ b₂} {v'' : a₃ ⟶ b₃} {f f₁ : a ⟶ a₁} {g g₁ : b ⟶ b₁}
  {f' : a₁ ⟶ a₂} {g' : b₁ ⟶ b₂} {f'' : a₂ ⟶ a₃} {g'' : b₂ ⟶ b₃}

/-- A square with changed sides is natural to the square itself. -/
theorem isNatural_changeSides_left (s : BicatSquare u v f g) (p : f ≅ f₁) (q : g ≅ g₁) :
    IsNatural (BicatSquare.changeSides p q s) s p.inv q.inv :=
  IsNatural.inv_cells (p := p) (q := q) (isNatural_changeSides s p q)

/-- A square with changed sides is natural to the square along 2-cells inverse to the changes. -/
theorem isNatural_of_changeSides {s : BicatSquare u v f g} {i : f ≅ f₁} {j : g ≅ g₁}
    {p : f₁ ⟶ f} {q : g₁ ⟶ g} (hp : i.hom ≫ p = 𝟙 f) (hq : j.hom ≫ q = 𝟙 g) :
    IsNatural (BicatSquare.changeSides i j s) s p q := by
  have h := isNatural_changeSides_changeSides (s := s) (i := i) (i₁ := Iso.refl f) (j := j)
    (j₁ := Iso.refl g) (p := p) (q := q) (by simpa using hp) (by simpa using hq)
  rwa [changeSides_refl] at h

/-- Naturality to a square with changed sides. -/
theorem IsNatural.changeSides_right {f₂ : a ⟶ a₁} {g₂ : b ⟶ b₁} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ⟶ f₁} {q : g ⟶ g₁} (h : IsNatural s t p q)
    {i : f₁ ≅ f₂} {j : g₁ ≅ g₂} {p' : f ⟶ f₂} {q' : g ⟶ g₂} (hp : p' = p ≫ i.hom)
    (hq : q' = q ≫ j.hom) : IsNatural s (BicatSquare.changeSides i j t) p' q' := by
  subst hp hq
  exact h.trans (isNatural_changeSides t i j)

/-- Composition of squares reassociated to the right. -/
theorem comp_assoc_symm (s : BicatSquare u v f g) (t : BicatSquare v v' f' g')
    (r : BicatSquare v' v'' f'' g'') :
    BicatSquare.comp (BicatSquare.comp s t) r =
      BicatSquare.changeSides (α_ f f' f'').symm (α_ g g' g'').symm
        (BicatSquare.comp s (BicatSquare.comp t r)) := by
  rw [comp_assoc, changeSides_changeSides]
  conv_lhs => rw [← changeSides_refl (BicatSquare.comp (BicatSquare.comp s t) r)]
  simp

end BicatSquare

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom} {x y : Word O}

/-- The comparison of the tensor product of identities matches the identification of paths. -/
theorem matches_tensorId (x y : Word O) (l : List O) :
    R.Matches (f := .tensor (.id x) (.id y)) (g := .id (.tensor x y))
      (tensorId (x.eval obj) (y.eval obj)).hom l
      (eqToHom (congrArg (Layers.eval obj layerHom)
        (x.liftLayers_nil (G := G) (y.flatten l)))) := by
  change BicatSquare.IsNatural
    (BicatSquare.paste (associatorNat (𝟙 (x.eval obj)) (𝟙 (y.eval obj)) (𝟙 (nest obj l)))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 (x.eval obj)))
          (BicatSquare.changeSides _ _ (BicatSquare.idSides (y.reading obj l))))
        (BicatSquare.changeSides _ _ (BicatSquare.comp
          (BicatSquare.changeSides _ _ (BicatSquare.idSides (x.reading obj (y.flatten l))))
          (x.slide obj layerHom (Layers.nil (y.flatten l)))))))
    (BicatSquare.changeSides _ _ (BicatSquare.idSides ((Word.tensor x y).reading obj l))) _ _
  rw [x.slide_eq_nil (Layers.nil (G := G) (y.flatten l)) rfl, BicatSquare.comp_changeSides,
    BicatSquare.idSides_comp, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides,
    SymmetricMonoidalBicategory.isTransformation.associatorNat_id',
    BicatSquare.tensor_id_changeSides, BicatSquare.id_id, BicatSquare.tensor_idSides,
    BicatSquare.changeSides_changeSides]
  rw [BicatSquare.paste_changeSides_idSides, BicatSquare.paste_changeSides_idSides]
  · refine BicatSquare.isNatural_changeSides_changeSides ?_ ?_
    · simp only [Iso.symm_hom, Iso.trans_inv, Category.assoc]
      erw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Iso.inv_hom_id,
        HomFunctor.tensorHom₂_id, Category.comp_id]
    · simp [Layers.evalAppend, LayerReading.layers]
      generalize_proofs e₁ e₂
      revert e₁ e₂
      generalize (x.liftLayers (Layers.nil (G := G) (y.flatten l))).eval obj layerHom = q
      intro e₁ e₂
      subst e₂
      simp [unitors_equal]
  · ext
    simp
  · ext
    have h := congrArg Iso.hom (tensorComp_id (x.eval obj) (nest obj (y.flatten l)))
    simp only [Iso.trans_hom, whiskerRightIso_hom] at h
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      eqToIso_refl, tensorIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
    change _ ≫ _ ≫ tensorHom (𝟙 (x.eval obj)) (𝟙 (nest obj (y.flatten l))) ◁ _ ≫
      (tensorComp (𝟙 (x.eval obj)) (𝟙 (nest obj (y.flatten l))) (𝟙 (x.eval obj))
        (𝟙 (nest obj (y.flatten l)))).hom ≫
      tensorHom₂ (ρ_ (𝟙 (x.eval obj))).hom (λ_ (𝟙 (nest obj (y.flatten l)))).hom = _
    rw [← unitors_equal]
    erw [h]
    rw [whisker_exchange_assoc]
    simp

/-- The exchange of the path `q` in the second factor past the path of a 1-morphism in the first,
given by squares before and behind `q`. -/
def exchange {m m' : List O} {f : x.eval obj ⟶ y.eval obj}
    {p : Layers G (x.flatten m) (y.flatten m)} {p' : Layers G (x.flatten m') (y.flatten m')}
    (s : BicatSquare (x.reading obj m) (y.reading obj m) (tensorHom f (𝟙 (nest obj m)))
      (p.eval obj layerHom))
    (s' : BicatSquare (x.reading obj m') (y.reading obj m') (tensorHom f (𝟙 (nest obj m')))
      (p'.eval obj layerHom))
    (q : Layers G m m') :
    p.eval obj layerHom ≫ (y.liftLayers q).eval obj layerHom ≅
      (x.liftLayers q).eval obj layerHom ≫ p'.eval obj layerHom :=
  BicatSquare.transport (x.readingInverse obj m)
    (BicatSquare.comp s (y.slide obj layerHom q)) (BicatSquare.comp (x.slide obj layerHom q) s')
    (interchange f (q.eval obj layerHom))

/-- The exchange is natural along the interchange. -/
theorem isNatural_exchange {m m' : List O} {f : x.eval obj ⟶ y.eval obj}
    {p : Layers G (x.flatten m) (y.flatten m)} {p' : Layers G (x.flatten m') (y.flatten m')}
    (s : BicatSquare (x.reading obj m) (y.reading obj m) (tensorHom f (𝟙 (nest obj m)))
      (p.eval obj layerHom))
    (s' : BicatSquare (x.reading obj m') (y.reading obj m') (tensorHom f (𝟙 (nest obj m')))
      (p'.eval obj layerHom))
    (q : Layers G m m') :
    BicatSquare.IsNatural (BicatSquare.comp s (y.slide obj layerHom q))
      (BicatSquare.comp (x.slide obj layerHom q) s') (interchange f (q.eval obj layerHom)).hom
      (exchange s s' q).hom :=
  BicatSquare.isNatural_transport _ _ _ _

/-- The 2-cell between paths matched by the comparison of a tensor product of composites: the
path of the second factor of the first composite is exchanged past that of the first factor of the
second. -/
def tensorCompCell {x' x'' y' y'' : Word O} (f : Sentence H x x') (f' : Sentence H x' x'')
    (g : Sentence H y y') (g' : Sentence H y' y'') (l : List O) :
    (R.layers (.tensor (.comp f f') (.comp g g')) l).eval obj layerHom ⟶
      (R.layers (.comp (.tensor f g) (.tensor f' g')) l).eval obj layerHom :=
  ((Layers.evalAppend obj layerHom ((R.layers f (y.flatten l)).append (R.layers f' (y.flatten l)))
        (x''.liftLayers ((R.layers g l).append (R.layers g' l)))).hom ≫
      (Layers.evalAppend obj layerHom (R.layers f (y.flatten l))
        (R.layers f' (y.flatten l))).hom ▷ _ ≫
      _ ◁ (eqToHom (congrArg (Layers.eval obj layerHom)
            (x''.liftLayers_append (R.layers g l) (R.layers g' l))) ≫
        (Layers.evalAppend obj layerHom (x''.liftLayers (R.layers g l))
          (x''.liftLayers (R.layers g' l))).hom)) ⊗≫
    (R.layers f (y.flatten l)).eval obj layerHom ◁
      (exchange (R.square f' (y.flatten l)) (R.square f' (y'.flatten l))
        (R.layers g l)).hom ▷ (x''.liftLayers (R.layers g' l)).eval obj layerHom ⊗≫
    ((Layers.evalAppend obj layerHom (R.layers f (y.flatten l))
          (x'.liftLayers (R.layers g l))).inv ▷ _ ≫
      _ ◁ (Layers.evalAppend obj layerHom (R.layers f' (y'.flatten l))
        (x''.liftLayers (R.layers g' l))).inv ≫
      (Layers.evalAppend obj layerHom (R.layers (.tensor f g) l)
        (R.layers (.tensor f' g') l)).inv)

/-- The comparison of a tensor product of composites with the composite of tensor products matches
the exchange. -/
theorem matches_tensorComp {x' x'' y' y'' : Word O} (f : Sentence H x x') (f' : Sentence H x' x'')
    (g : Sentence H y y') (g' : Sentence H y' y'') (l : List O) :
    R.Matches (f := .tensor (.comp f f') (.comp g g'))
      (g := .comp (.tensor f g) (.tensor f' g'))
      (tensor.mapComp (f.eval obj hom ×ₘ g.eval obj hom)
        (f'.eval obj hom ×ₘ g'.eval obj hom)).hom l (tensorCompCell f f' g g' l) := by
  change BicatSquare.IsNatural
    (BicatSquare.paste (associatorNat (f.eval obj hom ≫ f'.eval obj hom)
        (g.eval obj hom ≫ g'.eval obj hom) (𝟙 (nest obj l)))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (f.eval obj hom ≫ f'.eval obj hom))
          (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square g l) (R.square g' l))))
        (BicatSquare.changeSides _ _ (BicatSquare.comp
          (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square f (y.flatten l))
            (R.square f' (y.flatten l))))
          (x''.slide obj layerHom ((R.layers g l).append (R.layers g' l)))))))
    (BicatSquare.changeSides _ _ (BicatSquare.comp
      (BicatSquare.paste (associatorNat (f.eval obj hom) (g.eval obj hom) (𝟙 (nest obj l)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (f.eval obj hom)) (R.square g l))
          (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square f (y.flatten l))
            (x'.slide obj layerHom (R.layers g l))))))
      (BicatSquare.paste (associatorNat (f'.eval obj hom) (g'.eval obj hom) (𝟙 (nest obj l)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (f'.eval obj hom)) (R.square g' l))
          (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square f' (y'.flatten l))
            (x''.slide obj layerHom (R.layers g' l)))))))) _ _
  have hA : associatorNat (f.eval obj hom ≫ f'.eval obj hom) (g.eval obj hom ≫ g'.eval obj hom)
      (𝟙 (nest obj l)) = BicatSquare.changeSides
        (tensorIso (Iso.refl (tensorHom (f.eval obj hom ≫ f'.eval obj hom)
          (g.eval obj hom ≫ g'.eval obj hom))) (λ_ (𝟙 (nest obj l))))
        (tensorIso (Iso.refl (f.eval obj hom ≫ f'.eval obj hom))
          (tensorIso (Iso.refl (g.eval obj hom ≫ g'.eval obj hom)) (λ_ (𝟙 (nest obj l)))))
        (associatorNat (f.eval obj hom ≫ f'.eval obj hom) (g.eval obj hom ≫ g'.eval obj hom)
          (𝟙 (nest obj l) ≫ 𝟙 (nest obj l))) := by
    refine BicatSquare.eq_changeSides ?_
    have h := SymmetricMonoidalBicategory.isTransformation.associatorNat_natural
      (𝟙 (f.eval obj hom ≫ f'.eval obj hom)) (𝟙 (g.eval obj hom ≫ g'.eval obj hom))
      (λ_ (𝟙 (nest obj l))).hom
    rw [HomFunctor.tensorHom₂_id] at h
    exact h
  rw [Word.slide_append x'' (R.layers g l) (R.layers g' l) _ rfl, BicatSquare.comp_changeSides,
    BicatSquare.changeSides_changeSides, BicatSquare.comp_assoc,
    BicatSquare.changeSides_changeSides,
    hA,
    SymmetricMonoidalBicategory.isTransformation.associatorNat_comp',
    BicatSquare.changeSides_changeSides, BicatSquare.tensor_id_changeSides,
    ← BicatSquare.id_comp, BicatSquare.tensor_comp, BicatSquare.changeSides_changeSides,
    ← BicatSquare.comp_paste, ← BicatSquare.comp_paste, BicatSquare.comp_changeSides,
    BicatSquare.comp_assoc, BicatSquare.changeSides_changeSides]
  rw [BicatSquare.comp_assoc_symm (R.square f (y.flatten l)) (R.square f' (y.flatten l))
      (x''.slide obj layerHom (R.layers g l)),
    BicatSquare.comp_assoc_symm (R.square f (y.flatten l))
      (x'.slide obj layerHom (R.layers g l)) (R.square f' (y'.flatten l)),
    BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_left,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
  refine BicatSquare.IsNatural.changeSides_right
    (BicatSquare.IsNatural.paste (BicatSquare.isNatural_changeSides_left _ _ _)
      (BicatSquare.IsNatural.paste
        (BicatSquare.isNatural_of_changeSides ?hTp (Iso.hom_inv_id _))
        ((((BicatSquare.isNatural_refl (R.square f (y.flatten l))).comp
          (isNatural_exchange (R.square f' (y.flatten l)) (R.square f' (y'.flatten l))
            (R.layers g l))).comp
          (BicatSquare.isNatural_refl (x''.slide obj layerHom (R.layers g' l)))).changeSides
          ?hPp (Iso.hom_inv_id_assoc _ _)))) ?hp ?hq
  case hTp =>
    rw [Iso.comp_inv_eq, Category.id_comp]
    change (tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _)
        ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 (nest obj l))).hom) =
      ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (tensorComp _ _ _ _).hom) ≫
        tensorHom₂ (𝟙 _) (tensorHom₂ (𝟙 _) (λ_ (𝟙 (nest obj l))).hom)
    rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp]
  case hPp =>
    have h := SymmetricMonoidalBicategoryData.interchange_comp_comp (f.eval obj hom)
      (f'.eval obj hom) ((R.layers g l).eval obj layerHom) ((R.layers g' l).eval obj layerHom)
    have hN := HomFunctor.tensorComp_natural (𝟙 (f.eval obj hom ≫ f'.eval obj hom))
      (𝟙 (𝟙 (nest obj (y.flatten l)))) (𝟙 (𝟙 (x''.eval obj)))
      (Layers.evalAppend obj layerHom (R.layers g l) (R.layers g' l)).inv
    simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
      Category.comp_id, Category.id_comp] at hN
    have hI : ∀ {a a' b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ≅ f') (θ : g ≅ g'),
        (tensorIso η θ).hom = tensorHom₂ η.hom θ.hom := fun _ _ => rfl
    rw [Iso.comp_inv_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      eqToIso_refl, Iso.trans_refl, Iso.refl_hom, hI, Category.assoc, id_whiskerRight,
      Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, Sentence.eval] at h hN ⊢
    erw [reassoc_of% hN, ← HomFunctor.tensorHom₂_comp]
    rw [Category.id_comp, leftUnitor_naturality]
    rw [← Category.comp_id (ρ_ (f.eval obj hom ≫ f'.eval obj hom)).hom,
      HomFunctor.tensorHom₂_comp]
    exact (reassoc_of% h) _
  case hp =>
    change tensorHom₂ (tensorComp _ _ _ _).inv (𝟙 _) =
      ((tensorHom₂ (𝟙 _) (λ_ (𝟙 (nest obj l))).inv) ≫
        tensorHom₂ (tensorComp _ _ _ _).inv (𝟙 _) ≫ (tensorComp _ _ _ _).inv) ≫
      (tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 (nest obj l))).hom
    simp [← HomFunctor.tensorHom₂_comp]
  case hq =>
    simp only [tensorCompCell, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      eqToIso.inv, Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
      Category.comp_id, LayerReading.layers]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc]
    bicategory

end SymmetricMonoidalComputad.LayerReading

end Canon
