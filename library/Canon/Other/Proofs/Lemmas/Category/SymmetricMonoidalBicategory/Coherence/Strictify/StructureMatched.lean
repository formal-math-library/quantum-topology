import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Slides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Units

/-!
# The cells of composition and of tensor products are matched

The cells of composition, the comparison of the tensor product with identities and the units and
counits of the structure equivalences match identifications of paths, so they are matched in every
congruence. The comparison with composites is matched when the sentence past which a path is
exchanged slides.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom}
  {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}
  (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) {x y z k : Word O}

include h

/-- A cell matching identifications of paths is matched. -/
theorem IsMatched.of_eqToHom {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom}
    (e : ∀ l, R.layers f l = R.layers g l)
    (hη : ∀ l, R.Matches η.hom l (eqToHom (congrArg (Layers.eval obj layerHom) (e l)))) :
    R.IsMatched P η := fun l => ⟨_, h.eqToIso (e l), hη l⟩

/-- The associator of composition is matched. -/
theorem isMatched_compAssoc (f : Sentence H x y) (g : Sentence H y z) (p : Sentence H z k) :
    R.IsMatched P (f := .comp (.comp f g) p) (g := .comp f (.comp g p))
      (α_ (f.eval obj hom) (g.eval obj hom) (p.eval obj hom)) :=
  IsMatched.of_eqToHom h (fun _ => Layers.append_assoc _ _ _) (matches_compAssoc f g p)

/-- The left unitor of composition is matched. -/
theorem isMatched_idComp (f : Sentence H x y) :
    R.IsMatched P (f := .comp (.id x) f) (g := f) (λ_ (f.eval obj hom)) :=
  fun l => ⟨Iso.refl _, h.refl _, matches_idComp f l⟩

/-- The right unitor of composition is matched. -/
theorem isMatched_compId (f : Sentence H x y) :
    R.IsMatched P (f := .comp f (.id y)) (g := f) (ρ_ (f.eval obj hom)) :=
  IsMatched.of_eqToHom h (fun _ => Layers.append_nil _) (matches_compId f)

/-- The comparison of the tensor product with identities is matched. -/
theorem isMatched_tensorId (x y : Word O) :
    R.IsMatched P (f := .tensor (.id x) (.id y)) (g := .id (.tensor x y))
      (tensorId (x.eval obj) (y.eval obj)) :=
  IsMatched.of_eqToHom h (fun _ => x.liftLayers_nil _) (matches_tensorId x y)

/-- The comparison of the tensor product with composites is matched when the second sentence of
the first composite slides. -/
theorem isMatched_tensorComp {x' x'' y' y'' : Word O} (f : Sentence H x x')
    {f' : Sentence H x' x''} (g : Sentence H y y') (g' : Sentence H y' y'') (hf : R.Slides P f') :
    R.IsMatched P (f := .tensor (.comp f f') (.comp g g'))
      (g := .comp (.tensor f g) (.tensor f' g'))
      (tensor.mapComp (f.eval obj hom ×ₘ g.eval obj hom)
        (f'.eval obj hom ×ₘ g'.eval obj hom)) := fun l => by
  let A := R.layers f (y.flatten l)
  let A₁ := R.layers f' (y.flatten l)
  let A₂ := R.layers f' (y'.flatten l)
  let B₁ := x''.liftLayers (R.layers g l)
  let B₂ := x''.liftLayers (R.layers g' l)
  let C := x'.liftLayers (R.layers g l)
  refine ⟨_, h.trans
    (h.prependPath (A.append A₁) (h.eqToIso (x''.liftLayers_append (R.layers g l) (R.layers g' l))))
    (h.trans (h.eqToIso (Layers.append_assoc A A₁ (B₁.append B₂)))
      (h.trans (h.prependPath A (h.trans (h.eqToIso (Layers.append_assoc A₁ B₁ B₂).symm)
          (h.trans (h.append B₂ (hf (R.layers g l)))
            (h.eqToIso (Layers.append_assoc C A₂ B₂)))))
        (h.eqToIso (Layers.append_assoc A C (A₂.append B₂)).symm))), ?_⟩
  convert matches_tensorComp f f' g g' l using 1
  have e₁ : ∀ {L₀ L₁ L₂ L₃ : List O} (a : Layers G L₀ L₁) (b : Layers G L₁ L₂)
      (c : Layers G L₂ L₃), eqToHom (congrArg (Layers.eval obj layerHom)
        (Layers.append_assoc a b c)) ≫ (a.evalAppend obj layerHom (b.append c)).hom =
      ((a.append b).evalAppend obj layerHom c).hom ≫ (a.evalAppend obj layerHom b).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ (b.evalAppend obj layerHom c).inv := fun a b c => by
    rw [← cancel_mono (a.eval obj layerHom ◁ (b.evalAppend obj layerHom c).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact Layers.evalAppend_assoc a b c
  have e₂ : ∀ {L₀ L₁ L₂ L₃ : List O} (a : Layers G L₀ L₁) (b : Layers G L₁ L₂)
      (c : Layers G L₂ L₃), eqToHom (congrArg (Layers.eval obj layerHom)
        (Layers.append_assoc a b c).symm) ≫ ((a.append b).evalAppend obj layerHom c).hom ≫
          (a.evalAppend obj layerHom b).hom ▷ _ =
      (a.evalAppend obj layerHom (b.append c)).hom ≫ _ ◁ (b.evalAppend obj layerHom c).hom ≫
        (α_ _ _ _).inv := fun a b c => by
    rw [← cancel_mono (α_ _ _ _).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Layers.evalAppend_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have e₃ : ∀ {L₀ L₁ L₂ L₃ : List O} (a : Layers G L₀ L₁) (b : Layers G L₁ L₂)
      (c : Layers G L₂ L₃), (a.evalAppend obj layerHom b).inv ▷ _ ≫
        ((a.append b).evalAppend obj layerHom c).inv ≫ eqToHom (congrArg (Layers.eval obj layerHom)
          (Layers.append_assoc a b c)) =
      (α_ _ _ _).hom ≫ _ ◁ (b.evalAppend obj layerHom c).inv ≫
        (a.evalAppend obj layerHom (b.append c)).inv := fun a b c => by
    rw [← cancel_mono (a.evalAppend obj layerHom (b.append c)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [e₁, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  have e₄ : ∀ {L₀ L₁ L₂ L₃ : List O} (a : Layers G L₀ L₁) (b : Layers G L₁ L₂)
      (c : Layers G L₂ L₃), (a.evalAppend obj layerHom (b.append c)).inv ≫
        eqToHom (congrArg (Layers.eval obj layerHom) (Layers.append_assoc a b c).symm) =
      _ ◁ (b.evalAppend obj layerHom c).hom ≫ (α_ _ _ _).inv ≫
        (a.evalAppend obj layerHom b).inv ▷ _ ≫ ((a.append b).evalAppend obj layerHom c).inv :=
      fun a b c => by
    rw [← cancel_mono ((a.append b).evalAppend obj layerHom c).hom,
      ← cancel_mono ((a.evalAppend obj layerHom b).hom ▷ c.eval obj layerHom)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, inv_hom_whiskerRight]
    rw [e₂, Iso.inv_hom_id_assoc]
  dsimp only [LayerReading.layers, A, A₁, A₂, B₁, B₂, C, tensorCompCell]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom, Iso.symm_hom,
    Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [reassoc_of% e₁, Iso.inv_hom_id_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp]
  rw [reassoc_of% e₂]
  simp only [e₃, e₄]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  simp only [whiskerLeft_inv_hom_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]
  bicategory

/-- The unit of an identity's equivalence is matched. -/
theorem isMatched_idUnit (x : Word O) :
    R.IsMatched P (f := .id x) (g := .comp (.id x) (.idInv x)) (λ_ (𝟙 (x.eval obj))).symm :=
  fun l => ⟨Iso.refl _, h.refl _, matches_idUnit x l⟩

/-- The counit of an identity's equivalence is matched. -/
theorem isMatched_idCounit (x : Word O) :
    R.IsMatched P (f := .comp (.idInv x) (.id x)) (g := .id x) (λ_ (𝟙 (x.eval obj))) :=
  fun l => ⟨Iso.refl _, h.refl _, matches_idCounit x l⟩

/-- The unit of an associator is matched. -/
theorem isMatched_assocUnit (x y z : Word O) :
    R.IsMatched P (f := .id _) (g := .comp (.assoc x y z) (.assocInv x y z))
      (associator (x.eval obj) (y.eval obj) (z.eval obj)).unit :=
  fun l => ⟨Iso.refl _, h.refl _, matches_assocUnit x y z l⟩

/-- The counit of an associator is matched. -/
theorem isMatched_assocCounit (x y z : Word O) :
    R.IsMatched P (f := .comp (.assocInv x y z) (.assoc x y z)) (g := .id _)
      (associator (x.eval obj) (y.eval obj) (z.eval obj)).counit :=
  fun l => ⟨Iso.refl _, h.refl _, matches_assocCounit x y z l⟩

/-- The unit of a left unitor is matched. -/
theorem isMatched_leftUnitorUnit (x : Word O) :
    R.IsMatched P (f := .id _) (g := .comp (.leftUnitor x) (.leftUnitorInv x))
      (leftUnitor (x.eval obj)).unit :=
  fun l => ⟨Iso.refl _, h.refl _, matches_leftUnitorUnit x l⟩

/-- The counit of a left unitor is matched. -/
theorem isMatched_leftUnitorCounit (x : Word O) :
    R.IsMatched P (f := .comp (.leftUnitorInv x) (.leftUnitor x)) (g := .id _)
      (leftUnitor (x.eval obj)).counit :=
  fun l => ⟨Iso.refl _, h.refl _, matches_leftUnitorCounit x l⟩

/-- The unit of a right unitor is matched. -/
theorem isMatched_rightUnitorUnit (x : Word O) :
    R.IsMatched P (f := .id _) (g := .comp (.rightUnitor x) (.rightUnitorInv x))
      (rightUnitor (x.eval obj)).unit :=
  fun l => ⟨Iso.refl _, h.refl _, matches_rightUnitorUnit x l⟩

/-- The counit of a right unitor is matched. -/
theorem isMatched_rightUnitorCounit (x : Word O) :
    R.IsMatched P (f := .comp (.rightUnitorInv x) (.rightUnitor x)) (g := .id _)
      (rightUnitor (x.eval obj)).counit :=
  fun l => ⟨Iso.refl _, h.refl _, matches_rightUnitorCounit x l⟩

end Canon.SymmetricMonoidalComputad.LayerReading
