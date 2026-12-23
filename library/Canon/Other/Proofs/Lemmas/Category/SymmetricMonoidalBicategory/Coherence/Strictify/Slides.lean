import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Matched
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Tensor
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Squares

/-!
# Sentences slide

A sentence slides when the exchange of its path with any path behind its letters is in a given
congruence. Composites and identities slide.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

/-- The interchange with an identity is the comparison of unitors. -/
theorem SymmetricMonoidalBicategoryData.interchange_id_left {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] (a : B) {b b' : B} (g : b ⟶ b') :
    (tensorId a b).inv ▷ tensorHom (𝟙 a) g ≫ (interchange (𝟙 a) g).hom =
      ((λ_ (tensorHom (𝟙 a) g)).hom ≫ (ρ_ (tensorHom (𝟙 a) g)).inv) ≫
        tensorHom (𝟙 a) g ◁ (tensorId a b').inv := by
  have hr : tensorHom (𝟙 a) g ◁ (tensorId a b').inv ≫ (tensorComp (𝟙 a) g (𝟙 a) (𝟙 b')).hom ≫
      tensorHom₂ (λ_ (𝟙 a)).hom (ρ_ g).hom = (ρ_ (tensorHom (𝟙 a) g)).hom := by
    rw [unitors_equal, show tensorHom₂ (ρ_ (𝟙 a)).hom (ρ_ g).hom =
      tensor.map₂ (ρ_ (𝟙 a ×ₘ g : (a, b) ⟶ (a, b'))).hom from rfl, tensor.map₂_right_unitor]
    simp
  have hl : (tensorId a b).inv ▷ tensorHom (𝟙 a) g ≫ (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) g).hom ≫
      tensorHom₂ (λ_ (𝟙 a)).hom (λ_ g).hom = (λ_ (tensorHom (𝟙 a) g)).hom := by
    rw [show tensorHom₂ (λ_ (𝟙 a)).hom (λ_ g).hom =
      tensor.map₂ (λ_ (𝟙 a ×ₘ g : (a, b) ⟶ (a, b'))).hom from rfl, tensor.map₂_left_unitor]
    simp
  change _ ≫ (tensorComp _ _ _ _).hom ≫
      tensorHom₂ ((ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv) ((λ_ g).hom ≫ (ρ_ g).inv) ≫
        (tensorComp _ _ _ _).inv = _
  rw [← unitors_equal, HomFunctor.tensorHom₂_comp, Category.assoc, reassoc_of% hl]
  simp only [Category.assoc]
  congr 1
  rw [← cancel_mono (tensorComp (𝟙 a) g (𝟙 a) (𝟙 b')).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (tensorIso (λ_ (𝟙 a)) (ρ_ g)).hom]
  change tensorHom₂ _ _ ≫ tensorHom₂ (λ_ (𝟙 a)).hom (ρ_ g).hom =
    (_ ≫ _ ≫ _) ≫ tensorHom₂ (λ_ (𝟙 a)).hom (ρ_ g).hom
  rw [← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id, Iso.inv_hom_id, HomFunctor.tensorHom₂_id,
    Category.assoc, Category.assoc, hr, Iso.inv_hom_id]

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  (R : LayerReading obj hom G layerHom)
  (P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop)

/-- A sentence slides in a congruence when it contains the exchange of its path with every path
behind its letters. -/
def Slides {x y : Word O} (f : Sentence H x y) : Prop :=
  ∀ {m m' : List O} (q : Layers G m m'),
    P (p := (R.layers f m).append (y.liftLayers q))
      (q := (x.liftLayers q).append (R.layers f m'))
      ((R.layers f m).evalAppend obj layerHom (y.liftLayers q) ≪≫
        exchange (R.square f m) (R.square f m') q ≪≫
        ((x.liftLayers q).evalAppend obj layerHom (R.layers f m')).symm)

variable {R} {P}

/-- The exchange of a composite is that of its second factor, then that of its first. -/
theorem exchange_comp {x y z : Word O} (f : Sentence H x y) (g : Sentence H y z) {m m' : List O}
    (q : Layers G m m') :
    (exchange (R.square (.comp f g) m) (R.square (.comp f g) m') q).hom =
      ((R.layers f m).evalAppend obj layerHom (R.layers g m)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (exchange (R.square g m) (R.square g m') q).hom ≫ (α_ _ _ _).inv ≫
        (exchange (R.square f m) (R.square f m') q).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((R.layers f m').evalAppend obj layerHom (R.layers g m')).inv := by
  have hI := SymmetricMonoidalBicategoryData.isNatural_interchange_comp (f.eval obj hom)
    (g.eval obj hom) (q.eval obj layerHom)
  have hn := (((BicatSquare.isNatural_comp_assoc (R.square f m) (R.square g m)
      (z.slide obj layerHom q)).trans
    ((BicatSquare.isNatural_refl (R.square f m)).comp
      (isNatural_exchange (R.square g m) (R.square g m') q))).trans
    ((BicatSquare.isNatural_comp_assoc (R.square f m) (y.slide obj layerHom q)
      (R.square g m')).inv_cells)).trans
    ((((isNatural_exchange (R.square f m) (R.square f m') q).comp
      (BicatSquare.isNatural_refl (R.square g m'))).trans
    (BicatSquare.isNatural_comp_assoc (x.slide obj layerHom q) (R.square f m')
      (R.square g m'))))
  refine (BicatSquare.IsNatural.eq_transport (x.readingInverse obj m) ?_).symm
  change BicatSquare.IsNatural (BicatSquare.comp (BicatSquare.changeSides _ _ _) _)
    (BicatSquare.comp _ (BicatSquare.changeSides _ _ _)) _ _
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right]
  refine hn.changeSides ?_ (by simp)
  simpa [BicatSquare.IsNatural] using hI

/-- The exchanges of two sentences differ by cells which their difference matches. -/
theorem exchange_matches {x y : Word O} {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom}
    {m m' : List O} {n : (R.layers f m).eval obj layerHom ≅ (R.layers g m).eval obj layerHom}
    {n' : (R.layers f m').eval obj layerHom ≅ (R.layers g m').eval obj layerHom}
    (hn : R.Matches η.hom m n.hom) (hn' : R.Matches η.hom m' n'.hom) (q : Layers G m m') :
    (exchange (R.square g m) (R.square g m') q).hom =
      n.inv ▷ _ ≫ (exchange (R.square f m) (R.square f m') q).hom ≫ _ ◁ n'.hom := by
  refine (BicatSquare.IsNatural.eq_transport (x.readingInverse obj m) ?_).symm
  have hc := (((BicatSquare.IsNatural.inv_cells (p := tensorIso η (Iso.refl (𝟙 (nest obj m))))
      (q := n) hn).comp (BicatSquare.isNatural_refl (y.slide obj layerHom q))).trans
      (isNatural_exchange (R.square f m) (R.square f m') q)).trans
    ((BicatSquare.isNatural_refl (x.slide obj layerHom q)).comp hn')
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    Category.assoc] at hc
  convert hc using 1
  have hi := SymmetricMonoidalBicategoryData.isNatural_interchange η.hom (q.eval obj layerHom)
  simp only [BicatSquare.IsNatural] at hi
  rw [← hi, ← comp_whiskerRight_assoc]
  erw [← HomFunctor.tensorHom₂_comp]
  rw [Iso.inv_hom_id, Iso.refl_inv, Category.comp_id, HomFunctor.tensorHom₂_id, id_whiskerRight,
    Category.id_comp]

/-- A composite of sliding sentences slides. -/
theorem Slides.comp (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) {x y z : Word O}
    {f : Sentence H x y} {g : Sentence H y z} (hf : R.Slides P f) (hg : R.Slides P g) :
    R.Slides P (.comp f g) := by
  intro m m' q
  have hq :=
      h.trans (h.eqToIso (Layers.append_assoc (R.layers f m) (R.layers g m) (z.liftLayers q)))
    (h.trans (h.prependPath (R.layers f m) (hg q))
      (h.trans (h.eqToIso (Layers.append_assoc (R.layers f m) (y.liftLayers q)
          (R.layers g m')).symm)
        (h.trans (h.append (R.layers g m') (hf q))
          (h.eqToIso (Layers.append_assoc (x.liftLayers q) (R.layers f m') (R.layers g m'))))))
  refine (congrArg (fun i => P (p := (R.layers (.comp f g) m).append (z.liftLayers q))
    (q := (x.liftLayers q).append (R.layers (.comp f g) m')) i) (Iso.ext ?_)).mpr hq
  have h₁ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (R.layers f m) (R.layers g m)
    (z.liftLayers q)
  have h₂ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (R.layers f m) (y.liftLayers q)
    (R.layers g m')
  have h₃ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (x.liftLayers q) (R.layers f m')
    (R.layers g m')
  rw [← cancel_mono (whiskerLeftIso _ (Layers.evalAppend obj layerHom _ _)).inv] at h₁ h₃
  rw [← cancel_mono (Layers.evalAppend obj layerHom _ _).inv] at h₁ h₃
  simp only [whiskerLeftIso_inv, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id,
    Category.comp_id] at h₁ h₃
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom, Iso.symm_hom,
    exchange_comp, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  have h₂' : eqToHom (congrArg (Layers.eval obj layerHom)
        (Layers.append_assoc (R.layers f m) (y.liftLayers q) (R.layers g m')).symm) ≫
        (Layers.evalAppend obj layerHom ((R.layers f m).append (y.liftLayers q))
            (R.layers g m')).hom ≫
          (Layers.evalAppend obj layerHom (R.layers f m) (y.liftLayers q)).hom ▷ _ =
      (Layers.evalAppend obj layerHom (R.layers f m) _).hom ≫
        _ ◁ (Layers.evalAppend obj layerHom (y.liftLayers q) (R.layers g m')).hom ≫
        (α_ _ _ _).inv := by
    rw [← cancel_mono (α_ _ _ _).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← h₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h₁, h₃, reassoc_of% h₂']
  simp

/-- The exchange of an identity is the comparison of unitors. -/
theorem exchange_id (x : Word O) {m m' : List O} (q : Layers G m m') :
    (exchange (R.square (.id x) m) (R.square (.id x) m') q).hom =
      (λ_ ((x.liftLayers q).eval obj layerHom)).hom ≫ (ρ_ _).inv := by
  refine (BicatSquare.IsNatural.eq_transport (x.readingInverse obj m) ?_).symm
  change BicatSquare.IsNatural (BicatSquare.comp (BicatSquare.changeSides _ _ _) _)
    (BicatSquare.comp _ (BicatSquare.changeSides _ _ _)) _ _
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right]
  refine ((BicatSquare.isNatural_idSides_comp (x.slide obj layerHom q)).trans
    (BicatSquare.isNatural_comp_idSides (x.slide obj layerHom q)).inv_cells).changeSides ?_
    (by simp)
  simpa using interchange_id_left (x.eval obj) (q.eval obj layerHom)

/-- An identity slides. -/
theorem slides_id (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) (x : Word O) :
    R.Slides P (.id x) := fun q => h.mem_unitor_comparison _ (exchange_id x q)

/-- A sentence matched to a sliding one slides. -/
theorem Slides.of_isMatched (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) {x y : Word O}
    {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom} (hη : R.IsMatched P η)
    (hf : R.Slides P f) : R.Slides P g := by
  intro m m' q
  obtain ⟨n, hn, hl⟩ := hη m
  obtain ⟨n', hn', hl'⟩ := hη m'
  refine (congrArg (fun i => P (p := (R.layers g m).append (y.liftLayers q))
    (q := (x.liftLayers q).append (R.layers g m')) i) (Iso.ext ?_)).mpr
    (h.trans (h.append (y.liftLayers q) (h.symm hn))
      (h.trans (hf q) (h.prependPath (x.liftLayers q) hn')))
  simp [exchange_matches hl hl']

end SymmetricMonoidalComputad.LayerReading

end Canon
