import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.PentagonSquares
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.NaturalityMatched

/-!
# The pentagonator is matched

The paths of both sides of a pentagonator are empty, and its cell matches their identification.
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

/-- A composite of squares on empty paths is natural to that of squares with identity sides. -/
theorem isNatural_comp_nil {L : List O} {x y z : B} {u : x ⟶ nest obj L} {v : y ⟶ nest obj L}
    {k : z ⟶ nest obj L} {f : x ⟶ y} {f' : y ⟶ z} {F : x ⟶ z} {p q : Layers G L L}
    (hp : p = .nil L) (hq : q = .nil L) (i : f ≫ f' ≅ F)
    {s : BicatSquare u v f (p.eval obj layerHom)} {t : BicatSquare v k f' (q.eval obj layerHom)}
    {s' : BicatSquare u v f (𝟙 (nest obj L))} {t' : BicatSquare v k f' (𝟙 (nest obj L))}
    (hs : BicatSquare.IsNatural s s' (𝟙 f) (eqToHom (congrArg (Layers.eval obj layerHom) hp)))
    (ht : BicatSquare.IsNatural t t' (𝟙 f') (eqToHom (congrArg (Layers.eval obj layerHom) hq))) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides i (Layers.evalAppend obj layerHom p q).symm (BicatSquare.comp s t))
      (BicatSquare.changeSides i (λ_ (𝟙 (nest obj L))) (BicatSquare.comp s' t')) (𝟙 F)
      (eqToHom (congrArg (Layers.eval obj layerHom)
        ((congrArg₂ Layers.append hp hq).trans (Layers.append_nil _)))) := by
  subst hp hq
  refine (hs.comp ht).changeSides (by simp) ?_
  simp [Layers.evalAppend]

/-- The pentagonator is matched. -/
theorem isMatched_pentagonator (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (a b c d : Word O) :
    R.IsMatched P
      (f := .comp (.tensor (.assoc a b c) (.id d))
        (.comp (.assoc a (.tensor b c) d) (.tensor (.id a) (.assoc b c d))))
      (g := .comp (.assoc (.tensor a b) c d) (.assoc a b (.tensor c d)))
      (pentagonator (a.eval obj) (b.eval obj) (c.eval obj) (d.eval obj)) := by
  have eT : ∀ {L : List O} (x : Word O), (Layers.nil (G := G) _).append (x.liftLayers (.nil L)) =
      Layers.nil (G := G) (x.flatten L) := fun x => x.liftLayers_nil _
  refine IsMatched.of_eqToHom h (fun l => ?e) fun l => ?_
  case e =>
    exact congrArg₂ Layers.append (eT (L := d.flatten l) (.tensor a (.tensor b c)))
      (congrArg₂ Layers.append rfl (eT (L := (Word.tensor b (.tensor c d)).flatten l) a))
  have n₁ := isNatural_tensorPathSquare_nil (R.square (.assoc a b c) (d.flatten l))
  have n₃ := isNatural_tensorPathSquare_nil
    (R.square (.id a) ((Word.tensor b (.tensor c d)).flatten l))
  have h₁ := (BicatSquare.isNatural_refl (associatorNat
      (associator (a.eval obj) (b.eval obj) (c.eval obj)).hom (𝟙 (d.eval obj))
      (𝟙 (nest obj l)))).paste
    ((BicatSquare.isNatural_refl (BicatSquare.tensor
      (BicatSquare.id (associator (a.eval obj) (b.eval obj) (c.eval obj)).hom)
      (R.square (.id d) l))).paste n₁)
  have h₃ := (BicatSquare.isNatural_refl (associatorNat (𝟙 (a.eval obj))
      (associator (b.eval obj) (c.eval obj) (d.eval obj)).hom (𝟙 (nest obj l)))).paste
    ((BicatSquare.isNatural_refl (BicatSquare.tensor (BicatSquare.id (𝟙 (a.eval obj)))
      (R.square (.assoc b c d) l))).paste n₃)
  have hi := isNatural_comp_nil (obj := obj) (layerHom := layerHom) (p := .nil _)
    (q := R.layers (.tensor (.id a) (.assoc b c d)) l) rfl (eT a)
    (compTensorRight _ _ _)
    (BicatSquare.isNatural_refl (R.square (.assoc a (.tensor b c) d) l)) h₃
  have hf := isNatural_comp_nil (obj := obj) (layerHom := layerHom)
    (p := R.layers (.tensor (.assoc a b c) (.id d)) l)
    (q := R.layers (.comp (.assoc a (.tensor b c) d) (.tensor (.id a) (.assoc b c d))) l)
    (eT (.tensor a (.tensor b c))) (eT a) (compTensorRight _ _ _) h₁ hi
  have hg :=
      isNatural_comp_nil (obj := obj) (layerHom := layerHom) (p := .nil _) (q := .nil _) rfl rfl
    (compTensorRight _ _ _)
    (BicatSquare.isNatural_refl (R.square (.assoc (.tensor a b) c d) l))
    (BicatSquare.isNatural_refl (R.square (.assoc a b (.tensor c d)) l))
  have hp := isNatural_rebracketIso_pentagon (a := a.eval obj) (b := b.eval obj) (c := c.eval obj)
    (d := d.eval obj) (d.reading obj l) (c.reading obj (d.flatten l))
    (b.reading obj (c.flatten (d.flatten l))) (a.reading obj (b.flatten (c.flatten (d.flatten l))))
  have hg' := BicatSquare.IsNatural.inv_cells
    (p := Iso.refl (tensorHom (Sentence.eval obj hom
      (.comp (.assoc (.tensor a b) c d) (.assoc a b (.tensor c d)))) (𝟙 (nest obj l))))
    (q := Iso.refl (𝟙 (nest obj (((Word.tensor (.tensor (.tensor a b) c) d)).flatten l)))) hg
  refine Eq.mp ?_ ((hf.trans hp).trans hg')
  · simp only [Category.id_comp, Category.comp_id, Iso.refl_inv]
    rfl

end Canon.SymmetricMonoidalComputad.LayerReading
