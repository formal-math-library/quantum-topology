import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.RightUnitReadings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.PentagonatorMatched

/-!
# The right unit is matched

The paths of both sides of a right unit 2-cell are empty, and the cell matches their identification.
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

/-- The right unit is matched. -/
theorem isMatched_rightUnit (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (a b : Word O) :
    R.IsMatched P (f := .tensor (.id a) (.rightUnitor b))
      (g := .comp (.rightUnitor (.tensor a b)) (.assoc a b .unit))
      (rightUnit (a.eval obj) (b.eval obj)) := by
  have eT : ∀ {L : List O} (x : Word O), (Layers.nil (G := G) _).append (x.liftLayers (.nil L)) =
      Layers.nil (G := G) (x.flatten L) := fun x => x.liftLayers_nil _
  refine IsMatched.of_eqToHom h (fun l => ?e) fun l => ?_
  case e => exact eT (L := b.flatten l) a
  have n₃ := isNatural_tensorPathSquare_nil (R.square (.id a) (b.flatten l))
  have hf := (BicatSquare.isNatural_refl (associatorNat (𝟙 (a.eval obj))
      (rightUnitor (b.eval obj)).hom (𝟙 (nest obj l)))).paste
    ((BicatSquare.isNatural_refl (BicatSquare.tensor (BicatSquare.id (𝟙 (a.eval obj)))
      (R.square (.rightUnitor b) l))).paste n₃)
  have hg := isNatural_comp_nil (obj := obj) (layerHom := layerHom) (p := .nil _) (q := .nil _)
    rfl rfl (compTensorRight _ _ _)
    (BicatSquare.isNatural_refl (R.square (.rightUnitor (.tensor a b)) l))
    (BicatSquare.isNatural_refl (R.square (.assoc a b .unit) l))
  have hp := isNatural_rightUnit_readings (a.eval obj) (b.eval obj) (b.reading obj l)
    (a.reading obj (b.flatten l))
  have hg' := BicatSquare.IsNatural.inv_cells
    (p := Iso.refl (tensorHom (Sentence.eval obj hom
      (.comp (.rightUnitor (.tensor a b)) (.assoc a b .unit))) (𝟙 (nest obj l))))
    (q := Iso.refl (𝟙 (nest obj ((Word.tensor a b).flatten l)))) hg
  refine Eq.mp ?_ ((hf.trans hp).trans hg')
  simp only [Category.id_comp, Category.comp_id, Iso.refl_inv]
  rfl

end Canon.SymmetricMonoidalComputad.LayerReading
