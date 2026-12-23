import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LeftUnitReadings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.PentagonatorMatched

/-!
# The left unit is matched

The paths of both sides of a left unit 2-cell are empty, and the cell matches their identification.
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

/-- The left unit is matched. -/
theorem isMatched_leftUnit (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (a b : Word O) :
    R.IsMatched P (f := .tensor (.leftUnitor a) (.id b))
      (g := .comp (.assoc .unit a b) (.leftUnitor (.tensor a b)))
      (leftUnit (a.eval obj) (b.eval obj)) := by
  have eT : ∀ {L : List O} (x : Word O), (Layers.nil (G := G) _).append (x.liftLayers (.nil L)) =
      Layers.nil (G := G) (x.flatten L) := fun x => x.liftLayers_nil _
  refine IsMatched.of_eqToHom h (fun l => ?e) fun l => ?_
  case e => exact eT (L := b.flatten l) a
  have n₁ := isNatural_tensorPathSquare_nil (R.square (.leftUnitor a) (b.flatten l))
  have hf := (BicatSquare.isNatural_refl (associatorNat
      (leftUnitor (a.eval obj)).hom (𝟙 (b.eval obj)) (𝟙 (nest obj l)))).paste
    ((BicatSquare.isNatural_refl (BicatSquare.tensor
      (BicatSquare.id (leftUnitor (a.eval obj)).hom) (R.square (.id b) l))).paste n₁)
  have hg := isNatural_comp_nil (obj := obj) (layerHom := layerHom) (p := .nil _) (q := .nil _)
    rfl rfl (compTensorRight _ _ _)
    (BicatSquare.isNatural_refl (R.square (.assoc .unit a b) l))
    (BicatSquare.isNatural_refl (R.square (.leftUnitor (.tensor a b)) l))
  have hp := isNatural_leftUnit_readings (a.eval obj) (b.eval obj) (b.reading obj l)
    (a.reading obj (b.flatten l))
  have hg' := BicatSquare.IsNatural.inv_cells
    (p := Iso.refl (tensorHom (Sentence.eval obj hom
      (.comp (.assoc .unit a b) (.leftUnitor (.tensor a b)))) (𝟙 (nest obj l))))
    (q := Iso.refl (𝟙 (nest obj (((Word.tensor (.tensor .unit a) b)).flatten l)))) hg
  refine Eq.mp ?_ ((hf.trans hp).trans hg')
  simp only [Category.id_comp, Category.comp_id, Iso.refl_inv]
  rfl

end Canon.SymmetricMonoidalComputad.LayerReading
