import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.MiddleUnitReadings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.PentagonatorMatched

/-!
# The middle unit is matched

The paths of both sides of a middle unit are empty, and its cell matches their identification.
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

/-- The middle unit is matched. -/
theorem isMatched_middleUnit (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    (a b : Word O) :
    R.IsMatched P
      (f := .comp (.tensor (.rightUnitor a) (.id b))
        (.comp (.assoc a .unit b) (.tensor (.id a) (.leftUnitor b))))
      (g := .id (.tensor a b))
      (middleUnit (a.eval obj) (b.eval obj)) := by
  have eT : ∀ {L : List O} (x : Word O), (Layers.nil (G := G) _).append (x.liftLayers (.nil L)) =
      Layers.nil (G := G) (x.flatten L) := fun x => x.liftLayers_nil _
  refine IsMatched.of_eqToHom h (fun l => ?e) fun l => ?_
  case e =>
    exact congrArg₂ Layers.append (eT (L := b.flatten l) (.tensor a .unit))
      (congrArg₂ Layers.append rfl (eT (L := b.flatten l) a))
  have n₁ := isNatural_tensorPathSquare_nil (R.square (.rightUnitor a) (b.flatten l))
  have n₃ := isNatural_tensorPathSquare_nil (R.square (.id a) (b.flatten l))
  have h₁ := (BicatSquare.isNatural_refl (associatorNat
      (rightUnitor (a.eval obj)).hom (𝟙 (b.eval obj))
      (𝟙 (nest obj l)))).paste
    ((BicatSquare.isNatural_refl (BicatSquare.tensor
      (BicatSquare.id (rightUnitor (a.eval obj)).hom)
      (R.square (.id b) l))).paste n₁)
  have h₃ := (BicatSquare.isNatural_refl (associatorNat (𝟙 (a.eval obj))
      (leftUnitor (b.eval obj)).hom (𝟙 (nest obj l)))).paste
    ((BicatSquare.isNatural_refl (BicatSquare.tensor (BicatSquare.id (𝟙 (a.eval obj)))
      (R.square (.leftUnitor b) l))).paste n₃)
  have hi := isNatural_comp_nil (obj := obj) (layerHom := layerHom) (p := .nil _)
    (q := R.layers (.tensor (.id a) (.leftUnitor b)) l) rfl (eT a)
    (compTensorRight _ _ _)
    (BicatSquare.isNatural_refl (R.square (.assoc a .unit b) l)) h₃
  have hf := isNatural_comp_nil (obj := obj) (layerHom := layerHom)
    (p := R.layers (.tensor (.rightUnitor a) (.id b)) l)
    (q := R.layers (.comp (.assoc a .unit b) (.tensor (.id a) (.leftUnitor b))) l)
    (eT (.tensor a .unit)) (eT a) (compTensorRight _ _ _) h₁ hi
  have hp := isNatural_middleUnit_readings (a.eval obj) (b.eval obj) (b.reading obj l)
    (a.reading obj (b.flatten l))
  have hq := hf.trans hp
  refine Eq.mp ?_ hq
  simp only [Category.id_comp, Category.comp_id]
  rfl

end Canon.SymmetricMonoidalComputad.LayerReading
