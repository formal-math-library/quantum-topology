import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.NestReading
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ReadingCells

/-!
# Sentences as paths of layers

Given paths of layers for the generators and for the braidings, with the squares that relate them
through readings, every sentence `f : x → y` has a path `layers f l` from the letters of `x` in
front of `l` to those of `y`, and a square between the readings of `x` and `y` with sides `f ⊗ l`
and that path.

## Main definitions

* `SymmetricMonoidalComputad.LayerReading`: the given paths and squares.
* `LayerReading.layers` and `LayerReading.square`.
-/

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- Paths of layers for the generating 1-morphisms and the braidings of words, with squares
through the readings. -/
structure LayerReading (obj : O → B) {H : Word O → Word O → Type t}
    (hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj))
    (G : List O → List O → Type g)
    (layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')) where
  /-- The path of a generator in front of a list. -/
  gen {a b : Word O} (h : H a b) (l : List O) : Layers G (a.flatten l) (b.flatten l)
  /-- The square of a generator. -/
  genSquare {a b : Word O} (h : H a b) (l : List O) :
    BicatSquare (a.reading obj l) (b.reading obj l) (tensorHom (hom h) (𝟙 (nest obj l)))
      ((gen h l).eval obj layerHom)
  /-- The path of a braiding in front of a list. -/
  braid (a b : Word O) (l : List O) :
    Layers G ((Word.tensor a b).flatten l) ((Word.tensor b a).flatten l)
  /-- The square of a braiding. -/
  braidSquare (a b : Word O) (l : List O) :
    BicatSquare ((Word.tensor a b).reading obj l) ((Word.tensor b a).reading obj l)
      (tensorHom (braiding (a.eval obj) (b.eval obj)) (𝟙 (nest obj l)))
      ((braid a b l).eval obj layerHom)

namespace LayerReading

variable {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  (R : LayerReading obj hom G layerHom)

/-- The path of a sentence. -/
@[reducible]
def layers : ∀ {x y : Word O}, Sentence H x y → ∀ l : List O,
    Layers G (x.flatten l) (y.flatten l)
  | _, _, .of h, l => R.gen h l
  | _, _, .id _, _ => .nil _
  | _, _, .idInv _, _ => .nil _
  | _, _, .assoc _ _ _, _ => .nil _
  | _, _, .assocInv _ _ _, _ => .nil _
  | _, _, .leftUnitor _, _ => .nil _
  | _, _, .leftUnitorInv _, _ => .nil _
  | _, _, .rightUnitor _, _ => .nil _
  | _, _, .rightUnitorInv _, _ => .nil _
  | _, _, .braiding a b, l => R.braid a b l
  | _, _, .braidingInv a b, l => R.braid b a l
  | _, _, .comp f g, l => (layers f l).append (layers g l)
  | _, _, .tensor (a' := x') (b := y) f g, l =>
      (layers f (y.flatten l)).append (x'.liftLayers (layers g l))

/-- The square on the tensor product of a 1-morphism with a path: the 1-morphism is read in front
of the source of the path, and the path slides through the reading of its target. -/
def tensorPathSquare {x x' : Word O} {m m' : List O} {f : x.eval obj ⟶ x'.eval obj}
    {p : Layers G (x.flatten m) (x'.flatten m)}
    (s : BicatSquare (x.reading obj m) (x'.reading obj m) (tensorHom f (𝟙 (nest obj m)))
      (p.eval obj layerHom))
    (q : Layers G m m') :
    BicatSquare (x.reading obj m) (x'.reading obj m') (tensorHom f (q.eval obj layerHom))
      ((p.append (x'.liftLayers q)).eval obj layerHom) :=
  BicatSquare.changeSides
    (tensorComp f (𝟙 (nest obj m)) (𝟙 (x'.eval obj)) (q.eval obj layerHom) ≪≫
      tensorIso (ρ_ f) (λ_ (q.eval obj layerHom)))
    (Layers.evalAppend obj layerHom p (x'.liftLayers q)).symm
    (BicatSquare.comp s (x'.slide obj layerHom q))

/-- The square of a sentence between the readings of its source and target. -/
def square : ∀ {x y : Word O} (f : Sentence H x y) (l : List O),
    BicatSquare (x.reading obj l) (y.reading obj l)
      (tensorHom (f.eval obj hom) (𝟙 (nest obj l))) ((R.layers f l).eval obj layerHom)
  | _, _, .of h, l => R.genSquare h l
  | _, _, .id x, l =>
      BicatSquare.changeSides (tensorId (x.eval obj) (nest obj l)).symm (Iso.refl _)
        (BicatSquare.idSides (x.reading obj l))
  | _, _, .idInv x, l =>
      BicatSquare.changeSides (tensorId (x.eval obj) (nest obj l)).symm (Iso.refl _)
        (BicatSquare.idSides (x.reading obj l))
  | _, _, .assoc x y z, l =>
      rebracketIso (z.reading obj l) (y.reading obj (z.flatten l))
        (x.reading obj (y.flatten (z.flatten l))) ≪≫ (ρ_ _).symm
  | _, _, .assocInv x y z, l =>
      inverseSquare (.ofEquivalence _)
        (rebracketIso (z.reading obj l) (y.reading obj (z.flatten l))
          (x.reading obj (y.flatten (z.flatten l))) ≪≫ (ρ_ _).symm)
  | _, _, .leftUnitor x, l => leftUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm
  | _, _, .leftUnitorInv x, l =>
      inverseSquare (.ofEquivalence _) (leftUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm)
  | _, _, .rightUnitor x, l => rightUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm
  | _, _, .rightUnitorInv x, l =>
      inverseSquare (.ofEquivalence _) (rightUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm)
  | _, _, .braiding a b, l => R.braidSquare a b l
  | _, _, .braidingInv a b, l => R.braidSquare b a l
  | _, _, .comp f g, l =>
      BicatSquare.changeSides (compTensorRight (f.eval obj hom) (g.eval obj hom) (nest obj l))
        (Layers.evalAppend obj layerHom (R.layers f l) (R.layers g l)).symm
        (BicatSquare.comp (square f l) (square g l))
  | _, _, .tensor (a := x) (a' := x') (b := y) (b' := y') f g, l =>
      BicatSquare.paste (associatorNat (f.eval obj hom) (g.eval obj hom) (𝟙 (nest obj l)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (f.eval obj hom)) (square g l))
          (tensorPathSquare (square f (y.flatten l)) (R.layers g l)))

end LayerReading

end Canon.SymmetricMonoidalComputad
