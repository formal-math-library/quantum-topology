import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Exchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Squares

/-!
# The paths of the braidings of words

The braiding of two words, read in front of a list, is a path of exchanges of neighbouring letters.
The paths and squares are defined by recursion on the words: a product in the first place splits
by the hexagonator `S`, one in the second place by `R`, two letters give an exchange and the unit
gives the empty path through the comparison of the braiding with the unitors.

## Main definitions

* `SymmetricMonoidalComputad.PathReading`: paths with squares for one 1-morphism, in front of
  every list, with the operations of the structure.
* `SymmetricMonoidalComputad.braidReading`: those of the braiding of two words.
* `SymmetricMonoidalComputad.LayerReading.ofGenerators`: the reading extending given generators.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalBicategory BicatSquare

universe w v u t g

namespace SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The braiding with a product splits into the two braidings, by the hexagonator `R`. -/
def braidingSplitForward (a b c : B) :
    braiding a (tensorObj b c) ≅
      ((associator a b c).inv ≫ tensorHom (braiding a b) (𝟙 c) ≫ (associator b a c).hom) ≫
        tensorHom (𝟙 b) (braiding a c) ≫ (associator b c a).inv :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (associator b c a).unit ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (hexagonExchange a b c).symm _ ≪≫ α_ _ _ _

/-- The braiding with the unit is the composite of the inverses of the unitors. -/
def braidingUnitSplit (a : B) :
    braiding a unit ≅ (rightUnitor a).inv ≫ (leftUnitor a).inv :=
  (λ_ _).symm ≪≫ whiskerRightIso (rightUnitor a).counit.symm _ ≪≫
    whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ (leftUnitor a).unit) ≪⊗≫
    whiskerLeftIso (rightUnitor a).inv (whiskerRightIso (braidingUnitIso a) (leftUnitor a).inv)
      ≪⊗≫ Iso.refl ((rightUnitor a).inv ≫ (leftUnitor a).inv)

/-- The braiding of the unit with an object is the composite of the unitors, inverse to that with
the unit in the second place. -/
def unitBraidingSplit (a : B) :
    braiding unit a ≅ (leftUnitor a).hom ≫ (rightUnitor a).hom :=
  WeakInverse.isoInv (braidingInverse a unit)
    ((WeakInverse.ofEquivalence (rightUnitor a)).symm.comp
      (WeakInverse.ofEquivalence (leftUnitor a)).symm)
    (braidingUnitSplit a)

/-- An associator between an identity and a reading by identities is the associator. -/
def associatorReadingIso (a b c : B) :
    (associator a b c).hom ≫ tensorHom (𝟙 a) (𝟙 (tensorObj b c)) ≫ 𝟙 _ ≅
      (associator a b c).hom :=
  whiskerLeftIso _ (ρ_ _ ≪≫ tensorId a (tensorObj b c)) ≪≫ ρ_ _

/-- The braiding of the first two factors, read after bracketing to the right, is their exchange. -/
def swapHeadSquare (a b c : B) :
    BicatSquare (associator a b c).hom (associator b a c).hom (tensorHom (braiding a b) (𝟙 c))
      (swapHead a b c) :=
  (λ_ _).symm ≪≫ whiskerRightIso (associator a b c).unit _ ≪≫ α_ _ _ _

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]
  (obj : O → B) (G : List O → List O → Type g)
  (layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L'))

/-- Paths with squares through readings for a 1-morphism between the values of two words, in
front of every list. -/
structure PathReading (x y : Word O) (f : x.eval obj ⟶ y.eval obj) where
  /-- The path in front of a list. -/
  path (l : List O) : Layers G (x.flatten l) (y.flatten l)
  /-- The square in front of a list. -/
  square (l : List O) :
    BicatSquare (x.reading obj l) (y.reading obj l) (tensorHom f (𝟙 (nest obj l)))
      ((path l).eval obj layerHom)

namespace PathReading

variable {obj} {G} {layerHom} {x y z : Word O}

/-- An identity. -/
def id (x : Word O) : PathReading obj G layerHom x x (𝟙 _) where
  path _ := .nil _
  square l := BicatSquare.changeSides (tensorId (x.eval obj) (nest obj l)).symm (Iso.refl _)
    (BicatSquare.idSides (x.reading obj l))

/-- An associator. -/
def assoc (x y z : Word O) :
    PathReading obj G layerHom (.tensor (.tensor x y) z) (.tensor x (.tensor y z))
      (associator (x.eval obj) (y.eval obj) (z.eval obj)).hom where
  path _ := .nil _
  square l := rebracketIso (z.reading obj l) (y.reading obj (z.flatten l))
    (x.reading obj (y.flatten (z.flatten l))) ≪≫ (ρ_ _).symm

/-- An inverse associator. -/
def assocInv (x y z : Word O) :
    PathReading obj G layerHom (.tensor x (.tensor y z)) (.tensor (.tensor x y) z)
      (associator (x.eval obj) (y.eval obj) (z.eval obj)).inv where
  path _ := .nil _
  square l :=
      inverseSquare (.ofEquivalence _) ((assoc (G := G) (layerHom := layerHom) x y z).square l)

/-- An inverse left unitor. -/
def leftUnitorInv (x : Word O) :
    PathReading obj G layerHom x (.tensor .unit x) (leftUnitor (x.eval obj)).inv where
  path _ := .nil _
  square l := inverseSquare (.ofEquivalence _) (leftUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm)

/-- A left unitor. -/
def leftUnitor (x : Word O) :
    PathReading obj G layerHom (.tensor .unit x) x
      (SymmetricMonoidalBicategoryData.leftUnitor (x.eval obj)).hom where
  path _ := .nil _
  square l := leftUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm

/-- A right unitor. -/
def rightUnitor (x : Word O) :
    PathReading obj G layerHom x (.tensor x .unit)
      (SymmetricMonoidalBicategoryData.rightUnitor (x.eval obj)).hom where
  path _ := .nil _
  square l := rightUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm

/-- An inverse right unitor. -/
def rightUnitorInv (x : Word O) :
    PathReading obj G layerHom (.tensor x .unit) x
      (SymmetricMonoidalBicategoryData.rightUnitor (x.eval obj)).inv where
  path _ := .nil _
  square l := inverseSquare (.ofEquivalence _) (rightUnitIso (x.reading obj l) ≪≫ (ρ_ _).symm)

/-- A composite. -/
def comp {f : x.eval obj ⟶ y.eval obj} {g : y.eval obj ⟶ z.eval obj}
    (r : PathReading obj G layerHom x y f) (s : PathReading obj G layerHom y z g) :
    PathReading obj G layerHom x z (f ≫ g) where
  path l := (r.path l).append (s.path l)
  square l := BicatSquare.changeSides (compTensorRight f g (nest obj l))
    (Layers.evalAppend obj layerHom (r.path l) (s.path l)).symm
    (BicatSquare.comp (r.square l) (s.square l))

/-- A tensor product. -/
def tensor {x' y' : Word O} {f : x.eval obj ⟶ x'.eval obj} {g : y.eval obj ⟶ y'.eval obj}
    (r : PathReading obj G layerHom x x' f) (s : PathReading obj G layerHom y y' g) :
    PathReading obj G layerHom (.tensor x y) (.tensor x' y') (tensorHom f g) where
  path l := (r.path (y.flatten l)).append (x'.liftLayers (s.path l))
  square l := BicatSquare.paste (associatorNat f g (𝟙 (nest obj l)))
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (s.square l))
      (LayerReading.tensorPathSquare (r.square (y.flatten l)) (s.path l)))

/-- Paths and squares carried along an invertible 2-cell. -/
def ofIso {f g : x.eval obj ⟶ y.eval obj} (η : g ≅ f) (r : PathReading obj G layerHom x y f) :
    PathReading obj G layerHom x y g where
  path := r.path
  square l := BicatSquare.changeSides (tensorIso η (Iso.refl _)).symm (Iso.refl _) (r.square l)

/-- The exchange of two letters. -/
def swap (a b : O) :
    PathReading obj G layerHom (.tensor (.of a) (.of b)) (.tensor (.of b) (.of a))
      (braiding (obj a) (obj b)) where
  path l := .cons (.swap a b l) (.nil _)
  square l :=
    changeEnds (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
      (associatorReadingIso (obj b) (obj a) (nest obj l)).symm
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (swapHeadSquare (obj a) (obj b) (nest obj l)))

/-- A product in the second place: the hexagonator `R`. -/
def splitForward (a b c : Word O)
    (r : PathReading obj G layerHom (.tensor a b) (.tensor b a)
        (braiding (a.eval obj) (b.eval obj)))
    (s : PathReading obj G layerHom (.tensor a c) (.tensor c a)
      (braiding (a.eval obj) (c.eval obj))) :
    PathReading obj G layerHom (.tensor a (.tensor b c)) (.tensor (.tensor b c) a)
      (braiding (a.eval obj) (tensorObj (b.eval obj) (c.eval obj))) :=
  ofIso (braidingSplitForward _ _ _)
    (((assocInv a b c).comp ((r.tensor (id c)).comp (assoc b a c))).comp
      (((id b).tensor s).comp (assocInv b c a)))

/-- A product in the first place: the hexagonator `S`. -/
def splitReverse (p q b : Word O)
    (r : PathReading obj G layerHom (.tensor p b) (.tensor b p)
        (braiding (p.eval obj) (b.eval obj)))
    (s : PathReading obj G layerHom (.tensor q b) (.tensor b q)
      (braiding (q.eval obj) (b.eval obj))) :
    PathReading obj G layerHom (.tensor (.tensor p q) b) (.tensor b (.tensor p q))
      (braiding (tensorObj (p.eval obj) (q.eval obj)) (b.eval obj)) :=
  ofIso (hexagonatorSplit _ _ _)
    ((assoc p q b).comp
      ((((id p).tensor s).comp ((assocInv p b q).comp (r.tensor (id q)))).comp (assoc b p q)))

end PathReading

variable {obj} {G} {layerHom}

/-- The braiding of the unit with a word. -/
def unitBraidReading : ∀ b : Word O,
    PathReading obj G layerHom (.tensor .unit b) (.tensor b .unit)
      (braiding unit (b.eval obj))
  | .unit =>
      .ofIso (braidingUnitSplit _)
        ((PathReading.rightUnitorInv .unit).comp (.leftUnitorInv .unit))
  | .of x =>
      .ofIso (unitBraidingSplit _) ((PathReading.leftUnitor (.of x)).comp (.rightUnitor (.of x)))
  | .tensor b c => .splitForward .unit b c (unitBraidReading b) (unitBraidReading c)

/-- The braiding of a letter with a word. -/
def letterBraidReading (a : O) : ∀ b : Word O,
    PathReading obj G layerHom (.tensor (.of a) b) (.tensor b (.of a))
      (braiding (obj a) (b.eval obj))
  | .unit => .ofIso (braidingUnitSplit _)
      ((PathReading.rightUnitorInv (.of a)).comp (.leftUnitorInv (.of a)))
  | .of x => .swap a x
  | .tensor b c => .splitForward (.of a) b c (letterBraidReading a b) (letterBraidReading a c)

/-- The paths of exchanges, with their squares, of the braidings of words. -/
def braidReading : ∀ a b : Word O,
    PathReading obj G layerHom (.tensor a b) (.tensor b a) (braiding (a.eval obj) (b.eval obj))
  | .unit, b => unitBraidReading b
  | .of a, b => letterBraidReading a b
  | .tensor p q, b => .splitReverse p q b (braidReading p b) (braidReading q b)

/-- The layer reading of given generators, with braidings read by exchanges. -/
@[reducible]
def LayerReading.ofGenerators {H : Word O → Word O → Type t}
    {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)}
    (gen : ∀ {a b : Word O}, H a b → ∀ l : List O, Layers G (a.flatten l) (b.flatten l))
    (genSquare : ∀ {a b : Word O} (h : H a b) (l : List O),
      BicatSquare (a.reading obj l) (b.reading obj l) (tensorHom (hom h) (𝟙 (nest obj l)))
        ((gen h l).eval obj layerHom)) :
    LayerReading obj hom G layerHom where
  gen := gen
  genSquare := genSquare
  braid a b l := (braidReading a b).path l
  braidSquare a b l := (braidReading a b).square l

end SymmetricMonoidalComputad

end Canon
