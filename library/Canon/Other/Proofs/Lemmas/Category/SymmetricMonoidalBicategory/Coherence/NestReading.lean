import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Layers
import Canon.Other.Proofs.Lemmas.Category.TensorSquare

/-!
# Reading a word in front of a nested product

A bracketed word `x` in front of a list `l` names the list `flatten x l` of the letters of `x`
followed by `l`. The 1-morphism `reading x l` from `x ⊗ nest l` to that nested product is invertible
up to 2-cells, and paths of layers slide through it: a path after the letters of `x` becomes the
path with those letters put in front.

## Main definitions

* `SymmetricMonoidalComputad.Word.flatten`, `Word.reading`, `Word.readingInverse`.
* `SymmetricMonoidalComputad.Word.liftLayers` and the square `Word.slide`.
-/

namespace Canon.SymmetricMonoidalComputad.Word

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u o g

variable {O : Type o}

/-- The letters of a word, put in front of a list. -/
@[reducible]
def flatten : Word O → List O → List O
  | .unit, l => l
  | .of a, l => a :: l
  | .tensor x y, l => flatten x (flatten y l)

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B] (obj : O → B)

/-- The 1-morphism from a word in front of a nested product to the nested product of all the
letters. -/
@[reducible]
def reading : ∀ (x : Word O) (l : List O),
    tensorObj (x.eval obj) (nest obj l) ⟶ nest obj (x.flatten l)
  | .unit, l => (leftUnitor (nest obj l)).hom
  | .of a, l => 𝟙 (nest obj (a :: l))
  | .tensor x y, l =>
      (associator (x.eval obj) (y.eval obj) (nest obj l)).hom ≫
        (tensorHom (𝟙 (x.eval obj)) (reading y l)) ≫ reading x (y.flatten l)

/-- The inverse of a reading. -/
@[reducible]
def readingInv : ∀ (x : Word O) (l : List O),
    nest obj (x.flatten l) ⟶ tensorObj (x.eval obj) (nest obj l)
  | .unit, l => (leftUnitor (nest obj l)).inv
  | .of a, l => 𝟙 (nest obj (a :: l))
  | .tensor x y, l =>
      readingInv x (y.flatten l) ≫ (tensorHom (𝟙 (x.eval obj)) (readingInv y l)) ≫
        (associator (x.eval obj) (y.eval obj) (nest obj l)).inv

/-- A reading is invertible up to 2-cells. -/
def readingInverse : ∀ (x : Word O) (l : List O),
    WeakInverse (x.reading obj l) (x.readingInv obj l)
  | .unit, _ => .ofEquivalence _
  | .of _, _ => ⟨(λ_ _).symm, λ_ _⟩
  | .tensor x y, l =>
      (WeakInverse.ofEquivalence _).comp₃ (WeakInverse.tensorLeft _ (readingInverse y l))
        (readingInverse x (y.flatten l))

variable {G : List O → List O → Type g}

/-- A path with the letters of a word put in front of every layer. -/
@[reducible]
def liftLayers : ∀ (x : Word O) {l l' : List O}, Layers G l l' →
    Layers G (x.flatten l) (x.flatten l')
  | .unit, _, _, p => p
  | .of a, _, _, p => p.lift a
  | .tensor x y, _, _, p => liftLayers x (liftLayers y p)

variable (hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L'))

/-- A path slides through a reading. -/
def slide : ∀ (x : Word O) {l l' : List O} (p : Layers G l l'),
    BicatSquare (x.reading obj l) (x.reading obj l')
      (tensorHom (𝟙 (x.eval obj)) (p.eval obj hom)) ((x.liftLayers p).eval obj hom)
  | .unit, _, _, p => leftUnitorNat (p.eval obj hom)
  | .of a, _, _, p =>
      BicatSquare.changeSides (Iso.refl _) (Layers.evalLift obj hom a p).symm
        (BicatSquare.id (tensorHom (𝟙 (obj a)) (p.eval obj hom)))
  | .tensor x y, _, _, p =>
      BicatSquare.paste
        (BicatSquare.changeSides (tensorIso (tensorId (x.eval obj) (y.eval obj)) (Iso.refl _))
          (Iso.refl _) (associatorNat (𝟙 (x.eval obj)) (𝟙 (y.eval obj)) (p.eval obj hom)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 (x.eval obj))) (slide y p))
          (slide x (y.liftLayers p)))

end Canon.SymmetricMonoidalComputad.Word
