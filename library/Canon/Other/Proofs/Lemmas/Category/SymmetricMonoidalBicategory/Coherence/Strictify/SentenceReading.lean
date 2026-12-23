import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Paths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Matched

/-!
# The reading of a sentence

The paths and squares of a sentence are those of its parts, composed by the operations on path
readings.

## Main definitions

* `SymmetricMonoidalComputad.LayerReading.pathReading`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u t g

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  (R : LayerReading obj hom G layerHom)

/-- The paths and squares of a sentence. -/
@[reducible]
def pathReading {x y : Word O} (f : Sentence H x y) :
    PathReading obj G layerHom x y (f.eval obj hom) where
  path := R.layers f
  square := R.square f

variable {x y : Word O}

variable {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}

/-- A cell is matched when it is matched along readings equal to those of the sentences. -/
theorem isMatched_of_pathReading {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom}
    {r : PathReading obj G layerHom x y (f.eval obj hom)}
    {t : PathReading obj G layerHom x y (g.eval obj hom)} (hr : R.pathReading f = r)
    (ht : R.pathReading g = t)
    (h : ∀ l, ∃ m, P (p := r.path l) (q := t.path l) m ∧
      BicatSquare.IsNatural (r.square l) (t.square l) (tensorHom₂ η.hom (𝟙 (𝟙 (nest obj l))))
        m.hom) :
    R.IsMatched P η := by
  subst hr ht
  exact h

end Canon.SymmetricMonoidalComputad.LayerReading
