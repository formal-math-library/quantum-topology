/-
Spaces attached to binary sentences with colours, glued along composition and tensor product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Systems of spaces of pieces

A binary word in a set of generating objects is coloured by one colour for each letter.  A system
of spaces of pieces gives every binary sentence and every colouring of its two words a space, with
a gluing which makes the space of a composite the sum over the colours in the middle of the tensor
products, a union which makes the space of a tensor product the tensor product of the spaces,
a distinguished vector for each structure symbol, and an action of paragraphs.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.WordColour`, `symbolPerm`: colourings of words and their
  change along structure symbols.
* `ShortProofs.TuraevViroExtended.Pieces.PieceSystem`: the systems.
* `ShortProofs.TuraevViroExtended.Pieces.structuralPerm`, `PieceSystem.canon`: the change of colours
  along a sentence of structure symbols and its distinguished vector.
* `ShortProofs.TuraevViroExtended.Pieces.PieceSystem.IsCoherent`: the values of the structure symbols
  of 2-cells on glued vectors.
-/

universe v u

open CategoryTheory Bicategory TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {G₀ : Type u} (I : Type u)

/-- The colourings of a binary word: one colour for each letter. -/
def WordColour : FreeMonoidalCategory G₀ → Type u
  | .of _ => I
  | .unit => PUnit
  | .tensor a b => WordColour a × WordColour b

variable {I}

/-- The change of colours along a structure symbol. -/
def symbolPerm : ∀ {a b : FreeMonoidalCategory G₀},
    BinaryWord₁.Symbol G₀ a b → WordColour I a ≃ WordColour I b
  | _, _, .id _ => Equiv.refl _
  | _, _, .assoc a b c => Equiv.prodAssoc (WordColour I a) (WordColour I b) (WordColour I c)
  | _, _, .leftUnitor a => Equiv.punitProd (WordColour I a)
  | _, _, .rightUnitor a => (Equiv.prodPUnit (WordColour I a)).symm
  | _, _, .braid a b => Equiv.prodComm (WordColour I a) (WordColour I b)

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}

/-- No generator occurs in the sentence. -/
def IsStructural : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → Prop
  | _, _, .word (.gen _) => False
  | _, _, .word (.sym _) => True
  | _, _, .word (.symInv _) => True
  | _, _, .comp f g => IsStructural f ∧ IsStructural g
  | _, _, .tensor f g => IsStructural f ∧ IsStructural g

/-- The change of colours along a sentence of structure symbols. -/
def structuralPerm : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b),
    IsStructural s → WordColour I a ≃ WordColour I b
  | _, _, .word (.gen _), h => False.elim h
  | _, _, .word (.sym x), _ => symbolPerm x
  | _, _, .word (.symInv x), _ => (symbolPerm x).symm
  | _, _, .comp f g, h => (structuralPerm g h.2).trans (structuralPerm f h.1)
  | _, _, .tensor f g, h => (structuralPerm f h.1).prodCongr (structuralPerm g h.2)

/-- The symbol is one of the ten whose source and target consist of structure symbols alone:
units, counits and the modifications. -/
def IsWordSymbol : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b},
    BinaryWord₂.Symbol G₁ f g → Prop
  | _, _, _, _, .unit _ => True
  | _, _, _, _, .counit _ => True
  | _, _, _, _, .tensorUnit _ _ => True
  | _, _, _, _, .pentagonator _ _ _ _ => True
  | _, _, _, _, .middleUnitor _ _ => True
  | _, _, _, _, .leftUnitor₂ _ _ => True
  | _, _, _, _, .rightUnitor₂ _ _ => True
  | _, _, _, _, .hexR _ _ _ => True
  | _, _, _, _, .hexS _ _ _ => True
  | _, _, _, _, .syllepsis _ _ => True
  | _, _, _, _, _ => False

/-- The source and the target of a word symbol are sentences of structure symbols. -/
theorem IsWordSymbol.isStructural {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {x : BinaryWord₂.Symbol G₁ f g} (hx : IsWordSymbol x) : IsStructural f ∧ IsStructural g := by
  cases x <;> simp_all [IsWordSymbol, IsStructural]

variable (k : Type*) [CommRing k]
  (G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u)
  (I)

/-- A space for every sentence and colouring of its words, with gluing along composition, union
along tensor products, vectors of the structure symbols and an action of paragraphs. -/
structure PieceSystem where
  /-- The space of a sentence with the colours `X` of its source and `Y` of its target. -/
  space : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → WordColour I a →
    WordColour I b → ModuleCat.{v} k
  /-- Gluing along the middle word. -/
  glue : ∀ {a b c : FreeMonoidalCategory G₀} (t : BinarySentence G₁ b c)
    (s : BinarySentence G₁ a b) (X : WordColour I a) (z : WordColour I b) (Y : WordColour I c),
    space s X z →ₗ[k] space t z Y →ₗ[k] space (t.comp s) X Y
  bijective_glue : ∀ {a b c : FreeMonoidalCategory G₀} (t : BinarySentence G₁ b c)
    (s : BinarySentence G₁ a b) (X : WordColour I a) (Y : WordColour I c),
    haveI := Classical.decEq (WordColour I b)
    Function.Bijective (DirectSum.toModule k (WordColour I b) (space (t.comp s) X Y)
      fun z => TensorProduct.lift (glue t s X z Y))
  /-- The union of two sentences side by side. -/
  union : ∀ {a b a' b' : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (t : BinarySentence G₁ a' b') (X : WordColour I a) (Y : WordColour I b)
    (X' : WordColour I a') (Y' : WordColour I b'),
    space s X Y →ₗ[k] space t X' Y' →ₗ[k] space (s.tensor t) (X, X') (Y, Y')
  bijective_union : ∀ {a b a' b' : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (t : BinarySentence G₁ a' b') (X : WordColour I a) (Y : WordColour I b)
    (X' : WordColour I a') (Y' : WordColour I b'),
    Function.Bijective (TensorProduct.lift (union s t X Y X' Y'))
  /-- The vector of a structure symbol. -/
  symVec : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) (X : WordColour I a),
    space (.word (.sym x)) X (symbolPerm x X)
  /-- The vector of the formal inverse of a structure symbol. -/
  symInvVec : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (Y : WordColour I b), space (.word (.symInv x)) Y ((symbolPerm x).symm Y)
  /-- The action of paragraphs. -/
  act : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (_ : Paragraph G₂ f g)
    (X : WordColour I a) (Y : WordColour I b), space f X Y →ₗ[k] space g X Y

variable {I k G₂}

namespace PieceSystem

variable (S : PieceSystem.{v} I k G₂)

/-- The vector of a sentence of structure symbols. -/
def canon : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b) (h : IsStructural s)
    (X : WordColour I a), S.space s X (structuralPerm s h X)
  | _, _, .word (.gen _), h, _ => False.elim h
  | _, _, .word (.sym x), _, X => S.symVec x X
  | _, _, .word (.symInv x), _, Y => S.symInvVec x Y
  | _, _, .comp f g, h, X =>
    S.glue f g X _ _ (canon g h.2 X) (canon f h.1 (structuralPerm g h.2 X))
  | _, _, .tensor f g, h, X => S.union f g _ _ _ _ (canon f h.1 X.1) (canon g h.2 X.2)

/-- The laws of the action: it is functorial in concatenation, natural in gluing and union, and
sends glued vectors along the structure symbols of 2-cells to the regrouped ones. -/
structure IsCoherent : Prop where
  act_cons : ∀ {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (x : Paragraph.Atom G₂ g h) (p : Paragraph G₂ f g) (X : WordColour I a) (Y : WordColour I b)
    (v : S.space f X Y), S.act (.cons x p) X Y v = S.act (.single x) X Y (S.act p X Y v)
  act_hcomp : ∀ {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g')
    (X : WordColour I a) (z : WordColour I b) (Y : WordColour I c) (v : S.space f' X z)
    (w : S.space f z Y),
    S.act (p.hcomp p') X Y (S.glue f f' X z Y v w) =
      S.glue g g' X z Y (S.act p' X z v) (S.act p z Y w)
  act_tensor : ∀ {a b a' b' : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {f' g' : BinarySentence G₁ a' b'} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g')
    (X : WordColour I a) (Y : WordColour I b) (X' : WordColour I a') (Y' : WordColour I b')
    (v : S.space f X Y) (w : S.space f' X' Y'),
    S.act (p.tensor p') (X, X') (Y, Y') (S.union f f' X Y X' Y' v w) =
      S.union g g' X Y X' Y' (S.act p X Y v) (S.act p' X' Y' w)
  act_ofSym_ofSymInv : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (X : WordColour I a) (Y : WordColour I b)
    (v : S.space g X Y), S.act (.ofSym x) X Y (S.act (.ofSymInv x) X Y v) = v
  act_ofSymInv_ofSym : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (X : WordColour I a) (Y : WordColour I b)
    (v : S.space f X Y), S.act (.ofSymInv x) X Y (S.act (.ofSym x) X Y v) = v
  act_id : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) (X : WordColour I a)
    (Y : WordColour I b) (v : S.space f X Y), S.act (.ofSym (.id f)) X Y v = v
  assocComp : ∀ {a b c d : FreeMonoidalCategory G₀} (f : BinarySentence G₁ c d)
    (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b) (X : WordColour I a)
    (y : WordColour I b) (z : WordColour I c) (Y : WordColour I d) (r : S.space f'' X y)
    (v : S.space f' y z) (w : S.space f z Y),
    S.act (.ofSym (.assocComp f f' f'')) X Y
        (S.glue (f.comp f') f'' X y Y r (S.glue f f' y z Y v w)) =
      S.glue f (f'.comp f'') X z Y (S.glue f' f'' X y z r v) w
  rightUnitComp : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b)
    (X : WordColour I a) (Y : WordColour I b) (v : S.space f X Y),
    S.act (.ofSym (.rightUnitComp f)) X Y
        (S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X) v) = v
  leftUnitComp : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b)
    (X : WordColour I a) (Y : WordColour I b) (v : S.space f X Y),
    S.act (.ofSym (.leftUnitComp f)) X Y
        (S.glue (BinarySentence.id b) f X Y Y v (S.symVec (.id b) Y)) = v
  tensorator : ∀ {a b c a' b' c' : FreeMonoidalCategory G₀} (f : BinarySentence G₁ b c)
    (g : BinarySentence G₁ b' c') (f' : BinarySentence G₁ a b) (g' : BinarySentence G₁ a' b')
    (X : WordColour I a) (z : WordColour I b) (Y : WordColour I c) (X' : WordColour I a')
    (z' : WordColour I b') (Y' : WordColour I c') (v : S.space f' X z) (v' : S.space g' X' z')
    (w : S.space f z Y) (w' : S.space g z' Y'),
    S.act (.ofSym (.tensorator f g f' g')) (X, X') (Y, Y')
        (S.glue (f.tensor g) (f'.tensor g') (X, X') (z, z') (Y, Y')
          (S.union f' g' X z X' z' v v') (S.union f g z Y z' Y' w w')) =
      S.union (f.comp f') (g.comp g') X Y X' Y' (S.glue f f' X z Y v w)
        (S.glue g g' X' z' Y' v' w')
  assocNat : ∀ {a b c a' b' c' : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a a')
    (g : BinarySentence G₁ b b') (h : BinarySentence G₁ c c') (X : WordColour I a)
    (X' : WordColour I a') (Y : WordColour I b) (Y' : WordColour I b') (Z : WordColour I c)
    (Z' : WordColour I c') (r : S.space f X X') (v : S.space g Y Y') (w : S.space h Z Z'),
    S.act (.ofSym (.assocNat f g h)) ((X, Y), Z) (X', Y', Z')
        (S.glue (f.tensor (g.tensor h)) (.word (.sym (.assoc a b c))) ((X, Y), Z) (X, Y, Z)
          (X', Y', Z') (S.symVec (.assoc a b c) ((X, Y), Z))
          (S.union f (g.tensor h) X X' (Y, Z) (Y', Z') r (S.union g h Y Y' Z Z' v w))) =
      S.glue (.word (.sym (.assoc a' b' c'))) ((f.tensor g).tensor h) ((X, Y), Z) ((X', Y'), Z')
        (X', Y', Z') (S.union (f.tensor g) h (X, Y) (X', Y') Z Z' (S.union f g X X' Y Y' r v) w)
        (S.symVec (.assoc a' b' c') ((X', Y'), Z'))
  leftUnitNat : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b)
    (X : WordColour I a) (Y : WordColour I b) (v : S.space f X Y),
    S.act (.ofSym (.leftUnitNat f)) (PUnit.unit, X) Y
        (S.glue f (.word (.sym (.leftUnitor a))) (PUnit.unit, X) X Y
          (S.symVec (.leftUnitor a) (PUnit.unit, X)) v) =
      S.glue (.word (.sym (.leftUnitor b))) ((BinarySentence.id .unit).tensor f) (PUnit.unit, X)
        (PUnit.unit, Y) Y
        (S.union (BinarySentence.id .unit) f PUnit.unit PUnit.unit X Y
          (S.symVec (.id .unit) PUnit.unit) v)
        (S.symVec (.leftUnitor b) (PUnit.unit, Y))
  rightUnitNat : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b)
    (X : WordColour I a) (Y : WordColour I b) (v : S.space f X Y),
    S.act (.ofSym (.rightUnitNat f)) X (Y, PUnit.unit)
        (S.glue (f.tensor (BinarySentence.id .unit)) (.word (.sym (.rightUnitor a))) X
          (X, PUnit.unit) (Y, PUnit.unit) (S.symVec (.rightUnitor a) X)
          (S.union f (BinarySentence.id .unit) X Y PUnit.unit PUnit.unit v
            (S.symVec (.id .unit) PUnit.unit))) =
      S.glue (.word (.sym (.rightUnitor b))) f X Y (Y, PUnit.unit) v
        (S.symVec (.rightUnitor b) Y)
  braidNat : ∀ {a b a' b' : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a a')
    (g : BinarySentence G₁ b b') (X : WordColour I a) (X' : WordColour I a')
    (Y : WordColour I b) (Y' : WordColour I b') (v : S.space f X X') (w : S.space g Y Y'),
    S.act (.ofSym (.braidNat f g)) (X, Y) (Y', X')
        (S.glue (g.tensor f) (.word (.sym (.braid a b))) (X, Y) (Y, X) (Y', X')
          (S.symVec (.braid a b) (X, Y)) (S.union g f Y Y' X X' w v)) =
      S.glue (.word (.sym (.braid a' b'))) (f.tensor g) (X, Y) (X', Y') (Y', X')
        (S.union f g X X' Y Y' v w) (S.symVec (.braid a' b') (X', Y'))
  act_canon : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (_ : IsWordSymbol x) (hf : IsStructural f)
    (hg : IsStructural g) (X : WordColour I a),
    (⟨structuralPerm f hf X, S.act (.ofSym x) X _ (S.canon f hf X)⟩ :
        Σ Y, S.space g X Y) = ⟨structuralPerm g hg X, S.canon g hg X⟩

end PieceSystem

end ShortProofs.TuraevViroExtended.Pieces
