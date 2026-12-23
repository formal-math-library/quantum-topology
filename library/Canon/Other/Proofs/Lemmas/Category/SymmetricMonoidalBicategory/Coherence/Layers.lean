import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data

/-!
# Layered 1-morphisms between right-nested products

Given objects `obj x` for the letters `x` of `O`, a list names the product of its letters nested to
the right and closed by the unit. A layer is an exchange of two neighbours, or one of given further
1-morphisms, tensored on the left with letters; a composite of layers is a path of layers. This is
the strict language in which coherence is stated: every sentence is isomorphic to a path, and
coherence cells become moves between paths.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} (obj : O → M)

/-- The product of the letters of a list, nested to the right and closed by the unit. -/
@[reducible]
def nest : List O → M
  | [] => unit
  | x :: L => tensorObj (obj x) (nest L)

/-- The exchange of the first two factors of a product nested to the right. -/
abbrev swapHead (a b c : M) : tensorObj a (tensorObj b c) ⟶ tensorObj b (tensorObj a c) :=
  (associator a b c).inv ≫ tensorHom (braiding a b) (𝟙 c) ≫ (associator b a c).hom

/-- A layer between lists: an exchange of neighbours or a further 1-morphism from `G`, with letters
put in front. -/
inductive Layer (G : List O → List O → Type g) : List O → List O → Type (max o g)
  /-- The exchange of the first two letters. -/
  | swap (x y : O) (L : List O) : Layer G (x :: y :: L) (y :: x :: L)
  /-- A further 1-morphism. -/
  | of {L L' : List O} (f : G L L') : Layer G L L'
  /-- A layer with a letter put in front. -/
  | cons (x : O) {L L' : List O} (f : Layer G L L') : Layer G (x :: L) (x :: L')

/-- A path of layers. -/
inductive Layers (G : List O → List O → Type g) : List O → List O → Type (max o g)
  /-- The empty path. -/
  | nil (L : List O) : Layers G L L
  /-- A layer followed by a path. -/
  | cons {L L' L'' : List O} (f : Layer G L L') (p : Layers G L' L'') : Layers G L L''

variable {G : List O → List O → Type g}
  (hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L'))

/-- The 1-morphism named by a layer. -/
@[reducible]
def Layer.eval : ∀ {L L' : List O}, Layer G L L' → (nest obj L ⟶ nest obj L')
  | _, _, .swap x y L => swapHead (obj x) (obj y) (nest obj L)
  | _, _, .of f => hom f
  | _, _, .cons x f => tensorHom (𝟙 (obj x)) (Layer.eval f)

/-- The composite named by a path of layers. -/
@[reducible]
def Layers.eval : ∀ {L L' : List O}, Layers G L L' → (nest obj L ⟶ nest obj L')
  | _, _, .nil _ => 𝟙 _
  | _, _, .cons f p => f.eval obj hom ≫ Layers.eval p

/-- One path after another. -/
@[reducible]
def Layers.append : ∀ {L L' L'' : List O}, Layers G L L' → Layers G L' L'' → Layers G L L''
  | _, _, _, .nil _, q => q
  | _, _, _, .cons f p, q => .cons f (Layers.append p q)

/-- A path with a letter put in front of every layer. -/
@[reducible]
def Layers.lift (x : O) : ∀ {L L' : List O}, Layers G L L' → Layers G (x :: L) (x :: L')
  | _, _, .nil _ => .nil _
  | _, _, .cons f p => .cons (.cons x f) (Layers.lift x p)

/-- A concatenation of paths names the composite. -/
def Layers.evalAppend : ∀ {L L' L'' : List O} (p : Layers G L L') (q : Layers G L' L''),
    (p.append q).eval obj hom ≅ p.eval obj hom ≫ q.eval obj hom
  | _, _, _, .nil _, q => (λ_ (q.eval obj hom)).symm
  | _, _, _, .cons _ p, q => whiskerLeftIso _ (Layers.evalAppend p q) ≪≫ (α_ _ _ _).symm

/-- A lifted path names the tensor product with the identity of the letter. -/
def Layers.evalLift (x : O) : ∀ {L L' : List O} (p : Layers G L L'),
    (p.lift x).eval obj hom ≅ tensorHom (𝟙 (obj x)) (p.eval obj hom)
  | _, _, .nil _ => (tensorId _ _).symm
  | _, _, .cons _ p => whiskerLeftIso _ (Layers.evalLift x p) ≪≫ compTensorLeft _ _ _

end Canon.SymmetricMonoidalBicategoryData
