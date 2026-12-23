import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Layers

/-!
# Layers with elbows

For two letters `a`, `b` with elbows `e : a ⊗ b ⟶ 1` and `c : 1 ⟶ a ⊗ b`, the further layers remove
or insert the pair at the head of a list. With the exchanges they are the paths that name the
sentences of a bordism presentation.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} (obj : O → M)

/-- A 1-morphism from two objects to the unit, applied to the first two factors. -/
abbrev evHead {a b : M} (e : tensorObj a b ⟶ unit) (c : M) : tensorObj a (tensorObj b c) ⟶ c :=
  (associator a b c).inv ≫ tensorHom e (𝟙 c) ≫ (leftUnitor c).hom

/-- A 1-morphism from the unit to two objects, inserting them as the first two factors. -/
abbrev coevHead {a b : M} (e : unit ⟶ tensorObj a b) (c : M) : c ⟶ tensorObj a (tensorObj b c) :=
  (leftUnitor c).inv ≫ tensorHom e (𝟙 c) ≫ (associator a b c).hom

/-- The elbow layers on the letters `a`, `b`. -/
inductive ElbowLayer (a b : O) : List O → List O → Type o
  /-- The pair at the head is removed. -/
  | ev (L : List O) : ElbowLayer a b (a :: b :: L) L
  /-- The pair is inserted at the head. -/
  | coev (L : List O) : ElbowLayer a b L (a :: b :: L)

variable {a b : O} (e : tensorObj (obj a) (obj b) ⟶ unit) (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The 1-morphism named by an elbow layer. -/
@[reducible]
def ElbowLayer.eval : ∀ {L L' : List O}, ElbowLayer a b L L' → (nest obj L ⟶ nest obj L')
  | _, _, .ev L => evHead e (nest obj L)
  | _, _, .coev L => coevHead c (nest obj L)

/-- The path of a circle: a pair is inserted and removed. -/
@[reducible]
def circleLayers (a b : O) (L : List O) : Layers (ElbowLayer a b) L L :=
  .cons (.of (.coev L)) (.cons (.of (.ev L)) (.nil L))

end Canon.SymmetricMonoidalBicategoryData
