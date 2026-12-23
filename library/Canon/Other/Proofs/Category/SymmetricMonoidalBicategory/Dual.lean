import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag

/-!
# Duals and fully dualizable objects in a symmetric monoidal bicategory

A dual of an object is witnessed by an evaluation and a coevaluation whose two zigzag composites
are isomorphic to identities. An object is fully dualizable if it has a dual whose evaluation and
coevaluation have all iterated left and right adjoints; that both adjoints of the evaluation
suffice is proved in `Canon.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse`.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- A dual of the object `X`: an object with an evaluation `X ⊗ dual ⟶ 1` and a coevaluation
`1 ⟶ dual ⊗ X` such that both zigzag composites, with the unitors and associators inserted, are
isomorphic to identities. No coherence between those two isomorphisms is asked for.

-/
structure DualData (X : B) where
  /-- The dual object. -/
  dual : B
  /-- The evaluation. -/
  ev : (tensorObj X dual) ⟶ unit
  /-- The coevaluation. -/
  coev : unit ⟶ (tensorObj dual X)
  /-- The zigzag on the object is isomorphic to the identity. -/
  zigzag : Nonempty (zigzagFst ev coev ≅ 𝟙 X)
  /-- The zigzag on the dual is isomorphic to the identity. -/
  zigzag' : Nonempty (zigzagSnd ev coev ≅ 𝟙 dual)

/-- An object of a symmetric monoidal bicategory is fully dualizable if it has a dual whose
evaluation and coevaluation admit all adjoints: they lie in a class of 1-morphisms in which every
1-morphism has both a left and a right adjoint that are again in the class.


-/
def IsFullyDualizableObject {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
    (X : B) : Prop :=
  ∃ (d : DualData X) (W : ∀ ⦃a b : B⦄, (a ⟶ b) → Prop), W d.ev ∧ W d.coev ∧
    ∀ ⦃a b : B⦄ (f : a ⟶ b), W f →
      (∃ g, Nonempty (Bicategory.Adjunction f g) ∧ W g) ∧
        ∃ g, Nonempty (Bicategory.Adjunction g f) ∧ W g

/-- A fully dualizable object has a dual whose evaluation has a left and a right adjoint. -/
theorem IsFullyDualizableObject.exists_adjoint_ev {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategory B] {X : B} (h : IsFullyDualizableObject X) :
    ∃ d : DualData X, IsRightAdjoint d.ev ∧ IsLeftAdjoint d.ev := by
  obtain ⟨d, _, he, -, hW⟩ := h
  obtain ⟨⟨_, ⟨r⟩, -⟩, ⟨_, ⟨l⟩, -⟩⟩ := hW d.ev he
  exact ⟨d, IsRightAdjoint.mk l, IsLeftAdjoint.mk r⟩

end Canon
