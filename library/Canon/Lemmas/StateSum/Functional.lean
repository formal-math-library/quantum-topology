/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Spherical
import Canon.Lemmas.StateSum.LabelModel
import Canon.Lemmas.TensorCat.EndScalar

/-!
# The label model of a linear monoidal category with a trace

For a linear monoidal category with a family `tr` of linear forms on endomorphisms, the weights
of the two tetrahedra of Barrett and Westbury are functions of four morphisms:
`posWeight` is `tr (β ≫ (d ◁ δ) ≫ (α ▷ a) ≫ γ)` and `negWeight` is
`tr (γ ≫ (α ▷ a) ≫ (d ◁ δ) ≫ β)`, with the associator in the middle.  Together with a family `S`
of objects and a dual pair of families of morphisms for the trace pairing of every triple of
labels they form a label model, `StateSum.categoryLabelModel`.

The proofs about the state sum model of a spherical category work with an arbitrary family of
linear forms and an arbitrary family of objects as labels: `StateSum.familyModel tr S` is the
state sum model built from them in the same way as `StateSum.categoryModel`, which is the case of
the trace of the category and of the family of all its simple objects.  `StateSum.scalarTraceForm`
is the left trace of a linear pivotal category as a family of linear forms with values in the
field, for categories that need not be spherical.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u v w u₁ v₁

namespace StateSum

section TraceForm

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

open Classical in
/-- The left trace of a `k`-linear pivotal category on the endomorphisms of an object `X`, as a
linear form with values in `k`: an endomorphism is sent to the scalar of its left trace, when the
scalars map bijectively onto the endomorphisms of the unit object, and to zero otherwise.  In an
additive spherical category it is `StateSum.sphericalTrace`. -/
noncomputable def scalarTraceForm (X : C) : (X ⟶ X) →ₗ[k] k :=
  if h : Function.Bijective (algebraMap k (End (𝟙_ C))) then
    { toFun := fun f => PivotalCategoryB.scalarTrace k f
      map_add' := fun f g => by
        simp only [PivotalCategoryB.scalarTrace, PivotalCategoryB.leftTrace_add]
        exact TensorCat.endScalar_add h _ _
      map_smul' := fun a f => by
        simp only [PivotalCategoryB.scalarTrace, PivotalCategoryB.leftTrace_smul, RingHom.id_apply,
          smul_eq_mul]
        exact TensorCat.endScalar_smul h _ _ }
  else 0

end TraceForm

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

/-- The state sum model of a linear monoidal category with a family `tr` of linear forms on
endomorphisms and a family `S` of objects used as labels.  The state space of the triangle with
labels `a, b, c` is the space of morphisms `S b ⟶ S a ⊗ S c`, and the partition functions are
built from `tr` as those of `StateSum.categoryModel` are built from the trace of a spherical
category. -/
noncomputable def familyModel [∀ X Y : C, Module.Finite k (X ⟶ Y)] {J : Type v} (S : J → C) :
    Model.{u, v, v₁} k J where
  H a b c := S b ⟶ S a ⊗ S c
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos a b c d e f :=
    inverseOrZero (tracePairing₂ tr (S e) (S d ⊗ S c) (S f) (S e ⊗ S a)) ∘ₗ
      posForm tr (S a) (S b) (S c) (S d) (S e) (S f)
  neg a b c d e f :=
    inverseOrZero (tracePairing₂ tr (S f) (S d ⊗ S b) (S b) (S c ⊗ S a)) ∘ₗ
      negForm tr (S a) (S b) (S c) (S d) (S e) (S f)

/-- The weight of the positive tetrahedron with the objects `a, b, c, d, e, f` on its edges
`(01), (02), (12), (23), (13), (03)`, as a function of the morphisms `β : f ⟶ d ⊗ b` and
`δ : b ⟶ c ⊗ a` of the faces `(023)`, `(012)` and `α : d ⊗ c ⟶ e`, `γ : e ⊗ a ⟶ f` of the faces
`(123)`, `(013)`. -/
def posWeight (a b c d e f : C) (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e)
    (γ : e ⊗ a ⟶ f) : k :=
  tr f (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ)

/-- The weight of the negative tetrahedron with the objects `a, b, c, d, e, f` on its edges
`(01), (02), (12), (23), (13), (03)`, as a function of the morphisms `α : e ⟶ d ⊗ c` and
`γ : f ⟶ e ⊗ a` of the faces `(123)`, `(013)` and `β : d ⊗ b ⟶ f`, `δ : c ⊗ a ⟶ b` of the faces
`(023)`, `(012)`. -/
def negWeight (a b c d e f : C) (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a) (β : d ⊗ b ⟶ f)
    (δ : c ⊗ a ⟶ b) : k :=
  tr f (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β)

/-- `posWeight` as a linear map in each of its four arguments. -/
def posWeightₗ (a b c d e f : C) :
    (f ⟶ d ⊗ b) →ₗ[k] (b ⟶ c ⊗ a) →ₗ[k] (d ⊗ c ⟶ e) →ₗ[k] (e ⊗ a ⟶ f) →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun β δ => LinearMap.mk₂ k (fun α γ => posWeight tr a b c d e f β δ α γ)
      (by intros; simp [posWeight, Preadditive.add_comp, Preadditive.comp_add])
      (by intros; simp [posWeight, Linear.smul_comp, Linear.comp_smul])
      (by intros; simp [posWeight, Preadditive.comp_add])
      (by intros; simp [posWeight, Linear.comp_smul]))
    (by intros; ext; simp [posWeight, Preadditive.add_comp])
    (by intros; ext; simp [posWeight, Linear.smul_comp])
    (by intros; ext; simp [posWeight, Preadditive.add_comp, Preadditive.comp_add])
    (by intros; ext; simp [posWeight, Linear.smul_comp, Linear.comp_smul])

@[simp]
theorem posWeightₗ_apply (a b c d e f : C) (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e)
    (γ : e ⊗ a ⟶ f) :
    posWeightₗ tr a b c d e f β δ α γ = posWeight tr a b c d e f β δ α γ :=
  rfl

/-- `negWeight` as a linear map in each of its four arguments. -/
def negWeightₗ (a b c d e f : C) :
    (e ⟶ d ⊗ c) →ₗ[k] (f ⟶ e ⊗ a) →ₗ[k] (d ⊗ b ⟶ f) →ₗ[k] (c ⊗ a ⟶ b) →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun α γ => LinearMap.mk₂ k (fun β δ => negWeight tr a b c d e f α γ β δ)
      (by intros; simp [negWeight, Preadditive.comp_add])
      (by intros; simp [negWeight, Linear.comp_smul])
      (by intros; simp [negWeight, Preadditive.add_comp, Preadditive.comp_add])
      (by intros; simp [negWeight, Linear.smul_comp, Linear.comp_smul]))
    (by intros; ext; simp [negWeight, Preadditive.add_comp, Preadditive.comp_add])
    (by intros; ext; simp [negWeight, Linear.smul_comp, Linear.comp_smul])
    (by intros; ext; simp [negWeight, Preadditive.add_comp])
    (by intros; ext; simp [negWeight, Linear.smul_comp])

@[simp]
theorem negWeightₗ_apply (a b c d e f : C) (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a) (β : d ⊗ b ⟶ f)
    (δ : c ⊗ a ⟶ b) :
    negWeightₗ tr a b c d e f α γ β δ = negWeight tr a b c d e f α γ β δ :=
  rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp]
theorem tracePairing_apply (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X) :
    tracePairing tr X Y f g = tr X (f ≫ g) :=
  rfl

/-- The label model of a linear monoidal category with a family `tr` of linear forms on
endomorphisms, a family `S` of objects and, for every triple of labels, a dual pair `B`, `B'` of
families of morphisms `S b ⟶ S a ⊗ S c` and `S a ⊗ S c ⟶ S b` for the trace pairing. -/
def categoryLabelModel {J : Type v} {I₀ : Type w} [Fintype I₀] (S : J → C)
    (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c)) :
    LabelModel.{u, v, w, v₁} k J I₀ where
  X a b c := S b ⟶ S a ⊗ S c
  Y a b c := S a ⊗ S c ⟶ S b
  addCommGroupX _ _ _ := inferInstance
  moduleX _ _ _ := inferInstance
  addCommGroupY _ _ _ := inferInstance
  moduleY _ _ _ := inferInstance
  pairing a b c := tracePairing tr (S b) (S a ⊗ S c)
  B := B
  B' := B'
  isDualPair := hB
  Wp a b c d e f := posWeightₗ tr (S a) (S b) (S c) (S d) (S e) (S f)
  Wn a b c d e f := negWeightₗ tr (S a) (S b) (S c) (S d) (S e) (S f)
  d j := tr (S j) (𝟙 (S j))

end StateSum
