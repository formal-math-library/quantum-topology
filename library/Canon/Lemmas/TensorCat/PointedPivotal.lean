import Canon.Lemmas.TensorCat.PointedLinear
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Trace

/-!
# Pivotal structures and centre objects of the pointed category of a bicharacter

The category `TensorCat.Pointed b` of a bicharacter `b` on an abelian group `G` with values in a
commutative ring `R` has a pivotal structure for every character `κ` of `G`: the pivotal
isomorphism of an object of degree `g` is the scalar `κ g`.  Every element `g` of `G` with a
character `χ` gives an object of the Drinfeld centre: the object of degree `g` with the
half-braidings of scalar `χ u`.  Over a field the spaces of morphisms have dimension one or
zero, and the trace of an operator on them is read off from its effect on scalars.

* `TensorCat.Pointed.pivotalOfCharacter`: the pivotal structure of a character.
* `TensorCat.Pointed.centerObj`: the object of the centre of an element and a character.
* `TensorCat.Pointed.trace_eq_of_scalar`: traces of operators on spaces of morphisms.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The tensor product of the pointed category is additive in each variable. -/
instance monoidalPreadditiveB : MonoidalPreadditive (Pointed b) where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

/-- The tensor product of the pointed category is linear in each variable. -/
instance monoidalLinear : MonoidalLinear R (Pointed b) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := hom_ext (by simp)

/-- In the pointed category the dual of a morphism has the same scalar. -/
@[simp] theorem scalar_rightAdjointMate {x y : Pointed b} (f : x ⟶ y) :
    scalar (fᘁ) = scalar f := by
  simp [rightAdjointMate]

/-- The coevaluation of a tensor product has scalar one. -/
theorem scalar_coevaluation_tensor (x y : Pointed b) :
    scalar (η_ (x ⊗ y) ((yᘁ : Pointed b) ⊗ (xᘁ : Pointed b))) = 1 := by
  rw [show η_ (x ⊗ y) ((yᘁ : Pointed b) ⊗ (xᘁ : Pointed b)) =
    η_ x (xᘁ : Pointed b) ⊗≫ (x ◁ η_ y (yᘁ : Pointed b)) ▷ (xᘁ : Pointed b) ⊗≫ 𝟙 _ from rfl]
  simp [monoidalComp]

/-- The evaluation of a tensor product has scalar one. -/
theorem scalar_evaluation_tensor (x y : Pointed b) :
    scalar (ε_ (x ⊗ y) ((yᘁ : Pointed b) ⊗ (xᘁ : Pointed b))) = 1 := by
  rw [show ε_ (x ⊗ y) ((yᘁ : Pointed b) ⊗ (xᘁ : Pointed b)) =
    𝟙 _ ⊗≫ (yᘁ : Pointed b) ◁ (ε_ x (xᘁ : Pointed b) ▷ y) ⊗≫ ε_ y (yᘁ : Pointed b) from rfl]
  simp [monoidalComp]

/-- The isomorphism between the dual of a tensor product and the tensor product of the duals
has scalar one. -/
theorem scalar_rightDualTensorIso_hom (x y : Pointed b) :
    scalar (rightDualTensorIso x y).hom = 1 := by
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate, scalar_coevaluation_tensor]

/-- The inverse of the isomorphism between the dual of a tensor product and the tensor product
of the duals has scalar one. -/
theorem scalar_rightDualTensorIso_inv (x y : Pointed b) :
    scalar (rightDualTensorIso x y).inv = 1 := by
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate, scalar_evaluation_tensor]

/-- The comparison of double duals of a tensor product has scalar one. -/
theorem scalar_doubleDualTensorHom (x y : Pointed b) :
    scalar (doubleDualTensorHom x y) = 1 := by
  simp [doubleDualTensorHom, scalar_rightDualTensorIso_hom, scalar_rightDualTensorIso_inv]

/-- The pivotal structure of the pointed category whose pivotal isomorphism at an object of
degree `g` has scalar `κ g`, for a character `κ` of the group of degrees. -/
@[reducible] def pivotalOfCharacter (κ : G → Rˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v) :
    PivotalCategoryB (Pointed b) where
  pivotalIso x := isoOfUnit (κ x.deg) (by simp)
  pivotalIso_naturality {x y} f := hom_ext (by
    by_cases h : x.deg = y.deg
    · simp only [scalar_comp, scalar_isoOfUnit_hom, scalar_rightAdjointMate]
      rw [h, mul_comm]
    · simp [scalar_eq_zero f h])
  pivotalIso_tensor x y := hom_ext (by simp [scalar_doubleDualTensorHom, hκ])

/-- The scalar of the pivotal isomorphism of the pivotal structure of a character. -/
@[simp] theorem scalar_pivotalIso_hom (κ : G → Rˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)
    (x : Pointed b) :
    scalar (@PivotalCategoryB.pivotalIso _ _ _ _ (pivotalOfCharacter κ hκ) x).hom = κ x.deg :=
  rfl

/-- The scalar of the inverse pivotal isomorphism of the pivotal structure of a character. -/
@[simp] theorem scalar_pivotalIso_inv (κ : G → Rˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)
    (x : Pointed b) :
    scalar (@PivotalCategoryB.pivotalIso _ _ _ _ (pivotalOfCharacter κ hκ) x).inv =
      ↑(κ x.deg)⁻¹ :=
  rfl

section AnyPivotal

variable [PivotalCategoryB (Pointed b)]

/-- For any pivotal structure on the pointed category, the scalars of a pivotal isomorphism and
of its inverse multiply to one. -/
theorem scalar_pivotalIso_hom_mul_inv (x : Pointed b) :
    scalar (PivotalCategoryB.pivotalIso x).hom * scalar (PivotalCategoryB.pivotalIso x).inv = 1 := by
  rw [← scalar_comp, Iso.hom_inv_id, scalar_id]

/-- For any pivotal structure on the pointed category, the scalar of the pivotal isomorphism is
multiplicative in the object. -/
theorem scalar_pivotalIso_tensor (x y : Pointed b) :
    scalar (PivotalCategoryB.pivotalIso (x ⊗ y)).hom =
      scalar (PivotalCategoryB.pivotalIso x).hom * scalar (PivotalCategoryB.pivotalIso y).hom := by
  have h := congrArg scalar (PivotalCategoryB.pivotalIso_tensor x y)
  simpa [scalar_doubleDualTensorHom] using h

/-- For any pivotal structure on the pointed category, isomorphic objects have pivotal
isomorphisms of the same scalar when the isomorphism has scalar one. -/
theorem scalar_pivotalIso_eq_of_hom {x y : Pointed b} (f : x ⟶ y) (hf : scalar f = 1) :
    scalar (PivotalCategoryB.pivotalIso x).hom = scalar (PivotalCategoryB.pivotalIso y).hom := by
  have h := congrArg scalar (PivotalCategoryB.pivotalIso_naturality f)
  simpa [hf] using h.symm

/-- For any pivotal structure on the pointed category, the pivotal isomorphism of the unit
object has scalar one. -/
theorem scalar_pivotalIso_unit :
    scalar (PivotalCategoryB.pivotalIso (𝟙_ (Pointed b))).hom = 1 := by
  have h1 := scalar_pivotalIso_tensor (𝟙_ (Pointed b)) (𝟙_ (Pointed b))
  rw [scalar_pivotalIso_eq_of_hom (λ_ (𝟙_ (Pointed b))).hom (by simp)] at h1
  have h2 := scalar_pivotalIso_hom_mul_inv (𝟙_ (Pointed b))
  calc scalar (PivotalCategoryB.pivotalIso (𝟙_ (Pointed b))).hom
      = scalar (PivotalCategoryB.pivotalIso (𝟙_ (Pointed b))).hom *
          (scalar (PivotalCategoryB.pivotalIso (𝟙_ (Pointed b))).hom *
            scalar (PivotalCategoryB.pivotalIso (𝟙_ (Pointed b))).inv) := by rw [h2, mul_one]
    _ = 1 := by rw [← mul_assoc, ← h1, h2]

/-- For any pivotal structure on the pointed category, the pivotal isomorphism of the dual of
an object has the inverse scalar. -/
theorem scalar_pivotalIso_rightDual (x : Pointed b) :
    scalar (PivotalCategoryB.pivotalIso (xᘁ : Pointed b)).hom =
      scalar (PivotalCategoryB.pivotalIso x).inv := by
  have h1 := scalar_pivotalIso_tensor (xᘁ : Pointed b) x
  rw [scalar_pivotalIso_eq_of_hom (ε_ x (xᘁ : Pointed b)) (by simp), scalar_pivotalIso_unit] at h1
  have h2 := scalar_pivotalIso_hom_mul_inv x
  calc scalar (PivotalCategoryB.pivotalIso (xᘁ : Pointed b)).hom
      = scalar (PivotalCategoryB.pivotalIso (xᘁ : Pointed b)).hom *
          (scalar (PivotalCategoryB.pivotalIso x).hom *
            scalar (PivotalCategoryB.pivotalIso x).inv) := by rw [h2, mul_one]
    _ = scalar (PivotalCategoryB.pivotalIso x).inv := by rw [← mul_assoc, ← h1, one_mul]

end AnyPivotal

/-- A multiplicative map from an additive group to the units of a ring sends opposites to
inverses. -/
theorem map_neg_of_map_add (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (u : G) :
    χ (-u) = (χ u)⁻¹ := by
  have h0 : χ 0 = 1 := by
    have h := hχ 0 0
    rw [add_zero] at h
    exact (mul_left_cancel (a := χ 0) (by rw [mul_one]; exact h)).symm
  rw [eq_inv_iff_mul_eq_one, ← hχ, neg_add_cancel, h0]

/-- The object of the Drinfeld centre of the pointed category given by the object of degree `g`
and the half-braiding with the object of degree `u` of scalar `χ u`, for a character `χ`. -/
def centerObj (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) : Center (Pointed b) :=
  ⟨⟨g⟩,
    { β := fun u => isoOfUnit (χ u.deg) (add_comm _ _)
      monoidal := fun u u' => hom_ext (by simp [hχ])
      naturality := fun {u u'} f => hom_ext (by
        by_cases h : u.deg = u'.deg
        · simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_isoOfUnit_hom]
          rw [h, mul_comm]
        · simp [scalar_eq_zero f h]) }⟩

/-- The underlying object of `centerObj g χ hχ` is the object of degree `g`. -/
theorem centerObj_fst (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    (centerObj (b := b) g χ hχ).1 = ⟨g⟩ := rfl

/-- The scalar of the half-braiding of `centerObj g χ hχ` with an object `u`. -/
@[simp] theorem scalar_centerObj_β_hom (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (u : Pointed b) : scalar ((centerObj (b := b) g χ hχ).2.β u).hom = χ u.deg := rfl

/-- The scalar of the inverse half-braiding of `centerObj g χ hχ` with an object `u`. -/
@[simp] theorem scalar_centerObj_β_inv (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (u : Pointed b) : scalar ((centerObj (b := b) g χ hχ).2.β u).inv = ↑(χ u.deg)⁻¹ := rfl

section Trace

variable {k : Type v} [Field k] {c : Bicharacter G k}

/-- The morphisms between two objects of the same degree are the scalars. -/
def homEquiv {x y : Pointed c} (h : x.deg = y.deg) : (x ⟶ y) ≃ₗ[k] k where
  toFun := scalar
  invFun a := ofScalar a h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := hom_ext (by simp)
  right_inv _ := by simp

/-- The space of morphisms between two objects has dimension one when their degrees agree and
zero otherwise. -/
theorem finrank_hom [DecidableEq G] (x y : Pointed c) :
    Module.finrank k (x ⟶ y) = if x.deg = y.deg then 1 else 0 := by
  split_ifs with h
  · rw [(homEquiv h).finrank_eq, Module.finrank_self]
  · have : Subsingleton (x ⟶ y) :=
      ⟨fun f g => hom_ext (by rw [scalar_eq_zero f h, scalar_eq_zero g h])⟩
    exact Module.finrank_zero_of_subsingleton

/-- The trace of an endomorphism of a space of morphisms of the pointed category that multiplies
scalars by `a`: it is `a` when the two objects have the same degree and zero otherwise. -/
theorem trace_eq_of_scalar [DecidableEq G] {x y : Pointed c} (T : Module.End k (x ⟶ y)) (a : k)
    (hT : ∀ f, scalar (T f) = a * scalar f) :
    LinearMap.trace k (x ⟶ y) T = if x.deg = y.deg then a else 0 := by
  have hT' : T = a • LinearMap.id := LinearMap.ext fun f => hom_ext (by simp [hT])
  split_ifs with h
  · rw [← LinearMap.trace_conj' T (homEquiv h)]
    have : (homEquiv h).conj T = a • LinearMap.id := by
      rw [hT']
      ext
      simp [LinearEquiv.conj_apply]
    rw [this, map_smul, LinearMap.trace_id, Module.finrank_self]
    simp
  · have : Subsingleton (x ⟶ y) :=
      ⟨fun f g => hom_ext (by rw [scalar_eq_zero f h, scalar_eq_zero g h])⟩
    rw [Subsingleton.elim T 0, map_zero]

end Trace

end Pointed

end TensorCat
