import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Two half-braidings on one object

Let `σ` and `σ'` be two half-braidings on an object `φ` of a linear monoidal category.  They
differ at an object `U` by a scalar `c` when the isomorphism `φ ⊗ U ≅ U ⊗ φ` of `σ'` is `c`
times that of `σ` (`CategoryTheory.HalfBraiding.RatioAt`).  The objects at which the two
half-braidings differ by a given scalar behave like the homogeneous objects of a grading: the
scalars multiply under tensor products and, when `φ` has a tensor inverse, there is no non-zero
morphism between objects with different scalars.

## Main results

* `CategoryTheory.HalfBraiding.RatioAt.of_comp_eq_smul`: the scalar at the underlying object of
  an object of the centre is the quotient of the two double braidings.
* `CategoryTheory.HalfBraiding.RatioAt.tensor`: the scalars multiply under tensor products.
* `CategoryTheory.HalfBraiding.RatioAt.whiskerLeft_eq_zero`,
  `CategoryTheory.HalfBraiding.RatioAt.eq_zero`: morphisms between objects with different
  scalars vanish.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

namespace HalfBraiding

variable {k : Type w} [Field k] {F : Type u} [Category.{v} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] {φ : F}

/-- The half-braidings `σ` and `σ'` on `φ` differ at the object `U` by the scalar `c`: the
isomorphism `φ ⊗ U ≅ U ⊗ φ` of `σ'` is `c` times that of `σ`. -/
def RatioAt (σ σ' : HalfBraiding φ) (c : k) (U : F) : Prop :=
  (σ'.β U).hom = c • (σ.β U).hom

namespace RatioAt

variable {σ σ' : HalfBraiding φ}

/-- If two half-braidings on `φ`, followed by one isomorphism `U ⊗ φ ≅ φ ⊗ U`, are the scalars
`a` and `a'` on `φ ⊗ U`, the half-braidings differ at `U` by the scalar `a' / a`.  The
isomorphism is in practice the half-braiding at `φ` of an object of the centre over `U`, and
the scalars are the double braidings of that object with the two objects over `φ`. -/
theorem of_comp_eq_smul {U : F} (t : U ⊗ φ ≅ φ ⊗ U) {a a' : k} (ha : a ≠ 0)
    (h : (σ.β U).hom ≫ t.hom = a • 𝟙 (φ ⊗ U)) (h' : (σ'.β U).hom ≫ t.hom = a' • 𝟙 (φ ⊗ U)) :
    RatioAt σ σ' (a' / a) U := by
  have e : (σ.β U).hom = a • t.inv := by
    rw [← cancel_mono t.hom, h, Linear.smul_comp, t.inv_hom_id]
  have e' : (σ'.β U).hom = a' • t.inv := by
    rw [← cancel_mono t.hom, h', Linear.smul_comp, t.inv_hom_id]
  unfold RatioAt
  rw [e, e', smul_smul, div_mul_cancel₀ a' ha]

/-- Two half-braidings that have the same inverse at `U` agree at `U`. -/
theorem one_of_comp_eq_id {U : F} (t : U ⊗ φ ≅ φ ⊗ U)
    (h : (σ.β U).hom ≫ t.hom = 𝟙 (φ ⊗ U)) (h' : (σ'.β U).hom ≫ t.hom = 𝟙 (φ ⊗ U)) :
    RatioAt σ σ' (1 : k) U := by
  have := of_comp_eq_smul (k := k) t one_ne_zero (by rw [h, one_smul]) (by rw [h', one_smul])
  rwa [div_one] at this

/-- If `σ` has double braiding `-1` and `σ'` has double braiding `1` with an object of the
centre over `U`, the half-braidings differ at `U` by the sign `-1`. -/
theorem neg_one_of_comp_eq_neg_id {U : F} (t : U ⊗ φ ≅ φ ⊗ U)
    (h : (σ.β U).hom ≫ t.hom = -𝟙 (φ ⊗ U)) (h' : (σ'.β U).hom ≫ t.hom = 𝟙 (φ ⊗ U)) :
    RatioAt σ σ' (-1 : k) U := by
  have := of_comp_eq_smul (k := k) t (neg_ne_zero.2 one_ne_zero) (by rw [h, neg_one_smul])
    (by rw [h', one_smul])
  rwa [one_div_neg_one_eq_neg_one] at this

/-- If `σ` has double braiding `1` and `σ'` has double braiding `-1` with an object of the
centre over `U`, the half-braidings differ at `U` by the sign `-1`. -/
theorem neg_one_of_comp_eq_id {U : F} (t : U ⊗ φ ≅ φ ⊗ U)
    (h : (σ.β U).hom ≫ t.hom = 𝟙 (φ ⊗ U)) (h' : (σ'.β U).hom ≫ t.hom = -𝟙 (φ ⊗ U)) :
    RatioAt σ σ' (-1 : k) U := by
  have := of_comp_eq_smul (k := k) t one_ne_zero (by rw [h, one_smul]) (by rw [h', neg_one_smul])
  rwa [div_one] at this

/-- The scalars by which two half-braidings differ multiply under tensor products. -/
theorem tensor [MonoidalPreadditive F] [MonoidalLinear k F] {c c' : k} {U U' : F}
    (h : RatioAt σ σ' c U) (h' : RatioAt σ σ' c' U') : RatioAt σ σ' (c * c') (U ⊗ U') := by
  unfold RatioAt at h h' ⊢
  rw [σ'.monoidal, σ.monoidal, h, h']
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_comm]

/-- A morphism between objects at which two half-braidings differ by different scalars
vanishes after tensoring with the object that carries the half-braidings. -/
theorem whiskerLeft_eq_zero {c c' : k} {U U' : F} (h : RatioAt σ σ' c U)
    (h' : RatioAt σ σ' c' U') (hc : c ≠ c') (f : U ⟶ U') : φ ◁ f = 0 := by
  have n := σ.naturality f
  have n' := σ'.naturality f
  unfold RatioAt at h h'
  rw [h, h', Linear.comp_smul, Linear.smul_comp, ← n] at n'
  have h0 : (c' - c) • (φ ◁ f ≫ (σ.β U').hom) = 0 := by
    rw [sub_smul, n', sub_self]
  have h1 : φ ◁ f ≫ (σ.β U').hom = 0 := by
    rw [← inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm hc)) (φ ◁ f ≫ (σ.β U').hom), h0, smul_zero]
  rw [← cancel_mono (σ.β U').hom, h1, zero_comp]

/-- When the object that carries two half-braidings has a tensor inverse, there is no non-zero
morphism between objects at which the half-braidings differ by different scalars. -/
theorem eq_zero [MonoidalPreadditive F] {c c' : k} {U U' : F} (h : RatioAt σ σ' c U)
    (h' : RatioAt σ σ' c' U') (hc : c ≠ c') {ψ : F} (e : ψ ⊗ φ ≅ 𝟙_ F) (f : U ⟶ U') :
    f = 0 := by
  have h0 := h.whiskerLeft_eq_zero h' hc f
  have h1 : f = (λ_ U).inv ≫ e.inv ▷ U ≫ (α_ ψ φ U).hom ≫ ψ ◁ (φ ◁ f) ≫ (α_ ψ φ U').inv ≫
      e.hom ▷ U' ≫ (λ_ U').hom := by
    rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc,
      inv_hom_whiskerRight_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h1, h0, MonoidalPreadditive.whiskerLeft_zero]
  simp

end RatioAt

end HalfBraiding

end CategoryTheory
