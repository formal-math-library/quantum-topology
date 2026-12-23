/-
Graded vector spaces in the matrix model: duals.
-/
import Canon.Lemmas.TensorCat.VecG.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Duals in `Vec_G^ω`

The dual of an object of `TensorCat.VecG k ω` has the same basis, with inverse degrees. The
coevaluation is the sum of the diagonal pairs of basis vectors; the evaluation pairs the
diagonal, scaled on the basis vectors of degree `g` by a product of values of the cocycle
for which the zigzag identities hold. The category is rigid.

* `TensorCat.VecG.dual X`: the dual object.
* `TensorCat.VecG.evScalar ω g`: the scalar of the evaluation in degree `g`.
* instances `ExactPairing X (dual X)`, `RigidCategory (VecG k ω)`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace groupCohomology.IsMulCocycle₃B

variable {G M : Type*} [Group G] [CommGroup M] {ω : G → G → G → M}

/-- The relation between the values of a 3-cocycle that makes the two zigzag identities of
the duality of `Vec_G^ω` agree. -/
theorem map_inv_zigzag (h : IsMulCocycle₃B ω) (g : G) :
    ω g g⁻¹ g * ω g⁻¹ g g⁻¹ * (ω 1 1 g * ω g 1 1) * (ω 1 1 g⁻¹ * ω g⁻¹ 1 1) = 1 := by
  have h1 := h g g⁻¹ g g⁻¹
  have h2 := h 1 1 g g⁻¹
  have h3 := h g g⁻¹ 1 1
  have h4 := h.map_one_mid g g⁻¹
  have h5 := h.map_one_one_one
  simp only [mul_inv_cancel, inv_mul_cancel, one_mul, mul_one] at h1 h2 h3
  apply Additive.ofMul.injective
  have h1 := congrArg Additive.ofMul h1
  have h2 := congrArg Additive.ofMul h2
  have h3 := congrArg Additive.ofMul h3
  have h4 := congrArg Additive.ofMul h4
  have h5 := congrArg Additive.ofMul h5
  simp only [ofMul_mul, ofMul_one] at h1 h2 h3 h4 h5 ⊢
  linear_combination (norm := abel) -h1 - h2 - h3 - h4 + h5 + h5

end groupCohomology.IsMulCocycle₃B

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

attribute [local ext (iff := false)] hom_ext

/-- The scalar of the evaluation `X* ⊗ X ⟶ 𝟙` on a basis vector of degree `g`. -/
def evScalar (ω : groupCohomology.mulCocycles₃ G kˣ) (g : G) : kˣ :=
  (ω.1 g g⁻¹ g)⁻¹ * ((ω.1 1 1 g)⁻¹ * (ω.1 g 1 1)⁻¹)

theorem mul_evScalar (g : G) :
    ω.1 g g⁻¹ g * evScalar ω g = (ω.1 1 1 g)⁻¹ * (ω.1 g 1 1)⁻¹ :=
  mul_inv_cancel_left _ _

theorem inv_mul_evScalar (g : G) :
    (ω.1 g⁻¹ g g⁻¹)⁻¹ * evScalar ω g = ω.1 g⁻¹ 1 1 * ω.1 1 1 g⁻¹ := by
  have h := groupCohomology.IsMulCocycle₃B.map_inv_zigzag ω.2 g
  unfold evScalar
  apply Additive.ofMul.injective
  have h := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
  linear_combination (norm := abel) -h

/-- The dual object: the same basis with inverse degrees. -/
abbrev dual (X : VecG k ω) : VecG k ω :=
  Obj.of k ω X.ι fun i => (X.deg i)⁻¹

/-- The coevaluation `𝟙 ⟶ X ⊗ X*`: the sum of the diagonal basis vectors. -/
def coev (X : VecG k ω) : 𝟙_ (VecG k ω) ⟶ X ⊗ dual X :=
  ofMat (Matrix.of fun (_ : PUnit) (p : X.ι × X.ι) => if p.1 = p.2 then 1 else 0) (by
    intro u p h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [unit_deg, tensor_deg, hp, mul_inv_cancel])

/-- The evaluation `X* ⊗ X ⟶ 𝟙`: the diagonal pairing, scaled by `evScalar ω g` on the
basis vectors of degree `g`. -/
def ev (X : VecG k ω) : dual X ⊗ X ⟶ 𝟙_ (VecG k ω) :=
  ofMat (Matrix.of fun (p : X.ι × X.ι) (_ : PUnit) =>
    if p.1 = p.2 then (evScalar ω (X.deg p.1) : k) else 0) (by
    intro p u h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [unit_deg, tensor_deg, hp, inv_mul_cancel])

theorem mat_coev (X : VecG k ω) (u : PUnit) (p : X.ι × X.ι) :
    mat (coev X) u p = if p.1 = p.2 then 1 else 0 := rfl

theorem mat_ev (X : VecG k ω) (p : X.ι × X.ι) (u : PUnit) :
    mat (ev X) p u = if p.1 = p.2 then (evScalar ω (X.deg p.1) : k) else 0 := rfl

theorem ev_coev (X : VecG k ω) :
    coev X ▷ X ≫ (α_ X (dual X) X).hom ≫ X ◁ ev X = (λ_ X).hom ≫ (ρ_ X).inv := by
  ext ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  rw [mat_leftUnitor_hom_comp, mat_rightUnitor_inv, mat_comp_apply]
  change ∑ x : (X.ι × X.ι) × X.ι, _ = _
  rw [Finset.sum_eq_single ((i, i), i)]
  · rw [mat_whiskerRight, mat_associator_hom_comp, mat_whiskerLeft, mat_coev, mat_ev]
    have h := congrArg Units.val (mul_evScalar (ω := ω) (X.deg i))
    simp only [Units.val_mul] at h
    by_cases hij : i = j
    · subst hij
      simpa using h
    · simp [hij]
  · rintro ⟨⟨a, b⟩, c⟩ _ hne
    rw [mat_whiskerRight, mat_associator_hom_comp, mat_whiskerLeft, mat_coev, mat_ev]
    by_cases h1 : i = c
    · subst h1
      by_cases h2 : a = b
      · subst h2
        by_cases h3 : a = i
        · subst h3
          exact absurd rfl hne
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem coev_ev (X : VecG k ω) :
    dual X ◁ coev X ≫ (α_ (dual X) X (dual X)).inv ≫ ev X ▷ dual X =
      (ρ_ (dual X)).hom ≫ (λ_ (dual X)).inv := by
  ext ⟨i, ⟨⟩⟩ ⟨⟨⟩, j⟩
  rw [mat_rightUnitor_hom_comp, mat_leftUnitor_inv, mat_comp_apply]
  change ∑ x : X.ι × X.ι × X.ι, _ = _
  rw [Finset.sum_eq_single (i, (i, i))]
  · rw [mat_whiskerLeft, mat_associator_inv_comp, mat_whiskerRight, mat_coev, mat_ev]
    have h := congrArg Units.val (inv_mul_evScalar (ω := ω) (X.deg i))
    simp only [Units.val_mul] at h
    by_cases hij : i = j
    · subst hij
      simpa using h
    · simp [hij]
  · rintro ⟨a, b, c⟩ _ hne
    rw [mat_whiskerLeft, mat_associator_inv_comp, mat_whiskerRight, mat_coev, mat_ev]
    by_cases h1 : i = a
    · subst h1
      by_cases h2 : b = c
      · subst h2
        by_cases h3 : i = b
        · subst h3
          exact absurd rfl hne
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The scalar of the evaluation `X ⊗ X* ⟶ 𝟙` of the left duality on a basis vector of
degree `g`. -/
def evLScalar (ω : groupCohomology.mulCocycles₃ G kˣ) (g : G) : kˣ :=
  (ω.1 g⁻¹ g g⁻¹)⁻¹ * ((ω.1 1 1 g⁻¹)⁻¹ * (ω.1 g⁻¹ 1 1)⁻¹)

theorem mul_evLScalar (g : G) :
    ω.1 g⁻¹ g g⁻¹ * evLScalar ω g = (ω.1 1 1 g⁻¹)⁻¹ * (ω.1 g⁻¹ 1 1)⁻¹ :=
  mul_inv_cancel_left _ _

theorem inv_mul_evLScalar (g : G) :
    (ω.1 g g⁻¹ g)⁻¹ * evLScalar ω g = ω.1 g 1 1 * ω.1 1 1 g := by
  have h := groupCohomology.IsMulCocycle₃B.map_inv_zigzag ω.2 g
  unfold evLScalar
  apply Additive.ofMul.injective
  have h := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
  linear_combination (norm := abel) -h

/-- The coevaluation `𝟙 ⟶ X* ⊗ X` of the left duality. -/
def coevL (X : VecG k ω) : 𝟙_ (VecG k ω) ⟶ dual X ⊗ X :=
  ofMat (Matrix.of fun (_ : PUnit) (p : X.ι × X.ι) => if p.1 = p.2 then 1 else 0) (by
    intro u p h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [unit_deg, tensor_deg, hp, inv_mul_cancel])

/-- The evaluation `X ⊗ X* ⟶ 𝟙` of the left duality: the diagonal pairing, scaled by
`evLScalar ω g` on the basis vectors of degree `g`. -/
def evL (X : VecG k ω) : X ⊗ dual X ⟶ 𝟙_ (VecG k ω) :=
  ofMat (Matrix.of fun (p : X.ι × X.ι) (_ : PUnit) =>
    if p.1 = p.2 then (evLScalar ω (X.deg p.1) : k) else 0) (by
    intro p u h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [unit_deg, tensor_deg, hp, mul_inv_cancel])

theorem mat_coevL (X : VecG k ω) (u : PUnit) (p : X.ι × X.ι) :
    mat (coevL X) u p = if p.1 = p.2 then 1 else 0 := rfl

theorem mat_evL (X : VecG k ω) (p : X.ι × X.ι) (u : PUnit) :
    mat (evL X) p u = if p.1 = p.2 then (evLScalar ω (X.deg p.1) : k) else 0 := rfl

theorem evL_coevL (X : VecG k ω) :
    coevL X ▷ dual X ≫ (α_ (dual X) X (dual X)).hom ≫ dual X ◁ evL X =
      (λ_ (dual X)).hom ≫ (ρ_ (dual X)).inv := by
  ext ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  rw [mat_leftUnitor_hom_comp, mat_rightUnitor_inv, mat_comp_apply]
  change ∑ x : (X.ι × X.ι) × X.ι, _ = _
  rw [Finset.sum_eq_single ((i, i), i)]
  · rw [mat_whiskerRight, mat_associator_hom_comp, mat_whiskerLeft, mat_coevL, mat_evL]
    have h := congrArg Units.val (mul_evLScalar (ω := ω) (X.deg i))
    simp only [Units.val_mul] at h
    by_cases hij : i = j
    · subst hij
      simpa using h
    · simp [hij]
  · rintro ⟨⟨a, b⟩, c⟩ _ hne
    rw [mat_whiskerRight, mat_associator_hom_comp, mat_whiskerLeft, mat_coevL, mat_evL]
    by_cases h1 : i = c
    · subst h1
      by_cases h2 : a = b
      · subst h2
        by_cases h3 : a = i
        · subst h3
          exact absurd rfl hne
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem coevL_evL (X : VecG k ω) :
    X ◁ coevL X ≫ (α_ X (dual X) X).inv ≫ evL X ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  ext ⟨i, ⟨⟩⟩ ⟨⟨⟩, j⟩
  rw [mat_rightUnitor_hom_comp, mat_leftUnitor_inv, mat_comp_apply]
  change ∑ x : X.ι × X.ι × X.ι, _ = _
  rw [Finset.sum_eq_single (i, (i, i))]
  · rw [mat_whiskerLeft, mat_associator_inv_comp, mat_whiskerRight, mat_coevL, mat_evL]
    have h := congrArg Units.val (inv_mul_evLScalar (ω := ω) (X.deg i))
    simp only [Units.val_mul] at h
    by_cases hij : i = j
    · subst hij
      simpa using h
    · simp [hij]
  · rintro ⟨a, b, c⟩ _ hne
    rw [mat_whiskerLeft, mat_associator_inv_comp, mat_whiskerRight, mat_coevL, mat_evL]
    by_cases h1 : i = a
    · subst h1
      by_cases h2 : b = c
      · subst h2
        by_cases h3 : i = b
        · subst h3
          exact absurd rfl hne
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The right duality between `X` and `X*`. -/
instance instExactPairing (X : VecG k ω) : ExactPairing X (dual X) where
  coevaluation' := coev X
  evaluation' := ev X
  coevaluation_evaluation' := coev_ev X
  evaluation_coevaluation' := ev_coev X

/-- The left duality between `X*` and `X`. -/
@[reducible] def exactPairingLeft (X : VecG k ω) : ExactPairing (dual X) X where
  coevaluation' := coevL X
  evaluation' := evL X
  coevaluation_evaluation' := coevL_evL X
  evaluation_coevaluation' := evL_coevL X

instance instHasRightDual (X : VecG k ω) : HasRightDual X where
  rightDual := dual X

instance instHasLeftDual (X : VecG k ω) : HasLeftDual X where
  leftDual := dual X
  exact := exactPairingLeft X

instance instRightRigidCategory : RightRigidCategory (VecG k ω) where

instance instLeftRigidCategory : LeftRigidCategory (VecG k ω) where

instance instRigidCategory : RigidCategory (VecG k ω) where

theorem rightDual_eq (X : VecG k ω) : Xᘁ = dual X := rfl

theorem leftDual_eq (X : VecG k ω) : (ᘁX) = dual X := rfl

theorem mat_rightCoev (X : VecG k ω) (u : PUnit) (p : X.ι × X.ι) :
    mat (η_ X Xᘁ) u p = if p.1 = p.2 then 1 else 0 := rfl

theorem mat_rightEv (X : VecG k ω) (p : X.ι × X.ι) (u : PUnit) :
    mat (ε_ X Xᘁ) p u = if p.1 = p.2 then (evScalar ω (X.deg p.1) : k) else 0 := rfl

end VecG

end TensorCat
