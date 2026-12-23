/-
The signature of the global dimension and the super Witt group.
-/
import Canon.Lemmas.StandardForms.GaloisSignature.RelativeCenterDim
import Canon.Lemmas.StandardForms.GaloisSignature.SuperProductDim
import Canon.Lemmas.TensorCat.HigherCentralCharge.Signature
import Canon.TensorCat.SuperWittGroup

/-!
# The signature of the global dimension over super vector spaces

Write `ε C` for the signature of the global dimension of a fusion category `C` over `ℂ` at an
automorphism `σ` of the algebraic numbers.  For categories over super vector spaces `sVec`
(Ng, Rowell, Wang and Zhang, Higher central charges and Witt groups, §3):

* `StandardForms.GaloisSignature.dimensionSignature_mul_of_isSuperTensorProduct`:
  `ε P * ε sVec = ε C * ε D` for a tensor product `P` of `C` and `D` over `sVec`;
* `StandardForms.GaloisSignature.dimensionSignature_relativeCenter`: a relative centre has the
  signature of `sVec`;
* `StandardForms.GaloisSignature.dimensionSignature_eq_of_isSuperWittEquivalent`: Witt equivalent
  categories over `sVec` have the same signature;
* `StandardForms.GaloisSignature.exists_superWittGroup_monoidHom`: `[C] ↦ ε C * ε sVec` is a
  homomorphism on the super Witt group.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u u₁ u₂ u₃

namespace StandardForms.GaloisSignature

section Number

variable (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) {x y : ℂ}

/-- The signature of the square root of a totally positive number is the sign of its image under
every extension of the automorphism to `ℂ`. -/
theorem coe_algebraicSignature_eq_sign {σ' : ℂ ≃+* ℂ}
    (hσ : ∀ a : algebraicClosure ℚ ℂ, σ' a = σ a) (hx : IsTotallyPositiveB x) :
    ((algebraicSignature σ (Real.sqrt x.re : ℂ) : ℤ) : ℂ) =
      ((SignType.sign (σ' (Real.sqrt x.re : ℂ)).re : SignType) : ℂ) :=
  (coe_algebraicSignature_sqrt_eq hσ hx).trans (ringEquiv_sqrt_div_sqrt_eq_sign hx σ')

/-- The signature of square roots of totally positive numbers is multiplicative. -/
theorem algebraicSignature_sqrt_mul (hx : IsTotallyPositiveB x) (hy : IsTotallyPositiveB y)
    (hxy : IsTotallyPositiveB (x * y)) :
    algebraicSignature σ (Real.sqrt (x * y).re : ℂ) =
      algebraicSignature σ (Real.sqrt x.re : ℂ) * algebraicSignature σ (Real.sqrt y.re : ℂ) := by
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  refine Units.ext (Int.cast_inj (α := ℂ).1 ?_)
  rw [Units.val_mul, Int.cast_mul, coe_algebraicSignature_eq_sign σ hσ hxy,
    coe_algebraicSignature_eq_sign σ hσ hx, coe_algebraicSignature_eq_sign σ hσ hy,
    sign_ringEquiv_sqrt_mul hx hy σ', SignType.coe_mul]

/-- The signature of the square root of the square of a totally positive number is `1`. -/
theorem algebraicSignature_sqrt_sq (hx : IsTotallyPositiveB x) (hx2 : IsTotallyPositiveB (x ^ 2)) :
    algebraicSignature σ (Real.sqrt (x ^ 2).re : ℂ) = 1 := by
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  refine Units.ext (Int.cast_inj (α := ℂ).1 ?_)
  rw [coe_algebraicSignature_eq_sign σ hσ hx2, sign_ringEquiv_sqrt_sq hx σ']
  simp

/-- Totally positive numbers that differ by squares of totally positive numbers have square roots
of the same signature. -/
theorem algebraicSignature_sqrt_eq_of_mul_sq_eq (hx : IsTotallyPositiveB x)
    (hy : IsTotallyPositiveB y) {a b : ℂ} (ha : IsTotallyPositiveB a) (hb : IsTotallyPositiveB b)
    (h : x * a ^ 2 = y * b ^ 2) :
    algebraicSignature σ (Real.sqrt x.re : ℂ) = algebraicSignature σ (Real.sqrt y.re : ℂ) := by
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  refine Units.ext (Int.cast_inj (α := ℂ).1 ?_)
  rw [coe_algebraicSignature_eq_sign σ hσ hx, coe_algebraicSignature_eq_sign σ hσ hy,
    sign_ringEquiv_sqrt_eq_of_mul_sq_eq hx hy ha hb h σ']

end Number

variable (σ : Gal(algebraicClosure ℚ ℂ/ℚ))

/-- The product of two totally positive numbers is totally positive. -/
theorem isTotallyPositive_mul {x y : ℂ} (hx : IsTotallyPositiveB x) (hy : IsTotallyPositiveB y) :
    IsTotallyPositiveB (x * y) := fun z hz =>
  MinpolyRoots.forall_root_mul (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
    (fun a ⟨r, hr, ha⟩ b ⟨s, hs, hb⟩ => ⟨r * s, mul_pos hr hs, by
      rw [ha, hb, Complex.ofReal_mul]⟩) hx hy z hz

section Product

variable {D : Type u₁} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D]
  {D' : Type u₂} [Category.{0} D'] [Preadditive D'] [Linear ℂ D'] [MonoidalCategory D']
  [BraidedCategory D'] [RightRigidCategory D'] [IsFusion ℂ D']
  (e : (SuperVec ℂ).1 ⥤ D) [e.Braided] [e.Additive] [e.Linear ℂ] [e.Full] [e.Faithful]
  (e' : (SuperVec ℂ).1 ⥤ D') [e'.Braided] [e'.Additive] [e'.Linear ℂ] [e'.Full] [e'.Faithful]
  {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [RightRigidCategory P]

/-- The signature of a tensor product over super vector spaces. -/
theorem dimensionSignature_mul_of_isSuperTensorProduct [RightRigidCategory (SuperVec ℂ).1]
    (h : IsSuperTensorProduct ℂ e e' P) :
    dimensionSignature σ P * dimensionSignature σ (SuperVec ℂ).1 =
      dimensionSignature σ D * dimensionSignature σ D' := by
  have := h.isFusion ℂ
  have := SuperVec.isFusion ℂ
  have hP := isTotallyPositive_globalDim ℂ P
  have hS := isTotallyPositive_globalDim ℂ (SuperVec ℂ).1
  have hD := isTotallyPositive_globalDim ℂ D
  have hD' := isTotallyPositive_globalDim ℂ D'
  have key := two_mul_globalDim_of_isSuperTensorProduct ℂ e e' h
  rw [← globalDim_superVec, mul_comm] at key
  unfold dimensionSignature
  rw [← algebraicSignature_sqrt_mul σ hP hS (isTotallyPositive_mul hP hS), key,
    algebraicSignature_sqrt_mul σ hD hD' (isTotallyPositive_mul hD hD')]

end Product

section Center

variable {A : Type u} [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [IsFusion ℂ A]
  (s : (SuperVec ℂ).1 ⥤ DrinfeldCenter A) [s.Braided] [s.Additive] [s.Linear ℂ]
  [(s ⋙ DrinfeldCenter.forget A).Full] [(s ⋙ DrinfeldCenter.forget A).Faithful]

/-- The relative centre has the signature of super vector spaces. -/
theorem dimensionSignature_relativeCenter [RightRigidCategory (SuperVec ℂ).1]
    [RightRigidCategory (IsSuperWittEquivalent.relativeCenter s).FullSubcategory] :
    dimensionSignature σ (IsSuperWittEquivalent.relativeCenter s).FullSubcategory =
      dimensionSignature σ (SuperVec ℂ).1 := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  have := isFusion_relativeCenter s
  have := SuperVec.isFusion ℂ
  have hZ := isTotallyPositive_globalDim ℂ (IsSuperWittEquivalent.relativeCenter s).FullSubcategory
  have hS := isTotallyPositive_globalDim ℂ (SuperVec ℂ).1
  have hA := isTotallyPositive_globalDim ℂ A
  have key : globalDim ℂ (SuperVec ℂ).1 *
      globalDim ℂ (IsSuperWittEquivalent.relativeCenter s).FullSubcategory =
      globalDim ℂ A ^ 2 := by
    rw [globalDim_superVec, two_mul_globalDim_relativeCenter s]
  have h1 := algebraicSignature_sqrt_mul σ hS hZ (isTotallyPositive_mul hS hZ)
  rw [key, algebraicSignature_sqrt_sq σ hA (by
    rw [sq]; exact isTotallyPositive_mul hA hA)] at h1
  exact ((eq_comm.trans mul_eq_one_iff_eq_inv).1 h1).trans (Int.units_inv_eq_self _) |>.symm

end Center

section Witt

variable {C : Type u₁} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  {D : Type u₂} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D]
  (e : (SuperVec ℂ).1 ⥤ C) [e.Braided] [e.Additive] [e.Linear ℂ] [e.Full] [e.Faithful]
  (e' : (SuperVec ℂ).1 ⥤ D) [e'.Braided] [e'.Additive] [e'.Linear ℂ] [e'.Full] [e'.Faithful]

/-- Witt equivalent categories over super vector spaces have the same signature. -/
theorem dimensionSignature_eq_of_isSuperWittEquivalent (h : IsSuperWittEquivalent ℂ e e') :
    dimensionSignature σ C = dimensionSignature σ D := by
  obtain ⟨-, -, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _,
    P₁, _, _, _, _, _, P₂, _, _, _, _, _, hr₁, hr₂, hP₁, hP₂, G, _, hG, hGe⟩ := h
  have := hP₁.isFusion ℂ
  have := hP₂.isFusion ℂ
  let _ : RigidCategory Z₁ := IsMultitensor.rigidCategory ℂ Z₁
  let _ : RigidCategory Z₂ := IsMultitensor.rigidCategory ℂ Z₂
  let _ : RigidCategory P₁ := IsMultitensor.rigidCategory ℂ P₁
  let _ : RigidCategory P₂ := IsMultitensor.rigidCategory ℂ P₂
  have := hG.1
  have := hG.2.1
  obtain ⟨a, ha, ea⟩ := exists_two_mul_globalDim_eq_sq hr₁
  obtain ⟨b, hb, eb⟩ := exists_two_mul_globalDim_eq_sq hr₂
  have h₁ := two_mul_globalDim_of_isSuperTensorProduct ℂ e f₁ hP₁
  have h₂ := two_mul_globalDim_of_isSuperTensorProduct ℂ e' f₂ hP₂
  rw [globalDim_eq_of_equivalence ℂ G] at h₂
  unfold dimensionSignature
  exact algebraicSignature_sqrt_eq_of_mul_sq_eq σ (isTotallyPositive_globalDim ℂ C)
    (isTotallyPositive_globalDim ℂ D) ha hb
    (by rw [← ea, ← eb]; linear_combination 2 * h₂ - 2 * h₁)

end Witt

section Hom

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- The signature does not depend on the choice of duals. -/
theorem dimensionSignature_eq_of_rightRigidCategory {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] (R₁ R₂ : RightRigidCategory C) :
    @dimensionSignature σ C _ _ _ _ R₁ = @dimensionSignature σ C _ _ _ _ R₂ := by
  unfold dimensionSignature
  rw [globalDim_eq_of_rightRigidCategory ℂ R₁ R₂]

/-- The signature times that of super vector spaces is a homomorphism on the super Witt group. -/
theorem exists_superWittGroup_monoidHom [RightRigidCategory (SuperVec ℂ).1] :
    ∃ φ : SuperWittGroup.{0, 0} ℂ →* ℤˣ,
      ∀ (D : SuperBraidedFusionCat.{0, 0} ℂ) [RightRigidCategory D.Obj],
        φ (PresentedGroup.of D) =
          dimensionSignature σ D.Obj * dimensionSignature σ (SuperVec ℂ).1 := by
  let f : SuperBraidedFusionCat.{0, 0} ℂ → ℤˣ := fun D =>
    let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory ℂ D.Obj
    dimensionSignature σ D.Obj * dimensionSignature σ (SuperVec ℂ).1
  have hf : ∀ (D : SuperBraidedFusionCat.{0, 0} ℂ) [RightRigidCategory D.Obj],
      f D = dimensionSignature σ D.Obj * dimensionSignature σ (SuperVec ℂ).1 := fun D _ =>
    congrArg (· * _) (dimensionSignature_eq_of_rightRigidCategory σ _ _)
  have hrel : ∀ r ∈ superWittRelators.{0, 0} ℂ, FreeGroup.lift f r = 1 := by
    rintro r (⟨D, D', h, rfl⟩ | ⟨D, D', P, h, rfl⟩)
    · let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory ℂ D.Obj
      let _ : RigidCategory D'.Obj := IsMultitensor.rigidCategory ℂ D'.Obj
      rw [map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mul_inv_eq_one,
        hf D, hf D', dimensionSignature_eq_of_isSuperWittEquivalent σ D.emb D'.emb h]
    · let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory ℂ D.Obj
      let _ : RigidCategory D'.Obj := IsMultitensor.rigidCategory ℂ D'.Obj
      let _ : RigidCategory P.Obj := IsMultitensor.rigidCategory ℂ P.Obj
      rw [map_mul, map_inv, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, mul_inv_eq_one, hf D, hf D', hf P,
        dimensionSignature_mul_of_isSuperTensorProduct σ D.emb D'.emb h, mul_mul_mul_comm,
        Int.units_mul_self, mul_one]
  exact ⟨PresentedGroup.toGroup hrel, fun D _ => by rw [PresentedGroup.toGroup.of, hf D]⟩

end Hom

end StandardForms.GaloisSignature
