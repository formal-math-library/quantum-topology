/-
The signature of the Frobenius–Perron dimension on the Witt group and the super Witt group.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.SymplecticLevel.DimensionSign
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.SuperWittDimension
import Canon.TensorCat.WittGroup

/-!
# Signatures of Frobenius–Perron dimensions

For an automorphism `τ` of `ℂ` the square fixes the square roots of the rational numbers, so the
sign of `τ² √x` does not see rational factors.

* `TensorCat.SymplecticLevel.sqrtSign_FPdimCat_eq_of_isWittEquivalent`: this sign at the
  Frobenius–Perron dimension is a Witt invariant;
* `TensorCat.SymplecticLevel.exists_hom_superWittGroup_sqrtSign`: it is a character of the super
  Witt group, `1` on pointed categories.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat.SymplecticLevel

universe u u₁ u₂

section Witt

variable {C : Type u₁} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]

/-- The dimension of a product with a Drinfeld centre. -/
theorem exists_FPdimCat_eq_mul_sq {P : Type u} [Category.{0} P] [Preadditive P] [Linear ℂ P]
    [MonoidalCategory P] [BraidedCategory P] (h : IsProductWithCenter ℂ C P) :
    ∃ _ : IsFusion ℂ P, ∃ a : ℝ, IsTotallyPositiveB a ∧
      FPdimCat ℂ P = FPdimCat ℂ C * a ^ 2 := by
  obtain ⟨A, _, _, _, _, _, _, hA, pA, lA, hI, T, _, hT, -⟩ := h
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory ℂ (DrinfeldCenter A)
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (DrinfeldCenter A)
  let _ : RigidCategory P := hT.nonempty_rigidCategory.some
  have hP : IsFusion ℂ P := isFusion_of_isDeligneProduct hT
  exact ⟨hP, FPdimCat ℂ A, isTotallyPositiveB_FPdimCat ℂ A, by
    rw [hT.FPdimCat_eq_mul, DrinfeldCenter.FPdimCat_eq_sq]⟩

/-- The Frobenius–Perron dimension is a Witt invariant modulo squares of totally positive
numbers. -/
theorem exists_FPdimCat_mul_sq_eq_of_isWittEquivalent {D : Type u₂} [Category.{0} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] [IsFusion ℂ D]
    (h : IsWittEquivalent ℂ C D) :
    ∃ a b : ℝ, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧
      FPdimCat ℂ C * a ^ 2 = FPdimCat ℂ D * b ^ 2 := by
  obtain ⟨-, -, P₁, _, _, _, _, _, _, _, P₂, _, _, _, _, _, _, _, h₁, h₂, hPP⟩ := h
  obtain ⟨hP₁, a, ha, ea⟩ := exists_FPdimCat_eq_mul_sq h₁
  obtain ⟨hP₂, b, hb, eb⟩ := exists_FPdimCat_eq_mul_sq h₂
  exact ⟨a, b, ha, hb, by
    rw [← ea, ← eb, FPdimCat_eq_of_isTensorEquivalent ℂ hPP.isTensorEquivalent]⟩

/-- **The signature of the Frobenius–Perron dimension is a Witt invariant.** -/
theorem sqrtSign_FPdimCat_eq_of_isWittEquivalent {D : Type u₂} [Category.{0} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] [IsFusion ℂ D]
    (h : IsWittEquivalent ℂ C D) (σ : ℂ ≃+* ℂ) :
    sqrtSign σ (FPdimCat ℂ C) = sqrtSign σ (FPdimCat ℂ D) := by
  obtain ⟨a, b, ha, hb, e⟩ := exists_FPdimCat_mul_sq_eq_of_isWittEquivalent h
  exact sqrtSign_eq_of_mul_sq_eq σ (FrobeniusPerron.FPdimCat_nonneg ℂ) (FrobeniusPerron.FPdimCat_nonneg ℂ) ha hb e

end Witt

/-- The square of an automorphism gives the sign `1` at a positive rational number. -/
theorem sqrtSign_ratCast (τ : ℂ ≃+* ℂ) {q : ℚ} (hq : 0 < q) :
    sqrtSign (τ.trans τ) (q : ℝ) = 1 :=
  sqrtSign_eq_one_of_fix _ (by exact_mod_cast hq) (trans_self_sqrt_rat τ hq.le)

/-- Half a totally positive number has the same sign. -/
theorem sqrtSign_div_two (τ : ℂ ≃+* ℂ) {x : ℝ} (hx : IsTotallyPositiveB x) :
    sqrtSign (τ.trans τ) (x / 2) = sqrtSign (τ.trans τ) x := by
  rw [show x / 2 = (((1 / 2 : ℚ)) : ℝ) * x by push_cast; ring,
    sqrtSign_mul' _ (by positivity) hx, sqrtSign_ratCast τ (by norm_num), one_mul]

/-- A sign as a unit of the integers, zero counting as positive. -/
def signUnit (s : SignType) : ℤˣ := if s = -1 then -1 else 1

/-- The unit of a product of non-zero signs. -/
theorem signUnit_mul {s t : SignType} (hs : s ≠ 0) (ht : t ≠ 0) :
    signUnit (s * t) = signUnit s * signUnit t := by
  revert hs ht
  cases s <;> cases t <;> decide

section Super

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- **The signature character of the super Witt group.** -/
theorem exists_hom_superWittGroup_sqrtSign (τ : ℂ ≃+* ℂ) :
    ∃ χ : SuperWittGroup.{0, 0} ℂ →* ℤˣ,
      (∀ D : SuperBraidedFusionCat.{0, 0} ℂ,
        χ (PresentedGroup.of D) = signUnit (sqrtSign (τ.trans τ) (FPdimCat ℂ D.Obj))) ∧
      ∀ D : SuperBraidedFusionCat.{0, 0} ℂ, IsPointed D.Obj → χ (PresentedGroup.of D) = 1 := by
  have hr : ∀ r ∈ superWittRelators.{0, 0} ℂ, FreeGroup.lift
      (fun D : SuperBraidedFusionCat.{0, 0} ℂ =>
        signUnit (sqrtSign (τ.trans τ) (FPdimCat ℂ D.Obj))) r = 1 := by
    rintro r (⟨D, D', hD, rfl⟩ | ⟨D, D', P, hD, rfl⟩)
    · have hk := mk_halfDimUnit_eq_of_isSuperWittEquivalent ℂ D.emb D'.emb hD
      rw [QuotientGroup.eq, mem_totallyPositiveSquareUnits] at hk
      obtain ⟨a, b, ha, hb, e⟩ := hk
      rw [Units.val_mul, Units.val_inv_eq_inv_val, halfDimUnit, halfDimUnit, Units.val_mk0,
        Units.val_mk0] at e
      have hD0 : FPdimCat ℂ D.Obj / 2 ≠ 0 :=
        (div_pos (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion ℂ D.Obj)) two_pos).ne'
      have e' : FPdimCat ℂ D'.Obj / 2 * a ^ 2 = FPdimCat ℂ D.Obj / 2 * b ^ 2 := by
        rw [← e, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hD0, one_mul]
      have hs := sqrtSign_eq_of_mul_sq_eq (τ.trans τ)
        (div_nonneg (FrobeniusPerron.FPdimCat_nonneg ℂ) zero_le_two) (div_nonneg (FrobeniusPerron.FPdimCat_nonneg ℂ) zero_le_two)
        ha hb e'
      rw [sqrtSign_div_two τ (isTotallyPositiveB_FPdimCat ℂ D'.Obj),
        sqrtSign_div_two τ (isTotallyPositiveB_FPdimCat ℂ D.Obj)] at hs
      simp [hs]
    · have h := (hD.two_mul_FPdimCat ℂ).symm
      have hs : sqrtSign (τ.trans τ) (FPdimCat ℂ P.Obj) =
          sqrtSign (τ.trans τ) (FPdimCat ℂ D.Obj) * sqrtSign (τ.trans τ) (FPdimCat ℂ D'.Obj) := by
        rw [← sqrtSign_mul' _ (FrobeniusPerron.FPdimCat_nonneg ℂ) (isTotallyPositiveB_FPdimCat ℂ D'.Obj), h,
          show (2 : ℝ) * FPdimCat ℂ P.Obj = ((2 : ℚ) : ℝ) * FPdimCat ℂ P.Obj by norm_num,
          sqrtSign_mul' _ (by norm_num) (isTotallyPositiveB_FPdimCat ℂ P.Obj),
          sqrtSign_ratCast τ (by norm_num), one_mul]
      simp [hs, signUnit_mul (sqrtSign_ne_zero _ (isTotallyPositiveB_FPdimCat ℂ D.Obj))
        (sqrtSign_ne_zero _ (isTotallyPositiveB_FPdimCat ℂ D'.Obj)),
        mul_comm (signUnit (sqrtSign (τ.trans τ) (FPdimCat ℂ D'.Obj))), Int.units_mul_self]
  refine ⟨PresentedGroup.toGroup hr, fun D => PresentedGroup.toGroup.of hr, fun D hD => ?_⟩
  have hpos := zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion ℂ D.Obj)
  refine (PresentedGroup.toGroup.of hr).trans ?_
  have hrank := (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank ℂ).1 hD
  rw [hrank] at hpos
  have hq : (0 : ℚ) < (rank D.Obj : ℕ) := by exact_mod_cast hpos
  have hone := sqrtSign_ratCast τ hq
  rw [Rat.cast_natCast] at hone
  rw [hrank, hone]
  rfl

end Super

end TensorCat.SymplecticLevel
