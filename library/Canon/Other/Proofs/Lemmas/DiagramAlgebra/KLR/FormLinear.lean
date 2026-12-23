import Canon.Other.Proofs.DiagramAlgebra.KLR.Form
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.RankShift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity
import Canon.Other.Proofs.QuantumGroup.GenericParameter

/-!
# Semilinearity of the form on the Grothendieck group

A power of `q` in either argument multiplies the form by that power, so that the form with values
in `ℚ((q))` is linear over Laurent polynomials in both arguments.
-/

noncomputable section

namespace Canon.KLR

open CategoryTheory
open scoped RatFunc

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section ext

variable [CommRing k] (P : KLRParameters D k)

lemma K0.of_T_smul {ν : I →₀ ℕ} (n : ℤ) (M : Proj P ν) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of P M =
      K0.of P ((GradedProjective.shift n).obj M) := by
  rw [K0.of, K0.of, ← map_smul, GradedProjective.K0.T_smul_of]

/-- Additive maps out of `K₀(R)` are determined by their values on the classes of modules. -/
lemma K0.addHom_ext {A : Type*} [AddCommGroup A] {f g : K0 P →+ A}
    (h : ∀ (ν : I →₀ ℕ) (M : Proj P ν), f (K0.of P M) = g (K0.of P M)) : f = g := by
  classical
  refine DirectSum.addHom_ext fun ν x => ?_
  let j : GradedProjective.K0 (degreePiece P ν) →+ K0 P :=
    DirectSum.of (fun μ => GradedProjective.K0 (degreePiece P μ)) ν
  exact DFunLike.congr_fun (SplitK0.hom_ext (f := f.comp j) (g := g.comp j) fun M => by
      have h' := h ν M
      simp only [K0.of, DirectSum.lof_eq_of] at h'
      exact h') x

end ext

variable [Field k] (P : KLRParameters D k)

open scoped Classical in
lemma form_T_smul_left (n : ℤ) (x y : K0 P) :
    form P ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) y =
      HahnSeries.single n 1 * form P x y := by
  refine DFunLike.congr_fun (K0.addHom_ext P (f := ((form P).flip y).comp
    (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T n : LaurentPolynomial ℤ)))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single n 1)).comp ((form P).flip y))
    fun ν M => ?_) x
  refine DFunLike.congr_fun (K0.addHom_ext P
    (f := form P ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of P M))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single n 1)).comp (form P (K0.of P M)))
    fun μ N => ?_) y
  rw [K0.of_T_smul, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
  rcases eq_or_ne ν μ with rfl | h
  · rw [form_of, form_of, GradedProjective.homRank_congr _
      (GradedProjective.dualShiftIso (reflection P ν) (reflection_mem_degreePiece P) n M)
      (Iso.refl N), GradedProjective.homRank_shift_left, neg_neg]
  · rw [form_of_ne P h, form_of_ne P h, mul_zero]

open scoped Classical in
lemma form_T_smul_right (n : ℤ) (x y : K0 P) :
    form P x ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • y) =
      HahnSeries.single n 1 * form P x y := by
  refine DFunLike.congr_fun (K0.addHom_ext P
    (f := (form P).flip ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • y))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single n 1)).comp ((form P).flip y))
    fun ν M => ?_) x
  refine DFunLike.congr_fun (K0.addHom_ext P
    (f := (form P (K0.of P M)).comp
      (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T n : LaurentPolynomial ℤ)))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single n 1)).comp (form P (K0.of P M)))
    fun μ N => ?_) y
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, AddMonoidHom.coe_mulLeft,
    K0.of_T_smul]
  rcases eq_or_ne ν μ with rfl | h
  · rw [form_of, form_of, GradedProjective.homRank_shift_right]
  · rw [form_of_ne P h, form_of_ne P h, mul_zero]

/-- The expansion of a Laurent polynomial as a Laurent series over `ℚ`. -/
def laurentExpansion : LaurentPolynomial ℤ →+* LaurentSeries ℚ :=
  (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp integralLaurentHom

@[simp] lemma laurentExpansion_T (n : ℤ) :
    laurentExpansion (LaurentPolynomial.T n) = HahnSeries.single n 1 := by
  simp [laurentExpansion, Units.val_zpow_eq_zpow_val, ← RatFunc.single_zpow]

/-- Extension of the coefficients from `ℤ` to `ℚ`. -/
def ratCoefficients : LaurentSeries ℤ →+ LaurentSeries ℚ :=
  AddMonoidHom.mk' (fun f => f.map (Int.castRingHom ℚ)) fun f g => by ext n; simp

/-- The form with values in `ℚ((q))`. -/
def formRat : K0 P →+ K0 P →+ LaurentSeries ℚ :=
  (AddMonoidHom.compHom ratCoefficients).comp (form P)

lemma formRat_apply (x y : K0 P) :
    formRat P x y = (form P x y).map (Int.castRingHom ℚ) := rfl

lemma map_single_one_mul (n : ℤ) (f : LaurentSeries ℤ) :
    (HahnSeries.single n (1 : ℤ) * f).map (Int.castRingHom ℚ) =
      HahnSeries.single n (1 : ℚ) * f.map (Int.castRingHom ℚ) := by
  ext m
  rw [HahnSeries.map_coeff, GradedProjective.coeff_single_one_mul]
  conv_rhs => rw [← sub_add_cancel m n]
  rw [HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.map_coeff]

lemma formRat_smul_left (c : LaurentPolynomial ℤ) (x y : K0 P) :
    formRat P (c • x) y = laurentExpansion c * formRat P x y := by
  induction c using LaurentPolynomial.induction_on' generalizing x with
  | add p q hp hq => rw [add_smul, map_add, AddMonoidHom.add_apply, hp, hq, map_add, add_mul]
  | C_mul_T m r =>
    rw [eq_intCast LaurentPolynomial.C r, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul,
      AddMonoidHom.zsmul_apply, map_mul, map_intCast, mul_assoc, ← zsmul_eq_mul,
      laurentExpansion_T, formRat_apply, formRat_apply, form_T_smul_left, map_single_one_mul]

lemma formRat_smul_right (c : LaurentPolynomial ℤ) (x y : K0 P) :
    formRat P x (c • y) = laurentExpansion c * formRat P x y := by
  induction c using LaurentPolynomial.induction_on' generalizing y with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_mul]
  | C_mul_T m r =>
    rw [eq_intCast LaurentPolynomial.C r, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul,
      map_mul, map_intCast, mul_assoc, ← zsmul_eq_mul,
      laurentExpansion_T, formRat_apply, formRat_apply, form_T_smul_right, map_single_one_mul]

end Canon.KLR

end
