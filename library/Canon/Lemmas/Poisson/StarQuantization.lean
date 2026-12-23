import Canon.NumberTheory.ModularForms.RankinCohen
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Tactic.LinearCombination

/-!
# The deformation quantization of a star product

A star product on a commutative algebra `A` for which `1` is neutral makes the power series over `A`
an associative algebra.  This algebra is a deformation quantization of `A`, and its commutators
induce the bracket of the star product.

## Main definitions

* `StarProduct.Series`: the power series with the deformed multiplication.
* `StarProduct.Series.quantization`: the deformation quantization.

## Main results

* `StarProduct.mulHom_assoc`: the deformed multiplication of power series is associative.
* `StarProduct.Series.inducesBracket`: the commutators induce the bracket of the star product.
-/

noncomputable section

open PowerSeries Finset

/-- Additive maps of power series that are linear over `X` are determined by the constants. -/
theorem PowerSeries.addHom_ext_of_X {R S : Type*} [Ring R] [Ring S] {F G : R⟦X⟧ →+ S⟦X⟧}
    (hF : ∀ f, F (X * f) = X * F f) (hG : ∀ f, G (X * f) = X * G f) (h : ∀ r, F (C r) = G (C r)) :
    F = G := by
  refine AddMonoidHom.ext fun f => PowerSeries.ext fun n => ?_
  induction n generalizing f with
  | zero =>
    rw [eq_X_mul_shift_add_const f, map_add F, map_add G, hF, hG, h]
    simp
  | succ n ih =>
    rw [eq_X_mul_shift_add_const f, map_add F, map_add G, hF, hG, h, map_add, map_add,
      coeff_succ_X_mul, coeff_succ_X_mul, ih]

namespace StarProduct

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (D : StarProduct k A)

/-- The deformed multiplication of power series is additive in both arguments. -/
def mulHom : A⟦X⟧ →+ A⟦X⟧ →+ A⟦X⟧ :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (D.mulPowerSeries f) fun g g' => by
      ext n
      simp [sum_add_distrib]) fun f f' => by
    ext g n
    simp [sum_add_distrib]

theorem mulHom_apply (f g : A⟦X⟧) : D.mulHom f g = D.mulPowerSeries f g :=
  rfl

theorem mulHom_X_mul (f g : A⟦X⟧) : D.mulHom f (X * g) = X * D.mulHom f g := by
  ext n
  simp only [mulHom_apply, coeff_mulPowerSeries]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mulPowerSeries, Nat.sum_antidiagonal_succ']
    simp [Nat.sum_antidiagonal_succ']

theorem X_mul_mulHom (f g : A⟦X⟧) : D.mulHom (X * f) g = X * D.mulHom f g := by
  ext n
  simp only [mulHom_apply, coeff_mulPowerSeries]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mulPowerSeries, Nat.sum_antidiagonal_succ']
    simp [Nat.sum_antidiagonal_succ]

theorem coeff_C_mulHom (a : A) (f : A⟦X⟧) (n : ℕ) : PowerSeries.coeff n (D.mulHom (C a) f) =
    ∑ p ∈ antidiagonal n, D.coeff p.1 a (PowerSeries.coeff p.2 f) := by
  rw [mulHom_apply, coeff_mulPowerSeries]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (0, p.2)]
  · simp
  · rintro ⟨i, j⟩ h h'
    rw [PowerSeries.coeff_C, if_neg, map_zero, LinearMap.zero_apply]
    rintro rfl
    exact h' (by simpa using h)
  · simp

theorem coeff_mulHom_C (a : A) (f : A⟦X⟧) (n : ℕ) : PowerSeries.coeff n (D.mulHom f (C a)) =
    ∑ p ∈ antidiagonal n, D.coeff p.1 (PowerSeries.coeff p.2 f) a := by
  rw [mulHom_apply, coeff_mulPowerSeries]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (p.2, 0)]
  · simp
  · rintro ⟨i, j⟩ h h'
    rw [PowerSeries.coeff_C, if_neg, map_zero]
    rintro rfl
    exact h' (by simpa using h)
  · simp

theorem coeff_C_mulHom_C (a b : A) (n : ℕ) :
    PowerSeries.coeff n (D.mulHom (C a) (C b)) = D.coeff n a b := by
  rw [coeff_C_mulHom, sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ h h'
    rw [PowerSeries.coeff_C, if_neg, map_zero]
    rintro rfl
    exact h' (by simpa using h)
  · simp

/-- **The deformed multiplication of power series is associative.** -/
theorem mulHom_assoc (f g h : A⟦X⟧) : D.mulHom (D.mulHom f g) h = D.mulHom f (D.mulHom g h) := by
  have h₁ : ∀ a b : A, D.mulHom (D.mulHom (C a) (C b)) = (D.mulHom (C a)).comp (D.mulHom (C b)) :=
    fun a b => addHom_ext_of_X (fun f => D.mulHom_X_mul _ f)
      (fun f => by simp [mulHom_X_mul]) fun c => by
        ext n
        rw [AddMonoidHom.comp_apply, coeff_mulHom_C, coeff_C_mulHom]
        simp only [coeff_C_mulHom_C, D.assoc]
  have h₂ : ∀ a : A, (D.mulHom.flip h).comp (D.mulHom (C a)) =
      (D.mulHom (C a)).comp (D.mulHom.flip h) := fun a =>
    addHom_ext_of_X (fun f => by simp [mulHom_X_mul, X_mul_mulHom])
      (fun f => by simp [mulHom_X_mul, X_mul_mulHom]) fun b => DFunLike.congr_fun (h₁ a b) h
  exact DFunLike.congr_fun (addHom_ext_of_X (F := (D.mulHom.flip h).comp (D.mulHom.flip g))
    (G := D.mulHom.flip (D.mulHom g h)) (fun f => by simp [X_mul_mulHom])
      (fun f => by simp [X_mul_mulHom]) fun a => DFunLike.congr_fun (h₂ a) g) f

theorem X_mul_smul (r : k⟦X⟧) (f : A⟦X⟧) : (X * r) • f = X * r • f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  congr 1
  exact map_X _

theorem X_smul (f : A⟦X⟧) : (X : k⟦X⟧) • f = X * f := by
  rw [← mul_one (X : k⟦X⟧), X_mul_smul, one_smul]

theorem coeff_C_smul (c : k) (f : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((C c : k⟦X⟧) • f) = c • PowerSeries.coeff n f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (congrArg (fun r => PowerSeries.coeff n (r * f)) (map_C _ _)).trans (coeff_C_mul _ _ _)

theorem smul_mulHom (r : k⟦X⟧) (f g : A⟦X⟧) : D.mulHom (r • f) g = r • D.mulHom f g :=
  DFunLike.congr_fun (addHom_ext_of_X
    (F := (D.mulHom.flip g).comp ((smulAddHom k⟦X⟧ A⟦X⟧).flip f))
    (G := (smulAddHom k⟦X⟧ A⟦X⟧).flip (D.mulHom f g))
    (fun r => (congrArg (D.mulHom · g) (X_mul_smul r f)).trans (D.X_mul_mulHom _ g))
    (fun r => X_mul_smul r _) fun c => by
      ext n
      simp [mulHom_apply, coeff_C_smul, smul_sum]) r

theorem mulHom_smul (r : k⟦X⟧) (f g : A⟦X⟧) : D.mulHom f (r • g) = r • D.mulHom f g :=
  DFunLike.congr_fun (addHom_ext_of_X
    (F := (D.mulHom f).comp ((smulAddHom k⟦X⟧ A⟦X⟧).flip g))
    (G := (smulAddHom k⟦X⟧ A⟦X⟧).flip (D.mulHom f g))
    (fun r => (congrArg (D.mulHom f) (X_mul_smul r g)).trans (D.mulHom_X_mul f _))
    (fun r => X_mul_smul r _) fun c => by
      ext n
      simp [mulHom_apply, coeff_C_smul, smul_sum]) r

/-- The element `1` is neutral for the deformed multiplication. -/
def IsUnital : Prop :=
  ∀ n ≠ 0, ∀ a, D.coeff n 1 a = 0 ∧ D.coeff n a 1 = 0

variable {D}

theorem IsUnital.one_mulHom (h : D.IsUnital) (f : A⟦X⟧) : D.mulHom 1 f = f := by
  ext n
  rw [← map_one C, coeff_C_mulHom, sum_eq_single (0, n)]
  · simp [D.coeff_zero]
  · rintro ⟨i, j⟩ h₁ h₂
    exact (h i (fun hi => h₂ (by simpa [hi] using h₁)) _).1
  · simp

theorem IsUnital.mulHom_one (h : D.IsUnital) (f : A⟦X⟧) : D.mulHom f 1 = f := by
  ext n
  rw [← map_one C, coeff_mulHom_C, sum_eq_single (0, n)]
  · simp [D.coeff_zero]
  · rintro ⟨i, j⟩ h₁ h₂
    exact (h i (fun hi => h₂ (by simpa [hi] using h₁)) _).2
  · simp

variable (D) in
/-- **The power series with the deformed multiplication.** -/
def Series (_ : D.IsUnital) : Type _ :=
  A⟦X⟧

namespace Series

variable (h : D.IsUnital)

instance : AddCommGroup (D.Series h) :=
  inferInstanceAs (AddCommGroup A⟦X⟧)

instance : Module k⟦X⟧ (D.Series h) :=
  inferInstanceAs (Module k⟦X⟧ A⟦X⟧)

instance : Ring (D.Series h) :=
  { (inferInstance : AddCommGroup (D.Series h)) with
    mul := D.mulPowerSeries
    one := (1 : A⟦X⟧)
    left_distrib f := map_add (D.mulHom f)
    right_distrib f g h := DFunLike.congr_fun (map_add D.mulHom f g) h
    zero_mul f := DFunLike.congr_fun (map_zero D.mulHom) f
    mul_zero f := map_zero (D.mulHom f)
    mul_assoc := D.mulHom_assoc
    one_mul := h.one_mulHom
    mul_one := h.mulHom_one }

instance : Algebra k⟦X⟧ (D.Series h) :=
  Algebra.ofModule D.smul_mulHom fun r f g => D.mulHom_smul r f g

/-- **The deformation quantization of a star product.** -/
def quantization : DeformationQuantization k A (D.Series h) where
  reduction :=
    { toFun := constantCoeff (R := A)
      map_one' := map_one (constantCoeff (R := A))
      map_mul' f g := by
        refine (coeff_zero_eq_constantCoeff_apply _).symm.trans
          ((D.coeff_mulPowerSeries f g 0).trans ?_)
        simp [D.coeff_zero]
      map_zero' := map_zero (constantCoeff (R := A))
      map_add' := map_add (constantCoeff (R := A)) }
  reduction_algebraMap f := by
    have h₁ : algebraMap k⟦X⟧ (D.Series h) f = (f • (1 : A⟦X⟧) : A⟦X⟧) :=
      Algebra.algebraMap_eq_smul_one f
    refine (congrArg (constantCoeff (R := A)) h₁).trans ?_
    rw [Algebra.smul_def, mul_one, algebraMap_apply'', ← coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]
  reduction_surjective a := ⟨C a, constantCoeff_C a⟩
  reduction_eq_zero_iff f := X_dvd_iff.symm.trans
    (exists_congr fun g => ⟨fun h => h.trans (X_smul (k := k) g).symm, fun h => h.trans (X_smul g)⟩)
  topologicallyFree := ⟨LinearEquiv.refl _ _⟩

/-- **The commutators of a star product induce its bracket.** -/
theorem inducesBracket (P : PoissonAlgebra k A) (hP : ∀ a b, P.bracket a b = D.bracket a b) :
    (quantization h).InducesBracket P := by
  intro (f : A⟦X⟧) (g : A⟦X⟧) (c : A⟦X⟧) H
  have h₁ : D.mulPowerSeries f g - D.mulPowerSeries g f = X * c := H.trans (X_smul (k := k) c)
  have h₂ := congrArg (PowerSeries.coeff 1) h₁
  rw [map_sub, coeff_mulPowerSeries, coeff_mulPowerSeries, ← zero_add 1, coeff_succ_X_mul] at h₂
  simp only [Nat.sum_antidiagonal_succ, D.coeff_zero, Nat.antidiagonal_zero, sum_singleton,
    LinearMap.mul_apply', coeff_zero_eq_constantCoeff_apply] at h₂
  refine (hP _ _).trans ?_
  change D.coeff 1 (constantCoeff f) (constantCoeff g) -
    D.coeff 1 (constantCoeff g) (constantCoeff f) = constantCoeff c
  linear_combination h₂

end Series

end StarProduct

end
