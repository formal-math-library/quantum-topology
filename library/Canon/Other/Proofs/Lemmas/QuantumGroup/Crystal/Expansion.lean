import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Regular
import Mathlib.RingTheory.LaurentSeries

/-!
# Expansions at `q = 0`

Regularity at zero read on Laurent series, and the subring of rational functions whose expansion
has integer coefficients, which contains the values of Lusztig's form on the integral form.

## Main statements

* `Canon.CrystalLattice.mem_regularAtZero_iff_coeff`, `Canon.CrystalLattice.isSmall_iff_coeff`
* `Canon.NegativeHalf.form_mem_integralExpansion`
* `Canon.NegativeHalf.isCongrModQ_iff`
-/

noncomputable section

open scoped LaurentSeries

namespace Canon

namespace CrystalLattice

/-- The expansion of an element of `A₀` is a power series, with constant term its value. -/
lemma exists_powerSeries_of_mem {x : RatFunc ℚ} (hx : x ∈ regularAtZero) :
    ∃ f : PowerSeries ℚ, (x : ℚ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℚ f ∧
      PowerSeries.constantCoeff f = valueAtZero ⟨x, hx⟩ := by
  have hd : PowerSeries.constantCoeff (x.denom : PowerSeries ℚ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact hx
  refine ⟨(x.num : PowerSeries ℚ) * (x.denom : PowerSeries ℚ)⁻¹, ?_, ?_⟩
  · rw [map_mul, RatFunc.coe_coe]
    conv_lhs => rw [← RatFunc.num_div_denom x, map_div₀]
    have hd' : HahnSeries.ofPowerSeries ℤ ℚ ((x.denom : PowerSeries ℚ)⁻¹) =
        (HahnSeries.ofPowerSeries ℤ ℚ (x.denom : PowerSeries ℚ))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, PowerSeries.inv_mul_cancel _ hd, map_one]
    rw [hd', RatFunc.coe_coe, div_eq_mul_inv]
    rfl
  · rw [map_mul, PowerSeries.constantCoeff_inv, Polynomial.constantCoeff_coe,
      Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_eq_eval_zero, ← div_eq_mul_inv]
    change _ = RatFunc.eval (RingHom.id ℚ) 0 x
    rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]

/-- A rational function is regular at zero exactly when its expansion has no negative powers. -/
lemma mem_regularAtZero_iff_coeff {x : RatFunc ℚ} :
    x ∈ regularAtZero ↔ ∀ n < 0, (x : ℚ⸨X⸩).coeff n = 0 := by
  refine ⟨fun hx n hn => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, -⟩ := exists_powerSeries_of_mem hx
    rw [hf, PowerSeries.coeff_coe, if_pos hn]
  by_contra hx
  have hy : IsSmall x⁻¹ := (mem_or_isSmall_inv x).resolve_left hx
  obtain ⟨f, hf, hf0⟩ := exists_powerSeries_of_mem hy.mem
  obtain ⟨_, hv⟩ := isSmall_iff.1 hy
  rw [hv] at hf0
  have hx0 : x ≠ 0 := fun e => hx (e ▸ zero_mem _)
  set g : PowerSeries ℚ := PowerSeries.mk fun n => (x : ℚ⸨X⸩).coeff n with hg
  have hgx : (x : ℚ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℚ g := by
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · exact h n hn
    · rw [hg, PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]
  have h1 : g * f = 1 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
    rw [map_mul, ← hgx, ← hf, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
  have := congrArg PowerSeries.constantCoeff h1
  rw [map_mul, hf0, mul_zero, map_one] at this
  exact zero_ne_one this

/-- A rational function is small exactly when its expansion has only positive powers. -/
lemma isSmall_iff_coeff {x : RatFunc ℚ} :
    IsSmall x ↔ ∀ n ≤ 0, (x : ℚ⸨X⸩).coeff n = 0 := by
  refine ⟨fun hx n hn => ?_, fun h => ?_⟩
  · obtain ⟨hx', hv⟩ := isSmall_iff.1 hx
    obtain ⟨f, hf, hf0⟩ := exists_powerSeries_of_mem hx'
    rcases hn.lt_or_eq with hn' | rfl
    · exact mem_regularAtZero_iff_coeff.1 hx' n hn'
    · rw [hf, PowerSeries.coeff_coe, if_neg (lt_irrefl _)]
      simpa [hv] using hf0
  · have hx' : x ∈ regularAtZero := mem_regularAtZero_iff_coeff.2 fun n hn => h n hn.le
    obtain ⟨f, hf, hf0⟩ := exists_powerSeries_of_mem hx'
    refine isSmall_iff.2 ⟨hx', ?_⟩
    have := h 0 le_rfl
    rw [hf, PowerSeries.coeff_coe, if_neg (lt_irrefl _)] at this
    rw [← hf0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact this

/-- The rational functions whose expansion at `q = 0` has integer coefficients. -/
def integralExpansion : Subring (RatFunc ℚ) where
  carrier := {x | ∀ n, (x : ℚ⸨X⸩).coeff n ∈ (Int.castRingHom ℚ).range}
  zero_mem' n := by simp
  one_mem' n := by
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {x y} hx hy n := by
    rw [map_add, HahnSeries.coeff_add]
    exact add_mem (hx n) (hy n)
  neg_mem' {x} hx n := by
    rw [map_neg, HahnSeries.coeff_neg]
    exact neg_mem (hx n)
  mul_mem' {x y} hx hy n := by
    rw [map_mul, HahnSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (hx p.1) (hy p.2)

lemma mem_integralExpansion {x : RatFunc ℚ} :
    x ∈ integralExpansion ↔ ∀ n, ∃ z : ℤ, (z : ℚ) = (x : ℚ⸨X⸩).coeff n :=
  forall_congr' fun _ => RingHom.mem_range

lemma coe_qVar_zpow (n : ℤ) :
    (((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) : ℚ⸨X⸩) = HahnSeries.single n 1 := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, coe_qVar, RatFunc.coe_X, ← RatFunc.single_zpow]

lemma qVar_zpow_mem_integralExpansion (n : ℤ) :
    ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ integralExpansion := fun m => by
  rw [coe_qVar_zpow, HahnSeries.coeff_single]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

lemma integralLaurent_le_integralExpansion : integralLaurent ≤ integralExpansion := by
  rintro _ ⟨p, rfl⟩
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | C_mul_T n a =>
    rw [map_mul, integralLaurentHom_T]
    refine mul_mem ?_ (qVar_zpow_mem_integralExpansion n)
    rw [show LaurentPolynomial.C a = ((a : ℤ) : LaurentPolynomial ℤ) from
      RingHom.congr_fun (RingHom.ext_int LaurentPolynomial.C (Int.castRingHom _)) a, map_intCast]
    exact intCast_mem _ a

end CrystalLattice

namespace NegativeHalf

open CrystalLattice

variable {I : Type*} {D : CartanDatum I}

lemma IsCongrModQ.mem_integralExpansion {x : RatFunc ℚ} {e : ℤ} (h : IsCongrModQ x e) :
    x ∈ integralExpansion := by
  obtain ⟨f, -, hf⟩ := isCongrModQ_iff_coe.1 h
  intro n
  rw [hf, PowerSeries.coeff_coe]
  split_ifs
  · exact zero_mem _
  · rw [PowerSeries.coeff_map]
    exact ⟨_, rfl⟩

/-- A rational function lies in `e + qℤ[[q]]` exactly when its expansion has integer coefficients
and it is `e` modulo `q`. -/
theorem isCongrModQ_iff {x : RatFunc ℚ} {e : ℤ} :
    IsCongrModQ x e ↔ x ∈ integralExpansion ∧ IsSmall (x - e) := by
  have hcoe : (((e : ℤ) : RatFunc ℚ) : ℚ⸨X⸩) = HahnSeries.single 0 (e : ℚ) := by
    rw [map_intCast, ← HahnSeries.C_apply, map_intCast]
  refine ⟨fun h => ⟨h.mem_integralExpansion, isSmall_iff_coeff.2 fun n hn => ?_⟩,
    fun ⟨hx, hs⟩ => ?_⟩
  · obtain ⟨f, rfl, hf⟩ := isCongrModQ_iff_coe.1 h
    rw [map_sub, hcoe, hf, HahnSeries.coeff_sub, PowerSeries.coeff_coe, HahnSeries.coeff_single]
    rcases hn.lt_or_eq with hn' | rfl
    · rw [if_pos hn', if_neg hn'.ne, sub_zero]
    · simp
  · choose z hz using mem_integralExpansion.1 hx
    have hs' := isSmall_iff_coeff.1 hs
    refine isCongrModQ_iff_coe.2 ⟨PowerSeries.mk fun n => z n, ?_, ?_⟩
    · have := hs' 0 le_rfl
      rw [map_sub, hcoe, HahnSeries.coeff_sub, HahnSeries.coeff_single_same, ← hz, sub_eq_zero]
        at this
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      exact_mod_cast this
    · ext n
      rw [PowerSeries.coeff_coe]
      split_ifs with hn
      · have := hs' n hn.le
        rwa [map_sub, hcoe, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hn.ne, sub_zero]
          at this
      · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast,
          Int.natAbs_of_nonneg (not_lt.1 hn), hz]

/-- The scalar by which `(θ_i^(n+1) x, y)` differs from `(θ_i^(n) x, e'_i y)`. -/
lemma inv_qNat_mul_formWeight_mem (i : I) (n : ℕ) :
    (qNat (qVar ^ D.d i) (n + 1))⁻¹ * formWeight D i ∈ integralExpansion := by
  have hd := D.d_pos i
  have hn := qNat_qVar_pow_ne_zero (D := D) i n
  set c : RatFunc ℚ := (((qVar ^ D.d i) ^ (-(n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) with hc
  have key : IsCongrModQ ((qNat (qVar ^ D.d i) (n + 1))⁻¹ * formWeight D i * c) 1 := by
    have h2 := one_sub_qVar_pow_ne_zero (n := 2 * D.d i) (by omega)
    have := isCongrModQ_of_mul (x := (qNat (qVar ^ D.d i) (n + 1))⁻¹ * formWeight D i * c)
      (1 - Polynomial.X ^ (2 * D.d i * (n + 1))) 1
      (by simp [hd.ne', Polynomial.coeff_X_pow]) ?_
    · simpa using this
    have hs := sub_inv_mul_qNat (qVar ^ D.d i) (n + 1)
    simp only [hc, formWeight, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, coe_qVar, ← pow_mul] at hs ⊢
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h2' : (1 : RatFunc ℚ) - RatFunc.X ^ (D.d i * 2) ≠ 0 := by rwa [mul_comm]
    field_simp at hs ⊢
    have hs' : (1 - RatFunc.X ^ (D.d i * 2)) * qNat (qVar ^ D.d i) (n + 1) *
        RatFunc.X ^ (D.d i * n) = 1 - RatFunc.X ^ (D.d i * 2 * (n + 1)) :=
      mul_left_cancel₀ (pow_ne_zero (D.d i) hX) (by linear_combination -hs)
    linear_combination -hs'
  have hc' : (((qVar ^ D.d i) ^ (n : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ integralExpansion :=
    integralLaurent_le_integralExpansion (qi_zpow_mem_integralLaurent D i n)
  have := mul_mem key.mem_integralExpansion hc'
  rwa [mul_assoc _ c, hc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    mul_one] at this

lemma augmentation_mem_integralLaurent {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    augmentation D x ∈ integralLaurent := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hy
    change augmentation D (dividedPower i n) ∈ integralLaurent
    rw [dividedPower, map_smul, map_pow, augmentation_theta]
    cases n with
    | zero => simp [qFactorial_zero, one_mem]
    | succ n => simp [zero_mem]
  | algebraMap c =>
    rw [algebraMap_laurent, AlgHom.commutes]
    exact ⟨c, rfl⟩
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The values of Lusztig's form on the integral form have integer expansions. -/
theorem form_mem_integralExpansion {x y : NegativeHalf D} (hx : x ∈ integralForm D)
    (hy : y ∈ integralForm D) : form D x y ∈ integralExpansion := by
  have hx' : x ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)) := by
    rw [span_dividedWord]
    exact hx
  induction hx' using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨w, rfl⟩ := hx'
    clear hx
    induction w generalizing y with
    | nil =>
      rw [dividedWord_nil, form_one_left]
      exact integralLaurent_le_integralExpansion (augmentation_mem_integralLaurent hy)
    | cons p w ih =>
      rw [dividedWord_cons]
      obtain ⟨i, m⟩ := p
      induction m generalizing y with
      | zero =>
        rw [show dividedPower (D := D) i 0 = 1 by simp [dividedPower, qFactorial_zero], one_mul]
        exact ih hy
      | succ m ihm =>
        have e : dividedPower i (m + 1) = (qNat (qVar ^ D.d i) (m + 1))⁻¹ •
            (theta i * dividedPower (D := D) i m) := by
          rw [theta_mul_dividedPower, smul_smul, inv_mul_cancel₀ (qNat_qVar_pow_ne_zero i m),
            one_smul]
        rw [e, smul_mul_assoc, map_smul, LinearMap.smul_apply, mul_assoc, form_theta_mul,
          smul_eq_mul, ← mul_assoc]
        exact mul_mem (inv_qNat_mul_formWeight_mem i m)
          (ihm (skewDerivation_mem_integralForm i hy))
  | zero => simp
  | add a b ha hb iha ihb =>
    have hU : ∀ {t}, t ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)) →
        t ∈ integralForm D := fun ht => by rwa [span_dividedWord] at ht
    rw [map_add, LinearMap.add_apply]
    exact add_mem (iha (hU ha)) (ihb (hU hb))
  | smul c a ha iha =>
    have hU : a ∈ integralForm D := by rwa [span_dividedWord] at ha
    rw [laurent_smul_def, map_smul, LinearMap.smul_apply]
    exact mul_mem (integralLaurent_le_integralExpansion ⟨c, rfl⟩) (iha hU)

end NegativeHalf

end Canon

end
