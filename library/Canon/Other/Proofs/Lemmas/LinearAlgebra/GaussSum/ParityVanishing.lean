import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# When the parity Gauss sum vanishes

For a symmetric integer matrix `A` the sum of `i ^ (v A v)` over the vectors modulo two vanishes
exactly when some vector in the kernel of `A` modulo two has `v A v` not a multiple of four;
otherwise it is an eighth root of unity times `√2` to the number of variables plus the dimension
of that kernel.

## Main results

* `Canon.sum_parityWeight_eq_zero_iff`
* `Canon.exists_sum_parityWeight_eq`
-/

noncomputable section

open Finset Matrix Complex
open scoped ComplexConjugate

namespace Canon

/-- A Gaussian integer of norm a power of two is an eighth root of unity times that of `√2`. -/
theorem gaussianInt_pow_eight_of_norm_eq_two_pow (m : ℕ) (z : GaussianInt)
    (hz : z.norm = 2 ^ m) : (z : ℂ) ^ 8 = 2 ^ (4 * m) := by
  induction m generalizing z with
  | zero =>
    obtain ⟨a, b⟩ := z
    simp only [Zsqrtd.norm_def, pow_zero, neg_mul, sub_neg_eq_add, one_mul] at hz
    have ha : a * a ≤ 1 := by nlinarith
    have hb : b * b ≤ 1 := by nlinarith
    have h1 : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have h2 : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h1, h1'⟩ := h1
    obtain ⟨h2, h2'⟩ := h2
    have hI : I ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, I_pow_four, one_pow]
    interval_cases a <;> interval_cases b <;>
      first | omega | norm_num [GaussianInt.toComplex_def, hI, neg_pow I]
  | succ m ih =>
    obtain ⟨a, b⟩ := z
    simp only [Zsqrtd.norm_def, neg_mul, sub_neg_eq_add, one_mul] at hz
    obtain ⟨c, hc⟩ : Even (a + b) := by
      by_contra h
      rw [Int.not_even_iff_odd] at h
      have h2 : Odd ((a + b) * (a + b)) := h.mul h
      rw [← Int.not_even_iff_odd] at h2
      exact h2 ⟨2 ^ m + a * b, by rw [pow_succ] at hz; linarith [hz]⟩
    let w : GaussianInt := ⟨c, b - c⟩
    have hw : w.norm = 2 ^ m := by
      simp only [w, Zsqrtd.norm_def]
      have : a = 2 * c - b := by omega
      subst this
      rw [pow_succ] at hz
      linarith
    have hzw : (⟨a, b⟩ : GaussianInt) = ⟨1, 1⟩ * w := by
      ext <;> simp [w]
      all_goals omega
    have h1 : (((⟨1, 1⟩ : GaussianInt) : ℂ)) ^ 8 = 2 ^ 4 := by
      rw [GaussianInt.toComplex_def]
      simp only [Int.cast_one, one_mul]
      have h2 : ((1 : ℂ) + I) ^ 2 = 2 * I := by linear_combination I_sq
      rw [show 8 = 2 * 4 from rfl, pow_mul, h2, mul_pow, I_pow_four, mul_one]
    rw [hzw, map_mul, mul_pow, h1, ih w hw]
    ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The vector of integers of a vector over `ℤ/2`. -/
def zmodTwoVec (x : n → ZMod 2) : n → ℤ := fun i => ((x i).val : ℤ)

/-- `i ^ (x A x)` of a vector over `ℤ/2`. -/
def parityForm (A : Matrix n n ℤ) (x : n → ZMod 2) : ℂ := parityWeight A (zmodTwoVec x)

omit [DecidableEq n] in
theorem parityForm_add {A : Matrix n n ℤ} (hA : A.IsSymm) (x y : n → ZMod 2) :
    parityForm A (x + y) = parityForm A x * parityForm A y *
      (-1) ^ (zmodTwoVec x ⬝ᵥ A *ᵥ zmodTwoVec y) := by
  obtain ⟨w, hw⟩ : ∃ w, zmodTwoVec x + zmodTwoVec y = zmodTwoVec (x + y) + (2 : ℤ) • w := by
    refine ⟨fun i => ((x i).val : ℤ) * (y i).val, funext fun i => ?_⟩
    simp only [zmodTwoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    generalize x i = a
    generalize y i = b
    revert a b
    decide
  have hxy : zmodTwoVec y ⬝ᵥ A *ᵥ zmodTwoVec x = zmodTwoVec x ⬝ᵥ A *ᵥ zmodTwoVec y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  rw [parityForm, parityForm, parityForm, ← parityWeight_add_two_smul hA _ w, ← hw, parityWeight,
    parityWeight, parityWeight]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hxy]
  rw [← I_sq, ← zpow_natCast I 2, ← _root_.zpow_mul, ← zpow_add₀ I_ne_zero, ← zpow_add₀ I_ne_zero]
  congr 1
  push_cast
  ring

omit [DecidableEq n] in
theorem parityForm_quadratic {A : Matrix n n ℤ} (hA : A.IsSymm) (x y z : n → ZMod 2) :
    parityForm A (x + y + z) * parityForm A x * parityForm A y * parityForm A z =
      parityForm A (x + y) * parityForm A (x + z) * parityForm A (y + z) := by
  have hadd : ∀ u v : n → ZMod 2, ((-1 : ℂ) ^ (zmodTwoVec (u + v) ⬝ᵥ A *ᵥ zmodTwoVec z)) =
      (-1) ^ (zmodTwoVec u ⬝ᵥ A *ᵥ zmodTwoVec z) * (-1) ^ (zmodTwoVec v ⬝ᵥ A *ᵥ zmodTwoVec z) := by
    intro u v
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← add_dotProduct,
      show zmodTwoVec u + zmodTwoVec v = zmodTwoVec (u + v) + (2 : ℤ) •
          (fun i => ((u i).val : ℤ) * (v i).val) from funext fun i => by
        simp only [zmodTwoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        generalize u i = a
        generalize v i = b
        revert a b
        decide,
      add_dotProduct, smul_dotProduct, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), smul_eq_mul,
      _root_.zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, _root_.one_zpow, mul_one]
  rw [parityForm_add hA (x + y) z, hadd, parityForm_add hA x y, parityForm_add hA x z,
    parityForm_add hA y z]
  ring

omit [DecidableEq n] in
theorem conj_parityForm_mul (A : Matrix n n ℤ) (x : n → ZMod 2) :
    conj (parityForm A x) * parityForm A x = 1 := by
  rw [parityForm, parityWeight_eq_expPiI]
  exact conj_expPiI_mul_self _

/-- The vectors modulo two in the kernel of an integer matrix modulo two. -/
def parityKernel (A : Matrix n n ℤ) : Submodule (ZMod 2) (n → ZMod 2) :=
  LinearMap.ker (A.map (Int.cast : ℤ → ZMod 2)).mulVecLin

omit [DecidableEq n] in
theorem mem_parityKernel {A : Matrix n n ℤ} {x : n → ZMod 2} :
    x ∈ parityKernel A ↔ ∀ i, Even ((A *ᵥ zmodTwoVec x) i) := by
  have hx : ∀ i, (((A *ᵥ zmodTwoVec x) i : ℤ) : ZMod 2) = (A.map Int.cast *ᵥ x) i := fun i => by
    simp [zmodTwoVec, mulVec, dotProduct]
  simp only [parityKernel, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply, ← hx,
    ZMod.intCast_eq_zero_iff_even]

theorem forall_parityForm_add_iff {A : Matrix n n ℤ} (hA : A.IsSymm) (x : n → ZMod 2) :
    (∀ y ∈ (⊤ : AddSubgroup (n → ZMod 2)),
      parityForm A (x + y) = parityForm A x * parityForm A y) ↔ x ∈ parityKernel A := by
  have hne : ∀ y, parityForm A y ≠ 0 := fun y h => by simpa [h] using conj_parityForm_mul A y
  have hiff : ∀ y, parityForm A (x + y) = parityForm A x * parityForm A y ↔
      Even (zmodTwoVec x ⬝ᵥ A *ᵥ zmodTwoVec y) := fun y => by
    rw [parityForm_add hA, mul_eq_left₀ (mul_ne_zero (hne x) (hne y)), neg_one_zpow_eq_ite]
    split_ifs with h <;> norm_num [h]
  simp only [AddSubgroup.mem_top, forall_const, hiff, mem_parityKernel]
  refine ⟨fun h i => ?_, fun h y => ?_⟩
  · have hi := h (Pi.single i 1)
    rw [show zmodTwoVec (Pi.single i (1 : ZMod 2)) = Pi.single i (1 : ℤ) from funext fun j => by
      by_cases hj : j = i <;> simp [zmodTwoVec, hj, ZMod.val_one],
      dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_single_one] at hi
    exact hi
  · rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
    exact even_sum _ fun i _ => (h i).mul_right _

/-- The squared size of the sum of `i ^ (v A v)`. -/
theorem sum_parityWeight_mul_conj {A : Matrix n n ℤ} (hA : A.IsSymm)
    [Decidable (∀ x ∈ parityKernel A, parityForm A x = 1)] :
    (∑ v : n → Fin 2, parityWeight A (parityVec v)) *
        conj (∑ v : n → Fin 2, parityWeight A (parityVec v)) =
      if ∀ x ∈ parityKernel A, parityForm A x = 1 then
        2 ^ (Fintype.card n + Module.finrank (ZMod 2) (parityKernel A)) else 0 := by
  classical
  have hs : ∑ v : n → Fin 2, parityWeight A (parityVec v) = ∑ x : n → ZMod 2, parityForm A x := rfl
  have : Fintype (⊤ : AddSubgroup (n → ZMod 2)) := Fintype.ofFinite _
  have hmain := sum_mul_sum_conj_of_quadratic (parityForm A) (conj_parityForm_mul A)
    (parityForm_quadratic hA) ⊤
  rw [show ∑ h : (⊤ : AddSubgroup (n → ZMod 2)), conj (parityForm A h) =
      ∑ x, conj (parityForm A x) from
    (AddSubgroup.topEquiv (G := n → ZMod 2)).toEquiv.sum_comp fun x => conj (parityForm A x),
    Fintype.card_congr (AddSubgroup.topEquiv (G := n → ZMod 2)).toEquiv] at hmain
  rw [hs, map_sum, hmain]
  simp only [forall_parityForm_add_iff hA]
  rw [Fintype.card_fun, ZMod.card]
  set K := parityKernel A
  rw [sum_subtype (p := fun x => x ∈ K) _ fun x => by simp [K]]
  have hmul : ∀ x y : K, parityForm A (x + y : K) = parityForm A x * parityForm A y := fun x y =>
    (forall_parityForm_add_iff hA x).2 x.2 y trivial
  split_ifs with h
  · rw [sum_congr rfl fun (x : K) _ => h x x.2, sum_const, card_univ, Module.card_eq_pow_finrank
      (K := ZMod 2) (V := K), ZMod.card, nsmul_one, pow_add]
    push_cast
    ring
  · push Not at h
    obtain ⟨x₀, hx₀, hne⟩ := h
    have hfix : ∑ x : K, parityForm A x = parityForm A x₀ * ∑ x : K, parityForm A x := by
      rw [mul_sum]
      calc ∑ x : K, parityForm A x = ∑ x : K, parityForm A ((⟨x₀, hx₀⟩ + x : K)) :=
            (Equiv.sum_comp (Equiv.addLeft (⟨x₀, hx₀⟩ : K)) fun x : K => parityForm A x).symm
        _ = _ := sum_congr rfl fun x _ => hmul _ _
    rw [(mul_eq_zero.1 (show (1 - parityForm A x₀) * ∑ x : K, parityForm A x = 0 by
      rw [sub_mul, one_mul, ← hfix, sub_self])).resolve_left (sub_ne_zero.2 hne.symm), mul_zero]

/-- The sum of `i ^ (v A v)` over the vectors modulo two vanishes exactly when this is not `1`
throughout the kernel modulo two. -/
theorem sum_parityWeight_eq_zero_iff {A : Matrix n n ℤ} (hA : A.IsSymm) :
    ∑ v : n → Fin 2, parityWeight A (parityVec v) = 0 ↔
      ∃ x ∈ parityKernel A, parityForm A x ≠ 1 := by
  rw [← or_self (∑ v : n → Fin 2, parityWeight A (parityVec v) = 0)]
  nth_rw 2 [← map_eq_zero (starRingEnd ℂ)]
  classical
  rw [← mul_eq_zero, sum_parityWeight_mul_conj hA]
  split_ifs with h
  · simpa using h
  · simpa using h

/-- When it does not vanish it is an eighth root of unity times a power of `√2`. -/
theorem exists_sum_parityWeight_eq {A : Matrix n n ℤ} (hA : A.IsSymm)
    (h : ∑ v : n → Fin 2, parityWeight A (parityVec v) ≠ 0) :
    ∃ ω : ℂ, ω ^ 8 = 1 ∧ ∑ v : n → Fin 2, parityWeight A (parityVec v) = ω *
      (Real.sqrt 2 : ℂ) ^ (Fintype.card n + Module.finrank (ZMod 2) (parityKernel A)) := by
  classical
  set S := ∑ v : n → Fin 2, parityWeight A (parityVec v)
  set m := Fintype.card n + Module.finrank (ZMod 2) (parityKernel A)
  have hnorm : S * conj S = 2 ^ m := by
    rw [sum_parityWeight_mul_conj hA, if_pos]
    by_contra hc
    push Not at hc
    exact h ((sum_parityWeight_eq_zero_iff hA).2 hc)
  obtain ⟨z, hz⟩ : ∃ z : GaussianInt, (z : ℂ) = S := by
    refine ⟨∑ v : n → Fin 2, ⟨0, 1⟩ ^ ((parityVec v ⬝ᵥ A *ᵥ parityVec v) % 4).toNat, ?_⟩
    rw [map_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [map_pow, GaussianInt.toComplex_def₂, parityWeight]
    conv_rhs => rw [← Int.emod_add_mul_ediv (parityVec v ⬝ᵥ A *ᵥ parityVec v) 4,
      zpow_add₀ I_ne_zero, _root_.zpow_mul, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast,
      I_pow_four, _root_.one_zpow, mul_one]
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have hzn : z.norm = 2 ^ m := by
    have h1 : ((z.norm : ℤ) : ℂ) = ((2 ^ m : ℤ) : ℂ) := by
      rw [GaussianInt.intCast_complex_norm, hz, ← Complex.mul_conj, hnorm]
      push_cast
      rfl
    exact_mod_cast h1
  have h2 : ((Real.sqrt 2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by simp)
  refine ⟨S / (Real.sqrt 2 : ℂ) ^ m, ?_, (div_mul_cancel₀ S h2).symm⟩
  rw [div_pow, ← hz, gaussianInt_pow_eight_of_norm_eq_two_pow m z hzn, ← pow_mul,
    show m * 8 = 2 * (4 * m) by ring, pow_mul (Real.sqrt 2 : ℂ), ← ofReal_pow,
    Real.sq_sqrt zero_le_two, ofReal_ofNat, div_self (by simp)]

end Canon

end
