import Canon.Lemmas.YangBaxter.GenericVerma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The braiding of a generic Verma module commutes with quantum sl(2)

The normalised braiding `B` of the Verma module of highest weight `s` (see
`YangBaxter.yangBaxter_genericVerma`) commutes with the images of the generators under the
coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, `Δ K = K ⊗ K`: the operators are given
on the basis by `E (b m) = c X m • b (m - 1)`, for the scalar `X m = YangBaxter.raiseScalar q s m`
and any factor `c`, `F (b m) = b (m + 1)` and `K (b m) = s q^(-2m) • b m`.
-/

open scoped TensorProduct

namespace YangBaxter

open TensorProduct

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {q s : kˣ}

/-- The raising scalar with natural exponents:
`(qᵐ - q⁻ᵐ) (s q q⁻ᵐ - s⁻¹ q⁻¹ qᵐ)`. -/
theorem raiseScalar_eq (m : ℕ) : raiseScalar q s m =
    ((q : k) ^ m - ((q⁻¹ : kˣ) : k) ^ m) *
      ((s : k) * (q : k) * ((q⁻¹ : kˣ) : k) ^ m -
        ((s⁻¹ : kˣ) : k) * ((q⁻¹ : kˣ) : k) * (q : k) ^ m) := by
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  simp only [raiseScalar, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, zpow_natCast,
    zpow_neg, zpow_sub₀ hq0, zpow_one, inv_pow, div_eq_mul_inv, mul_assoc]
  ring

section

variable (b : Module.Basis ℕ k V) (B : Module.End k (V ⊗[k] V)) {γ : ℕ → ℕ → k}
  (hγ₀ : ∀ a, γ a 0 = 1)
  (hγ : ∀ a n, γ a (n + 1) *
      (((q ^ ((n : ℤ) + 1) : kˣ) : k) - ((q ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
    γ a n * (q : k) ^ n * raiseScalar q s (a - n))
  (hB : ∀ a c, B (b a ⊗ₜ[k] b c) = ∑ n ∈ Finset.range (a + 1),
    (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n) •
      (b (c + n) ⊗ₜ[k] b (a - n)))
include hB

/-- A diagonal operator `g ⊗ g` commutes with the braiding when the product of two values of `g`
depends only on the sum of the indices. -/
theorem genericVerma_commute_diagonal (G : Module.End k V) (g : ℕ → k)
    (hG : ∀ m, G (b m) = g m • b m)
    (hg : ∀ a c n, n ≤ a → g (c + n) * g (a - n) = g a * g c) (z : V ⊗[k] V) :
    B (TensorProduct.map G G z) = TensorProduct.map G G (B z) := by
  suffices h : B ∘ₗ TensorProduct.map G G = TensorProduct.map G G ∘ₗ B from LinearMap.congr_fun h z
  refine (b.tensorProduct b).ext fun ⟨a, c⟩ => ?_
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, map_tmul, hG, tmul_smul,
    ← smul_tmul', map_smul, hB, map_sum, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  congr 1
  linear_combination (-(((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n)) *
    hg a c n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))

include hγ₀ hγ

/-- The braiding commutes with `E ⊗ K + 1 ⊗ E`. -/
theorem genericVerma_commute_raise (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (E K : Module.End k V)
    (c₀ : k) (hE : ∀ m, E (b m) = (c₀ * raiseScalar q s m) • b (m - 1))
    (hK : ∀ m, K (b m) = ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * m)) • b m) (z : V ⊗[k] V) :
    B ((TensorProduct.map E K + TensorProduct.map LinearMap.id E : Module.End k (V ⊗[k] V)) z) =
      (TensorProduct.map E K + TensorProduct.map LinearMap.id E : Module.End k (V ⊗[k] V))
        (B z) := by
  suffices h : B ∘ₗ (TensorProduct.map E K + TensorProduct.map LinearMap.id E :
        Module.End k (V ⊗[k] V)) =
      (TensorProduct.map E K + TensorProduct.map LinearMap.id E : Module.End k (V ⊗[k] V)) ∘ₗ B
    from LinearMap.congr_fun h z
  refine (b.tensorProduct b).ext fun ⟨a, c⟩ => ?_
  set S' := ((s⁻¹ : kˣ) : k) with hS'
  set Q' := ((q⁻¹ : kˣ) : k) with hQ'
  have hss : (s : k) * S' = 1 := s.mul_inv
  have hqq : (q : k) * Q' = 1 := q.mul_inv
  have hX0 : raiseScalar q s 0 = 0 := by simp [raiseScalar]
  let D : ℕ → k := fun m => (q : k) ^ m - Q' ^ m
  have hD : ∀ m : ℕ, ((q ^ ((m : ℤ) + 1) : kˣ) : k) - ((q ^ (-((m : ℤ) + 1)) : kˣ) : k) =
      D (m + 1) := fun m => by
    simp only [D, hQ', Units.val_zpow_eq_zpow_val, zpow_neg, Units.val_inv_eq_inv_val, inv_zpow,
      ← zpow_natCast, Nat.cast_add, Nat.cast_one]
  let T : ℕ → V ⊗[k] V := fun m => b (c + m - 1) ⊗ₜ[k] b (a - m)
  let h₁ : ℕ → k := fun m => (s : k) * Q' ^ (2 * c) *
    (S' ^ (a + c) * (s : k) * ((q : k) ^ (2 * (a - m) * (c + m - 1)) * γ a m * D m * (q * Q' ^ m)))
  let h₂ : ℕ → k := fun m => raiseScalar q s c *
    (S' ^ (a + c) * (s : k) * ((q : k) ^ (2 * (a - m) * (c + m - 1)) * γ a m))
  let h₃ : ℕ → k := fun m => S' ^ (a + c) * (q : k) ^ (2 * (a - m) * (c + m)) * γ a m *
    (raiseScalar q s (c + m) * ((s : k) * Q' ^ (2 * (a - m))))
  let h₄ : ℕ → k := fun m =>
    S' ^ (a + c) * (q : k) ^ (2 * (a - (m - 1)) * (c + m - 1)) * γ a m * D m * (q * Q' ^ m)
  have hpow : ∀ m : ℕ, (q : k) ^ m * ((q : k) * Q' ^ (m + 1)) = 1 := fun m => by
    rw [pow_succ, show (q : k) ^ m * ((q : k) * (Q' ^ m * Q')) =
      ((q : k) * Q') ^ m * ((q : k) * Q') by ring, hqq, one_pow, one_mul]
  -- raising the source
  have e₁ : ((s : k) * Q' ^ (2 * c) * raiseScalar q s a) • B (b (a - 1) ⊗ₜ[k] b c) =
      ∑ m ∈ Finset.range (a + 1), h₁ m • T m := by
    rw [Finset.sum_range_succ']
    have h0 : h₁ 0 = 0 := by simp [h₁, D]
    rw [h0, zero_smul, add_zero]
    cases a with
    | zero => simp [hX0]
    | succ a =>
      rw [Nat.add_sub_cancel, hB, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [smul_smul, T, h₁, show c + (m + 1) - 1 = c + m by omega, Nat.add_sub_add_right]
      congr 1
      have hs := coeff_shift hγ₀ hγ hq a m
      rw [hD] at hs
      rw [show a + 1 + c = a + c + 1 by omega, pow_succ]
      linear_combination (-((s : k) * Q' ^ (2 * c) * S' ^ (a + c)
        * (q : k) ^ (2 * (a - m) * (c + m)) * (q * Q' ^ (m + 1)) * ((s : k) * S'))) * hs -
        ((s : k) * Q' ^ (2 * c) * S' ^ (a + c) * (q : k) ^ (2 * (a - m) * (c + m)) * γ a m *
        raiseScalar q s (a + 1) * ((s : k) * S')) * hpow m -
        ((s : k) * Q' ^ (2 * c) * S' ^ (a + c) * (q : k) ^ (2 * (a - m) * (c + m)) * γ a m *
        raiseScalar q s (a + 1)) * hss
  have e₂ : raiseScalar q s c • B (b a ⊗ₜ[k] b (c - 1)) =
      ∑ m ∈ Finset.range (a + 1), h₂ m • T m := by
    cases c with
    | zero => simp [h₂, hX0]
    | succ c =>
      rw [Nat.add_sub_cancel, hB, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [smul_smul, T, h₂, show c + 1 + m - 1 = c + m by omega]
      congr 1
      rw [← add_assoc, pow_succ]
      linear_combination (-(raiseScalar q s (c + 1) * S' ^ (a + c) *
        (q : k) ^ (2 * (a - m) * (c + m)) * γ a m)) * hss
  have e₃ : ∑ n ∈ Finset.range (a + 1), (S' ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n *
      (raiseScalar q s (c + n) * ((s : k) * Q' ^ (2 * (a - n))))) •
        (b (c + n - 1) ⊗ₜ[k] b (a - n)) = ∑ m ∈ Finset.range (a + 1), h₃ m • T m := rfl
  have e₄ : ∑ n ∈ Finset.range (a + 1), (S' ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n *
      raiseScalar q s (a - n)) • (b (c + n) ⊗ₜ[k] b (a - n - 1)) =
        ∑ m ∈ Finset.range (a + 1), h₄ m • T m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun m => h₄ m • T m)]
    have h0 : h₄ 0 = 0 := by simp [h₄, D]
    rw [h0, zero_smul, Nat.sub_self, hX0, mul_zero, zero_smul]
    refine congrArg (· + (0 : V ⊗[k] V)) (Finset.sum_congr rfl fun m _ => ?_)
    simp only [T, h₄, show c + (m + 1) - 1 = c + m by omega, Nat.add_sub_cancel,
      show a - m - 1 = a - (m + 1) by omega]
    congr 1
    have hs := hγ a m
    rw [hD] at hs
    linear_combination (-(S' ^ (a + c) * (q : k) ^ (2 * (a - m) * (c + m)) *
      (q * Q' ^ (m + 1)))) * hs -
      (S' ^ (a + c) * (q : k) ^ (2 * (a - m) * (c + m)) * γ a m * raiseScalar q s (a - m)) * hpow m
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
    map_tmul, LinearMap.id_apply, hE, hK, tmul_smul, ← smul_tmul', map_smul]
  rw [hB a c]
  simp only [map_sum, map_smul, map_tmul, LinearMap.id_apply, hE, hK, tmul_smul, ← smul_tmul',
    smul_smul]
  have eL : ((s : k) * Q' ^ (2 * c) * (c₀ * raiseScalar q s a)) • B (b (a - 1) ⊗ₜ[k] b c) +
      (c₀ * raiseScalar q s c) • B (b a ⊗ₜ[k] b (c - 1)) =
      c₀ • ∑ m ∈ Finset.range (a + 1), (h₁ m + h₂ m) • T m := by
    simp only [add_smul, Finset.sum_add_distrib, ← e₁, ← e₂]
    module
  rw [eL, ← Finset.sum_add_distrib]
  have eR : ∑ m ∈ Finset.range (a + 1),
      ((S' ^ (a + c) * (q : k) ^ (2 * (a - m) * (c + m)) * γ a m *
          ((s : k) * Q' ^ (2 * (a - m)) * (c₀ * raiseScalar q s (c + m)))) •
          (b (c + m - 1) ⊗ₜ[k] b (a - m)) +
        (S' ^ (a + c) * (q : k) ^ (2 * (a - m) * (c + m)) * γ a m *
          (c₀ * raiseScalar q s (a - m))) • (b (c + m) ⊗ₜ[k] b (a - m - 1))) =
      c₀ • ∑ m ∈ Finset.range (a + 1), (h₃ m + h₄ m) • T m := by
    simp only [add_smul, Finset.sum_add_distrib, ← e₃, ← e₄, smul_add, Finset.smul_sum, smul_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ => ?_ <;> congr 1 <;> ring
  rw [eR]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  obtain ⟨r, rfl⟩ : ∃ r, a = r + m :=
    ⟨a - m, by have := Finset.mem_range.1 hm; omega⟩
  simp only [h₁, h₂, h₃, h₄, D, raiseScalar_eq, ← hQ', ← hS', Nat.add_sub_cancel]
  rcases m with _ | m
  · simp only [pow_zero, sub_self, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    rcases c with _ | c
    · simp
    · simp only [Nat.add_sub_cancel, two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one, pow_add,
        pow_one]
      have hr : (q : k) ^ r * Q' ^ r = 1 := by rw [← mul_pow, hqq, one_pow]
      linear_combination (-(((q : k) ^ c * q - Q' ^ c * Q') *
        ((s : k) * q * (Q' ^ c * Q') - S' * Q' * ((q : k) ^ c * q)) *
        (S' ^ r * (S' ^ c * S') * (s : k) * ((q : k) ^ (r * c) * (q : k) ^ (r * c) * γ r 0)) *
        ((q : k) ^ r * Q' ^ r + 1))) * hr
  · simp only [show c + (m + 1) - 1 = c + m by omega,
      show r + (m + 1) - (m + 1 - 1) = r + 1 by omega,
      show 2 * (r + 1) * (c + m) = 2 * r * (c + m) + c + c + m + m by ring]
    simp only [show 2 * r * (c + (m + 1)) = 2 * r * (c + m) + r + r by ring,
      show 2 * c = c + c by ring]
    simp only [show 2 * r = r + r by ring, pow_add, pow_one]
    have hr : (q : k) ^ r * Q' ^ r = 1 := by rw [← mul_pow, hqq, one_pow]
    have hc : (q : k) ^ c * Q' ^ c = 1 := by rw [← mul_pow, hqq, one_pow]
    have hm' : (q : k) ^ m * Q' ^ m = 1 := by rw [← mul_pow, hqq, one_pow]
    grobner

/-- The braiding commutes with `F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem genericVerma_commute_lower (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (F L : Module.End k V)
    (hF : ∀ m, F (b m) = b (m + 1))
    (hL : ∀ m, L (b m) = (((s⁻¹ : kˣ) : k) * (q : k) ^ (2 * m)) • b m) (z : V ⊗[k] V) :
    B ((TensorProduct.map F LinearMap.id + TensorProduct.map L F : Module.End k (V ⊗[k] V)) z) =
      (TensorProduct.map F LinearMap.id + TensorProduct.map L F : Module.End k (V ⊗[k] V))
        (B z) := by
  suffices h : B ∘ₗ (TensorProduct.map F LinearMap.id + TensorProduct.map L F :
        Module.End k (V ⊗[k] V)) =
      (TensorProduct.map F LinearMap.id + TensorProduct.map L F : Module.End k (V ⊗[k] V)) ∘ₗ B
    from LinearMap.congr_fun h z
  refine (b.tensorProduct b).ext fun ⟨a, c⟩ => ?_
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
    map_tmul, LinearMap.id_apply, hF, hL, ← smul_tmul', map_smul, hB, map_sum,
    Finset.smul_sum, smul_smul]
  set S' := ((s⁻¹ : kˣ) : k) with hS'
  rw [Finset.sum_range_succ' (fun n => (S' ^ (a + 1 + c) *
    (q : k) ^ (2 * (a + 1 - n) * (c + n)) * γ (a + 1) n) • b (c + n) ⊗ₜ[k] b (a + 1 - n))]
  -- the terms in the shape of the left side
  have hR : ∑ n ∈ Finset.range (a + 1), (S' ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) *
        γ a n * (S' * (q : k) ^ (2 * (c + n)))) • b (c + n) ⊗ₜ[k] b (a - n + 1) =
      ∑ n ∈ Finset.range (a + 1), (S' ^ (a + c + 1) *
        (q : k) ^ (2 * (a - n) * (c + n + 1)) * γ a (n + 1)) • b (c + n + 1) ⊗ₜ[k] b (a - n) +
      (S' ^ (a + c + 1) * (q : k) ^ (2 * (a + 1) * c)) • b c ⊗ₜ[k] b (a + 1) := by
    rw [Finset.sum_range_succ' (fun n => (S' ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) *
        γ a n * (S' * (q : k) ^ (2 * (c + n)))) • b (c + n) ⊗ₜ[k] b (a - n + 1)),
      Finset.sum_range_succ (fun n => (S' ^ (a + c + 1) *
        (q : k) ^ (2 * (a - n) * (c + n + 1)) * γ a (n + 1)) • b (c + n + 1) ⊗ₜ[k] b (a - n)),
      coeff_succ_self hγ hq, mul_zero, zero_smul, hγ₀]
    simp only [add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_range.1 hn
      obtain ⟨r, rfl⟩ : ∃ r, a = r + (n + 1) := ⟨a - (n + 1), by omega⟩
      rw [Nat.add_sub_cancel, show r + (n + 1) - n = r + 1 by omega, ← add_assoc c n 1]
      congr 1
      ring
    · simp only [Nat.sub_zero]
      congr 1
      ring
  simp only [smul_add, smul_smul, Finset.sum_add_distrib]
  rw [hR]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨r, rfl⟩ : ∃ r, a = r + n := ⟨a - n, by have := Finset.mem_range.1 hn; omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_sub_add_right, ← add_assoc, Nat.add_right_comm c 1 n,
      ← add_smul]
    congr 1
    have hk := coeff_ladder hγ₀ hγ hq (r + n) n (by omega)
    rw [Nat.add_sub_cancel] at hk
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, ← hS', neg_mul, zpow_neg] at hk
    rw [show (2 * ((r + n : ℕ) : ℤ)) = ((2 * (r + n) : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at hk
    have hq0 : (q : k) ≠ 0 := q.ne_zero
    have hss : S' * (s : k) = 1 := s.inv_mul
    have hqq : (q : k) ^ (2 * r) * ((q : k) ^ (2 * r))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hq0)
    linear_combination (S' ^ (r + n + c + 1) * (q : k) ^ (2 * r * (c + n + 1))) * hk +
      (S' ^ (r + n + c) * (q : k) ^ (2 * r * (c + n)) * γ (r + n) n * (q : k) ^ (2 * r) *
        ((q : k) ^ (2 * r))⁻¹) * hss +
      (S' ^ (r + n + c) * (q : k) ^ (2 * r * (c + n)) * γ (r + n) n) * hqq
  · simp only [Nat.sub_zero, Nat.add_zero, hγ₀]
    congr 1
    ring

end

end YangBaxter
