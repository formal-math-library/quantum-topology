import Canon.Lemmas.YangBaxter.Ladder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Yang–Baxter equation for the Verma module of generic highest weight

Let `b 0, b 1, …` be a basis of a vector space `V` over a field, `q` and `s` units of the field with
`q` not a root of unity, and `γ a n` scalars with `γ a 0 = 1` and
`γ a (n + 1) (qⁿ⁺¹ - q⁻ⁿ⁻¹) = γ a n qⁿ X (a - n)`, where
`X m = (qᵐ - q⁻ᵐ) (s q¹⁻ᵐ - s⁻¹ qᵐ⁻¹)` is `(q - q⁻¹)²` times the coefficient by which `E` maps
`v_m` to `v_{m-1}` in the Verma module of highest weight `s` of `U_q(sl₂)`. The operator

`B (b a ⊗ b c) = ∑_{n ≤ a} s^{-(a+c)} q^{2(a-n)(c+n)} γ a n • b (c + n) ⊗ b (a - n)`

is the braiding of this Verma module, normalised to fix `b 0 ⊗ b 0`, for the coproduct
`Δ E = E ⊗ K + 1 ⊗ E`. It satisfies the Yang–Baxter equation
(`YangBaxter.yangBaxter_genericVerma`).

Multiplication of every basis vector of a tensor power by `q` to twice the second elementary
symmetric function of its indices conjugates `B` into an operator of the form treated by
`YangBaxter.yangBaxter_of_ladder_basis`, in which the diagonal part depends only on the indices
of the source.
-/

open scoped TensorProduct

namespace YangBaxter

open TensorProduct

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] (q s : kˣ)

/-- The scalar `(qᵐ - q⁻ᵐ) (s q¹⁻ᵐ - s⁻¹ qᵐ⁻¹)`, a multiple of the coefficient of `E` on the
`m`-th basis vector of the Verma module of highest weight `s`. -/
def raiseScalar (m : ℕ) : k :=
  (((q ^ (m : ℤ) : kˣ) : k) - ((q ^ (-(m : ℤ)) : kˣ) : k)) *
    ((s : k) * ((q ^ (1 - (m : ℤ)) : kˣ) : k) - ((s⁻¹ : kˣ) : k) * ((q ^ ((m : ℤ) - 1) : kˣ) : k))

variable {q s}

/-- For `q` not a root of unity, `qᵐ - q⁻ᵐ` is non-zero for positive `m`. -/
theorem zpow_sub_zpow_neg_ne_zero (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (m : ℕ) :
    ((q ^ ((m : ℤ) + 1) : kˣ) : k) - ((q ^ (-((m : ℤ) + 1)) : kˣ) : k) ≠ 0 := by
  intro h
  have h1 : q ^ ((m : ℤ) + 1) = q ^ (-((m : ℤ) + 1)) := Units.ext (sub_eq_zero.1 h)
  apply hq (2 * (m + 1)) (by omega)
  have h2 : q ^ (((m : ℤ) + 1) + ((m : ℤ) + 1)) = 1 := by
    rw [zpow_add]
    nth_rewrite 2 [h1]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  rw [← zpow_natCast, ← h2]
  congr 1
  push_cast
  ring

variable {γ : ℕ → ℕ → k}
  (hγ₀ : ∀ a, γ a 0 = 1)
  (hγ : ∀ a n, γ a (n + 1) *
      (((q ^ ((n : ℤ) + 1) : kˣ) : k) - ((q ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
    γ a n * (q : k) ^ n * raiseScalar q s (a - n))
include hγ

/-- The coefficient of the term of index `a + 1` of the braiding of `b a` vanishes. -/
theorem coeff_succ_self (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (a : ℕ) : γ a (a + 1) = 0 := by
  have h := hγ a a
  rw [Nat.sub_self] at h
  simp only [raiseScalar, Nat.cast_zero, neg_zero, sub_self, zero_mul, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_right (zpow_sub_zpow_neg_ne_zero hq a)

include hγ₀

/-- Raising the index of the source multiplies the next coefficient by the first raising scalar. -/
theorem coeff_shift (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (a n : ℕ) :
    γ (a + 1) (n + 1) * (((q ^ ((n : ℤ) + 1) : kˣ) : k) - ((q ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
      γ a n * (q : k) ^ n * raiseScalar q s (a + 1) := by
  induction n with
  | zero =>
    have := hγ (a + 1) 0
    rw [Nat.sub_zero] at this
    simpa [hγ₀] using this
  | succ n ih =>
    have h1 := hγ (a + 1) (n + 1)
    rw [Nat.add_sub_add_right] at h1
    have h2 := hγ a n
    rw [h1]
    apply mul_right_cancel₀ (zpow_sub_zpow_neg_ne_zero hq n)
    linear_combination ((q : k) ^ (n + 1) * raiseScalar q s (a - n)) * ih -
      ((q : k) ^ (n + 1) * raiseScalar q s (a + 1)) * h2

/-- The recursion between the coefficients that makes the braiding commute with the ladder. -/
theorem coeff_ladder (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (a n : ℕ) (hn : n ≤ a) :
    γ (a + 1) (n + 1) + ((s⁻¹ * q ^ (2 * (a : ℤ)) : kˣ) : k) * γ a n =
      ((s * q ^ (-2 * ((a - n : ℕ) : ℤ)) : kˣ) : k) * γ a n + γ a (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = n + m := ⟨a - n, by omega⟩
  rw [Nat.add_sub_cancel_left]
  apply mul_right_cancel₀ (zpow_sub_zpow_neg_ne_zero hq n)
  have h1 := coeff_shift hγ₀ hγ hq (n + m) n
  have h2 := hγ (n + m) n
  rw [Nat.add_sub_cancel_left] at h2
  rw [add_mul, add_mul, h1, h2]
  simp only [raiseScalar, ← zpow_natCast, Nat.cast_add, Nat.cast_one, Units.val_mul]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  simp only [zpow_natCast, zpow_neg, zpow_add₀ hq0, zpow_sub₀ hq0, zpow_one, neg_mul, two_mul,
    neg_add]
  field_simp
  ring

/-- **The Yang–Baxter equation for a generic Verma module.** The normalised braiding of the Verma
module of highest weight `s`, for `q` not a root of unity, satisfies the Yang–Baxter equation. -/
theorem yangBaxter_genericVerma (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (b : Module.Basis ℕ k V)
    (B : Module.End k (V ⊗[k] V))
    (hB : ∀ a c, B (b a ⊗ₜ[k] b c) = ∑ n ∈ Finset.range (a + 1),
      (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n) •
        (b (c + n) ⊗ₜ[k] b (a - n))) :
    (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V *
        (TensorProduct.assoc k V V V).conj (B.rTensor V) =
      B.lTensor V * (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V := by
  let D : ℕ → ℕ → k := fun a c => ((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * a * c)
  let B' : Module.End k (V ⊗[k] V) := (b.tensorProduct b).constr k fun p =>
    D p.1 p.2 • ∑ n ∈ Finset.range (p.1 + 1), γ p.1 n • (b (p.2 + n) ⊗ₜ[k] b (p.1 - n))
  have hB' : ∀ a c, B' (b a ⊗ₜ[k] b c) =
      D a c • ∑ n ∈ Finset.range (a + 1), γ a n • (b (c + n) ⊗ₜ[k] b (a - n)) := fun a c => by
    rw [← Module.Basis.tensorProduct_apply]
    exact (b.tensorProduct b).constr_basis k _ (a, c)
  have hyb := yangBaxter_of_ladder_basis b B' D γ
    (fun c => ((s * q ^ (-2 * (c : ℤ)) : kˣ) : k))
    (fun a => ((s⁻¹ * q ^ (2 * (a : ℤ)) : kˣ) : k)) hB' (fun a => Units.ne_zero _) hγ₀
    (coeff_succ_self hγ hq) (coeff_ladder hγ₀ hγ hq)
    (fun a c => by
      have hq0 : (q : k) ≠ 0 := q.ne_zero
      have hs0 : (s : k) ≠ 0 := s.ne_zero
      simp only [D, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
        neg_mul, zpow_neg]
      rw [show (2 * (c : ℤ)) = ((2 * c : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        show a + 1 + c = a + c + 1 by omega, pow_succ,
        show 2 * (a + 1) * c = 2 * a * c + 2 * c by ring, pow_add]
      simp only [inv_pow]
      field_simp
      ring)
    (fun a c => by
      simp only [D, Units.val_mul, Units.val_zpow_eq_zpow_val]
      rw [show (2 * (a : ℤ)) = ((2 * a : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        show a + (c + 1) = a + c + 1 by omega, pow_succ,
        show 2 * a * (c + 1) = 2 * a * c + 2 * a by ring, pow_add]
      ring)
    (fun a c n hn => by
      rw [← Units.val_mul, ← Units.val_mul, mul_mul_mul_comm,
        mul_mul_mul_comm s (q ^ (-2 * (a : ℤ))), ← zpow_add, ← zpow_add]
      congr 3
      push_cast [Nat.cast_sub hn]
      ring)
    (fun a c n hn => by
      simp only [D]
      rw [mul_mul_mul_comm, ← pow_add, mul_mul_mul_comm (((s⁻¹ : kˣ) : k) ^ (0 + a)),
        ← pow_add, show 0 + (c + n) + (0 + (a - n)) = 0 + a + (0 + c) by omega]
      simp [pow_add, mul_comm])
  -- the symmetric conjugation
  let G : Module.End k (V ⊗[k] (V ⊗[k] V)) := (b.tensorProduct (b.tensorProduct b)).constr k
    fun p => (q : k) ^ (2 * (p.1 * p.2.1 + p.1 * p.2.2 + p.2.1 * p.2.2)) •
      (b p.1 ⊗ₜ[k] (b p.2.1 ⊗ₜ[k] b p.2.2))
  have hG : ∀ x y z, G (b x ⊗ₜ[k] (b y ⊗ₜ[k] b z)) =
      (q : k) ^ (2 * (x * y + x * z + y * z)) • (b x ⊗ₜ[k] (b y ⊗ₜ[k] b z)) := fun x y z => by
    simpa only [G, Module.Basis.tensorProduct_apply] using
      (b.tensorProduct (b.tensorProduct b)).constr_basis k
        (fun p => (q : k) ^ (2 * (p.1 * p.2.1 + p.1 * p.2.2 + p.2.1 * p.2.2)) •
          (b p.1 ⊗ₜ[k] (b p.2.1 ⊗ₜ[k] b p.2.2))) (x, y, z)
  have h₁ : (TensorProduct.assoc k V V V).conj (B.rTensor V) * G =
      G * (TensorProduct.assoc k V V V).conj (B'.rTensor V) := by
    refine (b.tensorProduct (b.tensorProduct b)).ext fun ⟨x, y, z⟩ => ?_
    simp only [Module.Basis.tensorProduct_apply, Module.End.mul_apply, hG, map_smul,
      LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_symm_tmul,
      LinearMap.rTensor_tmul, hB, hB', D, sum_tmul, ← smul_tmul', map_sum, assoc_tmul,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, x = n + m :=
      ⟨x - n, by have := Finset.mem_range.1 hn; omega⟩
    rw [Nat.add_sub_cancel_left]
    ring
  have h₂ : B.lTensor V * G = G * B'.lTensor V := by
    refine (b.tensorProduct (b.tensorProduct b)).ext fun ⟨x, y, z⟩ => ?_
    simp only [Module.Basis.tensorProduct_apply, Module.End.mul_apply, hG, map_smul,
      LinearMap.lTensor_tmul, hB, hB', D, tmul_sum, tmul_smul, map_sum, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, y = n + m :=
      ⟨y - n, by have := Finset.mem_range.1 hn; omega⟩
    rw [Nat.add_sub_cancel_left]
    ring
  have hGsurj : Function.Surjective G := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (b.tensorProduct (b.tensorProduct b)).span_eq,
      Submodule.span_le]
    rintro _ ⟨⟨x, y, z⟩, rfl⟩
    rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
    exact ⟨((q : k) ^ (2 * (x * y + x * z + y * z)))⁻¹ • (b x ⊗ₜ[k] (b y ⊗ₜ[k] b z)), by
      rw [map_smul, hG, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ q.ne_zero), one_smul]⟩
  refine LinearMap.ext fun u => ?_
  obtain ⟨v, rfl⟩ := hGsurj u
  have e₁ := fun w => LinearMap.congr_fun h₁ w
  have e₂ := fun w => LinearMap.congr_fun h₂ w
  simp only [Module.End.mul_apply] at e₁ e₂ ⊢
  rw [e₁, e₂, e₁, e₂, e₁, e₂]
  exact congrArg G (LinearMap.congr_fun hyb v)

end YangBaxter
