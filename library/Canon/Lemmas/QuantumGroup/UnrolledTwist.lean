/-
The ribbon operator of the unrolled quantum group of `sl(2)` commutes with the action of the
algebra, is natural and is invertible.
-/
import Canon.Lemmas.QuantumGroup.UnrolledHexagon
import Canon.Lemmas.QuantumGroup.UnrolledClosure
import Canon.Lemmas.CGP.Scalars
import Canon.QuantumGroup.UnrolledHighestWeight
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The ribbon operator of `U_q^H sl(2)` on weight modules

The operator

`θ = K ^ (r - 1) ∑_{n < r} ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) S(F ^ n) q ^ (-H² / 2) E ^ n`

on a weight module of the unrolled quantum group at `q = exp (π i / r)` is treated here as a
member of the family of operators `K ^ m ∑_{n < r} c_n S(F ^ n) φ(H) E ^ n`, whose values on
weight vectors are sums of the vectors `F ^ n E ^ n v`.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.twistSum_apply`: the value of
  `K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` on a weight vector.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isRepHom_ribbonSum`: `θ` commutes with the action of the
  algebra.
* `QuantumGroup.UnrolledSl2.WeightModuleB.comp_ribbonSum`: `θ` commutes with morphisms of weight
  modules.
* `QuantumGroup.UnrolledSl2.WeightModuleB.ribbonSum_apply_of_E_apply_eq_zero`: `θ` multiplies a
  highest weight vector of weight `μ` by `q ^ ((r - 1) μ - μ² / 2)`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.ribbonSum_bijective`: `θ` is bijective.
* `QuantumGroup.UnrolledSl2.WeightModuleB.ribbonSum_highestWeightRep_single`: on a highest weight
  module of highest weight `lam`, `θ` is the scalar `q ^ ((r - 1) lam - lam² / 2)`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.qPow_eq_one_iff`: `q ^ x = 1` exactly when `x` is an
  integer multiple of `2 r`.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} (V : WeightModuleB r)

/-- The operator `K ^ m ∑_{n < r} c_n S(F ^ n) φ(H) E ^ n` on a weight module, for a natural
number `m`, coefficients `c_n` and a function `φ` of the weights. -/
noncomputable def twistSum (m : ℕ) (c : ℕ → ℂ) (φ : ℂ → ℂ) : Module.End ℂ V.obj.V :=
  V.obj.ρ K ^ m * ∑ n ∈ Finset.range r,
    c n • (V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n)) * Module.End.spectralFun (V.obj.ρ H) φ *
      V.obj.ρ E ^ n)

variable {V}

/-- `S(F ^ n) = (-K F) ^ n` sends a vector `w` of weight `ν` to
`(-1) ^ n q ^ (n ν - n (n + 1)) F ^ n w`. -/
theorem antipode_F_pow_apply (n : ℕ) {ν : ℂ} {w : V.obj.V} (hw : V.obj.ρ H w = ν • w) :
    V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n)) w =
      ((-1) ^ n * CGP.qPow r (n * ν - n * (n + 1))) • (V.obj.ρ F ^ n) w := by
  rw [antipode_F_pow, map_pow, map_neg, map_mul]
  induction n generalizing ν w with
  | zero => simp [CGP.QPow.zero]
  | succ n ih =>
    have h1 : (-(V.obj.ρ K * V.obj.ρ F)) w = (-CGP.qPow r (ν - 2)) • V.obj.ρ F w := by
      rw [LinearMap.neg_apply, Module.End.mul_apply, V.K_apply (H_apply_F hw), neg_smul]
    rw [pow_succ, Module.End.mul_apply, h1, map_smul, ih (H_apply_F hw), smul_smul,
      pow_succ (V.obj.ρ F) n, Module.End.mul_apply]
    congr 1
    have h2 : CGP.qPow r ((↑(n + 1) : ℂ) * ν - ↑(n + 1) * (↑(n + 1) + 1)) =
        CGP.qPow r (ν - 2) * CGP.qPow r (↑n * (ν - 2) - ↑n * (↑n + 1)) := by
      rw [← CGP.QPow.add]
      congr 1
      push_cast
      ring
    rw [h2, pow_succ]
    ring

/-- The value of the operator `K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` on a vector of weight `μ`. -/
theorem twistSum_apply (m : ℕ) (c : ℕ → ℂ) (φ : ℂ → ℂ) {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) :
    twistSum V m c φ v = ∑ n ∈ Finset.range r,
      (c n * φ (μ + 2 * n) * ((-1) ^ n * CGP.qPow r (m * μ + (n * (μ + 2 * n) - n * (n + 1))))) •
        (V.obj.ρ F ^ n) ((V.obj.ρ E ^ n) v) := by
  unfold twistSum
  rw [Module.End.mul_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE := H_apply_E_pow hv n
  have hFE : V.obj.ρ H ((V.obj.ρ F ^ n) ((V.obj.ρ E ^ n) v)) =
      μ • (V.obj.ρ F ^ n) ((V.obj.ρ E ^ n) v) := by
    have h := H_apply_F_pow hE n
    rwa [add_sub_cancel_right] at h
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.spectralFun_apply_of_apply_eq_smul _ _ hE,
    map_smul (V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n))), antipode_F_pow_apply n hE,
    map_smul (V.obj.ρ K ^ m), map_smul (V.obj.ρ K ^ m), map_smul (V.obj.ρ K ^ m),
    K_pow_apply hFE, smul_smul, smul_smul, smul_smul, CGP.QPow.add, mul_comm μ (m : ℂ)]
  congr 1
  ring

/-- The scalar `{1}⁻¹ (s₁ a - s₂ b)` for the geometric sums `s₁ = ∑ q ^ (-2 i)` and
`s₂ = ∑ q ^ (2 i)`. -/
theorem geom_sub_geom (n : ℕ) (a b : ℂ) :
    (CGP.qBrace r 1)⁻¹ * ((∑ i ∈ Finset.range (n + 1), CGP.qPow r (-2) ^ i) * a -
        (∑ i ∈ Finset.range (n + 1), CGP.qPow r 2 ^ i) * b) =
      CGP.qBrace r (n + 1) * (CGP.qPow r (-n) * a - CGP.qPow r n * b) / CGP.qBrace r 1 ^ 2 := by
  rcases eq_or_ne (CGP.qBrace r 1) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul, zero_pow two_ne_zero, div_zero]
  · rw [eq_div_of_mul_eq h0 (CGP.QPow.geom_sum_neg_two r n),
      eq_div_of_mul_eq h0 (CGP.QPow.geom_sum_two r n)]
    field_simp

/-- `E F ^ (n + 1) w = F ^ (n + 1) E w + ({n + 1} {ν - n} / {1}²) F ^ n w` for a vector `w` of
weight `ν`. -/
theorem E_F_pow_succ_apply (n : ℕ) {ν : ℂ} {w : V.obj.V} (hw : V.obj.ρ H w = ν • w) :
    V.obj.ρ E ((V.obj.ρ F ^ (n + 1)) w) = (V.obj.ρ F ^ (n + 1)) (V.obj.ρ E w) +
      (CGP.qBrace r (n + 1) * CGP.qBrace r (ν - n) / CGP.qBrace r 1 ^ 2) •
        (V.obj.ρ F ^ n) w := by
  have h := mul_pow_succ_of_commutator (rho_E_mul_F V) (rho_K_mul_F V) (rho_Kinv_mul_F V) n
  have h' := congrArg (fun T : Module.End ℂ V.obj.V => T w) h
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, V.K_apply hw, V.Kinv_apply hw, map_sub, map_smul] at h'
  have hb : CGP.qPow r (-n) * CGP.qPow r ν - CGP.qPow r n * CGP.qPow r (-ν) =
      CGP.qBrace r (ν - n) := by
    unfold CGP.qBrace
    rw [← CGP.QPow.add, ← CGP.QPow.add]
    congr 2 <;> ring
  rw [h', smul_smul, smul_smul, ← sub_smul, smul_smul, geom_sub_geom, hb]

/-- `F E ^ (n + 1) w = E ^ (n + 1) F w - ({n + 1} {ν + n} / {1}²) E ^ n w` for a vector `w` of
weight `ν`. -/
theorem F_E_pow_succ_apply (n : ℕ) {ν : ℂ} {w : V.obj.V} (hw : V.obj.ρ H w = ν • w) :
    V.obj.ρ F ((V.obj.ρ E ^ (n + 1)) w) = (V.obj.ρ E ^ (n + 1)) (V.obj.ρ F w) -
      (CGP.qBrace r (n + 1) * CGP.qBrace r (ν + n) / CGP.qBrace r 1 ^ 2) •
        (V.obj.ρ E ^ n) w := by
  have hFE : V.obj.ρ F * V.obj.ρ E = V.obj.ρ E * V.obj.ρ F +
      (CGP.qBrace r 1)⁻¹ • (V.obj.ρ Kinv - V.obj.ρ K) := by
    rw [rho_E_mul_F V, smul_sub, smul_sub]
    abel
  have h := mul_pow_succ_of_commutator hFE (rho_Kinv_mul_E V) (rho_K_mul_E V) n
  have h' := congrArg (fun T : Module.End ℂ V.obj.V => T w) h
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, V.K_apply hw, V.Kinv_apply hw, map_sub, map_smul] at h'
  have hb : CGP.qPow r (-n) * CGP.qPow r (-ν) - CGP.qPow r n * CGP.qPow r ν =
      -CGP.qBrace r (ν + n) := by
    unfold CGP.qBrace
    rw [← CGP.QPow.add, ← CGP.QPow.add, neg_sub]
    congr 2 <;> ring
  rw [h', smul_smul, smul_smul, ← sub_smul, smul_smul, geom_sub_geom, hb, mul_neg, neg_div,
    neg_smul, sub_eq_add_neg]

/-! ### The coefficients of the ribbon operator -/

/-- The coefficient of `F ^ n E ^ n` in the ribbon operator on vectors of weight `μ`. -/
noncomputable def ribbonCoeff (r n : ℕ) (μ : ℂ) : ℂ :=
  rCoeff r n * CGP.qPow r (-(μ + 2 * n) ^ 2 / 2) *
    ((-1) ^ n * CGP.qPow r ((r - 1 : ℕ) * μ + (n * (μ + 2 * n) - n * (n + 1))))

/-- `q ^ (2 r) = 1`. -/
theorem qPow_two_mul_self {r : ℕ} (hr : r ≠ 0) : CGP.qPow r (2 * r) = 1 := by
  rw [two_mul, CGP.QPow.add, CGP.qPow_cast_self hr]
  norm_num

/-- The coefficients `a_n = {1} ^ (2 n) / {n}! q ^ (n (n - 1) / 2)` satisfy
`a_(m + 1) {m + 1} = a_m {1}² q ^ m`. -/
theorem rCoeff_succ_mul {r m : ℕ} (hm : m + 1 < r) :
    rCoeff r (m + 1) * CGP.qBrace r (m + 1) =
      rCoeff r m * CGP.qBrace r 1 ^ 2 * CGP.qPow r m := by
  have hbm : CGP.qBrace r ((m : ℂ) + 1) ≠ 0 := by
    have := CGP.QBrace.natCast_ne_zero (r := r) (j := m + 1) (by omega) hm
    simpa using this
  have hq : CGP.qPow r (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) - 1) / 2) =
      CGP.qPow r ((m : ℂ) * ((m : ℂ) - 1) / 2) * CGP.qPow r m := by
    rw [← CGP.QPow.add]
    congr 1
    push_cast
    ring
  unfold rCoeff
  rw [CGP.QBraceFactorial.succ, hq]
  field_simp
  ring

/-- The recursion of the coefficients of the ribbon operator that makes it commute with `E`
and with `F`. -/
theorem ribbonCoeff_add_two {r m : ℕ} (hm : m + 1 < r) (μ : ℂ) :
    ribbonCoeff r m (μ + 2) = ribbonCoeff r m μ + ribbonCoeff r (m + 1) μ *
      (CGP.qBrace r (m + 1) * CGP.qBrace r (μ + m + 2) / CGP.qBrace r 1 ^ 2) := by
  have hr : r ≠ 0 := by omega
  have hb1 : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero (by omega)
  have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have e1 : ribbonCoeff r m (μ + 2) = ribbonCoeff r m μ * CGP.qPow r (-2 * μ - 2 * m - 4) := by
    unfold ribbonCoeff
    have h : CGP.qPow r (-(μ + 2 + 2 * m) ^ 2 / 2) *
        CGP.qPow r ((r - 1 : ℕ) * (μ + 2) + (m * (μ + 2 + 2 * m) - m * (m + 1))) =
        CGP.qPow r (-(μ + 2 * m) ^ 2 / 2) *
          CGP.qPow r ((r - 1 : ℕ) * μ + (m * (μ + 2 * m) - m * (m + 1))) *
            CGP.qPow r (-2 * μ - 2 * m - 4) := by
      rw [← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, ← mul_one (CGP.qPow r (_ + _ + _)),
        ← qPow_two_mul_self hr, ← CGP.QPow.add]
      congr 1
      rw [hr1]
      ring
    linear_combination (rCoeff r m * (-1) ^ m) * h
  have e2 : ribbonCoeff r (m + 1) μ * CGP.qBrace r (m + 1) =
      -(ribbonCoeff r m μ * CGP.qBrace r 1 ^ 2 * CGP.qPow r (-μ - m - 2)) := by
    unfold ribbonCoeff
    have h : CGP.qPow r (-(μ + 2 * (m + 1 : ℕ)) ^ 2 / 2) *
        CGP.qPow r ((r - 1 : ℕ) * μ +
          ((m + 1 : ℕ) * (μ + 2 * (m + 1 : ℕ)) - (m + 1 : ℕ) * ((m + 1 : ℕ) + 1))) *
            CGP.qPow r m =
        CGP.qPow r (-(μ + 2 * m) ^ 2 / 2) *
          CGP.qPow r ((r - 1 : ℕ) * μ + (m * (μ + 2 * m) - m * (m + 1))) *
            CGP.qPow r (-μ - m - 2) := by
      rw [← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add]
      congr 1
      push_cast
      ring
    have h3 := rCoeff_succ_mul hm
    linear_combination ((-1) ^ (m + 1) * CGP.qPow r (-(μ + 2 * (m + 1 : ℕ)) ^ 2 / 2) *
      CGP.qPow r ((r - 1 : ℕ) * μ +
          ((m + 1 : ℕ) * (μ + 2 * (m + 1 : ℕ)) - (m + 1 : ℕ) * ((m + 1 : ℕ) + 1)))) * h3 +
      (rCoeff r m * CGP.qBrace r 1 ^ 2 * (-1) ^ (m + 1)) * h
  have e3 : CGP.qPow r (-μ - m - 2) * CGP.qBrace r (μ + m + 2) =
      1 - CGP.qPow r (-2 * μ - 2 * m - 4) := by
    unfold CGP.qBrace
    rw [mul_sub, ← CGP.QPow.add, ← CGP.QPow.add]
    have h0 : -μ - m - 2 + (μ + m + 2) = 0 := by ring
    have h1 : -μ - m - 2 + -(μ + m + 2) = -2 * μ - 2 * m - 4 := by ring
    rw [h0, h1, CGP.QPow.zero]
  rw [e1]
  have e4 : ribbonCoeff r (m + 1) μ *
      (CGP.qBrace r (m + 1) * CGP.qBrace r (μ + m + 2) / CGP.qBrace r 1 ^ 2) =
      -(ribbonCoeff r m μ * (1 - CGP.qPow r (-2 * μ - 2 * m - 4))) := by
    rw [← e3, ← mul_div_assoc, ← mul_assoc, e2]
    field_simp
  rw [e4]
  ring

/-! ### The ribbon operator commutes with the generators -/

/-- The operator `K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` preserves weight spaces. -/
theorem H_apply_twistSum (m : ℕ) (c : ℕ → ℂ) (φ : ℂ → ℂ) {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) :
    V.obj.ρ H (twistSum V m c φ v) = μ • twistSum V m c φ v := by
  rw [twistSum_apply m c φ hv, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := H_apply_F_pow (H_apply_E_pow hv n) n
  rw [add_sub_cancel_right] at h
  rw [map_smul, h, smul_comm]

variable (V) in
/-- The operator `K ^ (r - 1) ∑ a_n S(F ^ n) q ^ (-H² / 2) E ^ n` of a weight module, with
`a_n = {1} ^ (2 n) / {n}! q ^ (n (n - 1) / 2)`. -/
noncomputable def ribbonSum : Module.End ℂ V.obj.V :=
  twistSum V (r - 1) (rCoeff r) fun μ => CGP.qPow r (-μ ^ 2 / 2)

/-- The value of the ribbon operator on a vector of weight `μ`. -/
theorem ribbonSum_apply {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) :
    ribbonSum V v = ∑ n ∈ Finset.range r,
      ribbonCoeff r n μ • (V.obj.ρ F ^ n) ((V.obj.ρ E ^ n) v) :=
  twistSum_apply _ _ _ hv

/-- The ribbon operator commutes with `E` on weight vectors. -/
theorem ribbonSum_apply_E {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) :
    ribbonSum V (V.obj.ρ E v) = V.obj.ρ E (ribbonSum V v) := by
  rw [ribbonSum_apply (H_apply_E hv), ribbonSum_apply hv, map_sum]
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    simp
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have htop : (V.obj.ρ E ^ (s + 1)) v = 0 := by
    rw [V.E_pow, LinearMap.zero_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : (V.obj.ρ E ^ s) (V.obj.ρ E v) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ, htop]
  rw [hlast, map_zero, smul_zero, add_zero]
  have hstep : ∀ n ∈ Finset.range s,
      V.obj.ρ E (ribbonCoeff (s + 1) (n + 1) μ •
        (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ (n + 1)) v)) =
      ribbonCoeff (s + 1) (n + 1) μ • (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ (n + 1 + 1)) v) +
        (ribbonCoeff (s + 1) (n + 1) μ *
          (CGP.qBrace (s + 1) (n + 1) * CGP.qBrace (s + 1) (μ + n + 2) /
            CGP.qBrace (s + 1) 1 ^ 2)) • (V.obj.ρ F ^ n) ((V.obj.ρ E ^ (n + 1)) v) := by
    intro n _
    have hw := H_apply_E_pow hv (n + 1)
    have hν : μ + 2 * ((n + 1 : ℕ) : ℂ) - n = μ + n + 2 := by
      push_cast
      ring
    rw [map_smul, E_F_pow_succ_apply n hw, smul_add, smul_smul, ← Module.End.mul_apply (V.obj.ρ E),
      ← pow_succ', hν]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hshift : ∑ n ∈ Finset.range s, ribbonCoeff (s + 1) (n + 1) μ •
        (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ (n + 1 + 1)) v) +
      V.obj.ρ E (ribbonCoeff (s + 1) 0 μ • (V.obj.ρ F ^ 0) ((V.obj.ρ E ^ 0) v)) =
      ∑ n ∈ Finset.range s, ribbonCoeff (s + 1) n μ •
        (V.obj.ρ F ^ n) ((V.obj.ρ E ^ (n + 1)) v) := by
    have h1 := Finset.sum_range_succ' (fun n => ribbonCoeff (s + 1) n μ •
      (V.obj.ρ F ^ n) ((V.obj.ρ E ^ (n + 1)) v)) s
    have h2 := Finset.sum_range_succ (fun n => ribbonCoeff (s + 1) n μ •
      (V.obj.ρ F ^ n) ((V.obj.ρ E ^ (n + 1)) v)) s
    rw [htop, map_zero, smul_zero, add_zero] at h2
    rw [← h2, h1]
    simp
  rw [add_right_comm, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [← add_smul, ← ribbonCoeff_add_two (by omega) μ, ← Module.End.mul_apply (V.obj.ρ E ^ n),
    ← pow_succ]

/-- The ribbon operator commutes with `F` on weight vectors. -/
theorem ribbonSum_apply_F {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) :
    ribbonSum V (V.obj.ρ F v) = V.obj.ρ F (ribbonSum V v) := by
  rw [ribbonSum_apply (H_apply_F hv), ribbonSum_apply hv, map_sum]
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    simp
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have htop : ∀ w : V.obj.V, (V.obj.ρ F ^ (s + 1)) w = 0 := fun w => by
    rw [V.F_pow, LinearMap.zero_apply]
  have hstep : ∀ n ∈ Finset.range s,
      ribbonCoeff (s + 1) (n + 1) (μ - 2) •
        (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ (n + 1)) (V.obj.ρ F v)) =
      ribbonCoeff (s + 1) (n + 1) (μ - 2) •
          (V.obj.ρ F ^ (n + 1 + 1)) ((V.obj.ρ E ^ (n + 1)) v) +
        (ribbonCoeff (s + 1) (n + 1) (μ - 2) *
          (CGP.qBrace (s + 1) (n + 1) * CGP.qBrace (s + 1) (μ - 2 + n + 2) /
            CGP.qBrace (s + 1) 1 ^ 2)) • (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ n) v) := by
    intro n _
    have h := eq_add_of_sub_eq (F_E_pow_succ_apply n hv).symm
    have hν : μ - 2 + n + 2 = μ + n := by ring
    rw [h, map_add, map_smul, smul_add, smul_smul, ← Module.End.mul_apply (V.obj.ρ F ^ (n + 1)),
      ← pow_succ, hν]
  rw [Finset.sum_range_succ', Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hshift : ∑ n ∈ Finset.range s, ribbonCoeff (s + 1) (n + 1) (μ - 2) •
        (V.obj.ρ F ^ (n + 1 + 1)) ((V.obj.ρ E ^ (n + 1)) v) +
      ribbonCoeff (s + 1) 0 (μ - 2) • (V.obj.ρ F ^ 0) ((V.obj.ρ E ^ 0) (V.obj.ρ F v)) =
      ∑ n ∈ Finset.range s, ribbonCoeff (s + 1) n (μ - 2) •
        (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ n) v) := by
    have h1 := Finset.sum_range_succ' (fun n => ribbonCoeff (s + 1) n (μ - 2) •
      (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ n) v)) s
    have h2 := Finset.sum_range_succ (fun n => ribbonCoeff (s + 1) n (μ - 2) •
      (V.obj.ρ F ^ (n + 1)) ((V.obj.ρ E ^ n) v)) s
    rw [htop, smul_zero, add_zero] at h2
    rw [← h2, h1]
    simp
  rw [add_right_comm, hshift, ← Finset.sum_add_distrib, Finset.sum_range_succ]
  have hlast : V.obj.ρ F (ribbonCoeff (s + 1) s μ • (V.obj.ρ F ^ s) ((V.obj.ρ E ^ s) v)) = 0 := by
    rw [map_smul, ← Module.End.mul_apply (V.obj.ρ F), ← pow_succ', htop, smul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have h2 := ribbonCoeff_add_two (r := s + 1) (m := n) (by omega) (μ - 2)
  rw [sub_add_cancel] at h2
  rw [← add_smul, ← h2, map_smul, ← Module.End.mul_apply (V.obj.ρ F), ← pow_succ']


variable (V) in
/-- The ribbon operator commutes with the action of the unrolled quantum group. -/
theorem isRepHom_ribbonSum : Hopf.IsRepHom V.obj.ρ V.obj.ρ (ribbonSum V) := by
  refine isRepHom_of_generators ?_ ?_ ?_ ?_ ?_
  · exact Module.End.ext_of_iSup_eigenspace V.iSup_eigenspace fun μ v hv => ribbonSum_apply_E hv
  · exact Module.End.ext_of_iSup_eigenspace V.iSup_eigenspace fun μ v hv => ribbonSum_apply_F hv
  · refine Module.End.ext_of_iSup_eigenspace V.iSup_eigenspace fun μ v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, V.K_apply hv, map_smul]
    exact (V.K_apply (H_apply_twistSum _ _ _ hv)).symm
  · refine Module.End.ext_of_iSup_eigenspace V.iSup_eigenspace fun μ v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, V.Kinv_apply hv, map_smul]
    exact (V.Kinv_apply (H_apply_twistSum _ _ _ hv)).symm
  · refine Module.End.ext_of_iSup_eigenspace V.iSup_eigenspace fun μ v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_smul]
    exact (H_apply_twistSum _ _ _ hv).symm

/-- The operators `K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` are natural: they commute with morphisms of
weight modules. -/
theorem comp_twistSum {W : WeightModuleB r} {g : V.obj.V →ₗ[ℂ] W.obj.V}
    (hg : Hopf.IsRepHom V.obj.ρ W.obj.ρ g) (m : ℕ) (c : ℕ → ℂ) (φ : ℂ → ℂ) :
    g ∘ₗ twistSum V m c φ = twistSum W m c φ ∘ₗ g := by
  refine Module.End.ext_of_iSup_eigenspace V.iSup_eigenspace fun μ v hv => ?_
  have hgv : W.obj.ρ H (g v) = μ • g v := by
    have h := LinearMap.congr_fun (hg H) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_smul] at h
    exact h.symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistSum_apply m c φ hv,
    twistSum_apply m c φ hgv, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : g ((V.obj.ρ E ^ n) v) = (W.obj.ρ E ^ n) (g v) := by
    have h := LinearMap.congr_fun (hg (E ^ n)) v
    rwa [map_pow, map_pow] at h
  have hF : g ((V.obj.ρ F ^ n) ((V.obj.ρ E ^ n) v)) = (W.obj.ρ F ^ n) (g ((V.obj.ρ E ^ n) v)) := by
    have h := LinearMap.congr_fun (hg (F ^ n)) ((V.obj.ρ E ^ n) v)
    rwa [map_pow, map_pow] at h
  rw [map_smul, hF, hE]

/-- The ribbon operator is natural: it commutes with morphisms of weight modules. -/
theorem comp_ribbonSum {W : WeightModuleB r} {g : V.obj.V →ₗ[ℂ] W.obj.V}
    (hg : Hopf.IsRepHom V.obj.ρ W.obj.ρ g) : g ∘ₗ ribbonSum V = ribbonSum W ∘ₗ g :=
  comp_twistSum hg _ _ _

/-- The operator `K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` multiplies a vector `v` of weight `μ` with
`E v = 0` by `c_0 φ(μ) q ^ (m μ)`. -/
theorem twistSum_apply_of_E_apply_eq_zero [NeZero r] (m : ℕ) (c : ℕ → ℂ) (φ : ℂ → ℂ) {μ : ℂ}
    {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) (hE : V.obj.ρ E v = 0) :
    twistSum V m c φ v = (c 0 * φ μ * CGP.qPow r (m * μ)) • v := by
  rw [twistSum_apply m c φ hv, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ (V.obj.ρ E), Module.End.mul_apply, hE, map_zero, map_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne r))) h

/-- The operator `K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` on a vector `v` of weight `μ` with
`E² v = 0`. -/
theorem twistSum_apply_of_E_apply_E_apply_eq_zero (hr : 2 ≤ r) (m : ℕ) (c : ℕ → ℂ) (φ : ℂ → ℂ)
    {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) (hE : V.obj.ρ E (V.obj.ρ E v) = 0) :
    twistSum V m c φ v = (c 0 * φ μ * CGP.qPow r (m * μ)) • v -
      (c 1 * φ (μ + 2) * CGP.qPow r (m * μ + μ)) • V.obj.ρ F (V.obj.ρ E v) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  rw [twistSum_apply m c φ hv, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero, zero_add]
  · have e : μ + 2 * ((0 + 1 : ℕ) : ℂ) = μ + 2 := by norm_num
    have e' : (m : ℂ) * μ + (((0 + 1 : ℕ) : ℂ) * (μ + 2 * ((0 + 1 : ℕ) : ℂ)) -
        ((0 + 1 : ℕ) : ℂ) * (((0 + 1 : ℕ) : ℂ) + 1)) = m * μ + μ := by
      push_cast
      ring
    have e'' : (m : ℂ) * μ + (((0 : ℕ) : ℂ) * (μ + 2 * ((0 : ℕ) : ℂ)) -
        ((0 : ℕ) : ℂ) * (((0 : ℕ) : ℂ) + 1)) = m * μ := by
      push_cast
      ring
    rw [e', e'', e, Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul, zero_add, pow_one,
      pow_one, pow_one, pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply,
      sub_eq_add_neg, ← neg_smul, neg_one_mul, mul_neg]
    exact add_comm _ _
  · intro n _
    have h0 : (V.obj.ρ E ^ (n + 1 + 1)) v = 0 := by
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hE, map_zero]
    rw [h0, map_zero, smul_zero]

/-- The ribbon operator multiplies a vector `v` of weight `μ` with `E v = 0` by
`q ^ ((r - 1) μ - μ² / 2)`. -/
theorem ribbonSum_apply_of_E_apply_eq_zero [NeZero r] {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hE : V.obj.ρ E v = 0) :
    ribbonSum V v = CGP.qPow r ((r - 1 : ℕ) * μ - μ ^ 2 / 2) • v := by
  rw [ribbonSum_apply hv, Finset.sum_eq_single 0]
  · unfold ribbonCoeff
    rw [rCoeff_zero, pow_zero, pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply,
      one_mul, one_mul, ← CGP.QPow.add]
    congr 2
    push_cast
    ring
  · intro n _ hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ (V.obj.ρ E), Module.End.mul_apply, hE, map_zero, map_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne r))) h

variable (V) in
/-- The ribbon operator is injective. -/
theorem ribbonSum_injective [NeZero r] : Function.Injective (ribbonSum V) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hN
  have hH : ∀ x ∈ LinearMap.ker (ribbonSum V), V.obj.ρ H x ∈ LinearMap.ker (ribbonSum V) := by
    intro x hx
    have h := LinearMap.congr_fun (isRepHom_ribbonSum V H) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero] at h
    exact LinearMap.mem_ker.mpr h
  have : Nontrivial (LinearMap.ker (ribbonSum V)) := Submodule.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((V.obj.ρ H).restrict hH)
  obtain ⟨⟨v, hvN⟩, hv⟩ := hμ.exists_hasEigenvector
  have hHv : V.obj.ρ H v = μ • v := by
    have h := congrArg Subtype.val hv.apply_eq_smul
    exact h
  have hv0 : v ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hex : ∃ n, (V.obj.ρ E ^ n) v = 0 := ⟨r, by rw [V.E_pow, LinearMap.zero_apply]⟩
  classical
  have hn : (V.obj.ρ E ^ Nat.find hex) v = 0 := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, Module.End.one_apply] at hn
    exact hv0 hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hy : (V.obj.ρ E ^ m) v ≠ 0 := Nat.find_min hex (by omega)
  have hEy : V.obj.ρ E ((V.obj.ρ E ^ m) v) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', ← Nat.succ_eq_add_one, ← hm]
    exact hn
  have hry : ribbonSum V ((V.obj.ρ E ^ m) v) = 0 := by
    have h := LinearMap.congr_fun (isRepHom_ribbonSum V (E ^ m)) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hvN, map_zero,
      map_pow] at h
    exact h
  rw [ribbonSum_apply_of_E_apply_eq_zero (H_apply_E_pow hHv m) hEy] at hry
  rcases smul_eq_zero.mp hry with h | h
  · exact CGP.QPow.ne_zero _ _ h
  · exact hy h

variable (V) in
/-- The ribbon operator is bijective. -/
theorem ribbonSum_bijective [NeZero r] : Function.Bijective (ribbonSum V) :=
  ⟨ribbonSum_injective V, LinearMap.injective_iff_surjective.mp (ribbonSum_injective V)⟩


/-- A left inverse `T` of the ribbon operator multiplies by `q ^ (-x)` every vector that the
ribbon operator multiplies by `q ^ x`. -/
theorem apply_eq_smul_of_ribbonSum_apply {T : V.obj.V →ₗ[ℂ] V.obj.V}
    (hT : ∀ v, T (ribbonSum V v) = v) {x : ℂ} {v : V.obj.V}
    (hv : ribbonSum V v = CGP.qPow r x • v) : T v = CGP.qPow r (-x) • v := by
  have h := hT v
  rw [hv, map_smul] at h
  calc T v = (CGP.qPow r (-x) * CGP.qPow r x) • T v := by
        rw [CGP.qPow_neg_mul_qPow, one_smul]
    _ = CGP.qPow r (-x) • CGP.qPow r x • T v := (smul_smul _ _ _).symm
    _ = CGP.qPow r (-x) • v := by rw [h]

/-! ### Highest weight modules -/

section HighestWeight

variable {n : ℕ} {lam : ℂ} (h : hwCoeff r lam n = 0)

/-- In a highest weight module, `F ^ j v_0 = v_j`. -/
theorem highestWeightRep_F_pow_single {j : ℕ} (hj : j < n) :
    ((highestWeightRep r n lam h).ρ F ^ j) (Pi.single ⟨0, by omega⟩ 1) =
      (Pi.single ⟨j, hj⟩ 1 : Fin n → ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega)]
    exact highestWeightRep_F_single h hj

/-- The ribbon operator of a highest weight module of highest weight `lam` multiplies every
basis vector by `q ^ ((r - 1) lam - lam² / 2)`. -/
theorem ribbonSum_highestWeightRep_single [NeZero r] (hn : n ≤ r) (j : Fin n) :
    ribbonSum (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hn⟩ :
        WeightModuleB r) (Pi.single j 1) =
      CGP.qPow r ((r - 1 : ℕ) * lam - lam ^ 2 / 2) • (Pi.single j 1 : Fin n → ℂ) := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hH : (highestWeightRep r n lam h).ρ H (Pi.single ⟨0, hn0⟩ 1) =
      lam • (Pi.single ⟨0, hn0⟩ 1 : Fin n → ℂ) := by
    have h1 := highestWeightRep_H_single h ⟨0, hn0⟩
    simpa using h1
  have h0 := ribbonSum_apply_of_E_apply_eq_zero
    (V := (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hn⟩ : WeightModuleB r))
    hH (highestWeightRep_E_single_zero h hn0)
  have h1 := LinearMap.congr_fun (isRepHom_ribbonSum
    (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hn⟩ : WeightModuleB r)
    (F ^ (j : ℕ))) (Pi.single ⟨0, hn0⟩ 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_pow] at h1
  rw [h0, map_smul] at h1
  rw [highestWeightRep_F_pow_single h j.2] at h1
  exact h1

/-- On the highest weight vector `v_0` of a highest weight module, the operator
`K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` is the scalar `c_0 φ(lam) q ^ (m lam)`. -/
theorem twistSum_highestWeightRep_single_zero [NeZero r] (hn : 0 < n) (hnr : n ≤ r) (m : ℕ)
    (c : ℕ → ℂ) (φ : ℂ → ℂ) :
    twistSum (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hnr⟩ :
        WeightModuleB r) m c φ (Pi.single ⟨0, hn⟩ 1) =
      (c 0 * φ lam * CGP.qPow r (m * lam)) • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) := by
  have hH : (highestWeightRep r n lam h).ρ H (Pi.single ⟨0, hn⟩ 1) =
      lam • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) := by
    have h1 := highestWeightRep_H_single h ⟨0, hn⟩
    simpa using h1
  exact twistSum_apply_of_E_apply_eq_zero
    (V := (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hnr⟩ : WeightModuleB r))
    m c φ hH (highestWeightRep_E_single_zero h hn)

/-- On the vector `v_1 = F v_0` of a highest weight module, the operator
`K ^ m ∑ c_n S(F ^ n) φ(H) E ^ n` is the scalar
`c_0 φ(lam - 2) q ^ (m (lam - 2)) - c_1 φ(lam) q ^ ((m + 1) (lam - 2)) {lam} / {1}`. -/
theorem twistSum_highestWeightRep_single_one (hn : 1 < n) (hnr : n ≤ r) (m : ℕ)
    (c : ℕ → ℂ) (φ : ℂ → ℂ) :
    twistSum (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hnr⟩ :
        WeightModuleB r) m c φ (Pi.single ⟨1, hn⟩ 1) =
      (c 0 * φ (lam - 2) * CGP.qPow r (m * (lam - 2)) -
        c 1 * φ lam * CGP.qPow r (m * (lam - 2) + (lam - 2)) * hwCoeff r lam 1) •
          (Pi.single ⟨1, hn⟩ 1 : Fin n → ℂ) := by
  have hH : (highestWeightRep r n lam h).ρ H (Pi.single ⟨1, hn⟩ 1) =
      (lam - 2) • (Pi.single ⟨1, hn⟩ 1 : Fin n → ℂ) := by
    have h1 := highestWeightRep_H_single h ⟨1, hn⟩
    simpa using h1
  have hE : (highestWeightRep r n lam h).ρ E (Pi.single ⟨1, hn⟩ 1) =
      hwCoeff r lam 1 • (Pi.single ⟨0, by omega⟩ 1 : Fin n → ℂ) :=
    highestWeightRep_E_single_succ h (i := 0) hn
  have hEE : (highestWeightRep r n lam h).ρ E
      ((highestWeightRep r n lam h).ρ E (Pi.single ⟨1, hn⟩ 1)) = 0 := by
    rw [hE, map_smul, highestWeightRep_E_single_zero h (by omega), smul_zero]
  have hFE : (highestWeightRep r n lam h).ρ F
      ((highestWeightRep r n lam h).ρ E (Pi.single ⟨1, hn⟩ 1)) =
      hwCoeff r lam 1 • (Pi.single ⟨1, hn⟩ 1 : Fin n → ℂ) := by
    rw [hE, map_smul]
    exact congrArg _ (highestWeightRep_F_single h (i := 0) hn)
  have h0 := twistSum_apply_of_E_apply_E_apply_eq_zero
    (V := (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hnr⟩ : WeightModuleB r))
    (by omega) m c φ hH hEE
  rw [h0, hFE, smul_smul, ← sub_smul, sub_add_cancel]

end HighestWeight

/-! ### Powers of `q` -/

/-- `q ^ x = 1` exactly when `x` is an integer multiple of `2 r`. -/
theorem qPow_eq_one_iff {r : ℕ} (hr : r ≠ 0) (x : ℂ) :
    CGP.qPow r x = 1 ↔ ∃ m : ℤ, x = 2 * r * m := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [CGP.qPow_eq_exp, Complex.exp_eq_one_iff]
  refine exists_congr fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · have h1 : Real.pi * Complex.I * x = Real.pi * Complex.I * (2 * r * m) := by
      rw [div_eq_iff hr'] at hm
      rw [hm]
      ring
    exact mul_left_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) h1
  · rw [hm]
    field_simp

/-- `q ^ (r / 2) = i`. -/
theorem qPow_cast_self_div_two {r : ℕ} (hr : r ≠ 0) : CGP.qPow r (r / 2) = Complex.I := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have h1 : (Real.pi : ℂ) * Complex.I * (r / 2) / r = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [CGP.qPow_eq_exp, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The scalar `{1} = q - q⁻¹` is purely imaginary, so it is not `1`. -/
theorem qBrace_one_ne_one (r : ℕ) : CGP.qBrace r 1 ≠ 1 := by
  intro h
  have h1 := congrArg Complex.re h
  unfold CGP.qBrace at h1
  rw [CGP.qPow_eq_exp, CGP.qPow_eq_exp] at h1
  have e1 : (Real.pi : ℂ) * Complex.I * 1 / r = ((Real.pi / r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : (Real.pi : ℂ) * Complex.I * (-1) / r = ((-(Real.pi / r) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e1, e2, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg, sub_self, Complex.one_re] at h1
  exact zero_ne_one h1

end WeightModuleB

end UnrolledSl2

end QuantumGroup
