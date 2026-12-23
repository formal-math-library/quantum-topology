/-
The elements `E_i^(a) F_i^(b) 1_ζ` and `F_i^(b) E_i^(a) 1_ζ` of the idempotented quantum group
in the tensor square of Lusztig's algebra.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedTensorForm
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.QuantumGroup.IntegerExpansion

/-!
# Products of two divided powers of one colour in `U̇`, and their square lengths

Under the map `u ↦ u (1 ⊗ 1)` from `U̇ 1_ζ` to `f ⊗ f` the element `E_i^(a) F_i^(b) 1_ζ` goes to

`∑_t q_i^(t (t + b - a - ⟨h_i, ζ⟩)) (θ_i^(t), θ_i^(t)) θ_i^(a - t) ⊗ θ_i^(b - t)`,

the sum over `0 ≤ t ≤ min a b`.  The vectors `θ_i^(a - t) ⊗ θ_i^(b - t)` are orthogonal, so the
square length of `E_i^(a) F_i^(b) 1_ζ` for Lusztig's form is

`∑_t q_i^(2 t (t + b - a - ⟨h_i, ζ⟩)) (θ_i^(t), θ_i^(t))² (θ_i^(a - t), θ_i^(a - t))
(θ_i^(b - t), θ_i^(b - t))`,

which lies in `1 + q ℤ[[q]]` when `⟨h_i, ζ⟩ ≤ b - a`, and for `a, b ≥ 1` only then: otherwise the
terms `t = 0` and `t = 1` have orders `0` and `≤ 0`, and the terms of lowest order do not cancel.
The swap of the two factors of `f ⊗ f` exchanges `E_i` for the weight `-ζ` with `F_i` for the
weight `ζ`, which gives the square length of `F_i^(b) E_i^(a) 1_ζ`: it lies in `1 + q ℤ[[q]]`
when `⟨h_i, ζ⟩ ≥ b - a`, and for `a, b ≥ 1` only then.

## Main results

* `QuantumGroup.Udot.TensorRep.rep_divWordFree_EF_vac`: the image of `E_i^(a) F_i^(b) 1_ζ`.
* `QuantumGroup.Udot.TensorRep.tensorForm_rep_divWordFree_EF_vac`: its square length.
* `QuantumGroup.Udot.TensorRep.isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac`,
  `QuantumGroup.Udot.TensorRep.isOnePlusExpansion_tensorForm_rep_divWordFree_FE_vac`: the square
  lengths of `E_i^(a) F_i^(b) 1_ζ` for `⟨h_i, ζ⟩ ≤ b - a` and of `F_i^(b) E_i^(a) 1_ζ` for
  `⟨h_i, ζ⟩ ≥ b - a` lie in `1 + q ℤ[[q]]`.
* `QuantumGroup.Udot.TensorRep.not_isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac`,
  `QuantumGroup.Udot.TensorRep.not_isOnePlusExpansion_tensorForm_rep_divWordFree_FE_vac`: for
  `a, b ≥ 1` and the other weights they do not.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Udot

namespace TensorRep

open UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (h : I → X →+ ℤ)

/-- `θ_i θ_i^(s) = [s + 1] θ_i^(s + 1)`. -/
theorem theta_mul_dividedPower_theta (i : I) (s : ℕ) :
    theta C i * dividedPowerB (indeterminate ^ C.d i) (theta C i) s =
      qInt (indeterminate ^ C.d i) ((s : ℤ) + 1) •
        dividedPowerB (indeterminate ^ C.d i) (theta C i) (s + 1) :=
  mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) (s + 1))

/-- `τ_i θ_i^(s) = q_i^(-2 s) θ_i^(s)`. -/
theorem twist_dividedPower_theta (i : I) (s : ℕ) :
    twist C i (dividedPowerB (indeterminate ^ C.d i) (theta C i) s) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (-2 * (s : ℤ)) •
        dividedPowerB (indeterminate ^ C.d i) (theta C i) s := by
  rw [map_dividedPower, twist_theta, dividedPower_smul]
  congr 1
  rw [CartanDatum.pairing, C.cartan_diag, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 1
  ring

/-- `(_i r τ_i⁻¹) θ_i^(r + 1) = q_i^(r + 2) θ_i^(r)`. -/
theorem derTw_dividedPower_theta_succ (i : I) (r : ℕ) :
    derTw C i (dividedPowerB (indeterminate ^ C.d i) (theta C i) (r + 1)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((r : ℤ) + 2) •
        dividedPowerB (indeterminate ^ C.d i) (theta C i) r := by
  have h1 : der C i (dividedPowerB (indeterminate ^ C.d i) (theta C i) (r + 1)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (-(r : ℤ)) •
        dividedPowerB (indeterminate ^ C.d i) (theta C i) r := by
    have h2 := der_dividedPower_succ_mul C i r (der_one C i)
    rw [mul_one, mul_one, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val] at h2
    exact h2
  rw [derTw_apply, map_dividedPower, twistInv_theta, dividedPower_smul, map_smul, h1, smul_smul]
  congr 1
  rw [CartanDatum.pairing, C.cartan_diag, ← zpow_natCast, ← zpow_natCast (RatFunc.X : RatFunc ℚ),
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
  congr 1
  push_cast
  ring

/-- The divided power `θ_i^(b - t)` for `t ≤ b`, and `0` for `t > b`. -/
noncomputable def thetaSub (i : I) (b t : ℕ) : LusztigAlgebraB C :=
  if t ≤ b then dividedPowerB (indeterminate ^ C.d i) (theta C i) (b - t) else 0

/-- For `t = 0` it is `θ_i^(b)`. -/
theorem thetaSub_zero (i : I) (b : ℕ) :
    thetaSub C i b 0 = dividedPowerB (indeterminate ^ C.d i) (theta C i) b := by
  rw [thetaSub, if_pos (Nat.zero_le b), Nat.sub_zero]

/-- `(_i r τ_i⁻¹) θ_i^(b - t) = q_i^(b - t + 1) θ_i^(b - t - 1)`. -/
theorem derTw_thetaSub (i : I) (b t : ℕ) :
    derTw C i (thetaSub C i b t) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((b : ℤ) - t + 1) • thetaSub C i b (t + 1) := by
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · obtain ⟨r, rfl⟩ : ∃ r, b = t + 1 + r := ⟨b - (t + 1), by omega⟩
    rw [thetaSub, thetaSub, if_pos (by omega), if_pos (by omega),
      show t + 1 + r - t = r + 1 by omega, show t + 1 + r - (t + 1) = r by omega,
      derTw_dividedPower_theta_succ]
    congr 2
    push_cast
    ring
  · rw [thetaSub, thetaSub, if_pos le_rfl, if_neg (by omega), Nat.sub_self, dividedPower_zero,
      derTw_apply, map_one, der_one, smul_zero]
  · rw [thetaSub, thetaSub, if_neg (by omega), if_neg (by omega), map_zero, smul_zero]

/-- The identity of scalars behind the recursion for the image of `E_i^(a) F_i^(b) 1_ζ`. -/
theorem coeff_step {K : Type*} [Field K] (w : K) (hw : w ≠ 0) (a t : ℕ) (b n : ℤ)
    (g g' Q1 Q2 : K) (h1 : 1 - w ^ 2 ≠ 0) (h2 : 1 - w ^ (2 * (t + 1)) ≠ 0)
    (hg : g' = (1 - w ^ (2 * (t + 1)))⁻¹ * g)
    (hQ : Q1 * (1 - w ^ 2) = w ^ ((t : ℤ) + 1) * Q2 * (1 - w ^ 2) +
      w ^ (-(a : ℤ)) * (1 - w ^ (2 * (t + 1)))) :
    Q1 * (w ^ (((t : ℤ) + 1) * (t + 1 + b - (a + 1) - n)) * g') =
      w ^ (((t : ℤ) + 1) * (t + 1 + b - a - n)) * g' * Q2 +
        w ^ ((t : ℤ) * (t + b - a - n)) * g * (w ^ (-(1 + n)) * (1 - w ^ 2)⁻¹) *
          (w ^ (-2 * ((a : ℤ) - t)) * w ^ (b - t + 1)) := by
  have e1 : w ^ (((t : ℤ) + 1) * (t + 1 + b - a - n)) =
      w ^ (((t : ℤ) + 1) * (t + 1 + b - (a + 1) - n)) * w ^ ((t : ℤ) + 1) := by
    rw [← zpow_add₀ hw]
    congr 1
    ring
  have e2 : w ^ ((t : ℤ) * (t + b - a - n)) * w ^ (-(1 + n)) * w ^ (-2 * ((a : ℤ) - t)) *
      w ^ (b - t + 1) = w ^ (((t : ℤ) + 1) * (t + 1 + b - (a + 1) - n)) * w ^ (-(a : ℤ)) := by
    rw [← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw]
    congr 1
    ring
  have e3 : w ^ ((t : ℤ) * (t + b - a - n)) * g * (w ^ (-(1 + n)) * (1 - w ^ 2)⁻¹) *
      (w ^ (-2 * ((a : ℤ) - t)) * w ^ (b - t + 1)) =
      (w ^ ((t : ℤ) * (t + b - a - n)) * w ^ (-(1 + n)) * w ^ (-2 * ((a : ℤ) - t)) *
        w ^ (b - t + 1)) * g * (1 - w ^ 2)⁻¹ := by
    ring
  rw [e3, e2, e1, hg]
  generalize w ^ (((t : ℤ) + 1) * (t + 1 + b - (a + 1) - n)) = M
  generalize w ^ ((t : ℤ) + 1) = A at hQ ⊢
  generalize w ^ (-(a : ℤ)) = B at hQ ⊢
  field_simp
  linear_combination M * g * hQ

/-- A recursion for the quantum integers: `[a + 1] (1 - v²) = v^(t+1) [a - t] (1 - v²) +
v^(-a) (1 - v^(2 (t + 1)))`. -/
theorem qInt_succ_mul_one_sub_sq {K : Type*} [Field K] (v : Kˣ) (a t : ℕ) :
    qInt v ((a : ℤ) + 1) * (1 - (v : K) ^ 2) =
      (v : K) ^ ((t : ℤ) + 1) * qInt v ((a : ℤ) - t) * (1 - (v : K) ^ 2) +
        (v : K) ^ (-(a : ℤ)) * (1 - (v : K) ^ (2 * (t + 1))) := by
  have h1 := qInt_add v ((a : ℤ) - t) ((t : ℤ) + 1)
  have h2 := sub_inv_mul_qInt v ((t : ℤ) + 1)
  rw [show (a : ℤ) - t + (t + 1) = a + 1 by ring] at h1
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h1 h2
  rw [Units.val_inv_eq_inv_val] at h2
  have hv : (v : K) ≠ 0 := v.ne_zero
  have e1 : (v : K) ^ (-((a : ℤ) - t)) = (v : K) ^ (-(a : ℤ)) * (v : K) ^ t := by
    rw [← zpow_natCast, ← zpow_add₀ hv]
    congr 1
    ring
  have e2 : (v : K) ^ ((t : ℤ) + 1) = (v : K) ^ t * v := by
    rw [zpow_add₀ hv, zpow_natCast, zpow_one]
  have e3 : (v : K) ^ (-((t : ℤ) + 1)) = ((v : K) ^ t * v)⁻¹ := by
    rw [zpow_neg, e2]
  have e4 : (v : K) ^ (2 * (t + 1)) = ((v : K) ^ t * v) ^ 2 := by
    rw [← pow_succ, ← pow_mul, mul_comm]
  rw [e1, e2] at h1
  rw [e2, e3] at h2
  rw [h1, e2, e4]
  have ht : (v : K) ^ t ≠ 0 := pow_ne_zero _ hv
  generalize (v : K) ^ t = T at *
  generalize (v : K) ^ (-(a : ℤ)) = A at *
  generalize qInt v ((a : ℤ) - t) = Q2 at *
  generalize qInt v ((t : ℤ) + 1) = Q3 at *
  field_simp at h2
  linear_combination (-A) * h2

/-- The square length `(θ_i^(t), θ_i^(t))` of a divided power of a generator of `f`. -/
noncomputable def divNorm (i : I) (t : ℕ) : RatFunc ℚ :=
  form C (dividedPowerB (indeterminate ^ C.d i) (theta C i) t)
    (dividedPowerB (indeterminate ^ C.d i) (theta C i) t)

/-- `(1, 1) = 1`. -/
theorem divNorm_zero (i : I) : divNorm C i 0 = 1 := by
  rw [divNorm, dividedPower_zero, form_one_one]

/-- `(θ_i^(t + 1), θ_i^(t + 1)) = (1 - q_i^(2 (t + 1)))⁻¹ (θ_i^(t), θ_i^(t))`. -/
theorem divNorm_succ (i : I) (t : ℕ) :
    divNorm C i (t + 1) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (t + 1)))⁻¹ * divNorm C i t :=
  form_dividedPower_theta_succ C i t

/-- The image of `E_i^(a) F_i^(b) 1_ζ` in `f ⊗ f`:
`E_i^(a) (1 ⊗ θ_i^(b)) = ∑_t q_i^(t (t + b - a - ⟨h_i, ζ⟩)) (θ_i^(t), θ_i^(t))
θ_i^(a - t) ⊗ θ_i^(b - t)`. -/
theorem eOp_pow_one_tmul (ζ : X) (i : I) (b a : ℕ) :
    (qFactorial (indeterminate ^ C.d i) a)⁻¹ • ((eOp C h ζ i) ^ a)
        ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ]
          dividedPowerB (indeterminate ^ C.d i) (theta C i) b) =
      ∑ t ∈ Finset.range (a + 1),
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) •
          (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t) ⊗ₜ[RatFunc ℚ]
            thetaSub C i b t) := by
  induction a with
  | zero =>
    simp [qFactorial_zero, divNorm_zero, thetaSub_zero, dividedPower_zero]
  | succ a ih =>
    have hQ : qInt (indeterminate ^ C.d i) ((a : ℤ) + 1) ≠ 0 := qInt_X_pow_ne_zero (C.d_pos i) a
    have hw : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    rw [qFactorial_succ, pow_succ', Module.End.mul_apply, mul_inv, mul_comm, mul_smul,
      ← map_smul (eOp C h ζ i), ih, map_sum, Finset.sum_range_succ' _ (a + 1)]
    -- the summands of the left-hand side
    have hterm : ∀ t ∈ Finset.range (a + 1),
        eOp C h ζ i ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) *
            divNorm C i t) •
          (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t) ⊗ₜ[RatFunc ℚ]
            thetaSub C i b t)) =
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) *
            qInt (indeterminate ^ C.d i) ((a : ℤ) - t + 1)) •
          (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t + 1) ⊗ₜ[RatFunc ℚ]
            thetaSub C i b t) +
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) *
            coeffE C h ζ i * (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (-2 * ((a : ℤ) - t)) *
              ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((b : ℤ) - t + 1))) •
          (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t) ⊗ₜ[RatFunc ℚ]
            thetaSub C i b (t + 1)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hta : ((a - t : ℕ) : ℤ) = (a : ℤ) - t := Nat.cast_sub (by omega)
      rw [map_smul, eOp_tmul, theta_mul_dividedPower_theta, twist_dividedPower_theta,
        derTw_thetaSub, hta]
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
      congr 2
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ' _ a]
    have hG : ∑ k ∈ Finset.range a,
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + b - a -
            h i ζ)) * divNorm C i (k + 1)) *
            qInt (indeterminate ^ C.d i) ((a : ℤ) - ((k + 1 : ℕ) : ℤ) + 1)) •
          (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - (k + 1) + 1) ⊗ₜ[RatFunc ℚ]
            thetaSub C i b (k + 1)) =
        ∑ k ∈ Finset.range (a + 1),
          ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (((k : ℤ) + 1) * ((k : ℤ) + 1 + b - a -
              h i ζ)) * divNorm C i (k + 1)) *
              qInt (indeterminate ^ C.d i) ((a : ℤ) - k)) •
            (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - k) ⊗ₜ[RatFunc ℚ]
              thetaSub C i b (k + 1)) := by
      rw [Finset.sum_range_succ _ a, sub_self, qInt_zero, mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show a - (k + 1) + 1 = a - k by omega]
      congr 3
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [hG, add_right_comm, ← Finset.sum_add_distrib, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← add_smul, smul_smul, Nat.add_sub_add_right]
      congr 1
      rw [inv_mul_eq_iff_eq_mul₀ hQ]
      have h2 : (1 : RatFunc ℚ) - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (k + 1)) ≠ 0 := by
        rw [← pow_mul, sub_ne_zero]
        exact fun e => LusztigFree.X_pow_ne_one
          (Nat.mul_ne_zero (C.d_pos i).ne' (by omega)) e.symm
      have h3 := qInt_succ_mul_one_sub_sq (indeterminate ^ C.d i) a k
      have h4 := coeff_step ((RatFunc.X : RatFunc ℚ) ^ C.d i) hw a k b (h i ζ) (divNorm C i k)
        (divNorm C i (k + 1)) (qInt (indeterminate ^ C.d i) ((a : ℤ) + 1))
        (qInt (indeterminate ^ C.d i) ((a : ℤ) - k)) (LusztigFree.one_sub_sq_ne_zero C i) h2
        (divNorm_succ C i k) h3
      rw [coeffE]
      push_cast at h4 ⊢
      rw [h4]
      have e : (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) =
          ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (-(1 + h i ζ)) := by
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        ring
      rw [e]
    · rw [Nat.cast_zero, zero_mul, zero_mul, zpow_zero, divNorm_zero, one_mul, one_mul, sub_zero,
        Nat.sub_zero, Nat.sub_zero, smul_smul, inv_mul_cancel₀ hQ]

/-- The image of `E_i^(a) F_i^(b) 1_ζ` in `f ⊗ f`, as a combination of the vectors
`θ_i^(a - t) ⊗ θ_i^(b - t)`. -/
theorem rep_divWordFree_EF_vac (ζ : X) (i : I) (a b : ℕ) :
    rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C) =
      ∑ t ∈ Finset.range (a + 1),
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) •
          (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t) ⊗ₜ[RatFunc ℚ]
            thetaSub C i b t) := by
  have e : divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)] =
      dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) a *
        FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), j))
          (dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) b) := by
    simp [divWordFree, map_dividedPower]
  rw [e, map_mul, Module.End.mul_apply, rep_lift_neg_vac, map_dividedPower (v := _) (f := mk C),
    mk_ι, map_dividedPower, rep_ι_one, dividedPowerB, Ring.inverse_eq_inv', LinearMap.smul_apply,
    eOp_pow_one_tmul]

/-- The square length of `θ_i^(b - t)`, zero for `t > b`. -/
theorem form_thetaSub (i : I) (b t : ℕ) :
    form C (thetaSub C i b t) (thetaSub C i b t) = if t ≤ b then divNorm C i (b - t) else 0 := by
  by_cases htb : t ≤ b
  · rw [thetaSub, if_pos htb, if_pos htb, divNorm]
  · rw [thetaSub, if_neg htb, if_neg htb, map_zero]

/-- Different divided powers of `θ_i` are orthogonal. -/
theorem form_dividedPower_theta_of_ne (i : I) {m n : ℕ} (hmn : m ≠ n) :
    form C (dividedPowerB (indeterminate ^ C.d i) (theta C i) m)
      (dividedPowerB (indeterminate ^ C.d i) (theta C i) n) = 0 :=
  form_eq_zero_of_mem_weightSpace C
    (fun e => hmn (by simpa using DFunLike.congr_fun e i))
    (dividedPower_theta_mem_weightSpace C _ i m) (dividedPower_theta_mem_weightSpace C _ i n)

/-- The square length of the image of `E_i^(a) F_i^(b) 1_ζ` in `f ⊗ f`. -/
theorem tensorForm_rep_divWordFree_EF_vac (ζ : X) (i : I) (a b : ℕ) :
    tensorForm C
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C)) =
      ∑ t ∈ Finset.range (a + 1),
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) ^ 2 *
          (divNorm C i (a - t) * form C (thetaSub C i b t) (thetaSub C i b t)) := by
  rw [rep_divWordFree_EF_vac, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single t]
  · rw [map_smul, map_smul, LinearMap.smul_apply, tensorForm_tmul, smul_eq_mul, smul_eq_mul]
    simp only [divNorm]
    ring
  · intro t' ht' hne
    rw [Finset.mem_range] at ht ht'
    rw [map_smul, map_smul, LinearMap.smul_apply, tensorForm_tmul,
      form_dividedPower_theta_of_ne C i (show a - t' ≠ a - t by omega), zero_mul, smul_zero,
      smul_zero]
  · intro hnot
    exact absurd ht hnot

end TensorRep

end Udot

/-- `a + q ^ m c` has expansion in `1 + q ℤ[[q]]` when `a` and `c` have one and `m ≥ 1`. -/
theorem IsOnePlusExpansion.add_X_pow_mul {a c : RatFunc ℚ} (ha : IsOnePlusExpansion a)
    (hc : IsOnePlusExpansion c) {m : ℕ} (hm : m ≠ 0) :
    IsOnePlusExpansion (a + (RatFunc.X : RatFunc ℚ) ^ m * c) := by
  rw [isOnePlusExpansion_iff] at ha hc ⊢
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨w, hw, hwc⟩ := hc
  refine ⟨u + PowerSeries.X ^ m * w, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hm, zero_mul, add_zero,
      hu]
  · rw [map_add, map_mul, map_pow, hua, hwc, RatFunc.coe_X, map_add, map_mul, map_pow,
      PowerSeries.map_X, map_add, map_mul, map_pow, PowerSeries.coe_X]

/-- A sum of an element with expansion in `1 + q ℤ[[q]]` and of terms that are zero or a
positive power of `q` times such an element has expansion in `1 + q ℤ[[q]]`. -/
theorem IsOnePlusExpansion.add_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    {a : RatFunc ℚ} (ha : IsOnePlusExpansion a)
    (hf : ∀ t ∈ s, f t = 0 ∨ ∃ m : ℕ, m ≠ 0 ∧ ∃ c, IsOnePlusExpansion c ∧
      f t = (RatFunc.X : RatFunc ℚ) ^ m * c) :
    IsOnePlusExpansion (a + ∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using ha
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, ← add_assoc]
    refine ih ?_ (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rcases hf t (Finset.mem_insert_self t s) with h0 | ⟨m, hm, c, hc, hfc⟩
    · rw [h0, add_zero]
      exact ha
    · rw [hfc]
      exact ha.add_X_pow_mul hc hm

section Sharpness

open Crystal (regularAtZero evalZero)

/-- A rational function with expansion in `1 + q ℤ[[q]]` is regular at `q = 0`. -/
theorem IsOnePlusExpansion.mem_regularAtZero {a : RatFunc ℚ} (ha : IsOnePlusExpansion a) :
    a ∈ regularAtZero := by
  obtain ⟨u, -, hu⟩ := (isOnePlusExpansion_iff a).mp ha
  exact mem_regularAtZero_of_eq_ofPowerSeries hu

/-- A rational function with expansion in `1 + q ℤ[[q]]` has the value `1` at `q = 0`. -/
theorem IsOnePlusExpansion.evalZero_eq_one {a : RatFunc ℚ} (ha : IsOnePlusExpansion a) :
    evalZero a = 1 := by
  rw [← coeff_zero_of_mem_regularAtZero ha.mem_regularAtZero, ha.coeff_zero]

/-- A sum of terms `q ^ (E t) G t`, with the `G t` in `1 + q ℤ[[q]]`, does not have an expansion
in `1 + q ℤ[[q]]` when the terms `t = 0` and `t = 1` occur with `E 0 = 0` and `E 1 ≤ 0`: the
terms of lowest order do not cancel. -/
theorem not_isOnePlusExpansion_sum_zpow_mul (s : Finset ℕ) (E : ℕ → ℤ) (G : ℕ → RatFunc ℚ)
    (hG : ∀ t ∈ s, IsOnePlusExpansion (G t)) (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hE0 : E 0 = 0)
    (hE1 : E 1 ≤ 0) :
    ¬ IsOnePlusExpansion (∑ t ∈ s, (RatFunc.X : RatFunc ℚ) ^ E t * G t) := by
  intro hN
  obtain ⟨t0, ht0, hmin⟩ := Finset.exists_min_image s E ⟨0, h0⟩
  have hm1 : E t0 ≤ E 1 := hmin 1 h1
  have hm0 : E t0 ≤ 0 := hm1.trans hE1
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hterm : ∀ t ∈ s, (RatFunc.X : RatFunc ℚ) ^ (-E t0) * ((RatFunc.X : RatFunc ℚ) ^ E t * G t) =
      (RatFunc.X : RatFunc ℚ) ^ (E t - E t0) * G t := by
    intro t _
    rw [← mul_assoc, ← zpow_add₀ hX]
    congr 2
    ring
  have hreg : ∀ t ∈ s, (RatFunc.X : RatFunc ℚ) ^ (E t - E t0) * G t ∈ regularAtZero :=
    fun t ht => mul_mem (Crystal.X_zpow_mem_regularAtZero (sub_nonneg.mpr (hmin t ht)))
      (hG t ht).mem_regularAtZero
  have hval : ∀ t ∈ s, evalZero ((RatFunc.X : RatFunc ℚ) ^ (E t - E t0) * G t) =
      if E t = E t0 then 1 else 0 := by
    intro t ht
    rw [Crystal.evalZero_mul (Crystal.X_zpow_mem_regularAtZero (sub_nonneg.mpr (hmin t ht)))
      (hG t ht).mem_regularAtZero, (hG t ht).evalZero_eq_one, mul_one]
    split_ifs with h
    · rw [h, sub_self, zpow_zero, Crystal.evalZero_one]
    · have hk : 0 ≤ E t - E t0 - 1 := by
        have := hmin t ht
        omega
      rw [show E t - E t0 = 1 + (E t - E t0 - 1) by ring, zpow_add₀ hX, zpow_one,
        Crystal.evalZero_X_mul (Crystal.X_zpow_mem_regularAtZero hk)]
  have hsum : evalZero ((RatFunc.X : RatFunc ℚ) ^ (-E t0) *
      ∑ t ∈ s, (RatFunc.X : RatFunc ℚ) ^ E t * G t) =
      ∑ t ∈ s, if E t = E t0 then (1 : ℚ) else 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Crystal.evalZero_sum _ _ hreg,
      Finset.sum_congr rfl hval]
  have hlhs : evalZero ((RatFunc.X : RatFunc ℚ) ^ (-E t0) *
      ∑ t ∈ s, (RatFunc.X : RatFunc ℚ) ^ E t * G t) =
      evalZero ((RatFunc.X : RatFunc ℚ) ^ (-E t0)) := by
    rw [Crystal.evalZero_mul (Crystal.X_zpow_mem_regularAtZero (by omega)) hN.mem_regularAtZero,
      hN.evalZero_eq_one, mul_one]
  have hnn : ∀ t ∈ s, (0 : ℚ) ≤ if E t = E t0 then (1 : ℚ) else 0 := fun t _ => by
    split_ifs <;> norm_num
  rcases hm0.lt_or_eq with hneg | hzero
  · have e0 : evalZero ((RatFunc.X : RatFunc ℚ) ^ (-E t0)) = 0 := by
      rw [show -E t0 = 1 + (-E t0 - 1) by ring, zpow_add₀ hX, zpow_one,
        Crystal.evalZero_X_mul (Crystal.X_zpow_mem_regularAtZero (by omega))]
    have hpos : (1 : ℚ) ≤ ∑ t ∈ s, if E t = E t0 then (1 : ℚ) else 0 := by
      have h2 := Finset.single_le_sum hnn ht0
      rwa [if_pos rfl] at h2
    rw [hlhs, e0] at hsum
    linarith
  · have e0 : evalZero ((RatFunc.X : RatFunc ℚ) ^ (-E t0)) = 1 := by
      rw [hzero, neg_zero, zpow_zero, Crystal.evalZero_one]
    have hE1' : E 1 = E t0 := by omega
    have hE0' : E 0 = E t0 := by omega
    have hpos : (2 : ℚ) ≤ ∑ t ∈ s, if E t = E t0 then (1 : ℚ) else 0 := by
      have hsub : ({0, 1} : Finset ℕ) ⊆ s := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0
        · exact h1
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hnn t ht)
      rw [Finset.sum_pair (by norm_num), if_pos hE0', if_pos hE1'] at h2
      linarith
    rw [hlhs, e0] at hsum
    linarith

end Sharpness

namespace Udot

namespace TensorRep

open UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (h : I → X →+ ℤ)

/-- The square length of a divided power of `θ_i` has expansion in `1 + q ℤ[[q]]`. -/
theorem isOnePlusExpansion_divNorm (i : I) (t : ℕ) : IsOnePlusExpansion (divNorm C i t) :=
  isOnePlusExpansion_form_dividedPower_theta C i t

/-- The square length of the image of `E_i^(a) F_i^(b) 1_ζ` in `f ⊗ f` has expansion in
`1 + q ℤ[[q]]` when `⟨h_i, ζ⟩ ≤ b - a`. -/
theorem isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac (ζ : X) (i : I) (a b : ℕ)
    (hn : h i ζ ≤ (b : ℤ) - a) :
    IsOnePlusExpansion (tensorForm C
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))) := by
  rw [tensorForm_rep_divWordFree_EF_vac, Finset.sum_range_succ', add_comm]
  refine IsOnePlusExpansion.add_sum _ _ ?_ ?_
  · rw [Nat.cast_zero, zero_mul, zpow_zero, divNorm_zero, one_mul, one_pow, one_mul, Nat.sub_zero,
      form_thetaSub, if_pos (Nat.zero_le b), Nat.sub_zero]
    exact (isOnePlusExpansion_divNorm C i a).mul (isOnePlusExpansion_divNorm C i b)
  · intro t _
    rw [form_thetaSub]
    by_cases htb : t + 1 ≤ b
    · right
      rw [if_pos htb]
      have he : (0 : ℤ) < ((t + 1 : ℕ) : ℤ) * (((t + 1 : ℕ) : ℤ) + b - a - h i ζ) := by
        have h1 : (0 : ℤ) < ((t + 1 : ℕ) : ℤ) := by positivity
        have h2 : (0 : ℤ) < ((t + 1 : ℕ) : ℤ) + b - a - h i ζ := by omega
        positivity
      obtain ⟨k, hk, hk0⟩ : ∃ k : ℕ,
          ((t + 1 : ℕ) : ℤ) * (((t + 1 : ℕ) : ℤ) + b - a - h i ζ) = k ∧ k ≠ 0 :=
        ⟨_, (Int.toNat_of_nonneg he.le).symm, by omega⟩
      refine ⟨C.d i * (2 * k), Nat.mul_ne_zero (C.d_pos i).ne' (by omega),
        divNorm C i (t + 1) ^ 2 * (divNorm C i (a - (t + 1)) * divNorm C i (b - (t + 1))),
        ?_, ?_⟩
      · rw [pow_two]
        exact ((isOnePlusExpansion_divNorm C i _).mul (isOnePlusExpansion_divNorm C i _)).mul
          ((isOnePlusExpansion_divNorm C i _).mul (isOnePlusExpansion_divNorm C i _))
      · rw [hk, zpow_natCast]
        ring
    · left
      rw [if_neg htb, mul_zero, mul_zero]

/-- The swap of the two factors of `f ⊗ f` carries the operator `E_i` for the weight `-ζ` to the
operator `F_i` for the weight `ζ`. -/
theorem fOp_comm (ζ : X) (i : I) (m : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    fOp C h ζ i (TensorProduct.comm (RatFunc ℚ) _ _ m) =
      TensorProduct.comm (RatFunc ℚ) _ _ (eOp C h (-ζ) i m) := by
  have hc : coeffF C h ζ i = coeffE C h (-ζ) i := by
    rw [coeffF, coeffE, map_neg, sub_eq_add_neg]
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [TensorProduct.comm_tmul, fOp_tmul, eOp_tmul, map_add, map_smul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, hc]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The swap of the two factors of `f ⊗ f` carries the powers of `E_i` for the weight `-ζ` to
the powers of `F_i` for the weight `ζ`. -/
theorem fOp_pow_comm (ζ : X) (i : I) (b : ℕ)
    (m : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    (fOp C h ζ i ^ b) (TensorProduct.comm (RatFunc ℚ) _ _ m) =
      TensorProduct.comm (RatFunc ℚ) _ _ ((eOp C h (-ζ) i ^ b) m) := by
  induction b with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ b ih =>
    rw [pow_succ', Module.End.mul_apply, ih, fOp_comm, pow_succ', Module.End.mul_apply]

/-- The form on `f ⊗ f` is invariant under the swap of the two factors. -/
theorem tensorForm_comm (m m' : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    tensorForm C (TensorProduct.comm (RatFunc ℚ) _ _ m) (TensorProduct.comm (RatFunc ℚ) _ _ m') =
      tensorForm C m m' := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul x y =>
    induction m' using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x' y' =>
      rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul, tensorForm_tmul, tensorForm_tmul,
        mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The image of `F_i^(b) E_i^(a) 1_ζ` in `f ⊗ f` is the swap of the image of
`E_i^(b) F_i^(a) 1_{-ζ}`. -/
theorem rep_divWordFree_FE_vac (ζ : X) (i : I) (a b : ℕ) :
    rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)]) (vac C) =
      TensorProduct.comm (RatFunc ℚ) _ _
        (rep C h (-ζ) (divWordFree C (RatFunc ℚ) indeterminate [(1, i, b), (-1, i, a)])
          (vac C)) := by
  have e1 : divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)] =
      dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) b *
        FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j))
          (dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a) := by
    simp [divWordFree, map_dividedPower]
  have e2 : divWordFree C (RatFunc ℚ) indeterminate [(1, i, b), (-1, i, a)] =
      dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) b *
        FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), j))
          (dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a) := by
    simp [divWordFree, map_dividedPower]
  have hdp : ∀ T : Module.End (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C),
      dividedPowerB (indeterminate ^ C.d i) T b =
        Ring.inverse (qFactorial (indeterminate ^ C.d i) b) • T ^ b := fun _ => rfl
  rw [e1, e2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rep_lift_pos_vac,
    rep_lift_neg_vac, map_dividedPower (f := rep C h ζ), map_dividedPower (f := rep C h (-ζ)),
    rep_ι_one, rep_ι_neg_one, hdp, hdp, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    ← fOp_pow_comm, TensorProduct.comm_tmul]

/-- The square length of the image of `F_i^(b) E_i^(a) 1_ζ` in `f ⊗ f` has expansion in
`1 + q ℤ[[q]]` when `⟨h_i, ζ⟩ ≥ b - a`. -/
theorem isOnePlusExpansion_tensorForm_rep_divWordFree_FE_vac (ζ : X) (i : I) (a b : ℕ)
    (hn : (b : ℤ) - a ≤ h i ζ) :
    IsOnePlusExpansion (tensorForm C
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)]) (vac C))
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)]) (vac C))) := by
  rw [rep_divWordFree_FE_vac, tensorForm_comm]
  refine isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac C h (-ζ) i b a ?_
  rw [map_neg]
  omega

/-- The square length of the image of `E_i^(a) F_i^(b) 1_ζ` in `f ⊗ f` does not have an expansion
in `1 + q ℤ[[q]]` when `a, b ≥ 1` and `⟨h_i, ζ⟩ > b - a`. -/
theorem not_isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac (ζ : X) (i : I) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : (b : ℤ) - a < h i ζ) :
    ¬ IsOnePlusExpansion (tensorForm C
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)])
        (vac C))) := by
  have hz : ∀ k : ℤ, (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ k) ^ 2 =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (2 * k)) := by
    intro k
    rw [← zpow_natCast (RatFunc.X : RatFunc ℚ), ← zpow_mul, ← zpow_natCast _ 2, ← zpow_mul]
    congr 1
    push_cast
    ring
  have hsum : ∑ t ∈ Finset.range (a + 1),
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) ^ 2 *
        (divNorm C i (a - t) * form C (thetaSub C i b t) (thetaSub C i b t)) =
      ∑ t ∈ Finset.range (min a b + 1),
        (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (2 * ((t : ℤ) * (t + b - a - h i ζ)))) *
          (divNorm C i t ^ 2 * (divNorm C i (a - t) * divNorm C i (b - t))) := by
    rw [← Finset.sum_subset (s₁ := Finset.range (min a b + 1)) (s₂ := Finset.range (a + 1))]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [form_thetaSub, if_pos (by omega), mul_pow, hz]
      ring
    · intro t ht
      rw [Finset.mem_range] at ht ⊢
      omega
    · intro t ht hnot
      rw [Finset.mem_range] at ht hnot
      rw [form_thetaSub, if_neg (by omega), mul_zero, mul_zero]
  rw [tensorForm_rep_divWordFree_EF_vac, hsum]
  refine not_isOnePlusExpansion_sum_zpow_mul _ _ _ (fun t _ => ?_) ?_ ?_ ?_ ?_
  · rw [pow_two]
    exact ((isOnePlusExpansion_divNorm C i _).mul (isOnePlusExpansion_divNorm C i _)).mul
      ((isOnePlusExpansion_divNorm C i _).mul (isOnePlusExpansion_divNorm C i _))
  · rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range]
    omega
  · rw [Nat.cast_zero, zero_mul, mul_zero, mul_zero]
  · have hd : (0 : ℤ) ≤ C.d i := Int.natCast_nonneg _
    have h1 : (2 : ℤ) * (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) + b - a - h i ζ)) ≤ 0 := by
      push_cast
      omega
    exact mul_nonpos_of_nonneg_of_nonpos hd h1

/-- The square length of the image of `F_i^(b) E_i^(a) 1_ζ` in `f ⊗ f` does not have an expansion
in `1 + q ℤ[[q]]` when `a, b ≥ 1` and `⟨h_i, ζ⟩ < b - a`. -/
theorem not_isOnePlusExpansion_tensorForm_rep_divWordFree_FE_vac (ζ : X) (i : I) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : h i ζ < (b : ℤ) - a) :
    ¬ IsOnePlusExpansion (tensorForm C
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)]) (vac C))
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)])
        (vac C))) := by
  rw [rep_divWordFree_FE_vac, tensorForm_comm]
  refine not_isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac C h (-ζ) i hb ha ?_
  rw [map_neg]
  omega

end TensorRep

end Udot

end QuantumGroup
