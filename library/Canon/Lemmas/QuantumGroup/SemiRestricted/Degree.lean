/-
The grading by the scalar of `K ^ r` of the modules over `U_q sl(2)` at `q = exp (π i / r)`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledTwist
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Degrees of modules over `U_q sl(2)` at `q = exp (π i / r)`

As `q ^ (2 r) = 1`, the operator `K ^ r` commutes with `E`, `F` and `K`: its eigenspaces are stable
and, for `K` diagonalisable, span the module.  On the eigenspace of eigenvalue `exp (π i g)` the
module has degree `g ∈ ℂ / 2ℤ`; for `g` outside `ℤ` no eigenvalue of `K` there is a `2r`-th root
of unity.

## Main results

* `QuantumGroup.SemiRestricted.commute_K_pow`: `K ^ r` commutes with what `K` scales by `q ^ (2n)`.
* `QuantumGroup.SemiRestricted.iSup_eigenspace_pow`: powers of diagonalisable operators.
* `QuantumGroup.SemiRestricted.exp_mul_eq_iff`: `exp (π i g)` determines the class of `g`.
* `QuantumGroup.SemiRestricted.pow_two_mul_ne_one`: generic degrees have generic eigenvalues.
* `QuantumGroup.SemiRestricted.linearMap_eq_zero_of_pow_ne`: no maps between different degrees.
-/

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {K K' : Module.End ℂ V}

/-- If `K T K⁻¹ = c T` with `c ^ r = 1`, then `K ^ r` commutes with `T`. -/
theorem commute_K_pow (hK' : K' * K = 1) {T : Module.End ℂ V} {c : ℂ}
    (hT : K * T * K' = c • T) (hc : c ^ r = 1) : Commute (K ^ r) T := by
  have h1 : K * T = c • (T * K) := by
    have h := congrArg (· * K) hT
    simpa only [mul_assoc, hK', mul_one, smul_mul_assoc] using h
  have h2 : ∀ n : ℕ, K ^ n * T = c ^ n • (T * K ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ' K, ← pow_succ c]
  rw [Commute, SemiconjBy, h2, hc, one_smul]

/-- `(q ^ 2) ^ r = 1` and `(q⁻¹ ^ 2) ^ r = 1` at `q = exp (π i / r)`. -/
theorem rootQ_sq_pow_eq_one (hr : r ≠ 0) :
    (((rootQ r : ℂ) ^ 2) ^ r = 1) ∧ ((((rootQ r : ℂ)⁻¹) ^ 2) ^ r = 1) := by
  have h : ((rootQ r : ℂ) ^ 2) ^ r = 1 := by
    rw [← pow_mul]
    change CGP.qPow r 1 ^ (2 * r) = 1
    rw [← CGP.qPow_natCast_eq_pow, qPow_eq_one_iff hr]
    exact ⟨1, by push_cast; ring⟩
  exact ⟨h, by rw [inv_pow, inv_pow, h, inv_one]⟩

/-- The powers of a diagonalisable operator are diagonalisable. -/
theorem iSup_eigenspace_pow (hdiag : ⨆ μ : ℂ, Module.End.eigenspace K μ = ⊤) (n : ℕ) :
    ⨆ μ : ℂ, Module.End.eigenspace (K ^ n) μ = ⊤ := by
  rw [eq_top_iff, ← hdiag]
  refine iSup_le fun a v hv => Submodule.mem_iSup_of_mem (a ^ n) ?_
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, hv, map_smul, ih, smul_smul, pow_succ']

/-- `exp (π i g) = exp (π i h)` exactly when `g` and `h` have the same class in `ℂ / 2ℤ`. -/
theorem exp_mul_eq_iff (g h : ℂ) :
    Complex.exp (Real.pi * Complex.I * g) = Complex.exp (Real.pi * Complex.I * h) ↔
      (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = h := by
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  rw [Complex.exp_eq_exp_iff_exists_int, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h1 : g = h + 2 * n := mul_left_cancel₀ hpi (by linear_combination hn)
    rw [h1, zsmul_eq_mul]
    push_cast
    ring
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [zsmul_eq_mul] at hn
    have h1 : g = h - 2 * n := by linear_combination hn
    rw [h1]
    push_cast
    ring

/-- In a degree `g` that is not an integer no eigenvalue of `K` is a `2r`-th root of unity. -/
theorem pow_two_mul_ne_one {g : ℂ} (hg : ∀ a : ℤ, g ≠ a)
    (hdeg : K ^ r = Complex.exp (Real.pi * Complex.I * g) • (1 : Module.End ℂ V)) {a : ℂ} {v : V}
    (hv0 : v ≠ 0) (hv : K v = a • v) : a ^ (2 * r) ≠ 1 := by
  have hpow : (K ^ r) v = a ^ r • v :=
    Module.End.HasEigenvector.pow_apply ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩ r
  rw [hdeg, LinearMap.smul_apply, Module.End.one_apply] at hpow
  intro h1
  rw [mul_comm, pow_mul, ← smul_left_injective ℂ hv0 hpow, ← Complex.exp_nat_mul,
    Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (2 : ℂ) * (Real.pi * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  refine hg n (mul_left_cancel₀ hpi ?_)
  push_cast at hn
  linear_combination hn

/-- A linear map commuting with operators whose `n`-th powers are different scalars is zero. -/
theorem linearMap_eq_zero_of_pow_ne {L : Module.End ℂ W} {f : V →ₗ[ℂ] W}
    (hf : f ∘ₗ K = L ∘ₗ f) {n : ℕ} {c d : ℂ} (hK : K ^ n = c • (1 : Module.End ℂ V))
    (hL : L ^ n = d • (1 : Module.End ℂ W)) (hcd : c ≠ d) : f = 0 := by
  have h : ∀ m : ℕ, f ∘ₗ (K ^ m) = (L ^ m) ∘ₗ f := by
    intro m
    induction m with
    | zero => simp [Module.End.one_eq_id]
    | succ m ih =>
      rw [pow_succ, pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
        ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← pow_succ, ← pow_succ']
  refine LinearMap.ext fun v => ?_
  have h1 := LinearMap.congr_fun (h n) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hK, hL, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_smul] at h1
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
  exact h1.resolve_left (sub_ne_zero.mpr hcd)

end SemiRestricted

end QuantumGroup
