/-
A one-dimensional module of the unrolled quantum group of `sl(2)` that is not a weight module.
-/
import Canon.QuantumGroup.UnrolledWeight
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.Lemmas.CGP.Scalars

/-!
# The sign module of the unrolled quantum group of `sl(2)`

The unrolled quantum group has a homomorphism to the ground field that sends `E`, `F` and `H` to
`0` and `K`, `K⁻¹` to `-1`.  The one-dimensional module it defines is not a weight module: `H`
acts by zero, so `K` would have to act as `q ^ 0 = 1`.

## Main definitions

* `QuantumGroup.UnrolledSl2.signChar r`: the homomorphism, at `q = exp (π i / r)`.
* `QuantumGroup.UnrolledSl2.signRep r`: the module of dimension one on which the algebra acts
  through it.

## Main statements

* `QuantumGroup.UnrolledSl2.not_isWeightModule_signRep`: it is not a weight module.
-/

namespace QuantumGroup

namespace UnrolledSl2

/-- The homomorphism from the unrolled quantum group at `q = exp (π i / r)` to `ℂ` with
`E, F, H ↦ 0` and `K, K⁻¹ ↦ -1`. -/
noncomputable def signChar (r : ℕ) : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] ℂ :=
  lift 0 0 (-1) (-1) 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)

/-- `signChar` sends `E` to `0`. -/
@[simp] theorem signChar_E (r : ℕ) : signChar r E = 0 := lift_E ..

/-- `signChar` sends `F` to `0`. -/
@[simp] theorem signChar_F (r : ℕ) : signChar r F = 0 := lift_F ..

/-- `signChar` sends `K` to `-1`. -/
@[simp] theorem signChar_K (r : ℕ) : signChar r K = -1 := lift_K ..

/-- `signChar` sends `K⁻¹` to `-1`. -/
@[simp] theorem signChar_Kinv (r : ℕ) : signChar r Kinv = -1 := lift_Kinv ..

/-- `signChar` sends `H` to `0`. -/
@[simp] theorem signChar_H (r : ℕ) : signChar r H = 0 := lift_H ..

/-- The sign module: the one-dimensional module `ℂ` on which the unrolled quantum group acts
through `signChar`, so that `E`, `F` and `H` act by zero and `K` by `-1`. -/
noncomputable def signRep (r : ℕ) : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) where
  V := ℂ
  ρ := (Algebra.lmul ℂ ℂ).comp (signChar r)

/-- An element acts on the sign module as multiplication by its image under `signChar`. -/
theorem signRep_rho_apply (r : ℕ) (x : UnrolledSl2 ℂ (rootQ r)) (c : ℂ) :
    (signRep r).ρ x c = signChar r x * c :=
  rfl

/-- The sign module is not a weight module: `H` kills `1` and `K` sends it to `-1`, not to
`q ^ 0 • 1 = 1`. -/
theorem not_isWeightModule_signRep (r : ℕ) : ¬ isWeightModule r (signRep r) := by
  intro h
  have h0 : (signRep r).ρ H (1 : ℂ) = (0 : ℂ) • (1 : ℂ) := by
    rw [signRep_rho_apply, signChar_H, zero_mul, zero_smul]
  have h1 : (signRep r).ρ K (1 : ℂ) = CGP.qPow r 0 • (1 : ℂ) := h.2.1 0 (1 : ℂ) h0
  rw [signRep_rho_apply, signChar_K, CGP.qPow_zero_eq_one] at h1
  have h2 : (-1 : ℂ) * 1 = 1 * 1 := h1
  norm_num at h2

end UnrolledSl2

end QuantumGroup
