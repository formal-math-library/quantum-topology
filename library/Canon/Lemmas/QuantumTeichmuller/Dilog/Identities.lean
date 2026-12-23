import Canon.Lemmas.Analysis.WeylSystem.Folded
import Canon.StateIntegral.FockGoncharovLine

/-!
# Dilogarithm identities of two generators of a Weyl system

The quantum dilogarithm `Φ^ħ` of Fock and Goncharov on the line has modulus one and satisfies an
inversion formula. For two generators with `[x(u), x(v)] = ± 2πiħ` either `Φ^ħ` or its inverse
satisfies the pentagon and, with the parameters `ħ/2`, `ħ/3` at the second vector, the identities
of types `B₂` and `G₂`.

## Main results

* `QuantumTeichmuller.fockGoncharovPhiLine_mul_neg`: inversion.
* `QuantumTeichmuller.pentagon`, `QuantumTeichmuller.hexagon`, `QuantumTeichmuller.octagon`:
  the identities for both orientations.
-/

open scoped BoundedContinuousFunction Real ComplexConjugate
open StateIntegral Complex

noncomputable section

namespace QuantumTeichmuller

variable {ħ : ℝ}

/-- The two forms of Fock and Goncharov's function agree. -/
theorem fgPhi_eq {b : ℝ} (hb : 0 < b) : fgPhi hb = fockGoncharovPhiLine (b ^ 2) := by
  ext x
  simp [fgPhi, fockGoncharovPhiLine, faddeevPhiLine, Real.sqrt_sq hb.le, hb.ne', phiReal_apply,
    div_eq_inv_mul]

/-- `Φ^ħ` has modulus one on the line. -/
theorem norm_fockGoncharovPhiLine (hħ : 0 < ħ) (x : ℝ) : ‖fockGoncharovPhiLine ħ x‖ = 1 := by
  simpa [fockGoncharovPhiLine, faddeevPhiLine, (Real.sqrt_pos.2 hħ).ne'] using
    norm_faddeevPhi_real (Real.sqrt_pos.2 hħ) (x / (2 * π * Real.sqrt ħ))

/-- **Inversion**: `Φ^ħ(x) Φ^ħ(-x)` is a multiple of `exp (-i x² / 4πħ)`. -/
theorem fockGoncharovPhiLine_mul_neg (hħ : 0 < ħ) :
    ∃ c : ℂ, ∀ x : ℝ, fockGoncharovPhiLine ħ x * fockGoncharovPhiLine ħ (-x) =
      c * exp ((-(4 * π * ħ)⁻¹ * x ^ 2 : ℝ) * I) := by
  have hb := Real.sqrt_pos.2 hħ
  refine ⟨conj (faddeevPhi (Real.sqrt ħ) 0 ^ 2), fun x => ?_⟩
  set y := (2 * π * Real.sqrt ħ)⁻¹ * x with hy
  have h := DFunLike.congr_fun (phiReal_mul_reflect hb) y
  simp only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.compContinuous_apply,
    BoundedContinuousFunction.coe_smul, phiReal_apply, ContinuousMap.coe_mk, phiGaussian_apply,
    smul_eq_mul] at h
  rw [neg_one_mul] at h
  have hval : ∀ z, fockGoncharovPhiLine ħ z =
      conj (faddeevPhi (Real.sqrt ħ) (((2 * π * Real.sqrt ħ)⁻¹ * z : ℝ) : ℂ)) := fun z => by
    simp [fockGoncharovPhiLine, faddeevPhiLine, hb.ne', div_eq_inv_mul]
  rw [hval, hval, mul_neg, ← hy, ← map_mul, h, map_mul, ← exp_conj]
  congr 2
  rw [map_mul, conj_ofReal, conj_I, mul_neg, ← neg_mul, ← ofReal_neg]
  congr 2
  rw [hy, mul_pow, inv_pow, mul_pow, mul_pow, Real.sq_sqrt hħ.le]
  field_simp
  ring

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ω : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H}
  (hW : WeylSystem ω W) (hħ : 0 < ħ) {u v : E}

include hW hħ

/-- **The pentagon** of `1 / Φ^ħ` for `ω(u, v) = -2πħ` and of `Φ^ħ` for `ω(u, v) = 2πħ`. -/
theorem pentagon {φ : ℝ →ᵇ ℂ}
    (h : (ω u v = -(2 * π * ħ) ∧ φ = star (fockGoncharovPhiLine ħ)) ∨
      (ω u v = 2 * π * ħ ∧ φ = fockGoncharovPhiLine ħ)) :
    (hW.group u).calculus φ * (hW.group v).calculus φ =
      (hW.group v).calculus φ * (hW.group (u + v)).calculus φ * (hW.group u).calculus φ := by
  have hb := Real.sqrt_pos.2 hħ
  have e1 : fgPhi hb = fockGoncharovPhiLine ħ := by rw [fgPhi_eq, Real.sq_sqrt hħ.le]
  rcases h with ⟨huv, rfl⟩ | ⟨huv, rfl⟩
  · have e := congrArg star (hW.pentagon_fg hb (u := u) (v := v)
      (by rw [huv, Real.sq_sqrt hħ.le]))
    simpa [e1, ← map_star, mul_assoc] using e
  · have e := hW.pentagon_fg hb (u := v) (v := u)
      (by rw [hW.form_swap u v, huv, Real.sq_sqrt hħ.le])
    simpa [e1, add_comm v u] using e

/-- **The identity of type `B₂`** with the parameters `ħ` at `u` and `ħ / 2` at `v`. -/
theorem hexagon {φ φ' : ℝ →ᵇ ℂ}
    (h : (ω u v = -(2 * π * ħ) ∧ φ = star (fockGoncharovPhiLine ħ) ∧
        φ' = star (fockGoncharovPhiLine (ħ / 2))) ∨
      (ω u v = 2 * π * ħ ∧ φ = fockGoncharovPhiLine ħ ∧ φ' = fockGoncharovPhiLine (ħ / 2))) :
    (hW.group u).calculus φ * (hW.group v).calculus φ' =
      (hW.group v).calculus φ' * (hW.group (u + (2 : ℝ) • v)).calculus φ *
        (hW.group (u + v)).calculus φ' * (hW.group u).calculus φ := by
  have hb := Real.sqrt_pos.2 hħ
  have e1 : fgPhi hb = fockGoncharovPhiLine ħ := by rw [fgPhi_eq, Real.sq_sqrt hħ.le]
  have e2 : fgPhi (div_pos hb (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))) =
      fockGoncharovPhiLine (ħ / 2) := by
    rw [fgPhi_eq, div_pow, Real.sq_sqrt hħ.le, Real.sq_sqrt zero_le_two]
  rcases h with ⟨huv, rfl, rfl⟩ | ⟨huv, rfl, rfl⟩
  · have e := congrArg star (hW.folded_two_fg hb (u := u) (v := v)
      (by rw [huv, Real.sq_sqrt hħ.le]))
    simpa [e1, e2, ← map_star, mul_assoc] using e
  · have e := hW.folded_two_fg' hb (u := v) (v := u)
      (by rw [hW.form_swap u v, huv, Real.sq_sqrt hħ.le])
    simpa [e1, e2, mul_assoc, add_comm v u, add_comm ((2 : ℝ) • v) u] using e

/-- **The identity of type `G₂`** with the parameters `ħ` at `u` and `ħ / 3` at `v`. -/
theorem octagon {φ φ' : ℝ →ᵇ ℂ}
    (h : (ω u v = -(2 * π * ħ) ∧ φ = star (fockGoncharovPhiLine ħ) ∧
        φ' = star (fockGoncharovPhiLine (ħ / 3))) ∨
      (ω u v = 2 * π * ħ ∧ φ = fockGoncharovPhiLine ħ ∧ φ' = fockGoncharovPhiLine (ħ / 3))) :
    (hW.group u).calculus φ * (hW.group v).calculus φ' =
      (hW.group v).calculus φ' * (hW.group (u + (3 : ℝ) • v)).calculus φ *
        (hW.group (u + (2 : ℝ) • v)).calculus φ' *
          (hW.group ((2 : ℝ) • u + (3 : ℝ) • v)).calculus φ *
            (hW.group (u + v)).calculus φ' * (hW.group u).calculus φ := by
  have hb := Real.sqrt_pos.2 hħ
  have e1 : fgPhi hb = fockGoncharovPhiLine ħ := by rw [fgPhi_eq, Real.sq_sqrt hħ.le]
  have e2 : fgPhi (div_pos hb (Real.sqrt_pos.2 (three_pos : (0 : ℝ) < 3))) =
      fockGoncharovPhiLine (ħ / 3) := by
    rw [fgPhi_eq, div_pow, Real.sq_sqrt hħ.le, Real.sq_sqrt zero_le_three]
  rcases h with ⟨huv, rfl, rfl⟩ | ⟨huv, rfl, rfl⟩
  · have e := congrArg star (hW.folded_three_fg hb (u := u) (v := v)
      (by rw [huv, Real.sq_sqrt hħ.le]))
    simpa [e1, e2, ← map_star, mul_assoc] using e
  · have e := hW.folded_three_fg' hb (u := v) (v := u)
      (by rw [hW.form_swap u v, huv, Real.sq_sqrt hħ.le])
    simpa [e1, e2, mul_assoc, add_comm v u, add_comm ((2 : ℝ) • v) u,
      add_comm ((3 : ℝ) • v) u, add_comm ((3 : ℝ) • v) ((2 : ℝ) • u)] using e

end QuantumTeichmuller
