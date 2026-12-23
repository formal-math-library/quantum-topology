/-
A domain that is not coherent.
-/
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A domain that is not coherent

In a domain every map from the ring to itself has a finitely generated kernel, but a map from a
free module of rank two may have none: so it is for the polynomials `f(x, y)` for which `f(0, y)` is
constant.

## Main results

* `CoherentRing.constantOnAxis`: that ring.
* `CoherentRing.exists_ker_not_fg`: it is not coherent.
-/

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace CoherentRing

/-- The polynomials over `ℚ` in `X` and `Y` that are constant at `Y = 0`. -/
def constantOnAxis : Subring ℚ[X][Y] :=
  (C : ℚ →+* ℚ[X]).range.comap constantCoeff

/-- A polynomial divisible by `Y` is constant at `Y = 0`. -/
theorem mul_Y_mem (p : ℚ[X][Y]) : p * Y ∈ constantOnAxis :=
  ⟨0, by simp⟩

/-- The kernel of `(a, b) ↦ Y a - X Y b` on pairs of such polynomials is not finitely generated. -/
theorem exists_ker_not_fg :
    ∃ φ : (Fin 2 → constantOnAxis) →ₗ[constantOnAxis] constantOnAxis,
      ¬ (LinearMap.ker φ).FG := by
  let x : ℚ[X][Y] := C X
  let φ : (Fin 2 → constantOnAxis) →ₗ[constantOnAxis] constantOnAxis :=
    Fintype.linearCombination constantOnAxis ![⟨1 * Y, mul_Y_mem 1⟩, ⟨-x * Y, mul_Y_mem _⟩]
  have hφ : ∀ w, w ∈ LinearMap.ker φ ↔ (w 0 : ℚ[X][Y]) = x * (w 1 : ℚ[X][Y]) := fun w => by
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    simp only [φ, Fintype.linearCombination_apply, Fin.sum_univ_two, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Subring.coe_add, Subring.coe_mul, one_mul,
      ZeroMemClass.coe_zero]
    rw [show (w 0 : ℚ[X][Y]) * Y + (w 1 : ℚ[X][Y]) * (-x * Y) =
      ((w 0 : ℚ[X][Y]) - x * (w 1 : ℚ[X][Y])) * Y by ring, mul_eq_zero,
      or_iff_left X_ne_zero, sub_eq_zero]
  have h0 : ∀ w ∈ LinearMap.ker φ, (w 1 : ℚ[X][Y]).coeff 0 = 0 := fun w hw => by
    obtain ⟨a, ha⟩ := (w 0).2
    obtain ⟨b, hb⟩ := (w 1).2
    have h := congrArg (fun p : ℚ[X][Y] => p.coeff 0) ((hφ w).1 hw)
    simp only [x, mul_coeff_zero, coeff_C_zero] at h
    replace ha : C a = (w 0 : ℚ[X][Y]).coeff 0 := ha
    replace hb : C b = (w 1 : ℚ[X][Y]).coeff 0 := hb
    rw [← ha, ← hb] at h
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) h
    simp only [coeff_C_succ, coeff_X_mul, coeff_C_zero] at h1
    rw [← hb, ← h1, C_0]
  refine ⟨φ, ?_⟩
  rintro ⟨s, hs⟩
  let T := Submodule.span ℚ ((fun w : Fin 2 → constantOnAxis => (w 1 : ℚ[X][Y]).coeff 1) '' s)
  have key : ∀ w ∈ LinearMap.ker φ, (w 1 : ℚ[X][Y]).coeff 1 ∈ T := by
    intro w hw
    refine (Submodule.span_induction
      (p := fun w _ => (w 1 : ℚ[X][Y]).coeff 0 = 0 ∧ (w 1 : ℚ[X][Y]).coeff 1 ∈ T)
      (fun w hw => ⟨h0 w (hs ▸ Submodule.subset_span hw), Submodule.subset_span ⟨w, hw, rfl⟩⟩)
      (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) (hs ▸ hw)).2
    · exact ⟨by simp [ha.1, hb.1], by simpa using T.add_mem ha.2 hb.2⟩
    · obtain ⟨d, hd⟩ := c.2
      replace hd : C d = (c : ℚ[X][Y]).coeff 0 := hd
      rw [show ((c • a) 1 : ℚ[X][Y]) = c * a 1 from rfl, mul_coeff_zero, ha.1, mul_zero,
        mul_coeff_one, ha.1, mul_zero, add_zero, ← hd, ← smul_eq_C_mul]
      exact ⟨rfl, T.smul_mem _ ha.2⟩
  refine Polynomial.not_finite (R := ℚ) ⟨(eq_top_iff.2 fun q _ => ?_ : T = ⊤) ▸
    Submodule.fg_span (s.finite_toSet.image _)⟩
  have h := key ![⟨x * C q * Y, mul_Y_mem _⟩, ⟨C q * Y, mul_Y_mem _⟩]
    ((hφ _).2 (by simp [mul_assoc]))
  simpa using h

end CoherentRing

end
