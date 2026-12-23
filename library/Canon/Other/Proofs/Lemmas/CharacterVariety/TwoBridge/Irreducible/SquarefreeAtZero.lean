import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.RelationSquare
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The square root of the trace at a slope has simple roots at `c = 0`

At `c = 0` the trace at a slope `(a, b)` is `±` the Chebyshev polynomial of index `a`. By its
differential equation this polynomial is nowhere `±2` to the third order, so for odd `a` the
linear form of the abelian characters times the square root has simple roots there.

## Main results

* `Canon.CharacterVariety.IsSquareRoot.squarefree_abelianForm_mul`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- Where the first two derivatives of a Chebyshev polynomial vanish, so does the polynomial. -/
theorem eval_chebyshevC_eq_zero_of_derivative {a : ℤ} (ha : a ≠ 0) {z : ℂ}
    (h₁ : (derivative (Chebyshev.C ℂ a)).eval z = 0)
    (h₂ : (derivative (derivative (Chebyshev.C ℂ a))).eval z = 0) :
    (Chebyshev.C ℂ a).eval z = 0 := by
  have hode := congrArg (eval (2⁻¹ * z))
    (Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℂ) a)
  rw [Chebyshev.C_eq_two_mul_T_comp_half_mul_X, invOf_eq_inv] at h₁ h₂ ⊢
  simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_comp, derivative_C,
    derivative_X, mul_one, eval_mul, eval_comp, eval_ofNat, eval_C, eval_X, mul_eq_zero,
    inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h₁ h₂ ⊢
  simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_intCast,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h₁, h₂, mul_zero,
    zero_sub, zero_eq_neg, mul_eq_zero, pow_eq_zero_iff two_ne_zero, Int.cast_eq_zero, ha,
    false_or] at hode
  exact hode

/-- The evaluation at `c = 0` with complex coefficients. -/
def evalAtZero : ℤ[X] →+* ℂ := (Int.castRingHom ℂ).comp (evalRingHom 0)

theorem IsSquareRoot.squarefree_abelianForm_mul {v : ℤ × ℤ} {f Φ : ℤ[X][X]}
    (hΦ : IsSquareRoot v f Φ) (h : IsSlopeTrace v f) :
    Squarefree ((abelianForm v.2 * Φ).map evalAtZero) := by
  have ha : v.1 ≠ 0 := fun h0 => by simpa [h0] using hΦ.natDegree_eq
  obtain ⟨ε, hε⟩ := hΦ.sub_two
  set L := (abelianForm v.2).map evalAtZero with hL
  set G := (abelianForm v.2 * Φ).map evalAtZero with hG
  obtain ⟨s, hs⟩ : ∃ s : ℂ, f.map evalAtZero = C s * Chebyshev.C ℂ v.1 :=
    ⟨(((v.1 + v.2 + 1).negOnePow : ℤ) : ℂ), by
      rw [evalAtZero, ← Polynomial.map_map, h.map_eval_zero, Polynomial.map_mul, map_C,
        Chebyshev.map_C, eq_intCast]⟩
  have hLd : L.natDegree ≤ 1 := natDegree_map_le.trans (natDegree_abelianForm _).1.le
  have hL0 : L ≠ 0 := by
    rw [hL, ← leadingCoeff_ne_zero, leadingCoeff_map_of_leadingCoeff_ne_zero] <;>
      rw [(natDegree_abelianForm _).2] <;> split_ifs <;> simp [evalAtZero]
  have hG0 : G ≠ 0 := by
    rw [hG, Polynomial.map_mul]
    exact mul_ne_zero hL0 (hΦ.monic.map _).ne_zero
  have hPG : (C s * Chebyshev.C ℂ v.1 - 2) * L = C ((ε : ℤ) : ℂ) * G ^ 2 := by
    rw [← hs, hL, hG, ← Polynomial.map_ofNat evalAtZero 2, ← Polynomial.map_sub, hε]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, evalAtZero, RingHom.comp_apply,
      coe_evalRingHom, Int.coe_castRingHom, eval_C]
    ring
  set P := C s * Chebyshev.C ℂ v.1 - 2
  intro q hq
  by_contra hqu
  have hq0 : q ≠ 0 := fun h0 => by simp [h0, hG0] at hq
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q fun hd => hqu (isUnit_iff_degree_eq_zero.2 hd)
  have h2 : 2 ≤ G.rootMultiplicity z := by
    rw [le_rootMultiplicity_iff hG0, sq]
    exact (mul_dvd_mul (dvd_iff_isRoot.2 hz) (dvd_iff_isRoot.2 hz)).trans hq
  have hP0 : P ≠ 0 := fun h0 => by
    rw [h0, zero_mul, eq_comm] at hPG
    simp [hG0] at hPG
  have h4 : 4 ≤ P.rootMultiplicity z + L.rootMultiplicity z := by
    rw [← rootMultiplicity_mul (mul_ne_zero hP0 hL0), le_rootMultiplicity_iff (mul_ne_zero hP0 hL0),
      hPG]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact pow_dvd_pow_of_dvd ((le_rootMultiplicity_iff hG0).1 h2) 2
  have hL1 : L.rootMultiplicity z ≤ 1 := by
    refine le_trans ?_ hLd
    have := natDegree_le_of_dvd (pow_rootMultiplicity_dvd L z) hL0
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hd : ∀ n < 3, (derivative^[n] P).IsRoot z := fun n hn =>
    isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  have e0 := hd 0 (by omega)
  have e1 := hd 1 (by omega)
  have e2 := hd 2 (by omega)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, IsRoot.def,
    P, derivative_sub, derivative_C_mul, derivative_ofNat, sub_zero, eval_sub, eval_mul, eval_C,
    eval_ofNat] at e0 e1 e2
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at e0
  rw [eval_chebyshevC_eq_zero_of_derivative ha ((mul_eq_zero.1 e1).resolve_left hs0)
    ((mul_eq_zero.1 e2).resolve_left hs0)] at e0
  simp at e0

end Canon.CharacterVariety

end
