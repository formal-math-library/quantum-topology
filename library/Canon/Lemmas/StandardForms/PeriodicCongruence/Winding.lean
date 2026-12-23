/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Analysis.SimpleCurveWinding
import Canon.Lemmas.Analysis.WindingIntegral
import Canon.Lemmas.Diagram.Raw.Marking
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Components without crossings of a diagram with a rotational symmetry

Let the rotation by `2π / q`, `q ≥ 2`, carry a plane diagram off the origin to itself.  A component
without crossings is either carried to itself, and then winds once about the origin, or it winds
zero times, and then only the multiples of `q` bring it back: there is no orbit of a size strictly
between `1` and `q`.

## Main results

* `StandardForms.PeriodicCongruence.intCast_winding_of_free`: the parity of the winding.
* `StandardForms.PeriodicCongruence.eq_or_dvd_of_iterate_perm_eq`: the orbit.
-/

open Diagram

namespace StandardForms.PeriodicCongruence

variable {k q : ℕ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {π : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} {D : PlaneDiagram k} {i : Fin k}

/-- A point of a component without crossings lies on no other component and is passed once. -/
theorem sameParam_of_free (hfree : ∀ t, D i t ∉ D.crossings) {j : Fin k} {s t : ℝ}
    (e : D j s = D i t) : SameParam j i s t := by
  by_contra hne
  exact hfree t (e ▸ D.mem_crossings e hne)

/-- A component without crossings that a rotation by `2π / d`, `d ≥ 2`, carries to itself winds
about the origin. -/
theorem winding_ne_zero_of_map (h0 : ∀ i t, D i t ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hS : ∀ x, planeToComplex (S x) =
      Complex.exp (2 * Real.pi * Complex.I / d) * planeToComplex x)
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (hmap : ∀ t, S (D i t) = D i (Φ t)) {w : ℤ}
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi,
      planeToComplex (deriv (D i) t) / planeToComplex (D i t) = w * (2 * Real.pi * Complex.I)) :
    w ≠ 0 :=
  WindingIntegral.ne_zero_of_rotation_eq (z := fun t => planeToComplex (D i t))
    (z' := fun t => planeToComplex (deriv (D i) t))
    (fun t => planeToComplex.hasFDerivAt.comp_hasDerivAt t
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt)
    (planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp)))
    (fun t e => h0 i t (planeToComplex_injective (e.trans (map_zero _).symm)))
    (fun t => congrArg planeToComplex (D.periodic i t)) hw hd hΦ
    fun t => by rw [← hS, hmap]

/-- A component without crossings that the rotation moves does not wind about the origin. -/
theorem winding_eq_zero_of_moved (hq : 2 ≤ q)
    (hR : ∀ x, planeToComplex (R x) =
      Complex.exp (2 * Real.pi * Complex.I / q) * planeToComplex x)
    (hD : ∀ i t, R (D i t) = D (π i) (φ i t)) (h0 : ∀ i t, D i t ≠ 0)
    (hfree : ∀ t, D i t ∉ D.crossings) (hπ : π i ≠ i) {w : ℤ}
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi,
      planeToComplex (deriv (D i) t) / planeToComplex (D i t) = w * (2 * Real.pi * Complex.I)) :
    w = 0 := by
  by_contra hne
  obtain ⟨s, t, e⟩ := WindingIntegral.exists_rotation_eq
    (z := fun t => planeToComplex (D i t)) (z' := fun t => planeToComplex (deriv (D i) t))
    (fun t => planeToComplex.hasFDerivAt.comp_hasDerivAt t
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt)
    (planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp)))
    (fun t e => h0 i t (planeToComplex_injective (e.trans (map_zero _).symm)))
    (fun t => congrArg planeToComplex (D.periodic i t)) hw hne
    (ζ := Complex.exp (2 * Real.pi * Complex.I / q)) (p := q) (by omega)
    (Complex.isPrimitiveRoot_exp q (by omega)).pow_eq_one
  rw [← hR, hD] at e
  exact hπ (sameParam_of_free hfree (planeToComplex_injective e)).1

/-- **The winding of a component without crossings** is odd if the rotation carries it to itself
and even otherwise. -/
theorem intCast_winding_of_free (hq : 2 ≤ q)
    (hR : ∀ x, planeToComplex (R x) =
      Complex.exp (2 * Real.pi * Complex.I / q) * planeToComplex x)
    (hD : ∀ i t, R (D i t) = D (π i) (φ i t)) (hφ : ∀ i, Continuous (φ i))
    (h0 : ∀ i t, D i t ≠ 0) (hfree : ∀ t, D i t ∉ D.crossings) {w : ℤ}
    (hw : ∫ t in (0 : ℝ)..2 * Real.pi,
      planeToComplex (deriv (D i) t) / planeToComplex (D i t) = w * (2 * Real.pi * Complex.I)) :
    (w : ZMod 2) = if π i = i then 1 else 0 := by
  split_ifs with hπ
  · have h1 := winding_ne_zero_of_map h0 hq hR (hφ i) (fun t => (hD i t).trans (by rw [hπ])) hw
    have h2 := WindingIntegral.abs_le_one_of_injective (z := fun t => planeToComplex (D i t))
      (z' := fun t => planeToComplex (deriv (D i) t))
      (fun t => planeToComplex.hasFDerivAt.comp_hasDerivAt t
        ((D.contDiff i).differentiable (by simp) t).hasDerivAt)
      (planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp)))
      (fun t e => h0 i t (planeToComplex_injective (e.trans (map_zero _).symm)))
      (fun t => congrArg planeToComplex (D.periodic i t)) hw fun s t e => by
        obtain ⟨-, m, hm⟩ := sameParam_of_free hfree (planeToComplex_injective e)
        exact ⟨m, by linarith⟩
    obtain ⟨e, e'⟩ := abs_le.1 h2
    rcases (show w = 1 ∨ w = -1 by omega) with rfl | rfl
    · exact Int.cast_one
    · decide
  · rw [winding_eq_zero_of_moved hq hR hD h0 hfree hπ hw, Int.cast_zero]

/-- **The orbit of a component without crossings** has one or `q` elements. -/
theorem eq_or_dvd_of_iterate_perm_eq (hq : 2 ≤ q)
    (hR : ∀ x, planeToComplex (R x) =
      Complex.exp (2 * Real.pi * Complex.I / q) * planeToComplex x)
    (hD : ∀ i t, R (D i t) = D (π i) (φ i t)) (hφ : ∀ i, Continuous (φ i))
    (h0 : ∀ i t, D i t ≠ 0) (hπq : π ^ q = 1) (hfree : ∀ t, D i t ∉ D.crossings) {m : ℕ}
    (hm : (⇑π)^[m] i = i) : π i = i ∨ q ∣ m := by
  refine or_iff_not_imp_left.2 fun hπ => ?_
  have hper : Function.IsPeriodicPt π q i := by
    show (⇑π)^[q] i = i
    rw [Equiv.Perm.iterate_eq_pow, hπq, Equiv.Perm.one_apply]
  obtain ⟨d, hd⟩ := hper.minimalPeriod_dvd
  set c := Function.minimalPeriod π i
  obtain rfl | hd1 := eq_or_ne d 1
  · rw [hd, mul_one]
    exact Function.IsPeriodicPt.minimalPeriod_dvd hm
  exfalso
  have hc : c ≠ 0 := fun e => by rw [e, zero_mul] at hd; omega
  have hd2 : 2 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · rw [mul_zero] at hd; omega
    · omega
  have hiter : ∀ j, ∃ Φ : ℝ → ℝ, Continuous Φ ∧
      ∀ t, (⇑R)^[j] (D i t) = D ((⇑π)^[j] i) (Φ t) := fun j => by
    induction j with
    | zero => exact ⟨id, continuous_id, fun t => rfl⟩
    | succ j ih =>
      obtain ⟨Φ, hΦ, h⟩ := ih
      exact ⟨φ ((⇑π)^[j] i) ∘ Φ, (hφ _).comp hΦ, fun t => by
        rw [Function.iterate_succ_apply', h, hD, Function.iterate_succ_apply']; rfl⟩
  have hS : ∀ (j : ℕ) x, planeToComplex ((⇑R)^[j] x) =
      Complex.exp (2 * Real.pi * Complex.I / q) ^ j * planeToComplex x := fun j x => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', hR, ih, pow_succ']
      ring
  obtain ⟨Φ, hΦ, hΦc⟩ := hiter c
  obtain ⟨w, hw⟩ := WindingIntegral.exists_int_integral_div_eq
    (z := fun t => planeToComplex (D i t)) (z' := fun t => planeToComplex (deriv (D i) t))
    (T := 2 * Real.pi)
    (fun t => planeToComplex.hasFDerivAt.comp_hasDerivAt t
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt)
    (planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp)))
    (fun t e => h0 i t (planeToComplex_injective (e.trans (map_zero _).symm)))
    (congrArg planeToComplex (by simpa using D.periodic i 0))
  refine winding_ne_zero_of_map h0 hd2 (S := (⇑R)^[c]) (fun x => ?_) hΦ (fun t => ?_) hw
    (winding_eq_zero_of_moved hq hR hD h0 hfree hπ hw)
  · rw [hS, ← Complex.exp_nat_mul]
    congr 2
    rw [hd]
    push_cast
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc
    field_simp
  · rw [hΦc, Function.isPeriodicPt_minimalPeriod π i]

end StandardForms.PeriodicCongruence
