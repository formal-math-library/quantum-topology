/-
The torus knot and the curve of type `(p, q)` on the Clifford torus.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.CliffordCurves

/-!
# Torus knots as curves on the Clifford torus

The torus knot `Knot.torusKnot p q h` is parametrised by a real angle, for coprime `p` and `q`. The
curve `Knot.cliffordCurve p q` is a map of the unit circle, for all integers `p` and `q`. The first
is the second in the angle coordinate, and the second is a simple closed curve exactly when `p` and
`q` are coprime, so the torus knots are the simple ones among the curves.

* `SharedLemmasB.torusKnot_apply_eq_cliffordCurve`: the parametrisations agree.
* `SharedLemmasB.cliffordCurve_injective_iff`: the curve is simple exactly when there is a torus knot.
-/

open Knot

namespace SharedLemmasB

/-- The torus knot `T(p, q)` at the angle `t` is the point of the curve of type `(p, q)` at
`e^{it}`. -/
theorem torusKnot_apply_eq_cliffordCurve (p q : ℤ) (h : Int.gcd p q = 1) (i : Fin 1) (t : ℝ) :
    torusKnot p q h i t = cliffordCurve p q (Circle.exp t) := by
  apply Subtype.ext
  rw [coe_cliffordCurve_exp]
  change torusCurve p q 0 t = _
  simp [torusCurve, h]

/-- The curve of type `(p, q)` is simple exactly when `p` and `q` are coprime, that is, when the
torus knot `T(p, q)` is defined. -/
theorem cliffordCurve_injective_iff (p q : ℤ) :
    Function.Injective (cliffordCurve p q) ↔ Int.gcd p q = 1 := by
  refine ⟨fun h => ?_, fun h => cliffordCurve_injective (Int.isCoprime_iff_gcd_eq_one.2 h)⟩
  have h1 : ∀ ζ : Circle, ζ ^ Int.gcd p q = 1 → ζ = 1 := fun ζ hζ => h <| by
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left p q
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right p q
    have hp : ζ ^ p = 1 := by rw [ha, zpow_mul, zpow_natCast, hζ, one_zpow]
    have hq : ζ ^ q = 1 := by rw [hb, zpow_mul, zpow_natCast, hζ, one_zpow]
    simp only [cliffordCurve, hp, hq, one_zpow]
  rcases Nat.eq_zero_or_pos (Int.gcd p q) with h0 | hpos
  · have h2 := congrArg (fun z : Circle => (z : ℂ).re) (h1 (-1) (by rw [h0, pow_zero]))
    norm_num at h2
  · have hd : (0 : ℝ) < Int.gcd p q := by exact_mod_cast hpos
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (h1 (Circle.exp (2 * Real.pi / Int.gcd p q)) (by
      rw [← zpow_natCast, ← Circle.exp_intCast_mul, Circle.exp_eq_one]
      exact ⟨1, by push_cast; field_simp⟩))
    have h2 : (1 : ℝ) = n * Int.gcd p q := by
      rw [div_eq_iff hd.ne'] at hn
      have h3 : 2 * Real.pi * (1 - n * Int.gcd p q) = 0 := by linarith
      linarith [(mul_eq_zero.1 h3).resolve_left (by positivity)]
    exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 ⟨n, by rw [mul_comm]; exact_mod_cast h2⟩)

end SharedLemmasB
