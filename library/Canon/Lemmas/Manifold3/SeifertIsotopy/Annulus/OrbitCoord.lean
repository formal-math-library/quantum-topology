/-
The orbit invariant of the boundary torus of a fibred solid torus.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Manifold3.SeifertFibred

/-!
# The invariant of the orbits in a fibred solid torus

Off the core a fibre of type `(p, q)` is determined by its distance from the core and the value of
`u ^ q * v ^ (-p)` in the polar coordinates `u` of the disc and `v` of the circle.

## Main results

* `Manifold3.SeifertIsotopy.fibredSolidTorus_iff_orbitCoord`
-/

noncomputable section

open Set Function Topology Metric Real

namespace Manifold3.SeifertIsotopy

/-- The invariant of the orbits of type `(p, q)` on the torus. -/
def orbitCoord (p q : ℤ) (x : Circle × Circle) : Circle := x.1 ^ q * x.2 ^ (-p)

/-- The orbits of type `(p, q)` on the torus are the level sets of `orbitCoord p q`. -/
theorem orbit_iff {p q m n : ℤ} (hmn : m * p + n * q = 1) (x y : Circle × Circle) :
    (∃ θ : Circle, y.1 = θ ^ p * x.1 ∧ y.2 = θ ^ q * x.2) ↔
      orbitCoord p q x = orbitCoord p q y := by
  constructor
  · rintro ⟨θ, h1, h2⟩
    simp only [orbitCoord, h1, h2, mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add, show p * q + q * -p = 0 by ring, zpow_zero, one_mul]
  · intro h
    let d : Circle × Circle := (y.1 / x.1, y.2 / x.2)
    have hd : d.1 ^ q = d.2 ^ p := by
      have h' : x.1 ^ q * (x.2 ^ p)⁻¹ = y.1 ^ q * (y.2 ^ p)⁻¹ := by
        simpa [orbitCoord, zpow_neg] using h
      show (y.1 / x.1) ^ q = (y.2 / x.2) ^ p
      rw [div_zpow, div_zpow, div_eq_div_iff_mul_eq_mul]
      rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq] at h'
      rw [mul_comm (y.2 ^ p)]
      exact h'.symm
    refine ⟨d.1 ^ m * d.2 ^ n, ?_, ?_⟩
    · rw [mul_zpow, ← zpow_mul, ← zpow_mul d.2, mul_comm n p, zpow_mul d.2, ← hd, ← zpow_mul,
        ← zpow_add, show m * p + q * n = 1 by linarith, zpow_one]
      exact (div_mul_cancel _ _).symm
    · rw [mul_zpow, ← zpow_mul, ← zpow_mul d.2, mul_comm m q, zpow_mul d.1, hd, ← zpow_mul,
        ← zpow_add, show p * m + n * q = 1 by linarith, zpow_one]
      exact (div_mul_cancel _ _).symm

/-- Off the core two points are on one fibre of type `(p, q)` when their distances from the core
and the invariants of their orbits agree. -/
theorem fibredSolidTorus_iff_orbitCoord {p q m n : ℤ} (hmn : m * p + n * q = 1)
    {x y : closedBall (0 : ℂ) 1 × Circle} (hx : (x.1 : ℂ) ≠ 0) :
    fibredSolidTorus p q x y ↔ ‖(y.1 : ℂ)‖ = ‖(x.1 : ℂ)‖ ∧
      orbitCoord p q (Jordan.dir x.1, x.2) = orbitCoord p q (Jordan.dir y.1, y.2) := by
  have hr : (‖(x.1 : ℂ)‖ : ℂ) ≠ 0 := by simpa using hx
  constructor
  · rintro ⟨θ, h1, h2⟩
    have hn : ‖(y.1 : ℂ)‖ = ‖(x.1 : ℂ)‖ := by rw [h1]; simp [Circle.norm_coe]
    refine ⟨hn, (orbit_iff hmn (Jordan.dir x.1, x.2) (Jordan.dir y.1, y.2)).1 ⟨θ, ?_, h2⟩⟩
    have hy : (y.1 : ℂ) ≠ 0 := by rwa [← norm_ne_zero_iff, hn, norm_ne_zero_iff]
    refine Circle.ext (mul_left_cancel₀ hr ?_)
    have h3 := Jordan.norm_mul_dir hy
    rw [hn] at h3
    rw [h3, h1, Circle.coe_mul]
    conv_lhs => rw [← Jordan.norm_mul_dir hx]
    ring
  · rintro ⟨hn, h⟩
    obtain ⟨θ, h1, h2⟩ := (orbit_iff hmn _ _).2 h
    have hy : (y.1 : ℂ) ≠ 0 := by rwa [← norm_ne_zero_iff, hn, norm_ne_zero_iff]
    refine ⟨θ, ?_, h2⟩
    have h1' := congrArg (fun c : Circle => (‖(x.1 : ℂ)‖ : ℂ) * c) h1
    have h3 := Jordan.norm_mul_dir hy
    rw [hn] at h3
    simp only [Circle.coe_mul] at h1'
    rw [h3] at h1'
    rw [h1', mul_left_comm, Jordan.norm_mul_dir hx]

end Manifold3.SeifertIsotopy

end
