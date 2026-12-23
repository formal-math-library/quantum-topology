/-
Flat tubes around elliptic orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Degrees

/-!
# Flat tubes around elliptic orbits

Let a metric be flat near the closed orbits of short period of a nondegenerate Reeb field. If the
flow near such an orbit has no shear, then it turns by a constant angle in each period, and this
angle is an irrational multiple of a full turn.

## Main results

* `SeibergWitten.VortexSurface.IsFlatBelow.exists_rotation_eq`: this statement.
-/

open Complex
open scoped Manifold

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*}
  {T : ι → LinearTube e}

/-- A flat tube without shear turns by a constant irrational number. -/
theorem IsFlatBelow.exists_rotation_eq (hL : IsFlatBelow v L T) {i : ι} (hi : (T i).shear = 0) :
    ∃ ν : ℝ, Irrational (ν * (T i).period / (2 * Real.pi)) ∧
      ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0 := by
  obtain ⟨ν, hν, h⟩ | ⟨ν, c, hc, -, h⟩ := hL.exists_exp_ne_one i
  · refine ⟨ν, fun ⟨q, hq⟩ => hν q.den q.pos (exp_eq_one_iff.2 ⟨q.num, ?_⟩), h⟩
    have h1 : ν * (T i).period * q.den = q.num * (2 * Real.pi) := by
      rw [eq_div_iff Real.two_pi_pos.ne'] at hq
      rw [← hq, mul_right_comm, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num,
        Rat.cast_intCast]
    have h2 : (ν * (T i).period * q.den : ℂ) = q.num * (2 * Real.pi) := mod_cast h1
    linear_combination I * h2
  · have h1 := (h 0).2
    rw [hi, ofReal_zero, mul_zero, exp_zero, mul_one, Pi.zero_apply] at h1
    exact absurd (ofReal_eq_zero.1 h1.symm) hc.ne'

end SeibergWitten.VortexSurface
