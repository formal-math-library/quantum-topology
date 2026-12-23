/-
The loops of a periodic curve in the fundamental group.
-/
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.UnitInterval

/-!
# Loops along a periodic curve

For a curve of period one on the line, the loop that runs over `m` periods is the `m`-th power of
the loop over one period.

## Main results

* `Function.Periodic.fromPath_eq_zpow`
-/

open Function Set
open scoped unitInterval

namespace Function.Periodic

variable {Y : Type*} [TopologicalSpace Y] {g : C(ℝ, Y)} {x : Y}

/-- **Running over `m` periods is the `m`-th power.** -/
theorem fromPath_eq_zpow (hg : Periodic g 1) (p : ℤ → Path x x)
    (hp : ∀ m u, p m u = g ((m : ℝ) * (u : ℝ))) (m : ℤ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p m)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p 1)) ^ m := by
  have hgm : ∀ (x : ℝ) (k : ℤ), g (x + k) = g x := fun x k => by simpa using hg.int_mul k x
  -- two runs are homotopic to one run
  have hadd : ∀ m k : ℤ, Path.Homotopic ((p m).trans (p k)) (p (m + k)) := by
    intro m k
    let φ : I → ℝ := fun u => m * min (2 * (u : ℝ)) 1 + k * max (2 * (u : ℝ) - 1) 0
    refine ⟨Path.Homotopy.symm
      { toFun := fun z => g ((1 - (z.1 : ℝ)) * (((m + k : ℤ) : ℝ) * z.2) + (z.1 : ℝ) * φ z.2)
        continuous_toFun := g.continuous.comp (by fun_prop)
        map_zero_left := fun u => ?_
        map_one_left := fun u => ?_
        prop' := fun r u hu => ?_ }⟩
    · simp [hp]
    · rw [Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs with h
      · simp [hp, φ, min_eq_left (show 2 * (u : ℝ) ≤ 1 by linarith),
          max_eq_right (show 2 * (u : ℝ) - 1 ≤ 0 by linarith)]
      · simp only [hp, φ, min_eq_right (show 1 ≤ 2 * (u : ℝ) by linarith),
          max_eq_left (show 0 ≤ 2 * (u : ℝ) - 1 by linarith), Icc.coe_one, sub_self, zero_mul,
          zero_add, one_mul, mul_one]
        rw [add_comm, hgm]
    · rw [Path.coe_toContinuousMap, hp]
      simp only [ContinuousMap.coe_mk]
      rcases hu with rfl | rfl <;> congr 1 <;> norm_num [φ]
      ring
  let f : Multiplicative ℤ →* FundamentalGroup Y x :=
    { toFun := fun k => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p k.toAdd))
      map_one' := by
        have h0 : p 0 = Path.refl x := by
          ext u
          rw [hp, ← (p 0).source, hp]
          simp
        rw [toAdd_one, h0]
        rfl
      map_mul' := fun a b => by
        rw [FundamentalGroup.mul_def, toAdd_mul, add_comm]
        exact (Quotient.sound (hadd b.toAdd a.toAdd)).symm }
  calc FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p m))
      = f (Multiplicative.ofAdd (1 : ℤ) ^ m) := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
        rfl
    _ = _ := map_zpow f _ m

end Function.Periodic
