/-
Constant series act as real numbers on a convenient space with a bounded action of formal series.
-/
import Canon.FieldTheory.ConvenientSpace
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Constant series on a convenient space

A convenient vector space may also be a module over formal series with real coefficients.  If this
action is bounded, then a constant series acts as the real number that it is: a bounded linear form
of the space turns the action of the constants on a point into an additive function of a real
variable, which is bounded near zero and hence linear.

## Main results

* `Supplements.C_smul_eq_of_isScalarlyBounded`: constant series act as real numbers.
-/

open Metric Set

namespace Supplements

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] [Module (PowerSeries ℝ) V] {φ : ι → V → ℝ}
  {S : Set V}

/-- On a convenient space with a bounded action of formal series a constant series acts as the real
number. -/
theorem C_smul_eq_of_isScalarlyBounded (h : IsConvenientOn φ S)
    (hS : ∀ c : PowerSeries ℝ, ∀ x ∈ S, c • x ∈ S)
    (hb : ∀ A, IsScalarlyBounded (fun i c => PowerSeries.coeff i c) A →
      ∀ B ⊆ S, IsScalarlyBounded φ B → IsScalarlyBounded φ (image2 (· • ·) A B))
    (r : ℝ) {x : V} (hx : x ∈ S) : PowerSeries.C r • x = r • x := by
  have key (i : ι) : φ i (PowerSeries.C r • x) = r * φ i x := by
    let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => φ i (PowerSeries.C s • x)) fun a b => by
      rw [map_add, add_smul, h.map_add i _ (hS _ x hx) _ (hS _ x hx)]
    have hA : IsScalarlyBounded (fun i (c : PowerSeries ℝ) => PowerSeries.coeff i c)
        (PowerSeries.C '' closedBall (0 : ℝ) 1) := fun n => ⟨1, by
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_closedBall, Real.dist_0_eq_abs] at hs
      show |PowerSeries.coeff n (PowerSeries.C s)| ≤ 1
      rw [PowerSeries.coeff_C]
      split_ifs
      · exact hs
      · simp⟩
    have hf : Continuous f := by
      obtain ⟨c, hc⟩ := hb _ hA {x} (singleton_subset_iff.2 hx) (fun j => ⟨|φ j x|, by simp⟩) i
      refine f.continuous_of_isBounded_nhds_zero (closedBall_mem_nhds (0 : ℝ) one_pos)
        ((isBounded_closedBall (x := (0 : ℝ)) (r := c)).subset ?_)
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_closedBall, Real.dist_0_eq_abs]
      exact hc _ ⟨_, ⟨s, hs, rfl⟩, x, rfl, rfl⟩
    have := map_real_smul f hf r 1
    simpa [f] using this
  have hsub : PowerSeries.C r • x + (-r) • x = 0 := by
    refine h.eq_zero _ (h.add_mem _ (hS _ x hx) _ (h.smul_mem _ x hx)) fun i => ?_
    rw [h.map_add i _ (hS _ x hx) _ (h.smul_mem _ x hx), key i, h.map_smul i _ x hx]
    ring
  rwa [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hsub

end Supplements
