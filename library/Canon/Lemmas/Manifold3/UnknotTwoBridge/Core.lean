/-
An unknot of the 3-sphere that meets the equatorial 2-sphere four times, and the four discs that
push it into that sphere off the two great circles of a diagram with two basepoints.
-/
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Crossing charts turned by a quarter

* `Manifold3.IsCrossingChart.exists_swap`: a crossing chart for the sets `A` and `B`, turned by a
  quarter, is a crossing chart for `B` and `A`.
* `Manifold3.UnknotTwoBridge.eq_of_sin_eq_sin`: the sine is injective on the numbers between `-1`
  and `1`.
-/

noncomputable section

namespace Manifold3

open Set Metric Topology

open scoped Manifold RealInnerProductSpace ContDiff

/-! ### Exchanging the two families of circles -/

section Exchange

variable {M : Type*} [TopologicalSpace M]

/-- A crossing chart for the sets `A` and `B`, turned by a quarter, is a crossing chart for `B`
and `A`. -/
theorem IsCrossingChart.exists_swap {S A B : Set M} {p : M} {c : OpenPartialHomeomorph S ℂ}
    (hc : IsCrossingChart S A B p c) : ∃ c', IsCrossingChart S B A p c' := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hball : ∀ z : ℂ, Complex.I⁻¹ * z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_I, inv_one,
      one_mul]
  refine ⟨c.transHomeomorph (Homeomorph.mulLeft₀ Complex.I hI), ?_, ?_, fun z hz => ?_⟩
  · ext z
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage, hc.1]
    exact hball z
  · change ((c.symm (Complex.I⁻¹ * 0) : S) : M) = p
    rw [mul_zero]
    exact hc.2.1
  · have h := hc.2.2 (Complex.I⁻¹ * z) ((hball z).2 hz)
    have hre : (Complex.I⁻¹ * z).re = z.im := by simp
    have him : (Complex.I⁻¹ * z).im = -z.re := by simp
    rw [hre, him, neg_eq_zero] at h
    exact ⟨h.2, h.1⟩

end Exchange

namespace UnknotTwoBridge

/-! ### Sines and cosines of numbers between `-1` and `1` -/

/-- The sine is injective on the numbers between `-1` and `1`. -/
theorem eq_of_sin_eq_sin {d e : ℝ} (hd : |d| ≤ 1) (he : |e| ≤ 1) (h : Real.sin d = Real.sin e) :
    d = e := by
  have h1 := abs_le.1 hd
  have h2 := abs_le.1 he
  exact Real.injOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ h

end UnknotTwoBridge

end Manifold3

end
