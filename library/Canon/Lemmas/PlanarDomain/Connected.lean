/-
Connectedness of round planar regions whose holes are centred on the real axis.
-/
import Canon.Lemmas.PlanarDomain.Region
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Connectedness of round planar regions

The region `PlanarDomain.region a r`, the closed unit disc with round holes removed, is connected
when the centres of the holes lie on the real axis and the holes lie inside the disc: every point
of the region is joined to the unit circle by a vertical segment pointing away from the real
axis, which meets no hole.  This covers the disc (no hole) and the pair of pants (two holes
centred on the real axis).
-/

open Set Metric

namespace PlanarDomain

variable {ι : Type*} {a : ι → ℂ} {r : ι → ℝ}

/-- The unit circle lies in the region, when every hole lies inside the unit disc. -/
theorem sphere_subset_region (hin : ∀ i, ‖a i‖ + r i ≤ 1) : sphere (0 : ℂ) 1 ⊆ region a r := by
  intro w hw
  rw [mem_sphere_zero_iff_norm] at hw
  refine ⟨hw.le, fun i => ?_⟩
  have h := norm_sub_norm_le w (a i)
  linarith [hin i]

/-- A point of a region with holes centred on the real axis is joined to a point of the unit
circle by a segment inside the region. -/
theorem exists_segment_subset_region (hreal : ∀ i, (a i).im = 0) {z : ℂ}
    (hz : z ∈ region a r) : ∃ z' : ℂ, ‖z'‖ = 1 ∧ segment ℝ z z' ⊆ region a r := by
  have hz1 : z.re * z.re + z.im * z.im ≤ 1 := by
    have h := hz.1
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg z) h
  set s : ℝ := Real.sqrt (1 - z.re * z.re) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = 1 - z.re * z.re := Real.mul_self_sqrt (by nlinarith [mul_self_nonneg z.im])
  -- the sign of the imaginary part decides the direction of the segment
  obtain ⟨v, hv, hvy⟩ : ∃ v : ℝ, v * v = 1 - z.re * z.re ∧
      ((0 ≤ z.im ∧ z.im ≤ v) ∨ (z.im ≤ 0 ∧ v ≤ z.im)) := by
    rcases le_total 0 z.im with h | h
    · exact ⟨s, hss, Or.inl ⟨h, by nlinarith⟩⟩
    · exact ⟨-s, by nlinarith, Or.inr ⟨h, by nlinarith⟩⟩
  refine ⟨⟨z.re, v⟩, ?_, ?_⟩
  · have h : ‖(⟨z.re, v⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · rintro w ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hre : (α • z + β • (⟨z.re, v⟩ : ℂ)).re = z.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [← add_mul, hαβ, one_mul]
    have him : (α • z + β • (⟨z.re, v⟩ : ℂ)).im = α * z.im + β * v := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    set w : ℂ := α • z + β • (⟨z.re, v⟩ : ℂ) with hw
    have hα1 : α = 1 - β := by linarith
    -- the imaginary part of `w` lies between those of `z` and of the end point
    have hbound : z.im * z.im ≤ w.im * w.im ∧ w.im * w.im ≤ v * v := by
      rw [him, hα1]
      rcases hvy with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hβ1 : β ≤ 1 := by linarith
        constructor <;> nlinarith [mul_nonneg hβ (sub_nonneg.2 h1),
          mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 h1)]
      · have hβ1 : β ≤ 1 := by linarith
        constructor <;> nlinarith [mul_nonneg hβ (sub_nonneg.2 h1),
          mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 h1)]
    refine ⟨?_, fun i => ?_⟩
    · have h : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre]
        nlinarith [hbound.2]
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h
    · refine (hz.2 i).trans ?_
      have h : ‖z - a i‖ ^ 2 ≤ ‖w - a i‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hreal i, sub_zero, hre]
        linarith [hbound.1]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The closed unit disc with round holes centred on the real axis and lying inside the disc is
connected. -/
theorem isConnected_region (hreal : ∀ i, (a i).im = 0) (hin : ∀ i, ‖a i‖ + r i ≤ 1) :
    IsConnected (region a r) := by
  have hsphere := sphere_subset_region hin
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  refine ⟨⟨1, hsphere h1⟩, isPreconnected_of_forall 1 fun z hz => ?_⟩
  obtain ⟨z', hz', hseg⟩ := exists_segment_subset_region hreal hz
  refine ⟨segment ℝ z z' ∪ sphere 0 1, union_subset hseg hsphere, Or.inr h1,
    Or.inl (left_mem_segment ℝ z z'), ?_⟩
  exact IsPreconnected.union z' (right_mem_segment ℝ z z') (by simpa using hz')
    (convex_segment z z').isPreconnected
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1)

end PlanarDomain
