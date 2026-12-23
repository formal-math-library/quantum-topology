import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Completion
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationCuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.DevelopedEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.SurgeryPath
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation

/-!
# Developed structures for surgery on the figure-eight knot

For a coprime pair `(p, q)` that is not exceptional the shapes with `p u + 2 q v = 2π i`, reached
from the regular ones along a segment, give a developing pair of the figure-eight group whose end
is exact and has the coefficient `(p, q)` in the frame of the truncation.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.exists_isDevelopedEnds`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open EisensteinInt DeformedEnd
open scoped QuadraticAlgebra

/-- The segment from the regular pair to that of `v`. -/
def pathParameter (v : ℂ) (t : ℝ) : ℂ := ((max 0 (min 1 t) : ℝ) : ℂ) * v

/-- The pairs along the segment to a point of the strip other than zero form an end path. -/
theorem isEndPath_pathParameter {v : ℂ} (hv : v ∈ strip) (h0 : v ≠ 0) :
    Parameters.IsEndPath (fun t => Parameters.ofStrip (pathParameter v t))
      (fun t => meridian (pathParameter v t)) (fun t => 2 * pathParameter v t) := by
  have hmem : ∀ t, pathParameter v t ∈ strip := fun t => by
    have := starConvex_zero_iff.1 starConvex_strip hv (le_max_left (0 : ℝ) (min 1 t))
      (max_le zero_le_one (min_le_left _ _))
    simpa [pathParameter, Complex.real_smul] using this
  have hc : Continuous (pathParameter v) := by unfold pathParameter; fun_prop
  have hmer : Continuous fun t => meridian (pathParameter v t) :=
    continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := meridian) (differentiableAt_meridian (hmem t)).continuousAt
        hc.continuousAt
  have hshape : Continuous fun t => shape (pathParameter v t) :=
    continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := shape) (differentiableAt_shape (hmem t)).continuousAt hc.continuousAt
  have hexp : Continuous fun t => Complex.exp (meridian (pathParameter v t) / 2) := by fun_prop
  refine ⟨fun t => Parameters.isPositive_ofStrip (hmem t), hexp,
    (continuous_const.sub (hexp.pow 2)).sub hshape, hmer, continuous_const.mul hc, fun t => rfl,
    fun t => Parameters.longitudeLift_ofStrip (hmem t), fun t ht => ?_, fun t ht => ?_⟩
  · have hz : pathParameter v t = 0 := by
      simp [pathParameter, min_eq_right (ht.trans zero_le_one), ht]
    simp [hz, Parameters.ofStrip_zero, meridian_zero]
  · refine Parameters.exp_meridian_ne_one (hmem t) (mul_ne_zero ?_ h0)
    exact_mod_cast (lt_max_of_lt_right (lt_min one_pos ht) : (0 : ℝ) < max 0 (min 1 t)).ne'

/-- **Developed structures for surgery.** For coprime `p`, `q` with `q ≠ 0`, `|p| ≠ 4 |q|`, and
`|p| ≥ 5` if `|q| = 1`, some developing pair of the figure-eight group has, in the frame of the
truncation at height two, an exact end of coefficient `(p, q)`. -/
theorem exists_isDevelopedEnds {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (h4 : |p| ≠ 4 * |q|) (h1 : |q| = 1 → 5 ≤ |p|) :
    ∃ (D : HyperbolicDevelopingPair figureEightGroup) (H₀ : Unit → ℝ) (k : Unit → SL(2, ℂ))
      (T u : Unit → ℂ),
      IsDevelopedEnds isHoroballTruncationBy_truncatedCore.meridianFrame
          (fun _ => toComplex longitude) H₀ D k T u ∧
        u () * (p + q * T ()) = 2 * Real.pi * Complex.I := by
  obtain ⟨v, hv, heq⟩ := exists_mem_strip hq h4 h1
  have hv0 : v ≠ 0 := fun h => by
    rw [h, meridian_zero] at heq
    simp [Real.pi_ne_zero] at heq
  obtain ⟨D, k, T, H₀, hT, hmul, hdev⟩ := (isEndPath_pathParameter hv hv0).exists_developedEnd
  have h1v : pathParameter v 1 = v := by simp [pathParameter]
  rw [h1v] at hmul hdev
  have hkey : meridian v * (p + q * T) = 2 * Real.pi * Complex.I := by
    linear_combination heq + (q : ℂ) * hmul
  refine ⟨D, fun _ => H₀, fun _ => k, fun _ => T, fun _ => meridian v,
    ⟨fun _ => hT, fun i x hx => ?_, fun _ => .inr ⟨p, q, hpq, hkey⟩⟩, hkey⟩
  have hframe : isHoroballTruncationBy_truncatedCore.meridianFrame i • x = x := by
    obtain ⟨h2, h3⟩ := isHoroballTruncationBy_truncatedCore.base_and_height_meridianFrame i x
    simp only [inv_one, one_smul, one_mul, norm_one] at h2 h3
    exact UpperHalfSpace3.ext h2 h3
  rw [hframe]
  exact hdev x hx

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
