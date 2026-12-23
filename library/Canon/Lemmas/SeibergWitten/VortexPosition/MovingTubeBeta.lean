/-
The second part of the spinor is exponentially small in the tube of an orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTube
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeBeta

/-!
# Solutions in the tube of an orbit: the second part

In the tube of a closed orbit the field does not move. So the part `β` of a solution is
exponentially small there, also if the solution is not bounded in the rest of the manifold.

## Main result

* `SeibergWitten.VortexPosition.exists_betaPath_le_of_isBoundedOnTube`
-/

open Manifold FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hn in
/-- The sizes of a solution and of its curvature, where the field does not move. -/
theorem bounds_of_isBoundedAt {κ r t : ℝ} {z : ℝ → MonopoleFloer.Field Y} {y : Y}
    (h : MovingPath.IsBoundedAt he u (fun _ _ => 1) (fun _ _ => ![1, 0, 0]) κ r z t y)
    (hr : 1 ≤ r) (hκ : κ ≤ r) : ‖(z t).2 y‖ ^ 2 ≤ 2 ∧
      (∀ k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ (2 * κ + 7) * r) ∧
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤ (2 * κ + 7) * r := by
  have hr0 : 0 < r := by linarith
  have h0 : 0 ≤ κ := (sq_nonneg _).trans h.gradientNorm_sq_betaField_le
  have h1 : κ / r ≤ 1 := (div_le_one hr0).2 hκ
  have h2 := h.defect_nonneg
  have h3 := h.gradientNorm_sq_le
  have h4 := h.excess_le
  simp only [MovingPath.excess, MovingPath.defect] at h2 h3 h4
  have hv1 (y : Y) : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp
  have h5 : ‖(z t).2 y‖ ^ 2 ≤ 2 := by linarith
  have h6 : √r ≤ r := (le_self_pow₀ (Real.one_le_sqrt.2 hr) two_ne_zero).trans_eq
    (Real.sq_sqrt hr0.le)
  refine ⟨h5, fun k => ?_, h3.trans ?_⟩
  · have h7 := abs_starCurvature_le_of_curvatureExcess (v := fun _ => ![1, 0, 0]) hn hv1 hr
      (MovingPath.isPathAt_const_iff.1 h.toIsPathAt) k
    rw [curvatureExcess, Pi.zero_apply, norm_zero] at h7
    have h8 := norm_sq_spinor_eq (v := fun _ => ![1, 0, 0]) (z := z) hn hv1 t y
    set N := ‖(z t).2 y‖ ^ 2
    set a := ‖alphaPath he u (fun _ => ![1, 0, 0]) z t y‖ ^ 2
    set β := ‖betaPath he u (fun _ => ![1, 0, 0]) z t y‖ ^ 2
    have ha : 0 ≤ a := sq_nonneg _
    have hβ : 0 ≤ β := sq_nonneg _
    have h9 : κ * √r ≤ κ * r := by gcongr
    have h10 : √r * a ≤ r * a := by gcongr
    have h11 : r * N ≤ r * 2 := by gcongr
    have h12 : 0 ≤ κ * r := by positivity
    rw [h8] at h4 h11 h7
    linarith [Real.sqrt_nonneg r]
  · have h7 : κ * r * (1 - ‖(z t).2 y‖ ^ 2 + κ / r) ≤ κ * r * 2 := by
      gcongr
      linarith [sq_nonneg ‖(z t).2 y‖]
    linarith

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hT hν in
/-- **The second part** of the spinor is exponentially small. -/
theorem exists_betaPath_le_of_isBoundedOnTube (κ : ℝ) {d R : ℝ} (hd : d < R) (hR : R ≤ T.radius) :
    ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsBoundedOnTube he u T κ R r z → ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ d →
      ‖betaPath he u (fun _ => ![1, 0, 0]) z s (T p)‖ + gradientNorm he u (fun t => (z t).1)
        (betaPath he u (fun _ => ![1, 0, 0]) z) s (T p) ≤ K * Real.exp (-(√r / K)) := by
  rcases le_or_gt R 0 with h0 | h0
  · exact ⟨1, one_pos, fun r _ z _ s p hp => absurd (norm_nonneg p.2) (by linarith)⟩
  obtain ⟨K, hK, h⟩ := exists_betaPath_le (L := 2 * |κ| + 7) hdir hn contMDiff_const
    (fun _ => by simp) contMDiff_const (hT.shrink h0 hR) hν (by positivity) hd
  refine ⟨K + |κ| + 1, by positivity, fun r hr z hz s p hp => ?_⟩
  have h1 := abs_nonneg κ
  have h2 := le_abs_self κ
  refine (h r (by linarith) z (fun t q hq => ?_) s p hp).trans ?_
  · have h3 := hz.isBoundedAt t q hq
    obtain ⟨h4, h5, h6⟩ := bounds_of_isBoundedAt hn h3 (by linarith) (by linarith)
    have h7 : (2 * κ + 7) * r ≤ (2 * |κ| + 7) * r := by gcongr; linarith
    exact ⟨MovingPath.isPathAt_const_iff.1 h3.toIsPathAt, h4, fun k => (h5 k).trans h7, h6.trans h7⟩
  · gcongr <;> linarith

end SeibergWitten.VortexPosition
