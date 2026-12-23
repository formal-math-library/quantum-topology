/-
Balls in coordinates bounded below by the standard cap.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapCoordinates
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic

/-!
# Balls in coordinates bounded below by the cap

* `Riemannian.StandardCap.exists_preimage_of_capCoord_le`: coordinates on a large ball in which a
  metric at some scale dominates a multiple of the standard cap cover the balls of bounded radius
  about the points of their unit ball.
-/

open scoped Manifold ContDiff
open Bundle Set

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.StandardCap

open Coord (Space)
open Surgery (pullback)

/-- Where `capCoord ≤ N Q` times the pulled back metric on the ball of radius `r`, the points at
distance less than `d` from the image of a point of the unit ball are images of points of norm at
most `2 exp a`, if `√(N Q) d ≤ a` and `r` is larger than `2 exp a`. -/
theorem exists_preimage_of_capCoord_le {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {ι : Space 3 → M} {r N Q d a : ℝ} (hι : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι (Metric.ball 0 r))
    (hinj : InjOn ι (Metric.ball 0 r))
    (himm : ∀ z ∈ Metric.ball (0 : Space 3) r, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ι z))
    (hQ : 0 < Q) (hN : 0 < N) (ha : 0 < a) (hd : d * √(N * Q) ≤ a)
    (hle : ∀ z ∈ Metric.ball (0 : Space 3) r, ∀ v, capCoord z v v ≤ N * (Q * pullback g ι z v v))
    (hr : 2 * Real.exp a < r) {u₁ : Space 3} (hu₁ : ‖u₁‖ ≤ 1) {y : M}
    (hy : y ∈ Riemannian.ball g (ι u₁) d) :
    ∃ u, ‖u‖ ≤ 2 * Real.exp a ∧ ι u = y := by
  obtain ⟨e, hes, -, hee, he, -⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (I := 𝓡 3) (J := 𝓡 3) (n := ∞) Metric.isOpen_ball hinj fun z hz =>
      Port.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint (Metric.isOpen_ball.mem_nhds hz) hι
        (by
          let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ι z
          exact ⟨himm z hz, LinearMap.surjective_of_injective (f := L.toLinearMap) (himm z hz)⟩)
  subst hee
  let _ : RiemannianBundle (fun x : Space 3 => TangentSpace (𝓡 3) x) :=
    ⟨(capMetric 3).toRiemannianMetric⟩
  set K : Set (Space 3) := {u | Manifold.riemannianEDist (𝓡 3) u₁ u ≤ ENNReal.ofReal a}
  have hK : IsCompact K :=
    isCompact_setOf_riemannianEDist_le (capMetric 3) isComplete_capMetric u₁ a
  have hKnorm : ∀ u ∈ K, ‖u‖ ≤ 2 * Real.exp a := fun u hu =>
    norm_le_of_riemannianEDist_le ha.le hu₁ hu
  have hc : 0 < 1 / √(N * Q) := by positivity
  obtain ⟨u, hu, hue⟩ := exists_preimage_of_riemannianEDist_lt (g := capMetric 3) (h := g)
    (Φ := e) (p := u₁) (R := ENNReal.ofReal a) (z := y) he hc
    (fun x hx v => by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have h1 := hle x (hes ▸ hx) v
      show 1 / (N * Q) * capCoord x v v ≤ pullback g e x v v
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith)
    hK (fun u hu => hes.symm ▸ mem_ball_zero_iff.2 ((hKnorm u hu).trans_lt hr))
    (fun u hu => (le_of_lt hu : u ∈ K))
    (by
      refine lt_of_lt_of_le hy ?_
      rw [← ENNReal.ofReal_mul hc.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      exact hd)
  exact ⟨u, hKnorm u (le_of_lt hu), hue⟩

end Riemannian.StandardCap

end
