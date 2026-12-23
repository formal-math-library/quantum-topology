/-
Points near the cores of surgery caps, and immersions into slices.
-/
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapCoordinates
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapBalls
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.HistoryControl
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Surgery.Existence.CapCurvature

/-!
# Points near a cap

A point of the core of a surgery cap has a point near it at which the cap is read, a bounded
distance from the tip; and an immersion into a slice is seen from the present through a lift.

* `Riemannian.Surgery.exists_cap_point`: a point near a point of the core of a cap.
* `Riemannian.Surgery.History.IsSlice.exists_lift`: an immersion into a slice seen from the present.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open StandardCap (capCoord capMetric)

universe u

/-- A cap of small quality has positive scale. -/
theorem IsSurgeryCap.scale_pos {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {δ Q : ℝ} {ψ : Space 3 → M} (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : 0 ≤ Q) : 0 < Q := by
  refine hQ.lt_of_ne fun h0 => ?_
  have hx : (0 : Space 3) ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹) :=
    Metric.mem_ball_self (Real.exp_pos _)
  have hc := h.close 0 (by simpa using (inv_pos.2 hδ).le) 0 hx
  rw [norm_iteratedFDeriv_zero] at hc
  obtain ⟨v, hv⟩ := exists_ne (0 : Space 3)
  have h1 := (StandardCap.half_le_and_le_two_mul_of_close
    (G := fun z => Q • pullback g ψ z) hδ1 hc v).1
  have h2 := StandardCap.isMetricOn_capCoord.pos (0 : Space 3) (mem_univ _) v hv
  simp [← h0] at h1
  linarith

/-- **A point near the core of a cap.** A point at distance less than `r` from a point of the core
of a cap of scale `Q`, with `r √(2 Q) ≤ R`, is a point of the cap with coordinates of size at most
`2 exp R`. -/
theorem exists_cap_point {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {δ Q r R : ℝ} {ψ : Space 3 → M} (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : 0 < Q) (hR : 0 < R) (hsize : 2 * Real.exp R < Real.exp δ⁻¹)
    (hrR : r * √(2 * Q) ≤ R) {u₁ : Space 3} (hu₁ : ‖u₁‖ ≤ 1) {z : M}
    (hz : z ∈ Riemannian.ball g (ψ u₁) r) :
    ∃ u₀, ‖u₀‖ ≤ 2 * Real.exp R ∧ ψ u₀ = z := by
  obtain ⟨hinj, -, hcmp⟩ := h.isMetricOn_smul_pullback hδ hδ1 hQ
  exact StandardCap.exists_preimage_of_capCoord_le h.contMDiffOn h.injOn hinj hQ two_pos hR hrR
    (fun x hx v => by
      have := (hcmp x hx v).1
      linarith) hsize hu₁ hz

/-- **Short segments in a cap.** Where the standard cap is at most `M` times the Euclidean metric,
the image of a coordinate ball of radius `κ r √Q` of a cap of scale `Q`, with `5000 M κ² ≤ 1`, lies
in the ball of radius `r / 48` about the image of its centre. -/
theorem IsSurgeryCap.mem_ball {X : Type*} [TopologicalSpace X] [ChartedSpace (Space 3) X]
    [IsManifold (𝓡 3) ∞ X]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : X => TangentSpace (𝓡 3) x)}
    {δ Q r κ M : ℝ} {ψ : Space 3 → X} (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : 0 < Q) (hr : 0 < r) (hM0 : 0 ≤ M) (hκ : 5000 * M * κ ^ 2 ≤ 1) {u₀ u : Space 3}
    (hsub : Metric.ball u₀ (κ * √(r ^ 2 * Q)) ⊆ Metric.ball 0 (Real.exp δ⁻¹))
    (hM : ∀ w ∈ Metric.ball u₀ (κ * √(r ^ 2 * Q)), ‖capCoord w‖ ≤ M)
    (hu : u ∈ Metric.ball u₀ (κ * √(r ^ 2 * Q))) :
    ψ u ∈ Riemannian.ball g (ψ u₀) (r / 48) := by
  let _ : RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hcmp := (h.isMetricOn_smul_pullback hδ hδ1 hQ).2.2
  have hu2 : ‖u - u₀‖ ≤ κ * √(r ^ 2 * Q) := (mem_ball_iff_norm.1 hu).le
  have hseg : segment ℝ u₀ u ⊆ Metric.ball u₀ (κ * √(r ^ 2 * Q)) :=
    (convex_ball _ _).segment_subset
      (Metric.mem_ball_self ((dist_nonneg).trans_lt (Metric.mem_ball.1 hu))) hu
  show Manifold.riemannianEDist (𝓡 3) (ψ u₀) (ψ u) < ENNReal.ofReal (r / 48)
  refine (Manifold.riemannianEDist_le_of_segment (a := ENNReal.ofReal (r / 50))
    (fun w hw => (h.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds
      (hsub (hseg hw)))).of_le (WithTop.coe_le_coe.2 le_top)) fun w hw => ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  rw [enorm_tangentSpace_eq g]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by positivity)).2 ?_)
  show pullback g ψ w (u - u₀) (u - u₀) ≤ _
  refine le_of_mul_le_mul_left (((hcmp w (hsub (hseg hw)) (u - u₀)).2).trans ?_) hQ
  have h3 : capCoord w (u - u₀) (u - u₀) ≤ M * (κ * √(r ^ 2 * Q)) ^ 2 := by
    refine ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((capCoord w).le_opNorm₂ (u - u₀) (u - u₀)))).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul (hM w (hseg hw)) (pow_le_pow_left₀ (norm_nonneg _) hu2 2) (sq_nonneg _) hM0
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
  nlinarith [mul_le_mul_of_nonneg_right hκ (by positivity : (0 : ℝ) ≤ r ^ 2 * Q)]

namespace History

/-- An immersion into the part of a slice that comes from a set lifts to an immersion into the set,
through which the family of the history is the pullback of the metric of the slice. -/
theorem IsSlice.exists_lift {S A : Stage.{u}} {H : History S} {U : Set S.space.carrier} {s t : ℝ}
    {Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier} (hA : H.IsSlice U s t A Φ)
    {ψ : Space 3 → A.space.carrier} {V : Set (Space 3)} (hV : IsOpen V)
    (hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ V)
    (hinjψ : ∀ u ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ u))
    (hpre : ∀ u ∈ V, ∃ z ∈ U, Φ z = ψ u) :
    ∃ φ : Space 3 → S.space.carrier, ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧
      (∀ u ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ u)) ∧ MapsTo φ V U ∧
      (∀ u ∈ V, H.family φ t u = pullback (A.metric t) ψ u) ∧
      ∀ u ∈ V, ∀ z ∈ U, Φ z = ψ u → φ u = z := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have htgt : MapsTo ψ V Φ.target := fun u hu => by
    obtain ⟨z, hz, hzu⟩ := hpre u hu
    exact hzu ▸ Φ.map_source (hA.subset_source hz)
  have hval : ∀ u ∈ V, ∀ z ∈ U, Φ z = ψ u → (Φ.symm ∘ ψ) u = z := fun u _ z hz hzu => by
    rw [Function.comp_apply, ← hzu, Φ.left_inv (hA.subset_source hz)]
  have hmaps : MapsTo (Φ.symm ∘ ψ) V U := fun u hu => by
    obtain ⟨z, hz, hzu⟩ := hpre u hu
    exact (hval u hu z hz hzu).symm ▸ hz
  have hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ.symm ∘ ψ) V := hA.contMDiffOn_symm.comp hψ htgt
  have hinj : ∀ u ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ.symm ∘ ψ) u) := fun u hu => by
    have hm : Φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨hA.contMDiffOn.mdifferentiableOn hne, hA.contMDiffOn_symm.mdifferentiableOn hne⟩
    rw [mfderiv_comp u (hm.mdifferentiableAt_symm (htgt hu))
      ((hψ.contMDiffAt (hV.mem_nhds hu)).mdifferentiableAt hne)]
    exact (hm.symm.mfderiv_injective (htgt hu)).comp (hinjψ u hu)
  refine ⟨Φ.symm ∘ ψ, hφ, hinj, hmaps, fun u hu => ?_, hval⟩
  rw [(hA.contMDiffOn_comp hV hφ hinj hmaps).2.2 u hu]
  have hev : Φ ∘ (Φ.symm ∘ ψ) =ᶠ[𝓝 u] ψ := eventually_of_mem (hV.mem_nhds hu)
    fun w hw => Φ.right_inv (htgt hw)
  exact pullback_eq_of_eventuallyEq _ hev

end History

end Riemannian.Surgery
