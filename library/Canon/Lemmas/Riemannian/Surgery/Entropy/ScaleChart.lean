/-
Parametrisations of bounded geometry at the scale of the scalar curvature.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Lifting
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Cutoff.Gradient
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.UniformCoordinates
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.Surgery.Entropy.Comparable
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic

/-!
# Scale charts

A scale chart at `x` parametrises the unit ball so that `R x · g` is within the factor `Λ` of the
inner product and `R` within the factor `Λ` of `R x > 0`, as at the centre of a neck or in a cap.

* `Riemannian.Surgery.IsScaleChart`: such a parametrisation.
* `Riemannian.Surgery.IsScaleChart.exists_cutoff`: its cutoff functions.
* `Riemannian.Surgery.isScaleChart_comp_affine`: a scale chart from a parametrisation in which
  the rescaled metric and the scalar curvature are bounded on both sides.
* `Riemannian.Surgery.exists_isScaleChart_of_mem_closure`: scale charts at the points of a set give
  them at the points of its closure.
* `Riemannian.Surgery.exists_le_entropySq_of_scaleChart`: the logarithmic Sobolev bound of a round
  sphere passes to it.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Metric MeasureTheory Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- A bound of the differential against the metric bounds the squared gradient. -/
theorem gradInner_le_of_abs_mfderiv_le {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) {c : ℝ}
    (h : ∀ v : TangentSpace (𝓡 n) x,
      |mvfderiv (𝓡 n) f x v| ≤ c * √(g.inner x v v)) :
    gradInner g f f x ≤ c ^ 2 := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hl : e.symm (chartPt x) = x := e.left_inv (mem_chart_source _ x)
  refine Coord.gradInner_self_le_sq_of_abs_fderiv_le
    (isMetricOn_chartMetric g (chart_mem_atlas _ x)) hy fun w => ?_
  have hc : fderiv ℝ (f ∘ e.symm) (chartPt x) = (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm (chartPt x))).comp
      (mfderiv (𝓡 n) (𝓡 n) e.symm (chartPt x)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp (chartPt x) (by rw [hl]; exact hf)
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) hy)
  rw [hc]
  have key : ∀ q : M, q = x → ∀ v : EuclideanSpace ℝ (Fin n),
      |mvfderiv (𝓡 n) f q v| ≤ c * √(g.inner q v v) := by
    rintro q rfl
    exact h
  exact key _ hl _

end Global

namespace Surgery

open Coord (Space)

variable {n : ℕ}

/-- A parametrisation of the unit ball about `x` in which the metric multiplied by the positive
scalar curvature at `x` is within the factor `Λ` of the inner product and the scalar curvature
within the factor `Λ` of that at `x`. -/
structure IsScaleChart {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    (Λ : ℝ) (x : M) (φ : Space n → M) : Prop where
  /-- The scalar curvature is positive at the point. -/
  scal_pos : 0 < Global.scal g x
  /-- The centre goes to the point. -/
  map_zero : φ 0 = x
  /-- The parametrisation is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ (Metric.ball 0 1)
  /-- The parametrisation is injective. -/
  injOn : InjOn φ (Metric.ball 0 1)
  /-- The rescaled metric is not small. -/
  le_pullback : ∀ z ∈ Metric.ball (0 : Space n) 1, ∀ u,
    ‖u‖ ^ 2 ≤ Λ * (Global.scal g x * pullback g φ z u u)
  /-- The rescaled metric is not large. -/
  pullback_le : ∀ z ∈ Metric.ball (0 : Space n) 1, ∀ u,
    Global.scal g x * pullback g φ z u u ≤ Λ * ‖u‖ ^ 2
  /-- The scalar curvature is not much larger than at the centre. -/
  scal_le : ∀ z ∈ Metric.ball (0 : Space n) 1, Global.scal g (φ z) ≤ Λ * Global.scal g x
  /-- The scalar curvature is not much smaller than at the centre. -/
  le_scal : ∀ z ∈ Metric.ball (0 : Space n) 1, Global.scal g x ≤ Λ * Global.scal g (φ z)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {Λ : ℝ} {x : M} {φ : Space n → M}

/-- A scale chart is one for every larger constant. -/
theorem IsScaleChart.mono (h : IsScaleChart g Λ x φ) {Λ' : ℝ} (hle : Λ ≤ Λ') :
    IsScaleChart g Λ' x φ := by
  have hR := h.scal_pos
  have hmem : (0 : Space n) ∈ Metric.ball (0 : Space n) 1 := Metric.mem_ball_self one_pos
  have hΛ : 0 < Λ := by
    have := h.scal_le 0 hmem
    rw [h.map_zero] at this
    exact pos_of_mul_pos_left (hR.trans_le this) hR.le
  refine ⟨hR, h.map_zero, h.contMDiffOn, h.injOn, fun z hz u => ?_, fun z hz u =>
    (h.pullback_le z hz u).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)), fun z hz =>
    (h.scal_le z hz).trans (mul_le_mul_of_nonneg_right hle hR.le), fun z hz => ?_⟩
  · exact (h.le_pullback z hz u).trans (mul_le_mul_of_nonneg_right hle
      (nonneg_of_mul_nonneg_right ((sq_nonneg ‖u‖).trans (h.le_pullback z hz u)) hΛ))
  · exact (h.le_scal z hz).trans (mul_le_mul_of_nonneg_right hle
      (nonneg_of_mul_nonneg_right (hR.le.trans (h.le_scal z hz)) hΛ))

/-- The differentials of such a parametrisation are bijective. -/
theorem IsScaleChart.bijective (h : IsScaleChart g Λ x φ) {z : Space n}
    (hz : z ∈ Metric.ball (0 : Space n) 1) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) φ z) := by
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ z
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu => by_contra fun h0 => by
    have h1 := h.le_pullback z hz u
    have h2 : pullback g φ z u u = 0 :=
      (congrArg (fun a : Space n => (g.inner (φ z) a a : ℝ)) hu).trans (_root_.map_zero _)
    rw [h2, mul_zero, mul_zero] at h1
    exact h0 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _))))
  exact ⟨hinj, LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩

/-- Such a parametrisation is a partial homeomorphism, smooth both ways. -/
theorem IsScaleChart.exists_openPartialHomeomorph (h : IsScaleChart g Λ x φ) :
    ∃ e : OpenPartialHomeomorph (Space n) M, e.source = Metric.ball 0 1 ∧ ⇑e = φ ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
  obtain ⟨e, he1, -, he3, he4, he5⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (n := ∞) (I := 𝓡 n) (J := 𝓡 n) Metric.isOpen_ball h.injOn fun z hz =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw =>
          h.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hw)) (h.bijective hz)
  exact ⟨e, he1, he3, he4, he5⟩

/-- Distances in such a parametrisation are at most `√(Λ / R)` times those of the coordinates. -/
theorem IsScaleChart.riemannianEDist_le (h : IsScaleChart g Λ x φ) {a b : Space n}
    (ha : a ∈ Metric.ball (0 : Space n) 1) (hb : b ∈ Metric.ball (0 : Space n) 1) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) (φ a) (φ b)) ≤
      ENNReal.ofReal (√Λ * ‖b - a‖ / √(Global.scal g x)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hseg := (convex_ball (0 : Space n) 1).segment_subset ha hb
  refine Manifold.riemannianEDist_le_of_segment (fun w hw => (h.contMDiffOn.contMDiffAt
    (Metric.isOpen_ball.mem_nhds (hseg hw))).of_le (by simp)) fun w hw => ?_
  rw [enorm_tangentSpace_eq g]
  refine ENNReal.ofReal_le_ofReal ?_
  have hR := Real.sqrt_pos.2 h.scal_pos
  rw [le_div_iff₀ hR, mul_comm, ← Real.sqrt_mul h.scal_pos.le]
  refine (Real.sqrt_le_sqrt (h.pullback_le w (hseg hw) (b - a))).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- A point at distance less than `r / √(Λ R)`, `r < 1`, from the centre lies in the image of the
closed ball of radius `r`. -/
theorem IsScaleChart.exists_eq_of_lt [T2Space M] (h : IsScaleChart g Λ x φ) (hΛ : 0 < Λ)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {q : M}
    (hq : q ∈ Riemannian.ball g x (r / (√Λ * √(Global.scal g x)))) :
    ∃ w ∈ Metric.closedBall (0 : Space n) r, φ w = q := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨e, hs, hφ, he, he'⟩ := h.exists_openPartialHomeomorph
  have hsub : Metric.closedBall (0 : Space n) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hr1
  have hk : 0 < √Λ * √(Global.scal g x) :=
    mul_pos (Real.sqrt_pos.2 hΛ) (Real.sqrt_pos.2 h.scal_pos)
  rw [← hφ]
  refine Manifold.exists_eq_of_riemannianEDist_lt (c := (√Λ * √(Global.scal g x))⁻¹) hr
    (inv_pos.2 hk) (hs ▸ hsub)
    (fun w hw => (he.contMDiffAt (e.open_source.mem_nhds (hs ▸ hsub hw))).mdifferentiableAt
      (by simp)) (he'.of_le (by simp)) (fun w hw v => ?_) ?_
  · rw [hφ, enorm_tangentSpace_eq g, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 hk.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hk, mul_assoc, ← Real.sqrt_mul h.scal_pos.le, ← Real.sqrt_mul hΛ.le,
      ← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt (h.le_pullback w (hsub hw) v)
  · rw [inv_mul_eq_div, hφ, h.map_zero]
    exact hq

/-- A cutoff of a scale chart: one on the image of the ball of radius `a / 2`, supported in that of
the ball of radius `a`, with differential bounded against the scalar curvature. -/
theorem IsScaleChart.exists_cutoff [T2Space M] (h : IsScaleChart g Λ x φ) (hΛ : 0 < Λ)
    (β : ContDiffBump (0 : Space n)) {B : ℝ} (hβ : β.rOut < 1)
    (hB : ∀ z, ‖fderiv ℝ β z‖ ≤ B) :
    ∃ ψ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ q, ψ q ∈ Icc 0 1) ∧
      (∀ z ∈ Metric.closedBall (0 : Space n) β.rIn, ψ (φ z) = 1) ∧
      tsupport ψ ⊆ φ '' Metric.closedBall 0 β.rOut ∧
      ∀ q (v : TangentSpace (𝓡 n) q), |mvfderiv (𝓡 n) ψ q v| ≤
        B * (√Λ * √(Global.scal g x)) * √(g.inner q v v) := by
  classical
  obtain ⟨e, hs, hφ, he, he'⟩ := h.exists_openPartialHomeomorph
  have hsub : Metric.closedBall (0 : Space n) β.rOut ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hβ
  set K := φ '' Metric.closedBall 0 β.rOut with hK
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (h.contMDiffOn.continuousOn.mono hsub)).isClosed
  have hKt : K ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← hφ]
    exact e.map_source (hs ▸ hsub hz)
  set ψ : M → ℝ := e.target.indicator (β ∘ e.symm) with hψ_def
  have hin : ∀ q ∈ e.target, ψ q = β (e.symm q) := fun q hq => indicator_of_mem hq _
  have hout : ∀ q ∉ e.target, ψ q = 0 := fun q hq => indicator_of_notMem hq _
  have hz0 : ∀ q ∉ K, ψ q = 0 := fun q hq => by
    by_cases ht : q ∈ e.target
    · rw [hin q ht, β.zero_of_le_dist]
      by_contra hlt
      exact hq ⟨e.symm q, Metric.mem_closedBall.2 (not_le.1 hlt).le,
        by rw [← hφ]; exact e.right_inv ht⟩
    · exact hout q ht
  have hev : ∀ q ∉ K, ψ =ᶠ[𝓝 q] fun _ => 0 := fun q hq =>
    eventually_of_mem (hKc.isOpen_compl.mem_nhds hq) hz0
  have hevt : ∀ q ∈ e.target, ψ =ᶠ[𝓝 q] β ∘ e.symm := fun q hq =>
    eventually_of_mem (e.open_target.mem_nhds hq) fun y hy => indicator_of_mem hy _
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ := fun q => by
    by_cases hq : q ∈ K
    · exact (β.contDiff.contMDiff.contMDiffAt.comp q
        (he'.contMDiffAt (e.open_target.mem_nhds (hKt hq)))).congr_of_eventuallyEq
          (hevt q (hKt hq))
    · exact (contMDiffAt_const).congr_of_eventuallyEq (hev q hq)
  refine ⟨ψ, hsm, fun q => ?_, fun z hz => ?_, closure_minimal (fun q hq => by_contra fun hqK =>
    hq (hz0 q hqK)) hKc, fun q v => ?_⟩
  · by_cases hq : q ∈ e.target
    · rw [hin q hq]
      exact ⟨β.nonneg, β.le_one⟩
    · rw [hout q hq]
      exact ⟨le_rfl, zero_le_one⟩
  · have hz1 : z ∈ e.source := hs ▸ hsub (Metric.closedBall_subset_closedBall β.rIn_lt_rOut.le hz)
    rw [← hφ, hin _ (e.map_source hz1), e.left_inv hz1]
    exact β.one_of_mem_closedBall hz
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    by_cases hq : q ∈ K
    · obtain ⟨z, hz, rfl⟩ := hq
      have hz1 : z ∈ e.source := hs ▸ hsub hz
      obtain ⟨w, rfl⟩ := (h.bijective (hsub hz)).2 v
      have hc : (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ψ (φ z)).comp (mfderiv (𝓡 n) (𝓡 n) φ z) =
          fderiv ℝ β z := by
        rw [← mfderiv_comp z ((hsm _).mdifferentiableAt (by simp))
          ((h.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hz))).mdifferentiableAt
            (by simp)), ← mfderiv_eq_fderiv]
        refine Filter.EventuallyEq.mfderiv_eq ?_
        filter_upwards [e.open_source.mem_nhds hz1] with y hy
        rw [Function.comp_apply, ← hφ, hin _ (e.map_source hy), e.left_inv hy]
      have hw : mvfderiv (𝓡 n) ψ (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z w) = fderiv ℝ β z w :=
        congrArg (fun L : Space n →L[ℝ] ℝ => L w) hc
      rw [hw]
      refine ((fderiv ℝ β z).le_opNorm w).trans ?_
      rw [mul_assoc]
      refine mul_le_mul (hB z) ?_ (norm_nonneg _) hB0
      rw [mul_assoc, ← Real.sqrt_mul h.scal_pos.le, ← Real.sqrt_mul hΛ.le]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (h.le_pullback z (hsub hz) w))
    · have hw : mvfderiv (𝓡 n) ψ q v = 0 := by
        show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ψ q v = 0
        rw [(hev q hq).mfderiv_eq, mfderiv_const]
        rfl
      rw [hw, abs_zero]
      positivity

/-- On a closed ball of coordinates of a round sphere the metric is comparable with the inner
product. -/
theorem exists_model (n : ℕ) (hn : 1 ≤ n) :
    ∃ (c : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (Space n))
      (c₁ c₂ : ℝ), c ∈ atlas (Space n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      c.target = univ ∧ 0 < c₁ ∧ 0 ≤ c₂ ∧
      ∀ z ∈ Metric.closedBall (0 : Space n) 1, ∀ w,
        c₁ * ‖w‖ ^ 2 ≤ chartMetric (sphereRoundMetric n).inner c z w w ∧
        chartMetric (sphereRoundMetric n).inner c z w w ≤ c₂ * ‖w‖ ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set c := chartAt (Space n) p
  have hc : c.target = univ := stereographic'_target _
  have hG := isMetricOn_chartMetric (sphereRoundMetric n) (chart_mem_atlas (Space n) p)
  set G := chartMetric (sphereRoundMetric n).inner c
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S := Metric.closedBall (0 : Space n) 1 ×ˢ Metric.sphere (0 : Space n) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hne : S.Nonempty := ((Metric.nonempty_closedBall.2 zero_le_one).prod
    (NormedSpace.sphere_nonempty.2 zero_le_one))
  have hcont : ContinuousOn (fun q : Space n × Space n => G q.1 q.2 q.2) S := by
    have h1 : ContinuousOn (fun q : Space n × Space n => G q.1) S :=
      hG.contDiffOn.continuousOn.comp continuousOn_fst fun q _ => by rw [hc]; trivial
    exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨q₁, hq₁, hmin⟩ := hS.exists_isMinOn hne hcont
  obtain ⟨q₂, hq₂, hmax⟩ := hS.exists_isMaxOn hne hcont
  have hpos : ∀ q ∈ S, 0 < G q.1 q.2 q.2 := fun q hq =>
    hG.pos q.1 (by rw [hc]; trivial) q.2 fun h0 => by
      simpa [h0] using hq.2
  refine ⟨c, G q₁.1 q₁.2 q₁.2, G q₂.1 q₂.2 q₂.2, chart_mem_atlas _ p, hc, hpos _ hq₁,
    (hpos _ hq₂).le, fun z hz w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hmem : (z, ‖w‖⁻¹ • w) ∈ S := ⟨hz, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']⟩
  have e : G z (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) = G z w w / ‖w‖ ^ 2 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  have h1 := isMinOn_iff.1 hmin _ hmem
  have h2 := isMaxOn_iff.1 hmax _ hmem
  dsimp only at h1 h2
  rw [e] at h1 h2
  exact ⟨(le_div_iff₀ (pow_pos hw0 2)).1 h1, (div_le_iff₀ (pow_pos hw0 2)).1 h2⟩

/-- **The logarithmic Sobolev bound in a scale chart**, at the scales up to that of the
curvature. -/
theorem exists_le_entropySq_of_scaleChart (n : ℕ) (hn : 1 ≤ n) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (x : M) (φ : Space n → M), IsScaleChart g Λ x φ → ∀ τ ∈ Ioc 0 (Global.scal g x)⁻¹,
      ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v → tsupport v ⊆ φ '' Metric.ball 0 1 →
        -C * (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) +
          Real.negMulLog (∫ y, v y ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
            Global.entropySq g τ v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := borel _
  have : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨rfl⟩
  obtain ⟨c, c₁, c₂, hcA, hct, hc₁, hc₂, hbd⟩ := exists_model n hn
  obtain ⟨C, hC⟩ := exists_le_entropySq_of_comparable.{u} (sphereRoundMetric n) hn
    (c₁ := c₁ / Λ) (c₂ := c₂ * Λ) (div_pos hc₁ hΛ) (mul_nonneg hc₂ hΛ.le) 1 0
  refine ⟨C, fun M _ _ _ _ _ _ _ g x φ h τ hτ v hv hsupp => ?_⟩
  obtain ⟨e, hs, hφ, he, he'⟩ := h.exists_openPartialHomeomorph
  set Q := Global.scal g x
  have hQ : 0 < Q := h.scal_pos
  set Φ := e.symm.trans c.symm with hΦ_def
  have hsrc : Φ.source = e.target := by
    rw [hΦ_def, OpenPartialHomeomorph.trans_source, e.symm_source, c.symm_source, hct,
      preimage_univ, inter_univ]
  have himg : φ '' Metric.ball 0 1 = e.target := by
    rw [← hs, ← hφ, e.image_source_eq_target]
  have hcs : ∀ z : Space n, ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm z := fun z =>
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hcA)).contMDiffAt
      (c.open_target.mem_nhds (by rw [hct]; trivial))
  have hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source := fun y hy =>
    ((hcs _).comp y (he'.contMDiffAt (e.open_target.mem_nhds (hsrc ▸ hy)))).contMDiffWithinAt
  have hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target :=
    he.comp ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hcA)).mono
      fun y hy => hy.1) fun y hy => hy.2
  have hform : ∀ y ∈ Φ.source, ∀ v', ∃ w,
      Global.comapForm (sphereRoundMetric n) Φ y v' v' =
        chartMetric (sphereRoundMetric n).inner c (e.symm y) w w ∧
      Q * g.inner y v' v' = Q * pullback g φ (e.symm y) w w ∧
      e.symm y ∈ Metric.ball (0 : Space n) 1 := by
    intro y hy v'
    rw [hsrc] at hy
    have hz : e.symm y ∈ Metric.ball (0 : Space n) 1 := hs ▸ e.map_target hy
    obtain ⟨z, hz', rfl⟩ : ∃ z ∈ e.source, e z = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    rw [e.left_inv hz'] at hz ⊢
    obtain ⟨w, rfl⟩ : ∃ w, mfderiv (𝓡 n) (𝓡 n) e z w = v' := by rw [hφ]; exact (h.bijective hz).2 v'
    refine ⟨w, ?_, ?_, hz⟩
    · have hΦd : (mfderiv (𝓡 n) (𝓡 n) Φ (e z)).comp (mfderiv (𝓡 n) (𝓡 n) e z) =
          mfderiv (𝓡 n) (𝓡 n) c.symm z := by
        rw [← mfderiv_comp z ((hΦ.contMDiffAt (Φ.open_source.mem_nhds
          (by rw [hsrc]; exact e.map_source hz'))).mdifferentiableAt (by simp))
          ((he.contMDiffAt (e.open_source.mem_nhds hz')).mdifferentiableAt (by simp))]
        refine Filter.EventuallyEq.mfderiv_eq ?_
        filter_upwards [e.open_source.mem_nhds hz'] with y hy
        show c.symm (e.symm (e y)) = c.symm y
        rw [e.left_inv hy]
      have hΦw : mfderiv (𝓡 n) (𝓡 n) Φ (e z) (mfderiv (𝓡 n) (𝓡 n) e z w) =
          mfderiv (𝓡 n) (𝓡 n) c.symm z w := congrArg (fun L : Space n →L[ℝ] Space n => L w) hΦd
      rw [Global.comapForm_apply, hΦw]
      exact form_congr (sphereRoundMetric n).inner
        (show Φ (e z) = c.symm z from congrArg c.symm (e.left_inv hz')) _ _
    · rw [hφ]
      rfl
  -- the rescaled metric
  set g' := scaleMetric g Q
  have hg' : ∀ y v', g'.inner y v' v' = Q * g.inner y v' v' := fun y v' =>
    scaleMetric_inner hQ y v' v'
  have key := Global.le_entropySq_scaleMetric g' (inv_pos.2 hQ) (τ := Q * τ) (μ := -C)
    (mul_pos hQ hτ.1) (P := fun f => tsupport f ⊆ Φ.source) (fun f hf hfs => ?_)
    (fun a f hf => (tsupport_mul_subset_right (f := fun _ => a) (g := f)).trans hf) hv
    (hsrc.symm ▸ himg ▸ hsupp)
  · rw [Global.scaleMetric_inv g hQ, inv_mul_cancel_left₀ hQ.ne'] at key
    exact key
  · refine hC M g' Φ hΦ hΦ' (fun y hy v' => ?_) (fun y hy v' => ?_) (Q * τ)
      ⟨mul_pos hQ hτ.1, ?_⟩ f hf hfs fun y hy => ?_
    · obtain ⟨w, e1, e2, hz⟩ := hform y hy v'
      rw [hg', e1, e2, div_mul_eq_mul_div, div_le_iff₀ hΛ]
      calc c₁ * (Q * pullback g φ (e.symm y) w w) ≤ c₁ * (Λ * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (h.pullback_le _ hz w) hc₁.le
        _ = c₁ * ‖w‖ ^ 2 * Λ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (hbd _ (Metric.ball_subset_closedBall hz) w).1 hΛ.le
    · obtain ⟨w, e1, e2, hz⟩ := hform y hy v'
      rw [hg', e1, e2, mul_assoc]
      exact (hbd _ (Metric.ball_subset_closedBall hz) w).2.trans
        (mul_le_mul_of_nonneg_left (h.le_pullback _ hz w) hc₂)
    · rw [← le_div_iff₀' hQ, one_div]
      exact hτ.2
    · obtain ⟨z, hz, rfl⟩ : y ∈ φ '' Metric.ball 0 1 :=
        himg ▸ hsrc ▸ hfs (subset_tsupport f hy)
      rw [Global.scal_scaleMetric hQ, neg_zero]
      exact mul_nonneg (inv_nonneg.2 hQ.le)
        (nonneg_of_mul_nonneg_right (hQ.le.trans (h.le_scal z hz)) hΛ)

/-- A parametrisation of the ball of radius `d` about `a` in which `Q g` is between `m` and `k`
times the inner product and the scalar curvature between `c Q` and `C Q` is a scale chart, with a
constant of `m`, `k`, `c`, `C` and `d`. -/
theorem isScaleChart_comp_affine {φ : Space n → M} {a : Space n} {d Q m k c C Λ : ℝ}
    (hd : 0 < d) (hQ : 0 < Q) (hm : 0 < m) (hc : 0 < c)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ (Metric.ball a d)) (hinj : InjOn φ (Metric.ball a d))
    (hlo : ∀ y ∈ Metric.ball a d, ∀ u, m * ‖u‖ ^ 2 ≤ Q * pullback g φ y u u)
    (hhi : ∀ y ∈ Metric.ball a d, ∀ u, Q * pullback g φ y u u ≤ k * ‖u‖ ^ 2)
    (hscal : ∀ y ∈ Metric.ball a d, c * Q ≤ Global.scal g (φ y) ∧ Global.scal g (φ y) ≤ C * Q)
    (h1 : 1 ≤ Λ * (c * m * d ^ 2)) (h2 : C * k * d ^ 2 ≤ Λ) (h3 : C ≤ Λ * c) :
    IsScaleChart g Λ (φ a) fun z => φ (a + d • z) := by
  have hmem : ∀ z ∈ Metric.ball (0 : Space n) 1, a + d • z ∈ Metric.ball a d := fun z hz => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_lt_of_lt_one_right hd (mem_ball_zero_iff.1 hz)
  have ha : a ∈ Metric.ball a d := Metric.mem_ball_self hd
  obtain ⟨hQ1, hQ2⟩ := hscal a ha
  have hR : 0 < Global.scal g (φ a) := (mul_pos hc hQ).trans_le hQ1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hR.le.trans hQ2) hQ
  have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left
    (zero_le_one.trans h1) (mul_pos (mul_pos hc hm) (pow_pos hd 2))
  have hs : ∀ y : Space n, HasFDerivAt (fun z : Space n => a + d • z)
      (d • ContinuousLinearMap.id ℝ (Space n)) y := fun y =>
    ((hasFDerivAt_id y).const_smul d).const_add a
  have hpb : ∀ z ∈ Metric.ball (0 : Space n) 1, ∀ u,
      pullback g (fun z => φ (a + d • z)) z u u = d ^ 2 * pullback g φ (a + d • z) u u := by
    intro z hz u
    have h := pullback_comp g (φ := φ) (f := fun z => a + d • z) (z := z)
      ((hφ.contMDiffAt (Metric.isOpen_ball.mem_nhds (hmem z hz))).mdifferentiableAt (by simp))
      (hs z).differentiableAt
    rw [(hs z).fderiv] at h
    refine (congrArg (fun A : Space n →L[ℝ] Space n →L[ℝ] ℝ => A u u) h).trans ?_
    simp [pow_two, mul_assoc]
  refine ⟨hR, by simp, ?_, fun z hz w hw h => ?_, fun z hz u => ?_, fun z hz u => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · exact hφ.comp ((contDiff_const.add (contDiff_id.const_smul d)).contMDiff.contMDiffOn)
      fun z hz => hmem z hz
  · exact smul_right_injective _ hd.ne' (add_left_cancel (hinj (hmem z hz) (hmem w hw) h))
  · rw [hpb z hz]
    have hP : 0 ≤ Q * pullback g φ (a + d • z) u u :=
      (mul_nonneg hm.le (sq_nonneg _)).trans (hlo _ (hmem z hz) u)
    calc ‖u‖ ^ 2 ≤ Λ * (c * m * d ^ 2) * ‖u‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
      _ = Λ * (c * (d ^ 2 * (m * ‖u‖ ^ 2))) := by ring
      _ ≤ Λ * (c * (d ^ 2 * (Q * pullback g φ (a + d • z) u u))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hlo _ (hmem z hz) u) (sq_nonneg d)) hc.le) hΛ
      _ = Λ * (c * Q * (d ^ 2 * pullback g φ (a + d • z) u u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ1 (mul_nonneg (sq_nonneg d)
          (nonneg_of_mul_nonneg_right hP hQ))) hΛ
  · rw [hpb z hz]
    have hP : 0 ≤ Q * pullback g φ (a + d • z) u u :=
      (mul_nonneg hm.le (sq_nonneg _)).trans (hlo _ (hmem z hz) u)
    calc Global.scal g (φ a) * (d ^ 2 * pullback g φ (a + d • z) u u)
        ≤ C * Q * (d ^ 2 * pullback g φ (a + d • z) u u) :=
          mul_le_mul_of_nonneg_right hQ2 (mul_nonneg (sq_nonneg d)
            (nonneg_of_mul_nonneg_right hP hQ))
      _ = C * d ^ 2 * (Q * pullback g φ (a + d • z) u u) := by ring
      _ ≤ C * d ^ 2 * (k * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hhi _ (hmem z hz) u) (mul_nonneg hC (sq_nonneg d))
      _ = C * k * d ^ 2 * ‖u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  all_goals
    obtain ⟨hy1, hy2⟩ := hscal _ (hmem z hz)
  · calc Global.scal g (φ (a + d • z)) ≤ C * Q := hy2
      _ ≤ Λ * c * Q := mul_le_mul_of_nonneg_right h3 hQ.le
      _ ≤ Λ * Global.scal g (φ a) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hQ1 hΛ
  · calc Global.scal g (φ a) ≤ C * Q := hQ2
      _ ≤ Λ * c * Q := mul_le_mul_of_nonneg_right h3 hQ.le
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hy1 hΛ

/-- **Scale charts pass to the closure.** Charts with constant `Λ` at the points of a set give
charts with constant `4 Λ²` at the points of its closure. -/
theorem exists_isScaleChart_of_mem_closure [T2Space M] (hΛ : 1 ≤ Λ) {S : Set M}
    (hS : ∀ y ∈ S, ∃ φ, IsScaleChart g Λ y φ) (hx : x ∈ closure S) :
    ∃ φ, IsScaleChart g (4 * Λ ^ 2) x φ := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set T := |Global.scal g x| + 1
  have hT : 0 < T := by positivity
  obtain ⟨y, ⟨hyx, hyT⟩, hy⟩ := mem_closure_iff_nhds.1 hx
    (Riemannian.ball g x (1 / 2 / (√Λ * √T)) ∩ {y | Global.scal g y < T})
    (inter_mem ((Riemannian.isOpen_ball g x _).mem_nhds
      (Riemannian.mem_ball_self g x (by positivity)))
      ((isOpen_lt (Global.contMDiff_scal g).continuous continuous_const).mem_nhds
        (show Global.scal g x < T from (le_abs_self _).trans_lt (lt_add_one _))))
  obtain ⟨φ, hφ⟩ := hS y hy
  have hxy : x ∈ Riemannian.ball g y (1 / 2 / (√Λ * √(Global.scal g y))) := by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    show Manifold.riemannianEDist (𝓡 n) y x < _
    rw [Manifold.riemannianEDist_comm]
    refine lt_of_lt_of_le hyx (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (Real.sqrt_pos.2 hΛ0) (Real.sqrt_pos.2 hφ.scal_pos))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyT.le) (Real.sqrt_nonneg _))
  obtain ⟨w, hw, rfl⟩ := hφ.exists_eq_of_lt hΛ0 (r := 1 / 2) (by norm_num) (by norm_num) hxy
  have hsub : Metric.ball w (1 / 2) ⊆ Metric.ball (0 : Space n) 1 := Metric.ball_subset_ball' (by
    rw [dist_zero_right]
    linarith [mem_closedBall_zero_iff.1 hw])
  have hΛ2 : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ two_ne_zero
  refine ⟨_, isScaleChart_comp_affine (a := w) (d := 1 / 2) (m := 1 / Λ) (k := Λ) (c := 1 / Λ)
    (C := Λ) (by norm_num) hφ.scal_pos (by positivity) (by positivity)
    (hφ.contMDiffOn.mono hsub) (hφ.injOn.mono hsub) (fun z hz u => ?_)
    (fun z hz u => hφ.pullback_le z (hsub hz) u) (fun z hz => ⟨?_, hφ.scal_le z (hsub hz)⟩)
    ?_ ?_ ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hΛ0]
    exact hφ.le_pullback z (hsub hz) u
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hΛ0]
    exact hφ.le_scal z (hsub hz)
  · field_simp
    norm_num
  · linarith [sq_nonneg Λ]
  · field_simp
    linarith

end Surgery

end Riemannian
