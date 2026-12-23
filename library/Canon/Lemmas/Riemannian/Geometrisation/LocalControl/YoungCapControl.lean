/-
The derivatives of the curvature near young caps.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapControl
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCap
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.OneBall

/-!
# The curvature near young caps

Near a point that a short time ago was at distance a multiple of `h` from the core of a new cap the
derivatives of the curvature are at most universal multiples of the powers of `h⁻¹`.

* `Riemannian.Surgery.History.IsCapChart.exists_preimage_of_mem_ball`: balls about points of a
  cap chart lie in it.
* `Riemannian.Surgery.History.exists_derivSq_le_of_young_cap`: the bounds.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery.History

open Coord (Space)
open StandardCap (capMetric)

universe u

/-- **Balls in a cap chart.** Where the metric in a cap chart is at least a quarter of the cap at
the scale `Q`, the ball of radius `d` about the image of a point of the ball of radius `A₁`, with
`2 √Q d ≤ a`, lies in the image of the chart if its radius is large against `A₁` and `a`. -/
theorem IsCapChart.exists_preimage_of_mem_ball {S : Stage.{u}} {H : History S} {s δ Q R A₁ M a : ℝ}
    {ι : Space 3 → S.space.carrier} (hι : H.IsCapChart s δ Q R ι) (hQ : 0 < Q) (hA₁ : 0 < A₁)
    (hM : ∀ z ∈ Metric.closedBall (0 : Space 3) A₁, ‖StandardCap.capCoord z‖ ≤ M) (ha : 0 < a)
    (hR : 2 * Real.exp (A₁ * √|M| + a) < R)
    (hmet : ∀ z ∈ Metric.ball (0 : Space 3) R, ∀ v,
      StandardCap.capCoord z v v ≤ 4 * (Q * pullback (S.metric S.finish) ι z v v))
    {w₀ : Space 3} (hw₀ : w₀ ∈ Metric.ball 0 A₁) {y : S.space.carrier} {d : ℝ}
    (hd : 2 * √Q * d ≤ a) (hy : y ∈ Riemannian.ball (S.metric S.finish) (ι w₀) d) :
    ∃ u ∈ Metric.ball (0 : Space 3) R, ι u = y := by
  obtain ⟨e, hes, -, hee, he, -⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (I := 𝓡 3) (J := 𝓡 3) (n := ∞) Metric.isOpen_ball hι.injOn fun z hz =>
      Port.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint (Metric.isOpen_ball.mem_nhds hz) hι.contMDiffOn
        (by
          let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ι z
          exact ⟨hι.injective_mfderiv z hz,
            LinearMap.surjective_of_injective (f := L.toLinearMap) (hι.injective_mfderiv z hz)⟩)
  subst hee
  let _ : RiemannianBundle (fun x : Space 3 => TangentSpace (𝓡 3) x) :=
    ⟨(capMetric 3).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x) :=
    isContinuousRiemannianBundle (capMetric 3)
  -- the distance of the preimage of `x` from the tip of the cap
  have hw : Manifold.riemannianEDist (𝓡 3) (0 : Space 3) w₀ ≤ ENNReal.ofReal (A₁ * √|M|) := by
    refine Manifold.riemannianEDist_le_of_segment (f := id)
      (fun z _ => contMDiffAt_id) fun z hz => ?_
    refine le_of_eq_of_le (enorm_tangentSpace_eq (capMetric 3) _) ?_
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have hz' : z ∈ Metric.closedBall (0 : Space 3) A₁ :=
      (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self hA₁.le)
        (Metric.ball_subset_closedBall hw₀) hz
    rw [mfderiv_id]
    show StandardCap.capCoord z (w₀ - 0) (w₀ - 0) ≤ _
    rw [sub_zero]
    rw [mul_pow, Real.sq_sqrt (abs_nonneg M), mul_comm]
    refine ((le_abs_self _).trans ((StandardCap.capCoord z).le_opNorm₂ w₀ w₀)).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul ((hM z hz').trans (le_abs_self M))
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw₀).le 2) (sq_nonneg _)
      (abs_nonneg M)
  set K₀ : Set (Space 3) := {u | Manifold.riemannianEDist (𝓡 3) w₀ u ≤ ENNReal.ofReal a}
  have hK₀ : IsCompact K₀ :=
    isCompact_setOf_riemannianEDist_le (capMetric 3) StandardCap.isComplete_capMetric w₀ a
  have hK₀e : K₀ ⊆ e.source := fun u hu => by
    rw [hes, mem_ball_zero_iff]
    refine (StandardCap.norm_le_of_riemannianEDist_le (u₁ := 0) (R := A₁ * √|M| + a)
      (by positivity) (norm_zero.trans_le zero_le_one) ?_).trans_lt hR
    refine Manifold.riemannianEDist_triangle.trans ((add_le_add hw hu).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) ha.le]
  have hc : 0 < 1 / √(4 * Q) := by positivity
  obtain ⟨u, hu, hue⟩ := exists_preimage_of_riemannianEDist_lt (g := capMetric 3)
    (h := S.metric S.finish) (Φ := e) (p := w₀) (R := ENNReal.ofReal a) (z := y) he hc
    (fun z hz v => by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have h1 := hmet z (hes ▸ hz) v
      show 1 / (4 * Q) * StandardCap.capCoord z v v ≤ pullback (S.metric S.finish) e z v v
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith)
    hK₀ hK₀e (fun u hu => (le_of_lt hu : u ∈ K₀))
    (by
      refine lt_of_lt_of_le hy ?_
      rw [← ENNReal.ofReal_mul hc.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
      linarith)
  exact ⟨u, hes ▸ hK₀e (le_of_lt hu), hue⟩

/-- **The curvature near a young cap.** There is a time `θ₁` such that, where a point exists back
to a time `s ≥ t - θ₁ h²` at which a cap core is within `A h` of it, the derivatives of order
`j ≤ m` of the curvature in its ball of radius `A h` are at most `K j h^{-4-2j}`, for surgeries of
small quality and scale with canonical neighbourhoods; `K` depends on `A` alone. -/
theorem exists_derivSq_le_of_young_cap :
    ∃ θ₁ > 0, ∀ A : ℝ, 0 < A → ∃ K : ℕ → ℝ, ∀ C : ℝ, 0 < C → ∀ r₀ : ℝ, 0 < r₀ → ∀ m : ℕ,
      ∃ δ₀ > 0, ∃ h₀ > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h → P.h ≤ h₀ →
        0 ≤ P.C → P.C ≤ C → r₀ ≤ P.r → ∀ {S : Stage.{u}} {H : History S},
        H.IsBubblingOff P → H.CanonicalBefore P S.finish →
        ∀ {s : ℝ} {x : S.space.carrier}, s < S.finish → S.finish - s ≤ θ₁ * P.h ^ 2 →
          H.IsUnscathed s x →
          H.valueBack (fun B u z => u = B.start ∧ CapMeets P (A * P.h) B z) s x →
          ∀ y ∈ Riemannian.ball (S.metric S.finish) x (A * P.h), ∀ j ≤ m,
            Global.derivSq (S.metric S.finish) j y ≤ K j * (P.h ^ (4 + 2 * j))⁻¹ := by
  obtain ⟨θ₁, hθ₁, c, -, B, K, hyoung⟩ := exists_young_cap_chart.{u}
  refine ⟨θ₁ / 2, half_pos hθ₁.1, fun A hA => ?_⟩
  refine ⟨fun j => max (K j) 0 * 2 ^ (2 + j), fun C hC r₀ hr₀ m => ?_⟩
  -- the radii in the coordinates of the cap
  set A₁ := 2 * Real.exp (2 * A) + 1 with hA₁def
  have hA₁ : 0 < A₁ := by positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space 3) A₁).exists_bound_of_continuousOn
    (f := StandardCap.capCoord (E := Space 3))
    (StandardCap.isMetricOn_capCoord.contDiffOn.continuousOn.mono (subset_univ _))
  set D := A₁ * √|M| + 3 * A with hDdef
  have hD : 0 ≤ D := by positivity
  set A₂ := A₁ + 2 * Real.exp D with hA₂def
  have hA₁₂ : A₁ ≤ A₂ := le_add_of_nonneg_right (by positivity)
  obtain ⟨δ₀, hδ₀, h₀, hh₀, hchart⟩ := hyoung A₂ (hA₁.trans_le hA₁₂) C hC r₀ hr₀ m
  refine ⟨min δ₀ (min 1 (1 / A₁)), lt_min hδ₀ (lt_min one_pos (by positivity)), h₀, hh₀,
    fun {P} hδ hδle hh hhle hC0 hPC hPr {S H} hH hcn {s x} hs hθ hx hv y hy j hj => ?_⟩
  simp only [le_min_iff] at hδle
  obtain ⟨hδ₀', hδ1, hδA⟩ := hδle
  have hexp : A₁ < Real.exp P.δ⁻¹ := by
    rw [one_div, le_inv_comm₀ hδ hA₁] at hδA
    linarith [Real.add_one_le_exp P.δ⁻¹]
  -- the cap at the time `s`
  obtain ⟨B', HB, Φ, hE, hxΦ, hBs, hstart, Q, ψ, hQ, hQ', hψ, u₁, hu₁, hnear⟩ :=
    exists_isEarlier_start (N := fun B u z => u = B.start ∧ CapMeets P (A * P.h) B z)
      (fun _ _ _ h => h.1) hx hv
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hhQ : P.h ^ 2 * Q ≤ 2 :=
    (mul_le_mul_of_nonneg_left hQ' (sq_nonneg _)).trans_eq (by field_simp)
  have hsqrt : √Q * P.h ≤ √2 := by
    rw [← Real.sqrt_sq hh.le, ← Real.sqrt_mul hQ0.le, mul_comm Q]
    exact Real.sqrt_le_sqrt hhQ
  have hrR : A * P.h * √(2 * Q) ≤ 2 * A :=
    calc A * P.h * √(2 * Q) = A * √2 * (√Q * P.h) := by rw [Real.sqrt_mul zero_le_two]; ring
      _ ≤ A * √2 * √2 := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 2 * A := by rw [mul_assoc, Real.mul_self_sqrt zero_le_two]; ring
  obtain ⟨u₀, hu₀, hψu₀⟩ := exists_cap_point hψ hδ hδ1 hQ0 (show 0 < 2 * A by positivity)
    (show 2 * Real.exp (2 * A) < Real.exp P.δ⁻¹ by linarith) hrR (mem_closedBall_zero_iff.1 hu₁)
    (z := Φ x) ((Riemannian.mem_ball_comm _).1 hnear)
  have hv₁ : H.valueBack (fun B u z => u = B.start ∧ ∃ ψ : Space 3 → B.space.carrier,
      IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ z ∈ ψ '' Metric.ball 0 A₁) s x := by
    rw [hE.valueBack_eq (fun _ _ _ _ _ => rfl) hH (hBs ▸ B'.start_lt_finish),
      valueBack_of_start_le _ hBs.le]
    exact ⟨hBs.symm, ψ, hψ, u₀, mem_ball_zero_iff.2 (by linarith), hψu₀⟩
  have hsQ : (S.finish - s) * Q ≤ θ₁ := by
    refine (mul_le_mul_of_nonneg_right hθ hQ0.le).trans ?_
    nlinarith [hθ₁.1]
  obtain ⟨ι, hι, ⟨w₀, hw₀, rfl⟩, -, hbd, -⟩ :=
    hchart hδ hδ₀' hh hhle hC0 hPC hPr hH hcn hs hsQ hQ hx (Metric.ball_subset_ball hA₁₂) hv₁
  have hd : 2 * √Q * (A * P.h) ≤ 3 * A := by
    nlinarith [mul_le_mul_of_nonneg_left (hsqrt.trans
      (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩ : √(2 : ℝ) ≤ 3 / 2)) hA.le]
  obtain ⟨u, hu, rfl⟩ := hι.exists_preimage_of_mem_ball hQ0 hA₁ hM (show 0 < 3 * A by positivity)
    (lt_add_of_pos_left _ hA₁) (fun z hz v => ((hbd z hz).2.2 v).2) hw₀ hd hy
  refine ((hbd u hu).2.1 j hj).trans ?_
  have h2 : Q ≤ 2 / P.h ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  refine (mul_le_mul (le_max_left (K j) 0) (pow_le_pow_left₀ hQ0.le h2 _) (by positivity)
    (le_max_right _ _)).trans_eq ?_
  rw [div_pow, ← pow_mul, div_eq_mul_inv, show 2 * (2 + j) = 4 + 2 * j by ring]
  ring

end Riemannian.Surgery.History
