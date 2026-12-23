/-
Caps with curved tips survive surgeries.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapCoordinates
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Lemmas.Riemannian.Surgery.Necks.NeckRicci

/-!
# Caps with curved tips survive surgeries

The part that survives a surgery is bounded by the middle spheres of necks of quality `δ`. A
connected chart of moderate size that loses only some of its points therefore meets a middle
sphere, so its centre lies in that neck and has a direction of small Ricci curvature.

* `Riemannian.Surgery.IsSurgery.exists_isNeck_of_mem_frontier`: the boundary of what survives.
* `Riemannian.Surgery.exists_mapsTo_target_of_ricci_le`: charts with curved centres survive as a
  whole.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **The boundary of what survives a surgery** of quality at most `1` lies on the middle spheres
of its necks. -/
theorem IsSurgery.exists_isNeck_of_mem_frontier {P : SurgeryParams} {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (hsurg : IsSurgery P A B old)
    (hδ : 0 < P.δ) (hδle : P.δ ≤ 1) {p : A.space.carrier} (hp : p ∈ closure old.target)
    (hpn : p ∉ old.target) :
    ∃ (Q : ℝ) (φ : Space 3 → A.space.carrier),
      IsNeck (A.metric A.finish) P.δ Q φ ∧ Q ≤ 2 * (P.h ^ 2)⁻¹ ∧ ∃ z, ‖z‖ = 1 ∧ φ z = p := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hp
  set U := Ultrafilter.of (𝓝[old.target] p) with hU
  have hUp : (U : Filter A.space.carrier) ≤ 𝓝[old.target] p := Ultrafilter.of_le _
  have htar : ∀ᶠ a in (U : Filter A.space.carrier), a ∈ old.target := hUp self_mem_nhdsWithin
  have hlim : Tendsto id (U : Filter A.space.carrier) (𝓝 p) := hUp.trans nhdsWithin_le_nhds
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map old.symm) univ_mem
  have hx' : Tendsto old.symm (U : Filter A.space.carrier) (𝓝 x) := hx
  -- the limit in the new stage is a new point
  have hxs : x ∉ old.source := fun hxs => hpn <| by
    have h1 : Tendsto id (U : Filter A.space.carrier) (𝓝 (old x)) :=
      ((old.continuousAt hxs).tendsto.comp hx').congr' (htar.mono fun a ha => old.right_inv ha)
    exact tendsto_nhds_unique hlim h1 ▸ old.map_source hxs
  obtain ⟨Q, ψ, φ, -, hQ, hψ, ⟨z, hz, rfl⟩, hdisj, hφ, hold⟩ := hsurg.exists_cap x hxs
  obtain ⟨Φ, hsrc, rfl, -, -⟩ := hψ.exists_openPartialHomeomorph hδ hδle hφ.scale_pos
  have h1 : (1 : ℝ) < Real.exp P.δ⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 hδ)
  have hzs : z ∈ Φ.source := by
    rw [hsrc]
    exact Metric.closedBall_subset_ball h1 hz
  -- the points of the chart in the common part are outside the unit ball
  have hout : ∀ w ∈ Φ.source, Φ w ∈ old.source → 1 < ‖w‖ := fun w hw hwo => by
    by_contra hle
    push Not at hle
    have hcl : w ∈ closure (Metric.ball (0 : Space 3) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.2 hle
    obtain ⟨v, ⟨hv, hvs⟩, hvb⟩ := mem_closure_iff_nhds.1 hcl _
      (inter_mem ((Φ.continuousAt hw).preimage_mem_nhds (old.open_source.mem_nhds hwo))
        (Φ.open_source.mem_nhds hw))
    exact disjoint_left.1 hdisj ⟨v, hvb, rfl⟩ hv
  have hz' : Tendsto (fun a => Φ.symm (old.symm a)) (U : Filter A.space.carrier) (𝓝 z) := by
    have h := (Φ.continuousAt_symm (Φ.map_source hzs)).tendsto.comp hx'
    rwa [Φ.left_inv hzs] at h
  have hev : ∀ᶠ a in (U : Filter A.space.carrier),
      Φ (Φ.symm (old.symm a)) = old.symm a ∧ 1 < ‖Φ.symm (old.symm a)‖ := by
    filter_upwards [htar, hx' (Φ.open_target.mem_nhds (Φ.map_source hzs))] with a ha ha'
    have e := Φ.right_inv ha'
    exact ⟨e, hout _ (Φ.map_target ha') (by rw [e]; exact old.map_target ha)⟩
  have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz)
    (ge_of_tendsto hz'.norm (hev.mono fun a ha => ha.2.le))
  have hzshell := mem_shell_of_norm_eq_one (inv_pos.2 hδ) hz1
  refine ⟨Q, φ, hφ, hQ, z, hz1, tendsto_nhds_unique ?_ hlim⟩
  refine (((hφ.contMDiffOn.contMDiffAt ((isOpen_shell 3 _).mem_nhds hzshell)).continuousAt.tendsto
    ).comp hz').congr' ?_
  filter_upwards [htar, hev, hz' ((isOpen_shell 3 _).mem_nhds hzshell)] with a ha he hs
  have h2 := (hold _ hs he.2).2
  rw [he.1, old.right_inv ha] at h2
  exact h2.symm

/-- **Charts with curved centres survive.** For `c > 0` and surgeries of small quality, let a
chart on a ball of radius `r` at a surgery time have metrics at most `Λ² / Q` times the Euclidean
one and Ricci curvature at least `c Q` at its centre, where `(2 Λ r + 1) δ < 1` and `h⁻² ≤ 2 Q`.
If one of its points survives the surgery, all do. -/
theorem exists_mapsTo_target_of_ricci_le {c : ℝ} (hc : 0 < c) :
    ∃ δ₀ > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → ∀ {A B : Stage.{u}}
      {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}, IsSurgery P A B old →
      ∀ {Q r Λ : ℝ} {ι : Space 3 → A.space.carrier}, 0 < Q → (P.h ^ 2)⁻¹ ≤ 2 * Q → 0 ≤ Λ →
        (2 * Λ * r + 1) * P.δ < 1 → ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι (Metric.ball 0 r) →
        (∀ y ∈ Metric.ball (0 : Space 3) r, ∀ v,
          Q * pullback (A.metric A.finish) ι y v v ≤ Λ ^ 2 * ‖v‖ ^ 2) →
        (∀ v : TangentSpace (𝓡 3) (ι 0), c * Q * (A.metric A.finish).inner (ι 0) v v ≤
          ricciTensor (A.metric A.finish) (ι 0) v v) →
        (∃ y ∈ Metric.ball (0 : Space 3) r, ι y ∈ old.target) →
        MapsTo ι (Metric.ball 0 r) old.target := by
  obtain ⟨δ₂, hδ₂, hneck⟩ := exists_ricciTensor_lt_of_isNeck.{u} (show 0 < c / 4 by positivity)
  refine ⟨min δ₂ 1, by positivity,
    fun {P} hδ hδle {A B old} hsurg {Q r Λ ι} hQ hQh hΛ hsmall hι hmet hric hmeet => ?_⟩
  by_contra hnot
  obtain ⟨y₁, hy₁, hy₁t⟩ := hmeet
  -- a point of the chart on the boundary of the target
  obtain ⟨z, hz, hzc, hzt⟩ : ∃ z ∈ Metric.ball (0 : Space 3) r,
      ι z ∈ closure old.target ∧ ι z ∉ old.target := by
    by_contra hno
    push Not at hno
    set S := Metric.ball (0 : Space 3) r ∩ ι ⁻¹' old.target
    have hSo : IsOpen S := hι.continuousOn.isOpen_inter_preimage Metric.isOpen_ball old.open_target
    refine hnot fun y hy => ((convex_ball (0 : Space 3) r).isPreconnected.subset_of_closure_inter_subset
      hSo ⟨y₁, hy₁, hy₁, hy₁t⟩ ?_ hy).2
    rintro w ⟨hwc, hw⟩
    refine ⟨hw, hno w hw ?_⟩
    exact ((hι.continuousOn w hw).mono inter_subset_left).mem_closure hwc fun v hv => hv.2
  obtain ⟨Qn, φ, hφ, hQn, a, ha, hφa⟩ :=
    hsurg.exists_isNeck_of_mem_frontier hδ (hδle.trans (min_le_right _ _)) hzc hzt
  have hr : 0 < r := dist_nonneg.trans_lt hz
  have h0 : (0 : Space 3) ∈ Metric.ball (0 : Space 3) r := Metric.mem_ball_self hr
  -- the centre lies in the neck
  have hball : ι 0 ∈ Riemannian.ball (A.metric A.finish) (φ a) ((2 * Λ * r + 1) / √Qn) := by
    let _ : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(A.metric A.finish).toRiemannianMetric⟩
    rw [hφa]
    have hseg := (convex_ball (0 : Space 3) r).segment_subset hz h0
    refine lt_of_le_of_lt (Manifold.riemannianEDist_le_of_segment (a := ENNReal.ofReal (Λ * r / √Q))
      (fun w hw => (hι.contMDiffAt (Metric.isOpen_ball.mem_nhds (hseg hw))).of_le (by simp))
      fun w hw => ?_) ((ENNReal.ofReal_lt_ofReal_iff (by
        have := hφ.scale_pos
        positivity)).2 ?_)
    · rw [enorm_tangentSpace_eq (A.metric A.finish)]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      rw [div_pow, Real.sq_sqrt hQ.le, le_div_iff₀ hQ, mul_comm]
      refine (hmet w (hseg hw) (0 - z)).trans ?_
      rw [mul_pow]
      gcongr
      rw [zero_sub, norm_neg]
      exact (mem_ball_zero_iff.1 hz).le
    · rw [div_lt_div_iff₀ (Real.sqrt_pos.2 hQ) (Real.sqrt_pos.2 hφ.scale_pos)]
      have hs : √Qn ≤ 2 * √Q := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hQ.le]
        linarith
      calc Λ * r * √Qn ≤ Λ * r * (2 * √Q) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ < (2 * Λ * r + 1) * √Q := by nlinarith [Real.sqrt_pos.2 hQ]
  have hL : |Real.log ‖a‖| + (2 * Λ * r + 1) < P.δ⁻¹ := by
    rw [ha, Real.log_one, abs_zero, zero_add, inv_eq_one_div, lt_div_iff₀ hδ]
    exact hsmall
  obtain ⟨b, hb, hbe, -⟩ := hφ.exists_abs_log_le_of_mem_ball (hδle.trans (min_le_right _ _))
    (norm_pos_iff.1 (ha ▸ one_pos)) hL hball
  obtain ⟨v, hv⟩ := hneck hφ (hδle.trans (min_le_left _ _)) b hb
  rw [← hbe] at hric
  have h1 := hric v
  have h2 : (0 : ℝ) ≤ (A.metric A.finish).inner (φ b) v v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact ((A.metric A.finish).pos (φ b) v hv0).le
  nlinarith [mul_le_mul_of_nonneg_right (show Qn ≤ 4 * Q by linarith) h2]

end Riemannian.Surgery

end
