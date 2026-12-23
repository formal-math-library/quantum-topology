/-
The tips of young caps.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCap

/-!
# The tips of young caps

A point that a surgery made a short time ago is joined to the tip of its cap by a connected set of
diameter of the order of `h` on which `R` is comparable with `h⁻²`, and at the tip the Ricci
curvature is at least a multiple of `h⁻²`.

* `Riemannian.Surgery.History.IsNewAt.exists_valueBack_cap`: the cap of a new point.
* `Riemannian.Surgery.exists_young_tip`: the tip.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)

universe u

/-- Where its trajectory begins, a point made by a surgery lies in the core of a cap of scale about
`h⁻²`. -/
theorem History.IsNewAt.exists_valueBack_cap {P : SurgeryParams} {s : ℝ} :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier}, H.IsBubblingOff P → H.IsNewAt s x →
      ∃ Q : ℝ, (P.h ^ 2)⁻¹ / 2 ≤ Q ∧ Q ≤ 2 * (P.h ^ 2)⁻¹ ∧
        H.valueBack (fun B u z => u = B.start ∧ ∃ ψ : Space 3 → B.space.carrier,
          IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ z ∈ ψ '' Metric.ball 0 2) s x
  | _, .start _, _, _, h => h.elim
  | _, .surgery H B old, x, hH, h => by
    rcases h with ⟨rfl, hxs⟩ | ⟨hlt, hxs, h⟩
    · obtain ⟨Q, ψ, -, hQ, hQ', hψ, hxψ, -⟩ := hH.2.1.exists_cap x hxs
      refine ⟨Q, hQ, hQ', ?_⟩
      simp only [History.valueBack, if_pos le_rfl]
      exact ⟨trivial, ψ, hψ, image_mono (Metric.closedBall_subset_ball one_lt_two) hxψ⟩
    · obtain ⟨Q, hQ, hQ', hv⟩ := History.IsNewAt.exists_valueBack_cap hH.1 h
      refine ⟨Q, hQ, hQ', ?_⟩
      simp only [History.valueBack, if_neg hlt.not_ge]
      exact hv

/-- **The tip of a young cap.** There are universal `θ`, `c`, `D` and `B` such that, for surgeries
of small quality and scale, a point made at most `θ h²` ago is joined to a point with
`Ric ≥ c h⁻² g` by a connected set in its ball of radius `D h`, on which `c h⁻² ≤ R ≤ B h⁻²`. -/
theorem exists_young_tip :
    ∃ θ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D B : ℝ, ∀ C : ℝ, ∀ r₁ > (0 : ℝ),
      ∃ δ₀ > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ P : SurgeryParams, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → 0 ≤ P.C → P.C ≤ C → r₁ ≤ P.r →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P S.finish →
      ∀ s w, H.IsNewAt s w → S.finish - s ≤ θ * P.h ^ 2 →
        ∃ p U, IsPreconnected U ∧ w ∈ U ∧ p ∈ U ∧ U ⊆ ball (S.metric S.finish) w (D * P.h) ∧
          (∀ y ∈ U, c * (P.h ^ 2)⁻¹ ≤ scal (S.metric S.finish) y ∧
            scal (S.metric S.finish) y ≤ B * (P.h ^ 2)⁻¹) ∧
          ∀ v, c * (P.h ^ 2)⁻¹ * (S.metric S.finish).inner p v v ≤
            ricciTensor (S.metric S.finish) p v v := by
  obtain ⟨θ₁, hθ₁, c, hc, B, K, hyoung⟩ := History.exists_young_cap_chart.{u}
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space 3) 2).exists_bound_of_continuousOn
    (f := StandardCap.capCoord (E := Space 3))
    (StandardCap.isMetricOn_capCoord.contDiffOn.continuousOn.mono (subset_univ _))
  set Λ := √(4 * |M|)
  refine ⟨θ₁ / 2, half_pos hθ₁.1, c / 2, half_pos hc, 2 * (4 * Λ) + 1, 2 * |B|,
    fun C r₁ hr₁ => ?_⟩
  obtain ⟨δ₀, hδ₀, h₀, hh₀, hyoung⟩ :=
    hyoung 2 two_pos (max C 1) (lt_max_of_lt_right one_pos) r₁ hr₁ 0
  refine ⟨δ₀, hδ₀, h₀, hh₀,
    fun P hδ hδle hh hhle hC0 hPC hPr {S H} hH hcn s w hnew hage => ?_⟩
  obtain ⟨Q, hQh, hQh', hv⟩ := hnew.exists_valueBack_cap hH
  have hh2 : 0 < (P.h ^ 2)⁻¹ := by positivity
  have hQ : 0 < Q := lt_of_lt_of_le (half_pos hh2) hQh
  have hsS : s < S.finish := hnew.le_start.trans_lt S.start_lt_finish
  have hθ : (S.finish - s) * Q ≤ θ₁ := by
    refine (mul_le_mul hage hQh' hQ.le (mul_nonneg (half_pos hθ₁.1).le (sq_nonneg _))).trans_eq ?_
    field_simp
  obtain ⟨ι, hι, ⟨z, hz, hzw⟩, -, hbd, hric⟩ := hyoung hδ hδle hh hhle hC0
    (hPC.trans (le_max_left _ _)) hPr hH hcn hsS hθ hQh hnew.isUnscathed subset_rfl hv
  refine ⟨ι 0, ι '' Metric.ball 0 2, (convex_ball _ _).isPreconnected.image _
    hι.contMDiffOn.continuousOn, ⟨z, hz, hzw⟩, mem_image_of_mem _ (Metric.mem_ball_self two_pos),
    ?_, forall_mem_image.2 fun y hy => ⟨?_, ?_⟩, fun v => le_trans ?_ (hric v)⟩
  · let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(S.metric S.finish).toRiemannianMetric⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← hzw]
    have hseg := (convex_ball (0 : Space 3) 2).segment_subset hz hy
    refine lt_of_le_of_lt (Manifold.riemannianEDist_le_of_segment
      (a := ENNReal.ofReal (Λ * 4 / √Q))
      (fun u hu => (hι.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds (hseg hu))).of_le
        (by simp))
      fun u hu => ?_) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    · rw [enorm_tangentSpace_eq (S.metric S.finish)]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      rw [div_pow, Real.sq_sqrt hQ.le, le_div_iff₀ hQ, mul_comm, mul_pow,
        Real.sq_sqrt (by positivity)]
      refine ((hbd u (hseg hu)).2.2 (y - z)).1.trans ?_
      have h1 : StandardCap.capCoord u (y - z) (y - z) ≤ |M| * ‖y - z‖ ^ 2 :=
        calc StandardCap.capCoord u (y - z) (y - z) ≤
              ‖StandardCap.capCoord u‖ * ‖y - z‖ * ‖y - z‖ :=
              (le_abs_self _).trans ((StandardCap.capCoord u).le_opNorm₂ _ _)
          _ ≤ |M| * ‖y - z‖ ^ 2 := by
              rw [mul_assoc, ← sq]
              exact mul_le_mul_of_nonneg_right ((hM u (Metric.ball_subset_closedBall
                (hseg hu))).trans (le_abs_self M)) (sq_nonneg _)
      have h2 : ‖y - z‖ ≤ 4 := (norm_sub_le y z).trans (by
        linarith [mem_ball_zero_iff.1 hy, mem_ball_zero_iff.1 hz])
      have h3 : |M| * ‖y - z‖ ^ 2 ≤ |M| * 4 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (abs_nonneg _)
      linarith
    · rw [div_lt_iff₀ (Real.sqrt_pos.2 hQ)]
      have hs : (2 * P.h)⁻¹ ≤ √Q := by
        refine Real.le_sqrt_of_sq_le (le_trans ?_ hQh)
        rw [inv_pow, mul_pow, mul_inv]
        linarith
      have hhs : 1 / 2 ≤ P.h * √Q := le_trans (le_of_eq (by field_simp))
        (mul_le_mul_of_nonneg_left hs hh.le)
      calc Λ * 4 < (2 * (4 * Λ) + 1) * (1 / 2) := by linarith
        _ ≤ (2 * (4 * Λ) + 1) * (P.h * √Q) := by gcongr
        _ = (2 * (4 * Λ) + 1) * P.h * √Q := by ring
  · linarith [(hbd y hy).1.1, mul_le_mul_of_nonneg_left hQh hc.le]
  · refine (hbd y hy).1.2.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) hQ.le).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hQh' (abs_nonneg B)]
  · exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hQh hc.le])
      (Global.inner_apply_self_nonneg (h := S.metric S.finish) _ v)

end Riemannian.Surgery

end
