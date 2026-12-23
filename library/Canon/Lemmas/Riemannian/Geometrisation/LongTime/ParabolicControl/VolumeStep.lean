/-
Volume and curvature along the trajectory of a ball that caps avoid.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.CurvatureFromFinalVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.OneBall

/-!
# Volume and curvature along a ball that caps avoid

Over an interval of length at most `τ r²` let a point be unscathed, let the balls of radius `r`
about its trajectory have sectional curvature at least `-r⁻²`, let no cap core come within `r` of
it at the surgeries, and let the final ball have volume at least `w r³`.  Then these balls have
volume at least `w' r³` and the scalar curvature at the centre is at most `L / r² + L / (u - a)`
at the times `u` after `a`.  This is what parabolic control of one ball asks of histories, with
`τ`, `L` and `w'` depending on `w` alone.

* `Riemannian.Surgery.exists_volume_scalBack_le_of_not_capMeets`: the two bounds.

Route: curvature from the final volume, balls that caps avoid consisting of old points.
-/

open scoped Manifold ContDiff
open Bundle Set MeasureTheory
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

/-- **Volume and curvature along a ball that caps avoid.** For `w` there are `τ`, `L` and a
smaller ratio `w'` such that over an interval of length at most `τ r²` the balls of radius `r`
about the trajectory keep volume at least `w' r³`, with `R ≤ L / r² + L / (u - a)` at the centre. -/
theorem exists_volume_scalBack_le_of_not_capMeets {w : ℝ} (hw : 0 < w) :
    ∃ w' τ L : ℝ, 0 < w' ∧ w' ≤ w ∧ 0 < τ ∧ 0 < L ∧ ∀ {P : SurgeryParams} {S : Stage.{u}}
      {H : History S} [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      H.IsBubblingOff P →
      ∀ {a r : ℝ} {x : S.space.carrier}, 0 < r → a < S.finish →
        S.finish - a ≤ τ * r ^ 2 → H.IsUnscathed a x →
        H.ForallBack (fun B u z => CurvatureMemOn (B.metric u)
          (Riemannian.ball (B.metric u) z r) (Ici (-(r ^ 2)⁻¹))) a x →
        H.ForallBack (fun B u z => a < u → u = B.start → ¬ CapMeets P r B z) a x →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ u ∈ Ioc a S.finish,
          H.valueBack (fun B u z => ∀ [MeasurableSpace B.space.carrier]
            [BorelSpace B.space.carrier], ENNReal.ofReal (w' * r ^ 3) ≤
              Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z r)) u x ∧
          H.scalBack u x ≤ L / r ^ 2 + L / (u - a) := by
  obtain ⟨τ, L, w', hτ, hL, hw', h⟩ := exists_scal_le_of_final_volume_ge.{u} hw
  refine ⟨min w' w, τ, L, lt_min hw' hw, min_le_right _ _, hτ, hL, ?_⟩
  intro P S H _ _ hH a r x hr ha hτr hu hsec hguard hvol u hu'
  obtain ⟨hv, -, hR, -⟩ := h P hH (good := fun B z => ¬ CapMeets P r B z) hr ha hτr
    (fun hsurg _ hz => hsurg.ball_subset_source hz) hu
    ((hsec.and hguard).imp fun B t z hh =>
      ⟨fun y hy => hh.1.mono (singleton_subset_iff.2 hy) subset_rfl, hh.2⟩) hvol u hu'
  refine ⟨History.valueBack_mono (fun B t z hz => ?_) hv, hR⟩
  intro _ _
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hr.le 3))).trans hz

end Riemannian.Surgery
