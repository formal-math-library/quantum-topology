/-
The sub-ball of universal volume ratio in a closed manifold.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.ComponentRestriction
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Spatial
import Canon.Lemmas.Riemannian.VolumeComparison.Strainer.SubBall

/-!
# A sub-ball of universal volume ratio

The slices of a flow with surgeries need not be connected.  On the component of the centre a ball
of radius `r` with sectional curvature at least `-r⁻²` and volume at least `w r³` has a sub-ball of
radius at least `θ r` and at most `r / 4` whose volume ratio does not depend on `w`, by comparison
of volumes down to the radius `r / 64`.

* `Riemannian.exists_fat_subball_of_compactSpace`: the sub-ball.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Set MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

universe u

/-- **A sub-ball of universal volume ratio** in a closed manifold, connected or not. -/
theorem exists_fat_subball_of_compactSpace :
    ∃ w₀ > 0, ∀ w, 0 < w → ∃ θ > 0, ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
      [CompactSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (z : M) (r : ℝ), 0 < r →
      CurvatureMemOn g (Riemannian.ball g z r) (Ici (-(r ^ 2)⁻¹)) →
      ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure g (Riemannian.ball g z r) →
      ∃ z₀ ρ, θ * r ≤ ρ ∧ ρ ≤ r / 4 ∧ z₀ ∈ Riemannian.ball g z (r / 4) ∧
        ENNReal.ofReal (w₀ * ρ ^ 3) ≤ Riemannian.volumeMeasure g (Riemannian.ball g z₀ ρ) := by
  obtain ⟨w₀, hw₀, hmain⟩ := exists_fat_subball.{u}
  refine ⟨w₀, hw₀, fun w hw => ?_⟩
  obtain ⟨θ, hθ, hsub⟩ :=
    hmain (w / (6 * Real.exp (2 * 1 ^ 2) * 1) ^ 3 / 64 ^ 3) (by positivity)
  refine ⟨θ, hθ, fun M _ _ _ _ _ _ _ g z r hr hK hvol => ?_⟩
  obtain ⟨U, g', hzU, hcpt, hconn, hd, hfg⟩ := Surgery.exists_comap_connectedComponent g z
  obtain ⟨m, hm, hdist⟩ := exists_metricSpace g'
  let _ : MetricSpace U := m.replaceTopology hm.symm
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have hne : Nonempty U := ⟨⟨z, hzU⟩⟩
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have himage : ∀ y : U, ∀ c,
      Riemannian.ball g (y : M) c = Subtype.val '' Riemannian.ball g' y c :=
    Geometrisation.ball_eq_image_comap hsm Subtype.val_injective hd hfg
  have hball : ∀ y c, Riemannian.ball g' y c = Metric.ball y c := ball_eq_metricBall hdist
  obtain ⟨Φ, hΦ, hsrc, htgt, hcl, hsymm⟩ :=
    Geometrisation.exists_partialHomeomorph_comap hsm Subtype.val_injective hd
  -- the measures of corresponding balls
  have hvolball : ∀ y : U, ∀ c, Riemannian.volumeMeasure g' (Riemannian.ball g' y c) =
      Riemannian.volumeMeasure g (Riemannian.ball g (y : M) c) := fun y c => by
    have hmap := Global.map_restrict_volumeMeasure (g := g') (h := g) (Φ := Φ)
      (hΦ ▸ hsm.contMDiffOn) (by rw [hΦ]; exact fun x _ v w => (hfg x v w).symm)
    rw [hsrc, Measure.restrict_univ, htgt] at hmap
    rw [himage, ← hmap, Measure.map_apply_of_aemeasurable
      ((htgt ▸ hsymm.continuousOn).aemeasurable hcl.measurableSet)
        (isOpen_ball g' y c).measurableSet,
      Measure.restrict_apply' hcl.measurableSet]
    congr 1
    ext p
    constructor
    · rintro ⟨hp, hpr⟩
      exact ⟨Φ.symm p, hp, by rw [← hΦ, Φ.right_inv (htgt ▸ hpr)]⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, q, rfl⟩
      rwa [mem_preimage, ← hΦ, Φ.left_inv (hsrc ▸ mem_univ q)]
  have hK' : CurvatureMemOn g' (Riemannian.ball g' ⟨z, hzU⟩ r) (Ici (-(r ^ 2)⁻¹)) :=
    (Geometrisation.curvatureMemOn_comap_iff hsm hfg _ _).1 (by rwa [← himage])
  obtain ⟨q, ρ, hρl, hρu, hρv⟩ := hsub U g' hdist ⟨z, hzU⟩ r hr
    (fun e he p hp hpb u v huv => by
      have h1 := hK' _ (by rwa [hball]) e he (e.map_target hp) u v huv
      rwa [e.right_inv hp] at h1) (by
    have h1 := ofReal_mul_pow_le_volume_ball (a := 1) (x := z) (z := z) (c := r / 64) hr
      (by positivity) (by linarith) (one_mul r).ge hK subset_rfl hvol
    rw [← hball, hvolball]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    ring)
  have hρ0 : 0 < ρ := (mul_pos hθ hr).trans_le hρl
  refine ⟨(q : M), ρ, hρl, by linarith [dist_nonneg (x := (⟨z, hzU⟩ : U)) (y := q)], ?_, ?_⟩
  · rw [himage ⟨z, hzU⟩, hball]
    exact mem_image_of_mem _ (Metric.mem_ball'.2 (by linarith))
  · rwa [← hvolball, hball]

end Riemannian
