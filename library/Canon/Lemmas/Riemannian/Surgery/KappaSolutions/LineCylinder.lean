/-
A solution with a line is a round cylinder.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.NeckPath
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SmoothSplitting

/-!
# Lines in kappa solutions

A line annihilates a plane of the curvature, so a solution with a line is not of positive
curvature; by rigidity it is a quotient of the round cylinder, and the antipodal quotient has no
line, its level spheres having bounded diameter and only one end.

* `Riemannian.KappaSolutions.not_hasPositiveSectionalCurvature_of_line`.
* `Riemannian.Surgery.IsCylinderMap.dist_map_le`: distances of images.
* `Riemannian.Surgery.IsCylinderMap.false_of_line`: the antipodal quotient has no line.
* `Riemannian.KappaSolutions.exists_isCylinderMap_of_line`.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

/-- A path of speed at most `s` for unit time bounds the distance by `s`. -/
theorem dist_le_of_speed_le {n : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {γ : ℝ → M} {s : ℝ} (hs : 0 ≤ s) (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc 0 1))
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) 1, g.inner (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)
      (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) ≤ s ^ 2) :
    dist (γ 0) (γ 1) ≤ s := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hs, ← hd]
  refine (Manifold.riemannianEDist_le_pathELength hγ rfl rfl zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine (MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht => (?_ : _ ≤ ENNReal.ofReal s)).trans ?_
  · rw [enorm_tangentSpace_eq g]
    exact ENNReal.ofReal_le_ofReal
      ((Real.sqrt_le_sqrt (hspeed t ht)).trans_eq (Real.sqrt_sq hs))
  · rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

namespace Surgery

variable {H : Type*} [MetricSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
  [IsManifold (𝓡 3) ∞ H]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}
  {Q : ℝ} {ρ : EuclideanSpace ℝ (Fin 3) → H}

/-- **Distances in the image of a cylinder**: at most the difference of the heights, plus `4`,
times the scale. -/
theorem IsCylinderMap.dist_map_le (h : IsCylinderMap g Q ρ)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : H, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {a b : Space 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    dist (ρ a) (ρ b) ≤ √(2 / Q) * (|Real.log ‖b‖ - Real.log ‖a‖| + 4) := by
  obtain ⟨w, w', hwC, hw0, hw1, hwd, hwne, hspeed⟩ := exists_contDiff_cylinder_path ha hb
  have hQ := h.scale_pos
  set s := |Real.log ‖b‖ - Real.log ‖a‖| + 4
  have hs : 0 ≤ s := by positivity
  rw [← hw0, ← hw1]
  refine dist_le_of_speed_le (γ := ρ ∘ w) hd (by positivity) ?_ fun t ht => ?_
  · exact fun t _ => ((h.contMDiffAt _ (hwne t).1).of_le
      (WithTop.coe_le_coe.2 le_top)).comp_contMDiffWithinAt t
        hwC.contMDiff.contMDiffAt.contMDiffWithinAt
  · let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ρ (w t)
    have hder : mfderiv 𝓘(ℝ) (𝓡 3) (ρ ∘ w) t 1 = L (w' t) := by
      rw [mfderiv_comp t ((h.contMDiffAt _ (hwne t).1).mdifferentiableAt (by simp))
        (hwd t).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
      show L (fderiv ℝ w t 1) = L (w' t)
      rw [(hwd t).hasFDerivAt.fderiv]
      simp
    have h1 := h.inner_eq (hwne t).1 (w' t) (w' t)
    rw [real_inner_self_eq_norm_sq] at h1
    change Q * g.inner (ρ (w t)) (L (w' t)) (L (w' t)) = _ at h1
    show g.inner (ρ (w t)) _ _ ≤ _
    rw [hder, mul_pow, Real.sq_sqrt (by positivity),
      show g.inner (ρ (w t)) (L (w' t)) (L (w' t)) =
        2 / Q * (‖w' t‖ / ‖w t‖) ^ 2 by
          rw [div_mul_eq_mul_div, eq_div_iff hQ.ne', mul_comm _ Q, h1, div_pow]
          ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hspeed t) 2)
      (by positivity)

/-- **The antipodal quotient of the cylinder has no line.** -/
theorem IsCylinderMap.false_of_line (h : IsCylinderMap g Q ρ)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : H, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    (hsurj : ρ '' {0}ᶜ = univ) {c : ℝ} (hc : 0 < c)
    (hfib : ∀ x ≠ 0, ∀ y ≠ 0, ρ x = ρ y ↔ y = x ∨ y = -((c / ‖x‖ ^ 2) • x))
    {σ : ℝ → H} (hσ : Isometry σ) : False := by
  choose r hr0 hr using fun z : H => (hsurj.ge (mem_univ z) : z ∈ ρ '' {0}ᶜ)
  -- the height above the middle sphere
  set lv : Space 3 → ℝ := fun x => |Real.log ‖x‖ - Real.log c / 2|
  set u : H → ℝ := fun z => lv (r z)
  have hu : ∀ x ≠ 0, u (ρ x) = lv x := fun x hx => by
    rcases (hfib x hx (r (ρ x)) (hr0 _)).1 (hr _).symm with he | he
    · simp only [u, he]
    · simp only [u, he, lv]
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.log_mul (by positivity) hn.ne', Real.log_div hc.ne' (by positivity), Real.log_pow]
      rw [← abs_neg]
      congr 1
      push_cast
      ring
  have hlv : ∀ x : Space 3, x ≠ 0 → ContinuousAt lv x := fun x hx =>
    ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hx)).sub continuousAt_const).abs
  have huc : Continuous u := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rw [ContinuousAt, ← hr z, ← Manifold.map_nhds_eq_of_bijective_mfderiv
      ((h.contMDiffAt _ (hr0 z)).of_le (WithTop.coe_le_coe.2 le_top))
      (h.bijective_mfderiv (hr0 z)), tendsto_map'_iff, hu _ (hr0 z)]
    refine (hlv _ (hr0 z)).congr' ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (hr0 z)] with x hx
    exact (hu x hx).symm
  -- each point has a representative outside the middle sphere
  have hup : ∀ z : H, ∃ x : Space 3, x ≠ 0 ∧ ρ x = z ∧ Real.log ‖x‖ = Real.log c / 2 + u z := by
    intro z
    rcases le_total (Real.log c / 2) (Real.log ‖r z‖) with hle | hle
    · exact ⟨r z, hr0 z, hr z, by simp only [u, lv, abs_of_nonneg (sub_nonneg.2 hle)]; ring⟩
    · have hn : 0 < ‖r z‖ := norm_pos_iff.2 (hr0 z)
      refine ⟨-((c / ‖r z‖ ^ 2) • r z), neg_ne_zero.2 (smul_ne_zero (by positivity) (hr0 z)),
        ((hfib _ (hr0 z) _ (neg_ne_zero.2 (smul_ne_zero (by positivity) (hr0 z)))).2
          (Or.inr rfl)).symm.trans (hr z), ?_⟩
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.log_mul (by positivity) hn.ne', Real.log_div hc.ne' (by positivity), Real.log_pow]
      simp only [u, lv, abs_of_nonpos (sub_nonpos.2 hle)]
      push_cast
      ring
  set T := √(2 / Q) * 4 + 1
  have hS : ∀ a b, u (σ a) = u (σ b) → |a - b| < T := fun a b hab => by
    rw [← Real.dist_eq, ← hσ.dist_eq]
    obtain ⟨x, hx, hxa, hxl⟩ := hup (σ a)
    obtain ⟨y, hy, hyb, hyl⟩ := hup (σ b)
    rw [← hxa, ← hyb]
    refine (h.dist_map_le hd hx hy).trans_lt ?_
    rw [hxl, hyl, hab, sub_self, abs_zero, zero_add]
    exact lt_add_one _
  -- sublevel sets are bounded
  have hK : ∀ L, ∃ D, ∀ t, u (σ t) ≤ L → |t| ≤ D := fun L => by
    refine ⟨√(2 / Q) * (|L - u (σ 0)| + |u (σ 0)| + |L| + 4), fun t ht => ?_⟩
    rw [← sub_zero t, ← Real.dist_eq, ← hσ.dist_eq]
    obtain ⟨x, hx, hxa, hxl⟩ := hup (σ t)
    obtain ⟨y, hy, hyb, hyl⟩ := hup (σ 0)
    rw [show dist (σ t) (σ 0) = dist (ρ x) (ρ y) by rw [hxa, hyb]]
    refine (h.dist_map_le hd hx hy).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [hxl, hyl, add_sub_add_left_eq_sub]
    have hu0 : ∀ z, 0 ≤ u z := fun z => abs_nonneg _
    rw [add_le_add_iff_right]
    calc |u (σ 0) - u (σ t)| ≤ |u (σ 0)| + |u (σ t)| := abs_sub _ _
      _ ≤ |u (σ 0)| + |L| := by
          rw [abs_of_nonneg (hu0 (σ t))]
          linarith [le_abs_self L]
      _ ≤ |L - u (σ 0)| + |u (σ 0)| + |L| := by linarith [abs_nonneg (L - u (σ 0))]
  have hT : 0 ≤ T := by positivity
  have hcomp := huc.comp hσ.continuous
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image hcomp.continuousOn
  obtain ⟨D, hD⟩ := hK L
  set E := max D T + 1
  have hET : T < E := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hbig : ∀ t, E ≤ |t| → L < u (σ t) := fun t ht => lt_of_not_ge fun hle => by
    linarith [hD t hle, le_max_left D T]
  have hmid : ∀ t ∈ Icc (-T) T, u (σ t) ≤ L := fun t ht => hL (mem_image_of_mem _ ht)
  obtain ⟨a, ha, hau⟩ := intermediate_value_Icc hET.le hcomp.continuousOn
    (show L ∈ Icc (u (σ T)) (u (σ E)) from
      ⟨hmid T ⟨by linarith, le_rfl⟩, (hbig E (le_abs_self E)).le⟩)
  obtain ⟨b, hb, hbu⟩ := intermediate_value_Icc' (a := -E) (b := -T) (by linarith)
    hcomp.continuousOn (show L ∈ Icc (u (σ (-T))) (u (σ (-E))) from
      ⟨hmid _ ⟨le_rfl, by linarith⟩, (hbig _ (by rw [abs_neg]; exact le_abs_self E)).le⟩)
  have h1 := hS a b (hau.trans hbu.symm)
  linarith [le_abs_self (a - b), ha.1, hb.2]

end Surgery

namespace KappaSolutions

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **A line excludes positive curvature.** -/
theorem not_hasPositiveSectionalCurvature_of_line (hK : HasNonnegSectionalCurvature g)
    (hg : IsComplete g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {σ : ℝ → M} (hσ : Isometry σ) : ¬ HasPositiveSectionalCurvature g := by
  intro hpos
  have := properSpace_of_isComplete g hg hd
  obtain ⟨b, P, -, -, -, -, -, -, hpar⟩ := exists_parallel_function_of_line g hd
    (fun e he y hy u v huv => hK.sectionalCurvature_nonneg he hy u v huv) hσ (σ 0)
  obtain ⟨-, T, hT, -, hR⟩ := hpar _ (chart_mem_atlas _ (σ 0)) _ (Global.chartPt_mem (σ 0))
  obtain ⟨u, hu⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ)
    (M := EuclideanSpace ℝ (Fin 3)) (by simp) (x := T) fun h0 => by simp [h0] at hT
  refine (hpos (σ 0) u T (LinearIndependent.pair_iff.2 fun s t h => ?_)).ne' ?_
  · exact (LinearIndependent.pair_iff.1 hu t s (by rw [← h, add_comm])).symm
  · rw [sectionalCurvature, show Global.chartG g (σ 0) = chartMetric g.inner
      (chartAt (EuclideanSpace ℝ (Fin 3)) (σ 0)) from rfl, hR, neg_zero, zero_div]

/-- **A solution with a line is a round cylinder.** -/
theorem exists_isCylinderMap_of_line {κ : ℝ} (hK2 : HasCylinderRigidity κ) {H : Type}
    [MetricSpace H] [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
    [IsManifold (𝓡 3) ∞ H] [MeasurableSpace H] [BorelSpace H]
    {h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x)} (hh : IsKappaSolution κ h)
    (ho : Manifold.IsOrientableB (𝓡 3) H)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) :=
        ⟨(h 0).toRiemannianMetric⟩
      ∀ x y : H, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {σ : ℝ → H} (hσ : Isometry σ) :
    ∃ (Q : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → H), Surgery.IsCylinderMap (h 0) Q ρ ∧
      ρ '' {0}ᶜ = univ ∧ InjOn ρ {0}ᶜ := by
  obtain ⟨Q, ρ, hρ, hsurj, hcase⟩ := hK2 H h hh ho (not_hasPositiveSectionalCurvature_of_line
    (hh.nonneg 0 le_rfl) (hh.isComplete 0 le_rfl) hd hσ)
  refine ⟨Q, ρ, hρ, hsurj, hcase.resolve_right ?_⟩
  rintro ⟨c, hc, hfib⟩
  exact hρ.false_of_line hd hsurj hc hfib hσ

end KappaSolutions

end Riemannian
