/-
Bounded curvature of noncollapsed ancient flows.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Lemmas.Manifold.SegmentMetric
import Canon.Lemmas.Riemannian.Geometrisation.CoveringMetric
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitOrientation
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Line
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.BlowUpLimits
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.CylinderSeparators
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CoverSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LineCylinder
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.InvolutionSet
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Separators

/-!
# Bounded curvature of noncollapsed ancient flows

A three-dimensional ancient flow of nonnegative curvature, noncollapsed on all scales and with `R`
largest at the time zero, has bounded curvature: otherwise the blow-ups at points of large
curvature of the simply connected covering would be cylinders, and there would be two arbitrarily
thin necks far apart that separate a space of nonnegative curvature.

* `Riemannian.KappaSolutions.exists_scal_le_of_ancient`: the bound.
-/

open Bundle Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.KappaSolutions

open Coord (Space)

section Scale

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- Noncollapsing on all scales passes to multiples of the metric. -/
private theorem noncollapsed_scaleMetric {κ c : ℝ} (hc : 0 < c)
    (h : ∀ (x : M) (r : ℝ), 0 < r → (∀ y ∈ Riemannian.ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x r))
    (x : M) (r : ℝ) (hr : 0 < r)
    (hb : ∀ y ∈ Riemannian.ball (scaleMetric g c) x r,
      curvatureNorm (scaleMetric g c) y ≤ (r ^ 2)⁻¹) :
    ENNReal.ofReal (κ * r ^ n) ≤
      Riemannian.volumeMeasure (scaleMetric g c) (Riemannian.ball (scaleMetric g c) x r) := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  obtain ⟨s, rfl⟩ : ∃ s, r = √c * s := ⟨r / √c, by field_simp⟩
  rw [ball_scaleMetric hc] at hb ⊢
  rw [volumeMeasure_scaleMetric hc, MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have h' := h x s (pos_of_mul_pos_right hr hs.le) fun y hy => by
    have h1 := hb y hy
    rw [curvatureNorm_scaleMetric hc, mul_pow, Real.sq_sqrt hc.le, mul_inv] at h1
    exact le_of_mul_le_mul_left h1 (inv_pos.2 hc)
  calc ENNReal.ofReal (κ * (√c * s) ^ n)
      = ENNReal.ofReal (√c ^ n) * ENNReal.ofReal (κ * s ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
        congr 1
        ring
    _ ≤ _ := by gcongr

end Scale

/-- The bound for simply connected manifolds. -/
private theorem exists_scal_le_of_simplyConnected {κ : ℝ} (hrig : HasCylinderRigidity κ)
    (hκ : 0 < κ) {Y : Type} [MetricSpace Y] [ProperSpace Y] [SimplyConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : Y => TangentSpace (𝓡 3) x)}
    (hflow : IsRicciFlowOn g (Iic 0)) (hc : IsComplete (g 0))
    (hd : letI : RiemannianBundle (fun x : Y => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : Y, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t))
    (hmono : ∀ t ≤ 0, ∀ y, Global.scal (g t) y ≤ Global.scal (g 0) y)
    (hncol : ∀ t ≤ 0, ∀ (y : Y) (r : ℝ), 0 < r →
      (∀ z ∈ Riemannian.ball (g t) y r, curvatureNorm (g t) z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        Riemannian.volumeMeasure (g t) (Riemannian.ball (g t) y r)) :
    ∃ B, ∀ y, Global.scal (g 0) y ≤ B := by
  by_contra! hB
  have hR : Continuous (Global.scal (g 0)) := (Global.contMDiff_scal (g 0)).continuous
  have : NoncompactSpace Y := ⟨fun hY => by
    obtain ⟨B, hB'⟩ := hY.bddAbove_image hR.continuousOn
    obtain ⟨y, hy⟩ := hB B
    exact hy.not_ge (hB' (mem_image_of_mem _ (mem_univ y)))⟩
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hX := (hnn 0 le_rfl).isNonnegCurved hc hd
  -- a minimum of the exhaustion and a wide set about it
  obtain ⟨o⟩ : Nonempty Y := inferInstance
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, LocalModels.farFunction o m ≤ LocalModels.farFunction o x :=
    (LocalModels.lipschitzWith_farFunction o).continuous.exists_forall_le
      (tendsto_atTop.2 fun C => mem_cocompact.2 ⟨_, hX.isCompact_setOf_farFunction_le o C,
        fun x (hx : ¬LocalModels.farFunction o x ≤ C) => le_of_not_ge hx⟩)
  obtain ⟨T, ι, s, ρ, hT, hι, hmaps, hinv, hs0, hs, hTm⟩ :=
    Manifold.exists_involution_set (n := 3) (by norm_num) m
  -- points to blow up at
  have hpick : ∀ k : ℕ, ∃ y, (k : ℝ) + 1 ≤ Global.scal (g 0) y ∧ (k : ℝ) ≤ dist m y ∧
      ∀ z, √(Global.scal (g 0) y) * dist z y ≤ k →
        Global.scal (g 0) z ≤ 4 * Global.scal (g 0) y := by
    intro k
    obtain ⟨B, hB'⟩ :=
      (isCompact_closedBall m (3 * ((k : ℝ) + 1))).bddAbove_image hR.continuousOn
    obtain ⟨x, hx⟩ := hB (max B ((k : ℝ) + 1))
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hxk : (k : ℝ) + 1 < Global.scal (g 0) x := (le_max_right _ _).trans_lt hx
    have hxfar : 3 * ((k : ℝ) + 1) < dist m x := by
      by_contra! h
      exact ((le_max_left _ _).trans_lt hx).not_ge
        (hB' (mem_image_of_mem _ (mem_closedBall'.2 h)))
    obtain ⟨y, hxy, hyd, hy⟩ := PointPicking.exists_of_isCompact hk (hk.trans hxk)
      (isCompact_closedBall x _) hR.continuousOn
    have h1 : 2 * ((k : ℝ) + 1) / √(Global.scal (g 0) x) ≤ 2 * ((k : ℝ) + 1) :=
      div_le_self (by positivity) (Real.one_le_sqrt.2 (by linarith [k.cast_nonneg' (α := ℝ)]))
    have h2 : 0 ≤ ((k : ℝ) + 1) / √(Global.scal (g 0) y) := by positivity
    refine ⟨y, by linarith, by linarith [dist_triangle m y x], fun z hz => hy z ?_⟩
    rw [le_div_iff₀ (Real.sqrt_pos.2 ((hk.trans hxk).trans_le hxy)), mul_comm]
    linarith
  choose y hyR hyfar hy4 using hpick
  set Q : ℕ → ℝ := fun k => Global.scal (g 0) (y k)
  have hQ1 : ∀ k, 1 ≤ Q k := fun k => le_trans (by linarith [k.cast_nonneg' (α := ℝ)]) (hyR k)
  have hQ : ∀ k, 0 < Q k := fun k => one_pos.trans_le (hQ1 k)
  have hfl : ∀ k, IsRicciFlowOn (fun t => scaleMetric (g (t / Q k)) (Q k)) (Iic 0) := fun k => by
    have h1 := (hflow.rescale (inv_pos.2 (hQ k))).mono (J := Iic 0)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hQ k).le) (mem_Iic.1 ht))
      ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩
    simpa only [inv_inv, ← div_eq_inv_mul] using h1
  have ht : ∀ k, ∀ t ≤ (0 : ℝ), t / Q k ≤ 0 := fun k t ht =>
    div_nonpos_of_nonpos_of_nonneg ht (hQ k).le
  -- the blow-up
  obtain ⟨φ, H, _, _, _, _, _, _, _, h, p, F, hφ, hK, hdH, hF⟩ :=
    exists_blowUpLimit_of_ancient hκ (fun _ => Y)
      (fun k t => scaleMetric (g (t / Q k)) (Q k)) y hfl
      (fun k => by rw [zero_div]; exact hc.scaleMetric (hQ k))
      (fun k t h0 => (hnn _ (ht k t h0)).scaleMetric (hQ k))
      (fun k t h0 z => by
        rw [Global.scal_scaleMetric (hQ k), Global.scal_scaleMetric (hQ k), zero_div]
        exact mul_le_mul_of_nonneg_left (hmono _ (ht k t h0) z) (inv_nonneg.2 (hQ k).le))
      (fun k t h0 => noncollapsed_scaleMetric (hQ k) (hncol _ (ht k t h0)))
      (A := fun k => (k : ℝ)) tendsto_natCast_atTop_atTop
      (fun k => by
        rw [Global.scal_scaleMetric (hQ k), zero_div]
        exact inv_mul_cancel₀ (hQ k).ne')
      (fun k z hz => by
        have hE := edist_scaleMetric (hQ k) dist_nonneg (hd (y k) z)
        rw [Global.scal_scaleMetric (hQ k), zero_div, inv_mul_le_iff₀ (hQ k), mul_comm (Q k)]
        rw [zero_div, Riemannian.ball, mem_ofPred_eq, hE, ENNReal.ofReal_lt_ofReal_iff',
          dist_comm] at hz
        exact hy4 k z hz.1.le)
  simp only [zero_div] at hF
  have hQφ : ∀ i, 0 < Q (φ i) := fun i => hQ _
  have hfar : Tendsto (fun i => dist m (y (φ i))) atTop atTop :=
    (tendsto_atTop_mono hyfar tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  obtain ⟨σ, hσ, -⟩ := (hnn 0 le_rfl).exists_line_of_isPointedLimit hc hd hdH hQφ hF m hfar
    (tendsto_atTop_mono (fun i => le_mul_of_one_le_left dist_nonneg
      (Real.one_le_sqrt.2 (hQ1 _))) hfar)
  obtain ⟨Q', ρ', hρ, hsurj, hinj⟩ := exists_isCylinderMap_of_line hrig hK
    (hF.isOrientableB fun _ => Manifold.nonempty_orientation_of_simplyConnectedSpace) hdH hσ
  obtain ⟨C, hC, hev⟩ := hρ.eventually_exists_separators
    (D := fun i a b => √(Q (φ i)) * dist a b) hF hdH
    (fun i a b => edist_scaleMetric (hQφ i) dist_nonneg (hd a b)) hsurj hinj
  -- two thin necks far apart
  have hsQ : Tendsto (fun i => √(Q (φ i))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_atTop_mono (fun k => (le_add_of_nonneg_right zero_le_one).trans (hyR k))
        tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)
  have hgood : ∀ᶠ i in atTop, ρ + 2 * (s / 2) < dist m (y (φ i)) ∧ ∃ S A B : Set Y,
      IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧ Bornology.IsBounded S ∧ S.Nonempty ∧
      diam S ≤ s / 2 ∧ infDist (y (φ i)) S ≤ s / 2 ∧ (∃ a ∈ A, diam S < infDist a S) ∧
      ∃ b ∈ B, diam S < infDist b S := by
    filter_upwards [hev, hfar.eventually_gt_atTop (ρ + 2 * (s / 2)),
      hsQ.eventually_ge_atTop (4 * C / s)]
      with i ⟨S, A, B, hA, hB', hAB, hcov, hxS, hSC, ⟨a, ha, haC⟩, b, hb, hbC⟩ hfi hQi
    refine ⟨hfi, S, A, B, hA, hB', hAB, hcov, ?_⟩
    set c := C / √(Q (φ i)) with hcdef
    have hsq : 0 < √(Q (φ i)) := Real.sqrt_pos.2 (hQφ i)
    have hle : ∀ z ∈ S, dist (y (φ i)) z ≤ c := fun z hz => (le_div_iff₀' hsq).2 (hSC z hz)
    have hc0 : 0 < c := by positivity
    have hcs : c ≤ s / 4 := by
      rw [hcdef, div_le_iff₀ hsq]
      rw [div_le_iff₀ hs0] at hQi
      linarith
    have hdiam : diam S ≤ 2 * c := diam_le_of_forall_dist_le (by positivity) fun u hu v hv =>
      (dist_triangle_left u v (y (φ i))).trans (by linarith [hle u hu, hle v hv])
    have hdeep : ∀ z, 4 * C ≤ √(Q (φ i)) * dist (y (φ i)) z → diam S < infDist z S := fun z hz => by
      have h4 : 4 * c ≤ dist (y (φ i)) z := by
        rw [hcdef, ← mul_div_assoc, div_le_iff₀' hsq]
        exact hz
      refine lt_of_lt_of_le (b := 3 * c) (by linarith) ((le_infDist ⟨_, hxS⟩).2 fun u hu => ?_)
      linarith [dist_triangle (y (φ i)) u z, hle u hu, dist_comm u z]
    exact ⟨isBounded_closedBall.subset fun z hz => mem_closedBall'.2 (hle z hz), ⟨_, hxS⟩,
      by linarith, by rw [infDist_zero_of_mem hxS]; positivity, ⟨a, ha, hdeep a haC⟩,
      b, hb, hdeep b hbC⟩
  obtain ⟨i, hi⟩ := hgood.exists
  obtain ⟨j, hj, hij⟩ :=
    (hgood.and (hfar.eventually_gt_atTop (dist m (y (φ i)) + 6 * (s / 2)))).exists
  have h6 := hX.dist_le_of_two_separators hX (Homeomorph.refl Y) (fun _ _ => le_rfl) hm hT hι
    hmaps hinv hs hTm (half_lt_self hs0) (x₁ := y (φ i)) (x₂ := y (φ j)) (by
      rintro x (rfl | rfl)
      exacts [hi, hj])
  simp only [Homeomorph.refl_apply, id_eq] at h6
  linarith [dist_triangle m (y (φ i)) (y (φ j))]

/-- **Ancient flows noncollapsed on all scales have bounded curvature.** A three-dimensional
ancient flow of complete metrics of nonnegative curvature, noncollapsed on all scales and with
`R` largest at the time zero, has bounded scalar curvature. -/
theorem exists_scal_le_of_ancient {κ : ℝ} (hrig : HasCylinderRigidity κ) (hκ : 0 < κ)
    {H : Type} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
    [MeasurableSpace H] [BorelSpace H]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x)}
    (hflow : IsRicciFlowOn g (Iic 0)) (hc : ∀ t ≤ 0, IsComplete (g t))
    (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t))
    (hmono : ∀ t ≤ 0, ∀ y, Global.scal (g t) y ≤ Global.scal (g 0) y)
    (hncol : ∀ t ≤ 0, ∀ (y : H) (r : ℝ), 0 < r →
      (∀ z ∈ Riemannian.ball (g t) y r, curvatureNorm (g t) z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        Riemannian.volumeMeasure (g t) (Riemannian.ball (g t) y r)) :
    ∃ B, ∀ y, Global.scal (g 0) y ≤ B := by
  obtain ⟨Y, _, _, _, h₀, q, _, _, hqs, hqc, -, hq₀, hd₀⟩ :=
    exists_simplyConnected_cover_metric (g 0) (hc 0 le_rfl)
  have hcov : IsCoveringMap q := hqc.isCoveringMap
  have hqd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q := fun x => by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) q x
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) q x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      by_contra hne
      refine (h₀.pos x v hne).ne' ?_
      rw [hq₀, hv, map_zero]
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hqs.contMDiffAt)
      ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩
  obtain ⟨h, hh⟩ := exists_isPullbackMetric (g := g) hqd
  have h0 : h 0 = h₀ := Manifold.metric_ext fun x v w => by rw [(hh 0).inner_eq, hq₀]
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨B, hB⟩ := exists_scal_le_of_simplyConnected hrig hκ (g := h)
    (hflow.of_isPullbackMetric hh) ((hh 0).isComplete hcov (hc 0 le_rfl)) (h0 ▸ hd₀)
    (fun t ht => (hh t).hasNonnegSectionalCurvature (hnn t ht))
    (fun t ht y => by rw [(hh t).scal_eq, (hh 0).scal_eq]; exact hmono t ht _)
    (fun t ht a r hr hb => by
      refine (hncol t ht (q a) r hr fun z hz => ?_).trans
        ((hh t).volumeMeasure_ball_le hcov ((hh t).isComplete hcov (hc t ht)) a r)
      rw [← (hh t).image_ball hcov] at hz
      obtain ⟨b, hb', rfl⟩ := hz
      exact ((hh t).curvatureNorm_eq b).ge.trans (hb b hb'))
  refine ⟨B, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := hqc.surjective y
  exact ((hh 0).scal_eq a).ge.trans (hB a)

end Riemannian.KappaSolutions

end
