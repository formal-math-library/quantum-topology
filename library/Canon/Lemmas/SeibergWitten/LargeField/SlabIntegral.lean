/-
Integrals over pieces of the cylinder over a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.MeanValue

/-!
# Integrals over pieces of a cylinder

Integrals of continuous functions over the pieces `[a, b] × U` of the cylinder `ℝ × Y`, with `Y`
closed, and the formula of Green for the Laplacian of a frame.

## Main definition

* `SeibergWitten.LargeField.slabIntegral he U a b`: the integral over `[a, b] × U`.

## Main results

* `SeibergWitten.LargeField.integral_mul_metricLaplacian`: the formula of Green.
* `SeibergWitten.LargeField.slabIntegral_mul_metricLaplacian_le`: the integral of the Laplacian with
  a cut-off.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The Laplacian of a smooth family is continuous. -/
theorem continuous_metricLaplacian {F : ℝ → Y → ℝ} (hF : IsSmoothFunctionFamily F) :
    Continuous fun p : ℝ × Y => metricLaplacian he F p.1 p.2 :=
  (continuous_finsetSum _ fun i _ => ((hF.pathDeriv he i).pathDeriv he i).continuous).add
    (continuous_finsetSum _ fun j _ => ((continuous_frameDivergence he j).comp
      continuous_snd).mul (hF.pathDeriv he (some j)).continuous)

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The Laplacian depends on the functions near the point only. -/
theorem metricLaplacian_congr {f g : ℝ → Y → ℝ} {t : ℝ} {y : Y}
    (h : ∀ᶠ p in 𝓝 (t, y), f p.1 p.2 = g p.1 p.2) :
    metricLaplacian he f t y = metricLaplacian he g t y := by
  have h1 (i : Option (Fin 3)) := pathDeriv_congr (e := e)
    (h.eventually_nhds.mono fun p hp => pathDeriv_congr (e := e) hp i) i
  have h2 (i : Fin 3) : frameDeriv e i (f t) y = frameDeriv e i (g t) y :=
    pathDeriv_congr (e := e) h (some i)
  simp only [metricLaplacian, pathLaplacian, h1, h2]

/-- **The formula of Green** on a piece of the cylinder. -/
theorem integral_mul_metricLaplacian {F G : ℝ → Y → ℝ} (hF : IsSmoothFunctionFamily F)
    (hG : IsSmoothFunctionFamily G) {a b : ℝ} (ha : ∀ y, G a y = 0)
    (ha' : ∀ y, deriv (fun s => G s y) a = 0) (hb : ∀ y, G b y = 0)
    (hb' : ∀ y, deriv (fun s => G s y) b = 0) :
    ∫ t in a..b, ∫ y, G t y * metricLaplacian he F t y ∂frameVolume e =
      ∫ t in a..b, ∫ y, F t y * metricLaplacian he G t y ∂frameVolume e := by
  let o : Manifold.Orientation (𝓡 3) Y :=
    { toFun := fun y => ((he.toBasisAt (mem_univ y)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation
      locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
        (fun y => he.toBasisAt (mem_univ y)) fun i => by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact (contMDiffOn_univ.1 (he.contMDiffOn i)).continuous }
  let f : InstantonFloer.Closed.OrientedFrame o := ⟨e, he, fun _ => rfl⟩
  have h1 (F : ℝ → Y → ℝ) (t : ℝ) (y : Y) : metricLaplacian he F t y =
      FarTopology.InstantonClosed.cylinderLaplacian f (fun _ => f) F t y := by
    rw [metricLaplacian, pathLaplacian, Fintype.sum_option, add_assoc, ← Finset.sum_add_distrib,
      FarTopology.InstantonClosed.cylinderLaplacian, FarTopology.InstantonClosed.volumeRate,
      deriv_const, zero_div, zero_mul, add_zero]
    rfl
  simp only [h1]
  exact FarTopology.InstantonClosed.integral_mul_cylinderLaplacian (e := f) (f := fun _ => f)
    (fun a b => (contMDiff_frameMatrix f.isFrame f.isFrame a b).comp contMDiff_snd) hF hG ha ha' hb
      hb'

omit [T2Space Y] in
include he in
/-- The integrals over a part of the slices of a continuous function are continuous in the time. -/
theorem continuous_setIntegral_frameVolume (U : Set Y) (F : C(ℝ × Y, ℝ)) :
    Continuous fun t => ∫ y in U, F (t, y) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (frameVolume e).restrict U) (f := fun t y => F (t, y)) F.continuous isCompact_univ

omit [T2Space Y] in
include he in
/-- The derivative in the time of the integrals over a part of the slices. -/
theorem hasDerivAt_setIntegral_frameVolume (U : Set Y) {F F' : C(ℝ × Y, ℝ)}
    (h : ∀ t y, HasDerivAt (fun s => F (s, y)) (F' (t, y)) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in U, F (s, y) ∂frameVolume e) (∫ y in U, F' (t, y) ∂frameVolume e)
      t := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc (F : C(ℝ × Y, ℝ)) (t : ℝ) : Continuous fun y => F (t, y) :=
    F.continuous.comp (Continuous.prodMk_right t)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn F'.continuous.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t 1)
    (F := fun s y => F (s, y)) (F' := fun s y => F' (s, y)) (bound := fun _ => C)
    (Metric.ball_mem_nhds _ one_pos) (Filter.Eventually.of_forall fun s =>
      (hc F s).aestronglyMeasurable) (integrable_frameVolume he (hc F t)).integrableOn
    (hc F' t).aestronglyMeasurable (ae_of_all _ fun y s hs => hC (s, y) ⟨?_, mem_univ y⟩)
    (integrable_const C) (ae_of_all _ fun y s _ => h s y)).2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The integral over the piece `[a, b] × U` of the cylinder, as a linear function. -/
def slabIntegral (U : Set Y) (a b : ℝ) : C(ℝ × Y, ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ t in a..b, ∫ y in U, F (t, y) ∂frameVolume e
  map_add' F G := by
    have h (F : C(ℝ × Y, ℝ)) (t : ℝ) : IntegrableOn (fun y => F (t, y)) U (frameVolume e) :=
      (integrable_frameVolume he (F.continuous.comp (Continuous.prodMk_right t))).integrableOn
    simp only [ContinuousMap.add_apply, integral_add (h F _) (h G _)]
    exact intervalIntegral.integral_add
      ((continuous_setIntegral_frameVolume he U F).intervalIntegrable _ _)
      ((continuous_setIntegral_frameVolume he U G).intervalIntegrable _ _)
  map_smul' c F := by
    simp [integral_const_mul]

variable {he} {U : Set Y} {a b c d : ℝ} {F G : C(ℝ × Y, ℝ)}

omit [T2Space Y] in
theorem slabIntegral_mono (hU : MeasurableSet U) (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, ∀ y ∈ U, F (t, y) ≤ G (t, y)) :
    slabIntegral he U a b F ≤ slabIntegral he U a b G := by
  have h1 (F : C(ℝ × Y, ℝ)) (t : ℝ) : IntegrableOn (fun y => F (t, y)) U (frameVolume e) :=
    (integrable_frameVolume he (F.continuous.comp (Continuous.prodMk_right t))).integrableOn
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((continuous_setIntegral_frameVolume he U F).intervalIntegrable _ _)
    ((continuous_setIntegral_frameVolume he U G).intervalIntegrable _ _)
    fun t ht => setIntegral_mono_on (h1 F t) (h1 G t) hU (h t ht)

omit [T2Space Y] in
theorem slabIntegral_nonneg (hU : MeasurableSet U) (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, ∀ y ∈ U, 0 ≤ F (t, y)) : 0 ≤ slabIntegral he U a b F :=
  (map_zero (slabIntegral he U a b)).symm.trans_le (slabIntegral_mono hU hab h)

omit [T2Space Y] in
theorem abs_slabIntegral_le (hU : MeasurableSet U) (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, ∀ y ∈ U, |F (t, y)| ≤ G (t, y)) :
    |slabIntegral he U a b F| ≤ slabIntegral he U a b G :=
  abs_le'.2 ⟨slabIntegral_mono hU hab fun t ht y hy => (abs_le'.1 (h t ht y hy)).1,
    (map_neg (slabIntegral he U a b) F).symm.trans_le
      (slabIntegral_mono hU hab fun t ht y hy => (abs_le'.1 (h t ht y hy)).2)⟩

omit [T2Space Y] in
theorem slabIntegral_univ (F : C(ℝ × Y, ℝ)) :
    slabIntegral he univ a b F = ∫ t in a..b, ∫ y, F (t, y) ∂frameVolume e := by
  simp [slabIntegral]

omit [T2Space Y] in
theorem slabIntegral_add_adjacent (F : C(ℝ × Y, ℝ)) (a b c : ℝ) :
    slabIntegral he U a b F + slabIntegral he U b c F = slabIntegral he U a c F :=
  intervalIntegral.integral_add_adjacent_intervals
    ((continuous_setIntegral_frameVolume he U F).intervalIntegrable _ _)
    ((continuous_setIntegral_frameVolume he U F).intervalIntegrable _ _)

omit [T2Space Y] in
/-- The integral over a smaller piece. -/
theorem slabIntegral_le_of_subset (hU : MeasurableSet U) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (h : ∀ t ∈ Ioo c d, ∀ y ∈ U, 0 ≤ F (t, y)) :
    slabIntegral he U a b F ≤ slabIntegral he U c d F := by
  have h2 := slabIntegral_nonneg (he := he) hU hca fun t ht =>
    h t ⟨ht.1, ht.2.trans_le (hab.trans hbd)⟩
  have h3 := slabIntegral_nonneg (he := he) hU hbd fun t ht =>
    h t ⟨(hca.trans hab).trans_lt ht.1, ht.2⟩
  linarith [slabIntegral_add_adjacent (he := he) (U := U) F c a b,
    slabIntegral_add_adjacent (he := he) (U := U) F c b d]

omit [T2Space Y] in
/-- The derivative in the time of the integral over a piece. -/
theorem hasDerivAt_slabIntegral {F' : C(ℝ × Y, ℝ)}
    (h : ∀ t y, HasDerivAt (fun s => F (s, y)) (F' (t, y)) t) (t : ℝ) :
    HasDerivAt (fun s => slabIntegral he U s (s + 1) F) (slabIntegral he U t (t + 1) F') t := by
  have h1 := continuous_setIntegral_frameVolume he U F
  have h2 (t : ℝ) := (h1.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h3 : slabIntegral he U t (t + 1) F' = (∫ y in U, F (t + 1, y) ∂frameVolume e) -
      ∫ y in U, F (t, y) ∂frameVolume e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_setIntegral_frameVolume he U h s)
    ((continuous_setIntegral_frameVolume he U F').intervalIntegrable _ _)
  have h4 : (fun s => slabIntegral he U s (s + 1) F) = fun s =>
      (∫ t in (0)..(s + 1), ∫ y in U, F (t, y) ∂frameVolume e) -
        ∫ t in (0)..s, ∫ y in U, F (t, y) ∂frameVolume e := funext fun s =>
    (intervalIntegral.integral_interval_sub_left (h1.intervalIntegrable _ _)
      (h1.intervalIntegrable _ _)).symm
  rw [h3, h4]
  exact ((h2 (t + 1)).comp_add_const t 1).sub (h2 t)

omit [T2Space Y] in
theorem slabIntegral_one : slabIntegral he U a b 1 = (b - a) * (frameVolume e).real U := by
  change ∫ _ in a..b, ∫ _ in U, (1 : ℝ) ∂frameVolume e = _
  simp

/-- **The integral of a Laplacian** with a cut-off. -/
theorem slabIntegral_mul_metricLaplacian_le (hab : a ≤ b) (hU : MeasurableSet U) {η : ℝ → Y → ℝ}
    (hη : IsSmoothFunctionFamily η)
    (hηU : tsupport (fun p : ℝ × Y => η p.1 p.2) ⊆ Ioo a b ×ˢ U) {K : ℝ}
    (hK : ∀ t y, metricLaplacian he η t y ≤ K) {F P : C(ℝ × Y, ℝ)}
    (hF : IsSmoothFunctionFamily fun t y => F (t, y)) (hF0 : ∀ t y, 0 ≤ F (t, y))
    (hP : ∀ t y, P (t, y) = η t y * metricLaplacian he (fun t y => F (t, y)) t y) :
    slabIntegral he U a b P ≤ K * slabIntegral he U a b F := by
  have h0 (t : ℝ) (y : Y) (h : (t, y) ∉ Ioo a b ×ˢ U) :
      (fun p : ℝ × Y => η p.1 p.2) =ᶠ[𝓝 (t, y)] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h' => h (hηU h')
  have hd (t : ℝ) (y : Y) (h : (t, y) ∉ Ioo a b ×ˢ U) :
      η t y = 0 ∧ deriv (fun s => η s y) t = 0 ∧ metricLaplacian he η t y = 0 :=
    ⟨(h0 t y h).self_of_nhds, (pathDeriv_congr (e := e) (g := fun _ _ => 0) (h0 t y h) none).trans
      (deriv_const t 0), (metricLaplacian_congr he (g := fun _ _ => 0) (h0 t y h)).trans
        (metricLaplacian_const he 0 t y)⟩
  let Q : C(ℝ × Y, ℝ) := ⟨fun p => F p * metricLaplacian he η p.1 p.2,
    F.continuous.mul (continuous_metricLaplacian he hη)⟩
  have h1 : slabIntegral he U a b P = slabIntegral he U a b Q := by
    refine Eq.trans ?_ ((integral_mul_metricLaplacian he hF hη (a := a) (b := b)
      (fun y => (hd _ y (by simp)).1) (fun y => (hd _ y (by simp)).2.1)
      (fun y => (hd _ y (by simp)).1) (fun y => (hd _ y (by simp)).2.1)).trans ?_)
    · refine intervalIntegral.integral_congr fun t _ => ?_
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        simp [hP, hd t y fun h => hy h.2]).trans (by simp [hP])
    · refine intervalIntegral.integral_congr fun t _ => ?_
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        simp [hd t y fun h => hy h.2]).symm
  rw [h1, ← smul_eq_mul, ← map_smul]
  exact slabIntegral_mono hU hab fun t _ y _ =>
    (mul_le_mul_of_nonneg_left (hK t y) (hF0 t y)).trans_eq (mul_comm _ _)

end SeibergWitten.LargeField
