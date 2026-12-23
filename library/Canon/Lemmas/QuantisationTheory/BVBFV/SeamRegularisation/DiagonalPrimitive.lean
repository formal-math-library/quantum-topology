/-
The primitive of the loop near a pair of equal feet of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerPrimitive
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalHomotopyTerm
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalStage
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TubeSeparation

/-!
# The primitive of the loop at the diagonal

Near a pair of equal feet at any point of a chart of the seam, the loop at the centres on the tube
is read by the retraction, so its small primitive at the embedded feet is the average over moved
feet of the loop inserted from width zero less the homotopies of the translations.  If the loop is small of
exponent one, both are small of exponent two, and so is the integral along the segment to the
centre.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_nhds_isDiagonalSmall_loopPrimitive`
-/

open Set Filter Function Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {δ : ℝ} {ι : S → EuclideanSpace ℝ (Fin N)}
  {r : EuclideanSpace ℝ (Fin N) → S} {U₀ : Set (EuclideanSpace ℝ (Fin N))} {s : S}

/-- The contraction is homogeneous in the heights. -/
theorem contraction_smul (w : ℝ) (h : ℝ × ℝ × ℝ) (t : ℝ) :
    contraction (w • h, t) = w • contraction (h, t) := by
  simp only [contraction, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

/-- The contraction keeps the wrong quadrant of heights. -/
theorem contraction_mem_wrongHeights {h : ℝ × ℝ × ℝ} (hh : h ∈ wrongHeights) (hw : 0 < h.2.2)
    (t : ℝ) : contraction (h, t) ∈ wrongHeights := by
  obtain ⟨ha, hb⟩ := hh
  have t0 := Real.smoothTransition.nonneg t
  have t1 := Real.smoothTransition.le_one t
  refine ⟨?_, ?_⟩
  · show 4 * h.2.2 < 5 * h.2.2 + (h.1 - 5 * h.2.2) * Real.smoothTransition t
    nlinarith [mul_nonneg t0 (sub_nonneg.2 ha.le), mul_nonneg (sub_nonneg.2 t1) hw.le]
  · show -(5 * h.2.2) + (h.2.1 + 5 * h.2.2) * Real.smoothTransition t < -(4 * h.2.2)
    nlinarith [mul_nonneg t0 (sub_nonneg.2 hb.le), mul_nonneg (sub_nonneg.2 t1) hw.le]

/-- The loop at the centres on the tube is read by the retraction in a chart. -/
theorem centredLoop_eq_chartReading
    (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ)
    {y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)} (hy : y ∈ U₀ ×ˢ U₀)
    (h₁ : r y.1 ∈ (extChartAt (𝓡 k) s).source) (h₂ : r y.2 ∈ (extChartAt (𝓡 k) s).source) (t : ℝ)
    (W : Fin (q + 1) → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) :
    centredLoop r Φ (y, t) W =
      chartReading s s (loopIntegral Φ)
        ((extChartAt (𝓡 k) s (r y.1), extChartAt (𝓡 k) s (r y.2)), centreHeights t) fun i =>
          ((fderiv ℝ (fun x => extChartAt (𝓡 k) s (r x)) y.1 (W i).1.1,
            fderiv ℝ (fun x => extChartAt (𝓡 k) s (r x)) y.2 (W i).1.2),
            (W i).2 • centreHeights 1) := by
  set c := extChartAt (𝓡 k) s with hc
  set g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k) := fun x => c (r x)
  set pc : CornerCoordinates k → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map c.symm c.symm) id with hpc
  set G : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ → CornerCoordinates k :=
    fun z => ((g z.1.1, g z.1.2), centreHeights z.2)
  have hev : ∀ {x : EuclideanSpace ℝ (Fin N)}, x ∈ U₀ → r x ∈ c.source →
      DifferentiableAt ℝ g x ∧ ∀ᶠ x' in 𝓝 x, r x' ∈ c.source := fun {x} hx hxs => by
    have hrx := hr.contMDiffAt (hU₀.mem_nhds hx)
    exact ⟨mdifferentiableAt_iff_differentiableAt.1 ((ContMDiffAt.comp x (g := c)
      (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source (I := 𝓡 k)])) hrx
        ).mdifferentiableAt (by simp)),
      hrx.continuousAt.eventually_mem ((isOpen_extChartAt_source s).mem_nhds hxs)⟩
  obtain ⟨hg₁, he₁⟩ := hev hy.1 h₁
  obtain ⟨hg₂, he₂⟩ := hev hy.2 h₂
  have hcd : HasFDerivAt centreHeights
      (ContinuousLinearMap.toSpanSingleton ℝ (centreHeights 1)) t :=
    (ContinuousLinearMap.toSpanSingleton ℝ (centreHeights 1)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall centreHeights_eq_smul)
  have p₁ : HasFDerivAt
      (fun z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ => z.1.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) (y, t) :=
    hasFDerivAt_fst.comp (y, t) hasFDerivAt_fst
  have p₂ : HasFDerivAt
      (fun z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ => z.1.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) (y, t) :=
    hasFDerivAt_snd.comp (y, t) hasFDerivAt_fst
  have hG : HasFDerivAt G _ (y, t) :=
    ((HasFDerivAt.comp (g := g) (y, t) hg₁.hasFDerivAt p₁).prodMk
      (HasFDerivAt.comp (g := g) (y, t) hg₂.hasFDerivAt p₂)).prodMk
        (HasFDerivAt.comp (g := centreHeights)
          (f := fun z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ => z.2) (y, t)
          hcd hasFDerivAt_snd)
  have heq : centreLift r =ᶠ[𝓝 (y, t)] fun z => pc (G z) := by
    filter_upwards [(continuous_fst.fst.tendsto (y, t)).eventually he₁,
      (continuous_fst.snd.tendsto (y, t)).eventually he₂] with z hz₁ hz₂
    exact Prod.ext (Prod.ext (c.left_inv hz₁).symm (c.left_inv hz₂).symm) rfl
  have hpcd : MDifferentiableAt 𝓘(ℝ, CornerCoordinates k) (cornerModel k) pc (G (y, t)) :=
    (contMDiffAt_pairChart ⟨c.map_source h₁, c.map_source h₂⟩ _).mdifferentiableAt (by simp)
  have e : centredLoop r Φ (y, t) =
      (show ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
          𝓘(ℝ, CornerCoordinates k) G (chartReading s s (loopIntegral Φ)) (y, t)) :=
    (Manifold.pullback_eq_of_eventuallyEq (loopIntegral Φ) heq).trans
      (pullback_pullback_at (g := G) (h := pc) hpcd hG.differentiableAt.mdifferentiableAt
        (loopIntegral Φ)).symm
  refine (DFunLike.congr_fun e W).trans ?_
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_eq_fderiv, hG.fderiv]
  rfl

/-- A form on the tube times the widths pulled back from the centres, read in a chart. -/
theorem chartReading_pullback_centreProjection (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι) {m : ℕ}
    (P : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ →
      ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) [⋀^Fin m]→L[ℝ] ℝ)
    {v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)}
    (hv : v ∈ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target) (h : ℝ × ℝ × ℝ)
    (u : Fin m → CornerCoordinates k) :
    chartReading s s (Manifold.pullback (cornerModel k)
        𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (centreProjection ι) P)
        (v, h) u =
      P ((ι ((extChartAt (𝓡 k) s).symm v.1), ι ((extChartAt (𝓡 k) s).symm v.2)), h.2.2) fun i =>
        ((fderiv ℝ (fun x => ι ((extChartAt (𝓡 k) s).symm x)) v.1 (u i).1.1,
          fderiv ℝ (fun x => ι ((extChartAt (𝓡 k) s).symm x)) v.2 (u i).1.2), (u i).2.2.2) := by
  set c := extChartAt (𝓡 k) s
  set κ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N) := fun x => ι (c.symm x)
  set pc : CornerCoordinates k → (S × S) × (ℝ × ℝ × ℝ) := Prod.map (Prod.map c.symm c.symm) id
  set G : CornerCoordinates k → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ :=
    fun z => ((κ z.1.1, κ z.1.2), z.2.2.2)
  have hκ : ∀ {x}, x ∈ c.target → DifferentiableAt ℝ κ x := fun {x} hx =>
    mdifferentiableAt_iff_differentiableAt.1 (((hι _).comp x ((contMDiffOn_extChartAt_symm s
      ).contMDiffAt ((isOpen_extChartAt_target s).mem_nhds hx))).mdifferentiableAt (by simp))
  have p₁ : HasFDerivAt (fun z : CornerCoordinates k => z.1.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) (v, h) :=
    hasFDerivAt_fst.comp (v, h) hasFDerivAt_fst
  have p₂ : HasFDerivAt (fun z : CornerCoordinates k => z.1.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) (v, h) :=
    hasFDerivAt_snd.comp (v, h) hasFDerivAt_fst
  have p₃ : HasFDerivAt (fun z : CornerCoordinates k => z.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))
          (ℝ × ℝ × ℝ)))) (v, h) :=
    hasFDerivAt_snd.comp (v, h) (hasFDerivAt_snd.comp (v, h) hasFDerivAt_snd)
  have hG : HasFDerivAt G _ (v, h) :=
    ((HasFDerivAt.comp (g := κ) (v, h) (hκ hv.1).hasFDerivAt p₁).prodMk
      (HasFDerivAt.comp (g := κ) (v, h) (hκ hv.2).hasFDerivAt p₂)).prodMk p₃
  have hproj : MDifferentiableAt (cornerModel k)
      𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (centreProjection ι)
      (pc (v, h)) :=
    ((((hι _).comp _ (contMDiffAt_fst.comp _ contMDiffAt_fst)).prodMk_space
      ((hι _).comp _ (contMDiffAt_snd.comp _ contMDiffAt_fst))).prodMk_space
      (contDiffAt_snd.snd.contMDiffAt.comp (pc (v, h)) contMDiffAt_snd)).mdifferentiableAt
      (by simp)
  have hpc : MDifferentiableAt 𝓘(ℝ, CornerCoordinates k) (cornerModel k) pc (v, h) :=
    (contMDiffAt_pairChart hv h).mdifferentiableAt (by simp)
  have e : chartReading s s (Manifold.pullback (cornerModel k) _ (centreProjection ι) P) (v, h) =
      (show CornerCoordinates k [⋀^Fin m]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, CornerCoordinates k)
          𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) G P (v, h)) :=
    pullback_pullback_at (g := pc) (h := centreProjection ι) hproj hpc P
  refine (DFunLike.congr_fun e u).trans ?_
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_eq_fderiv, hG.fderiv]
  rfl

variable [T2Space S]
  {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  {A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))}

/-- **The segment to the centre is small of exponent two** if the loop is of exponent one. -/
theorem isDiagonalSmall_stageIntegral_contraction (hΦ : IsClosedOffCorner δ Φ) (hδ : 0 < δ)
    {O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    (hloop : IsDiagonalSmall O wrongHeights 1 (chartReading s s (loopIntegral Φ))) :
    IsDiagonalSmall O wrongHeights 2
      (chartReading s s (stageIntegral (loopIntegral Φ) contraction)) := by
  obtain ⟨hs₁, -⟩ := routeSecondFirst_properties hΦ
  obtain ⟨hs₂, -⟩ := routeFirstSecond_properties hΦ
  set W := {z : (S × S) × (ℝ × ℝ × ℝ) |
    z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.1| ∧ z.2.2.2 < |z.2.2.1|}
  have hs : IsSmoothFormOn (cornerModel k) W (loopIntegral Φ) :=
    (hs₁.mono fun z (hz : z ∈ W) => ⟨hz.1, hz.2.1⟩).sub
      (hs₂.mono fun z (hz : z ∈ W) => ⟨hz.1, hz.2.2⟩)
  refine hloop.isDiagonalVerticalSmall.stage (fun h _ t => contDiff_contraction.contDiffAt)
    (fun w _ h _ t => contraction_smul w h t) (fun h t => rfl)
    (fun h hh hw t _ => contraction_mem_wrongHeights hh hw t) fun C => ?_
  refine ⟨min (δ / 11) (δ / (9 * (|C| + 1))), by positivity,
    fun v hv _ w hw h hh hH u => ?_⟩
  have hw9 := hw.2.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hw9
  have hC : C * w < δ := by
    linarith [hw.1, mul_le_mul_of_nonneg_right (le_abs_self C) hw.1.le,
      mul_nonneg (abs_nonneg C) hw.1.le]
  have hdom : h ∈ heightDomain δ := ⟨hh.1.trans_lt hC, hh.2.1.trans_lt hC,
    hh.2.2.symm ▸ ⟨hw.1, by linarith [hw.1, mul_nonneg (abs_nonneg C) hw.1.le]⟩⟩
  exact chartReading_stageIntegral (hO hv) hs
    (Eventually.of_forall fun y t => contDiff_contraction.contDiffAt)
    (fun t => contraction_mem hdom (by rw [hh.2.2]; linarith [hw.2.trans (min_le_left _ _), hδ])
      hH.1 hH.2 t) u

/-- **The primitive of a loop small of exponent one is small of exponent two.** -/
theorem exists_nhds_isDiagonalSmall_loopPrimitive (hq : q + 2 = k) (hδ : 0 < δ)
    (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι) (hrι : ∀ s, r (ι s) = s) (hA : IsCompact A)
    (hAU : A ⊆ U₀ ×ˢ U₀) (hιA : range (Prod.map ι ι) ⊆ interior A)
    (hmild : IsMildCorner r A δ Φ)
    {φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {w₁ : ℝ} (hw₁ : w₁ ∈ Ioo 0 (δ / 10)) (s : S)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ (extChartAt (𝓡 k) s).target)
    {O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} (hO : O ∈ 𝓝 (x, x))
    (hloop : IsDiagonalSmall O wrongHeights 1 (chartReading s s (loopIntegral Φ))) :
    ∃ O' ∈ 𝓝 (x, x),
      IsDiagonalSmall O' wrongHeights 2 (chartReading s s (loopPrimitive ι r φ A w₁ Φ)) := by
  classical
  subst hq
  set c := extChartAt (𝓡 (q + 2)) s with hc
  set κ : EuclideanSpace ℝ (Fin (q + 2)) → EuclideanSpace ℝ (Fin N) := fun y => ι (c.symm y)
  set g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (q + 2)) := fun y => c (r y)
  set μ : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) := volume.prod volume
  set p := c.symm x
  -- the chart and the tube near the point
  have hsrc : p ∈ c.source := c.map_target hx
  have htgt : c.target ∈ 𝓝 x := (isOpen_extChartAt_target s).mem_nhds hx
  have hκ0 : κ x = ι p := rfl
  have hκd : ContDiffAt ℝ ∞ κ x :=
    contMDiffAt_iff_contDiffAt.1 ((hι _).comp x ((contMDiffOn_extChartAt_symm s).contMDiffAt htgt))
  have hsU : ι p ∈ U₀ := (hAU (interior_subset (hιA ⟨(p, p), rfl⟩))).1
  obtain ⟨u₁, u₂, hu₁, hu₁s, hu₂, hu₂s, hu⟩ :=
    mem_nhds_prod_iff'.1 (isOpen_interior.mem_nhds (hιA ⟨(p, p), rfl⟩))
  set V := u₁ ∩ u₂ ∩ (U₀ ∩ r ⁻¹' c.source)
  have hVo : IsOpen V := (hu₁.inter hu₂).inter
    (hr.continuousOn.isOpen_inter_preimage hU₀ (isOpen_extChartAt_source s))
  have hV : ι p ∈ V := ⟨⟨hu₁s, hu₂s⟩, hsU, show r (ι p) ∈ c.source by rw [hrι]; exact hsrc⟩
  have hVA : V ×ˢ V ⊆ A := fun y hy => interior_subset (hu ⟨hy.1.1.1, hy.2.1.2⟩)
  have hgV : ∀ y ∈ V, ContDiffAt ℝ ∞ g y := fun y hy =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp y (g := c)
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓡 (q + 2))]; exact hy.2.2))
      (hr.contMDiffAt (hU₀.mem_nhds hy.2.1)))
  have hgκ : ∀ᶠ y in 𝓝 x, g (κ y) = y := eventually_of_mem htgt fun y hy => by
    show c (r (ι (c.symm y))) = y
    rw [hrι, c.right_inv hy]
  -- the averages of the inverse distance of the moved feet
  set f := V.piecewise g 0
  have hfm : Measurable f :=
    ContinuousOn.measurable_piecewise (fun y hy => (hgV y hy).continuousAt.continuousWithinAt)
      continuousOn_const hVo.measurableSet
  have hfg : f =ᶠ[𝓝 (ι p)] g :=
    eventually_of_mem (hVo.mem_nhds hV) fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hfs : HasStrictFDerivAt f (fderiv ℝ g (ι p)) (ι p) :=
    ((hgV _ hV).hasStrictFDerivAt (by simp)).congr_of_eventuallyEq hfg.symm
  have hsurj : Surjective (fderiv ℝ g (ι p)) := fun u => ⟨fderiv ℝ κ x u, by
    have h1 : HasFDerivAt (fun y => g (κ y)) ((fderiv ℝ g (ι p)).comp (fderiv ℝ κ x)) x :=
      HasFDerivAt.comp (g := g) x
        (by rw [hκ0]; exact ((hgV _ hV).differentiableAt (by simp)).hasFDerivAt)
        (hκd.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hgκ)) u⟩
  obtain ⟨W, hW, w', hw', C₀, hC₀, hsep⟩ :=
    exists_separatedPairAverage (by omega) hfs hfm hsurj
  obtain ⟨O₁, hO₁, ρ, hρ, L, hL, hmove⟩ := exists_movedFeet_bounds (κ := κ) (g := g) (x₀ := x)
    (hκd.of_le ENat.LEInfty.out) (by rw [hκ0]; exact (hgV _ hV).of_le ENat.LEInfty.out) hgκ
    (by rw [hκ0]; exact hVo.mem_nhds hV) hO
  set O' := O₁ ∩ (c.target ×ˢ c.target) ∩ (Prod.map κ κ ⁻¹' (W ×ˢ W)) ∩ O
  have hO' : O' ∈ 𝓝 (x, x) := by
    refine inter_mem (inter_mem (inter_mem hO₁ (prod_mem_nhds htgt htgt)) ?_) hO
    refine (hκd.continuousAt.prodMap hκd.continuousAt).preimage_mem_nhds ?_
    rw [Prod.map, hκ0]
    exact prod_mem_nhds hW hW
  refine ⟨O', hO', ?_⟩
  rw [loopPrimitive, chartReading_add]
  refine IsDiagonalSmall.add ?_ (isDiagonalSmall_stageIntegral_contraction hΦ hδ
    (fun v hv => hv.1.1.2) (hloop.mono inter_subset_right subset_rfl))
  -- the loop at the centres
  obtain ⟨hcs, hcd⟩ := centredLoop_properties hΦ hU₀ hr
  obtain ⟨hf, -⟩ := centredLoop_integrable hΦ hmild hU₀ hr hA hAU hw₁
  set D := chartReading s s (loopIntegral Φ)
  have he : ∀ y ∈ V ×ˢ V, ∀ t ∈ Ioc 0 (min ρ w'),
      ∀ Y : Fin (q + 1) → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ,
        centredLoop r Φ (y, t) Y = D ((g y.1, g y.2), centreHeights t) fun i =>
          ((fderiv ℝ g y.1 (Y i).1.1, fderiv ℝ g y.2 (Y i).1.2), (Y i).2 • centreHeights 1) :=
    fun y hy t _ Y => centredLoop_eq_chartReading hU₀ hr Φ ⟨hy.1.2.1, hy.2.2.1⟩ hy.1.2.2 hy.2.2.2
      t Y
  have hmove' := fun v (hv : v ∈ O') => hmove v hv.1.1.1
  have hsupp' : ∀ ξ, φ ξ ≠ 0 → ‖ξ‖ < 1 := fun ξ hξ =>
    mem_ball_zero_iff.1 (hsupp (subset_tsupport _ hξ))
  obtain ⟨Mφ, hMφ⟩ : ∃ M, ∀ ξ, ‖φ ξ‖ ≤ M :=
    (HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N)) 1) fun ξ hξ => image_eq_zero_of_notMem_tsupport fun h =>
        hξ (ball_subset_closedBall (hsupp h))).exists_bound_of_continuous hφ.continuous
  have hball : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) 1) :=
    measurableSet_ball
  have hμ : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hρ₀ : 0 < min ρ w' := lt_min hρ hw'
  have havg : ∀ v ∈ O', ∀ w ∈ Ioc 0 (min ρ w'),
      IntegrableOn (fun ξ => (‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2‖ ^ (q + 1))⁻¹)
          (ball 0 1) μ ∧
      ∫ ξ in ball 0 1, (‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2‖ ^ (q + 1))⁻¹ ∂μ ≤
        C₀ * (w ^ (q + 1))⁻¹ ∧
      ∀ᵐ ξ ∂μ.restrict (ball 0 1), (movedFeet g κ v w ξ).1 ≠ (movedFeet g κ v w ξ).2 := by
    intro v hv w hw
    obtain ⟨h1, h2, h3⟩ := hsep (κ v.1, κ v.2) hv.1.2 w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
    have heq : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) 1,
        f (κ v.1 + w • ξ.1) = (movedFeet g κ v w ξ).1 ∧
          f (κ v.2 + w • ξ.2) = (movedFeet g κ v w ξ).2 := fun ξ hξ => by
      obtain ⟨⟨a₁, a₂, -⟩, -⟩ := hmove' v hv w ⟨hw.1.le, hw.2.trans (min_le_left _ _)⟩ ξ
        (mem_ball_zero_iff.1 hξ).le
      exact ⟨piecewise_eq_of_mem _ _ _ a₁, piecewise_eq_of_mem _ _ _ a₂⟩
    refine ⟨h1.congr_fun (fun ξ hξ => ?_) hball,
      (setIntegral_congr_fun hball fun ξ hξ => ?_).trans_le h2, ?_⟩
    · simp only [(heq ξ hξ).1, (heq ξ hξ).2]
      rfl
    · simp only [(heq ξ hξ).1, (heq ξ hξ).2]
      rfl
    · filter_upwards [h3, ae_restrict_mem hball] with ξ hξ hξb
      rwa [(heq ξ hξb).1, (heq ξ hξb).2] at hξ
  intro C ε hε
  obtain ⟨r₁, hr₁, hbase⟩ := exists_abs_mollify_baseIntegral_le (μ := μ) (O' := O')
    hmove' he hloop hρ hρ₀ hL hC₀ hVA (fun ξ => hMφ ξ) hsupp' hball hμ havg C (half_pos hε)
  obtain ⟨r₂, hr₂, hhom⟩ := exists_abs_mollifyHomotopy_le (μ := μ) (O' := O')
    hmove' he hloop hρ hρ₀ hL (fun ξ => hMφ ξ) hsupp' hball hμ C (half_pos hε)
  refine ⟨min (min r₁ r₂) (min ρ w₁), lt_min (lt_min hr₁ hr₂) (lt_min hρ hw₁.1),
    fun v hv hd w hw h hh _ u hu => ?_⟩
  obtain ⟨hw0, hwr⟩ := hw
  simp only [le_min_iff] at hwr hd
  have hU := hu.isFootTame
  rw [hh.2.2] at hU
  have hA' : ∀ ξ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N), ‖ξ‖ < 1 →
      (κ v.1, κ v.2) + w • ξ ∈ A := fun ξ hξ => by
    obtain ⟨⟨a₁, a₂, -⟩, -⟩ := hmove' v hv w ⟨hw0.le, hwr.2.1⟩ ξ hξ.le
    exact hVA ⟨a₁, a₂⟩
  rw [chartReading_pullback_centreProjection hι _ hv.1.1.2 h u, hh.2.2,
    smallPrimitive_eq (z := ((κ v.1, κ v.2), w)) (hU₀.prod hU₀) hA hAU hw₁ hcs hcd hf hφ hsupp
      ⟨hw0, hwr.2.2⟩ hA', ContinuousAlternatingMap.sub_apply]
  refine (abs_sub _ _).trans ?_
  have e₁ := hbase v hv hd.1.1 w ⟨hw0, hwr.1.1⟩ _ hU
  have e₂ := hhom v hv hd.1.2 w ⟨hw0, hwr.1.2⟩ _ hU
  rw [show ε * (w / heightOrder v w) ^ 2 =
    ε / 2 * (w / heightOrder v w) ^ 2 + ε / 2 * (w / heightOrder v w) ^ 2 by ring]
  exact add_le_add e₁ e₂

end QuantisationTheory.BVBFV.SeamRegularisation

end
