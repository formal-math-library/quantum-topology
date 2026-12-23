/-
The loop and its primitive in windows at distinct feet.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandPrimitive
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandReference
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerPrimitive
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalTame

/-!
# The loop in windows

Let a form closed off the corner be stable in windows over feet which stay distinct.  Its
integrals along the stages are small like the square root of the width, so the loop is; the
primitive of the loop is small like the width on the wrong quadrant, so the form joining the ends
of the band is small like the square root of the width there.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isTameSmall_stageIntegral`
* `QuantisationTheory.BVBFV.SeamRegularisation.isTameSmall_routes`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_nhds_isTameSmall_loopPrimitive`
* `QuantisationTheory.BVBFV.SeamRegularisation.isTameSmall_loopCorrection`
-/

open Set Filter Function Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℕ} {O O' : Set X}
  {H H' : Set (ℝ × ℝ × ℝ)} {m m' : ℝ → ℝ}
  {D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

theorem IsTameSmall.mono (h : IsTameSmall O H m D) (hO : O' ⊆ O) (hH : H' ⊆ H) :
    IsTameSmall O' H' m D :=
  fun C ε hε => let ⟨r, hr, hb⟩ := h C ε hε
    ⟨r, hr, fun v hv w hw a ha haH => hb v (hO hv) w hw a ha (hH haH)⟩

theorem IsTameSmall.congr_rate (h : IsTameSmall O H m D) (e : ∀ w > (0 : ℝ), m w = m' w) :
    IsTameSmall O H m' D :=
  fun C ε hε => let ⟨r, hr, hb⟩ := h C ε hε
    ⟨r, hr, fun v hv w hw a ha haH u hu => e w hw.1 ▸ hb v hv w hw a ha haH u hu⟩

end Normed

/-- At small widths a window is in the height domain. -/
theorem exists_windowHeights_subset_heightDomain {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ r > (0 : ℝ), r < δ / 10 ∧ ∀ w ∈ Ioc 0 r, windowHeights C w ⊆ heightDomain δ := by
  have hr : δ / (16 * (|C| + 1)) * (16 * (|C| + 1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hr0 : 0 < δ / (16 * (|C| + 1)) := by positivity
  refine ⟨δ / (16 * (|C| + 1)), hr0, by nlinarith [abs_nonneg C], fun w hw => ?_⟩
  have hC : C * w ≤ |C| * (δ / (16 * (|C| + 1))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hw.1.le).trans
      (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg C))
  exact windowHeights_subset_heightDomain hw.1 (by nlinarith [abs_nonneg C, hw.2])
    (by nlinarith [abs_nonneg C])

variable {k q N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {s s' : S} {δ : ℝ}
  {O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}

/-- **The integral along a stage** homogeneous of degree one is small like the square root of the
width times, if the form is small on velocities the first of which moves no foot. -/
theorem isTameSmall_stageIntegral
    (hOt : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target)
    {W : Set ((S × S) × (ℝ × ℝ × ℝ))}
    {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hΦ : IsSmoothFormOn (cornerModel k) W Φ) {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ τ, ContDiffAt ℝ ∞ f (h, τ))
    (hhom : ∀ w : ℝ, 0 < w → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ τ, f (w • h, τ) = w • f (h, τ))
    (hwd : ∀ h τ, (f (h, τ)).2.2 = h.2.2) {H H' : Set (ℝ × ℝ × ℝ)} {m : ℝ → ℝ}
    (hH : ∀ h ∈ H, 0 < h.2.2 → ∀ τ ∈ Icc (0 : ℝ) 1, f (h, τ) ∈ H') (hδ : 0 < δ)
    (hW : ∀ v ∈ O, ∀ h ∈ heightDomain δ, h.2.2 < δ / 10 → h ∈ H → ∀ τ,
      (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), f (h, τ)) ∈ W)
    (hD : IsVerticalSmall O H' m (chartReading s s' Φ)) :
    IsTameSmall O H (fun w => √w * m w) (chartReading s s' (stageIntegral Φ f)) := by
  refine hD.stage (isStageBounded_of_homogeneous hf hhom hwd) hH fun C => ?_
  obtain ⟨r, hr, hrδ, hsub⟩ := exists_windowHeights_subset_heightDomain hδ C
  refine ⟨r, hr, fun v hv w hw h hh hhH u => ?_⟩
  have hpos : 0 < h.2.2 := by rw [hh.2.2]; exact hw.1
  have hev : ∀ᶠ y in 𝓝 h, ∀ τ, ContDiffAt ℝ ∞ f (y, τ) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds
      (show (0 : ℝ) < h.2.2 from hpos)] with y hy
    exact hf y hy
  exact chartReading_stageIntegral (hOt hv) hΦ hev
    (hW v hv h (hsub w hw hh) (by rw [hh.2.2]; exact hw.2.trans_lt hrδ) hhH) u

variable {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- **The routes and the loop are small like the square root of the width** at distinct feet, for
a stable form closed off the corner. -/
theorem isTameSmall_routes (hδ : 0 < δ) (hΦ : IsClosedOffCorner δ Φ)
    (hOt : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target)
    (hne : ∀ v ∈ O, (extChartAt (𝓡 k) s).symm v.1 ≠ (extChartAt (𝓡 k) s').symm v.2)
    (hst : IsTameStable O (chartReading s s' Φ)) :
    IsTameSmall O univ Real.sqrt (chartReading s s' (routeSecondFirst Φ)) ∧
      IsTameSmall O univ Real.sqrt (chartReading s s' (routeFirstSecond Φ)) ∧
      IsTameSmall O univ Real.sqrt (chartReading s s' (loopIntegral Φ)) := by
  have key : ∀ f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ,
      (∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ τ, ContDiffAt ℝ ∞ f (h, τ)) →
      (∀ w : ℝ, 0 < w → ∀ h : ℝ × ℝ × ℝ, ∀ τ, f (w • h, τ) = w • f (h, τ)) →
      (∀ h τ, (f (h, τ)).2.2 = h.2.2) →
      (∀ h ∈ heightDomain δ, ∀ τ, f (h, τ) ∈ heightDomain δ) →
      IsTameSmall O univ Real.sqrt (chartReading s s' (stageIntegral Φ f)) :=
    fun f hf hhom hwd hmem => (isTameSmall_stageIntegral (W := offCorner S δ) hOt hΦ.1 hf
      (fun w hw h _ τ => hhom w hw h τ) hwd (fun _ _ _ _ _ => mem_univ _) hδ
      (fun v hv h hh _ _ τ => ⟨hmem h hh τ, Or.inl (hne v hv)⟩)
      hst.isVerticalSmall).congr_rate fun w _ => mul_one _
  have h₁ := key moveSecond (fun h hh τ => contDiffAt_moveSecond hh τ)
    (fun w hw h τ => (stage_smul hw h τ).2.1) (fun h τ => rfl) fun h hh τ => moveSecond_mem hh τ
  have h₂ := key (fun x => moveFirst (setSecond x.1, x.2))
    (fun h hh τ => (contDiffAt_moveFirst (h := setSecond h) hh τ).comp (h, τ)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setSecond x.1, x.2))
      (((contDiffAt_setSecond hh).comp (h, τ) contDiffAt_fst).prodMk contDiffAt_snd))
    (fun w hw h τ => by
      show moveFirst (setSecond (w • h), τ) = _
      rw [(stage_smul hw h τ).2.2.2, (stage_smul hw _ τ).1])
    (fun h τ => rfl) fun h hh τ => moveFirst_mem (setSecond_mem hh) τ
  have h₃ := key moveFirst (fun h hh τ => contDiffAt_moveFirst hh τ)
    (fun w hw h τ => (stage_smul hw h τ).1) (fun h τ => rfl) fun h hh τ => moveFirst_mem hh τ
  have h₄ := key (fun x => moveSecond (setFirst x.1, x.2))
    (fun h hh τ => (contDiffAt_moveSecond (h := setFirst h) hh τ).comp (h, τ)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setFirst x.1, x.2))
      (((contDiffAt_setFirst hh).comp (h, τ) contDiffAt_fst).prodMk contDiffAt_snd))
    (fun w hw h τ => by
      show moveSecond (setFirst (w • h), τ) = _
      rw [(stage_smul hw h τ).2.2.1, (stage_smul hw _ τ).2.1])
    (fun h τ => rfl) fun h hh τ => moveSecond_mem (setFirst_mem hh) τ
  have hs := chartReading_add (s := s) (s' := s') (stageIntegral Φ moveSecond)
    (stageIntegral Φ fun x => moveFirst (setSecond x.1, x.2))
  have hs' := chartReading_add (s := s) (s' := s') (stageIntegral Φ moveFirst)
    (stageIntegral Φ fun x => moveSecond (setFirst x.1, x.2))
  refine ⟨hs ▸ h₁.add h₂, hs' ▸ h₃.add h₄, ?_⟩
  rw [loopIntegral, chartReading_sub]
  exact (hs ▸ h₁.add h₂ : IsTameSmall O univ Real.sqrt (chartReading s s' (routeSecondFirst Φ))).sub
    (hs' ▸ h₃.add h₄)

variable [T2Space S] {ι : S → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → S}
  {U₀ : Set (EuclideanSpace ℝ (Fin N))}
  {A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))}
  {G : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}

omit [T2Space S] in
/-- **The centred loop is small like the square root of the width** near distinct feet, if the loop
is. -/
theorem exists_closedBall_centredLoop_le (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) (hO : O ∈ 𝓝 (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s'
        s'))
    (hιU : ι s ∈ U₀ ∧ ι s' ∈ U₀) (hrι : ∀ x, r (ι x) = x)
    (hloop : IsTameSmall O univ Real.sqrt (chartReading s s' (loopIntegral G))) :
    ∃ ρ > (0 : ℝ), ∀ C ε : ℝ, 0 < ε → ∃ σ > (0 : ℝ),
      ∀ y ∈ closedBall (ι s, ι s') ρ, ∀ t ∈ Ioc 0 σ,
        ∀ u : Fin (q + 1) → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ,
          (∀ i, ‖(u i).1‖ ≤ C ∧ |(u i).2| ≤ C * √t) → |centredLoop r G (y, t) u| ≤ ε * √t := by
  set θ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
    fun y => (extChartAt (𝓡 k) s (r y.1), extChartAt (𝓡 k) s' (r y.2)) with hθ
  set U : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
    (U₀ ∩ r ⁻¹' (chartAt (EuclideanSpace ℝ (Fin k)) s).source) ×ˢ
      (U₀ ∩ r ⁻¹' (chartAt (EuclideanSpace ℝ (Fin k)) s').source)
  have hUo : IsOpen U :=
    (hr.continuousOn.isOpen_inter_preimage hU₀ (chartAt _ s).open_source).prod
      (hr.continuousOn.isOpen_inter_preimage hU₀ (chartAt _ s').open_source)
  have hy₀ : (ι s, ι s') ∈ U :=
    ⟨⟨hιU.1, by rw [mem_preimage, hrι]; exact mem_chart_source _ s⟩,
      hιU.2, by rw [mem_preimage, hrι]; exact mem_chart_source _ s'⟩
  have hcd : ∀ {x : S} {y : EuclideanSpace ℝ (Fin N)}, y ∈ U₀ →
      r y ∈ (chartAt (EuclideanSpace ℝ (Fin k)) x).source →
      ContDiffAt ℝ ∞ (fun z => extChartAt (𝓡 k) x (r z)) y := fun hy hry =>
    ((contMDiffAt_extChartAt' hry).comp _ (hr.contMDiffAt (hU₀.mem_nhds hy))).contDiffAt
  have hθd : ∀ y ∈ U, ContDiffAt ℝ ∞ θ y := fun y hy =>
    ((hcd hy.1.1 hy.1.2).comp y contDiffAt_fst).prodMk ((hcd hy.2.1 hy.2.2).comp y contDiffAt_snd)
  have hθ₀ : θ (ι s, ι s') = (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s' s') := by
    simp [hθ, hrι]
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hUo.mem_nhds hy₀)
    ((hθd _ hy₀).continuousAt.preimage_mem_nhds (hθ₀ ▸ hO)))
  obtain ⟨L, hL⟩ := (isCompact_closedBall (ι s, ι s') ρ).exists_bound_of_continuousOn
    (fun y hy => ((hθd y (hρU hy).1).continuousAt_fderiv (by simp)).continuousWithinAt :
      ContinuousOn (fderiv ℝ θ) _)
  refine ⟨ρ, hρ, fun C ε hε => ?_⟩
  set C' := (|L| + 5) * (|C| + 1)
  obtain ⟨σ, hσ, hb⟩ := hloop C' ε hε
  refine ⟨σ, hσ, fun y hy t ht u hu => ?_⟩
  set F : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ → CornerCoordinates k :=
    fun z => (θ z.1, centreHeights z.2)
  have hyU := (hρU hy).1
  have hvt : θ y ∈ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target :=
    ⟨(extChartAt (𝓡 k) s).map_source (by rw [extChartAt_source]; exact hyU.1.2),
      (extChartAt (𝓡 k) s').map_source (by rw [extChartAt_source]; exact hyU.2.2)⟩
  have hFd : HasFDerivAt F (((fderiv ℝ θ y).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ ((5 : ℝ), -(5 : ℝ), (1 : ℝ))).comp
        (ContinuousLinearMap.snd ℝ _ ℝ))) (y, t) := by
    refine (HasFDerivAt.comp (g := θ) (f := Prod.fst) (y, t)
      ((hθd y hyU).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst).prodMk ?_
    have e : (fun z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ =>
        centreHeights z.2) =
      (ContinuousLinearMap.toSpanSingleton ℝ ((5 : ℝ), -(5 : ℝ), (1 : ℝ))).comp
        (ContinuousLinearMap.snd ℝ _ ℝ) := funext fun z => by
      simp [centreHeights, mul_comm]
    rw [e]
    exact ContinuousLinearMap.hasFDerivAt _
  set pc : CornerCoordinates k → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
  have heq : (centreLift r : _ → (S × S) × (ℝ × ℝ × ℝ)) =ᶠ[𝓝 (y, t)] fun z => pc (F z) := by
    filter_upwards [(hUo.preimage continuous_fst).mem_nhds (show (y, t).1 ∈ U from hyU)] with z hz
    show ((r z.1.1, r z.1.2), centreHeights z.2) = _
    exact Prod.ext (Prod.ext ((extChartAt (𝓡 k) s).left_inv (by
      rw [extChartAt_source]; exact hz.1.2)).symm ((extChartAt (𝓡 k) s').left_inv (by
      rw [extChartAt_source]; exact hz.2.2)).symm) rfl
  have e : centredLoop r G (y, t) u = chartReading s s' (loopIntegral G) (F (y, t))
      fun i => fderiv ℝ F (y, t) (u i) := by
    have e1 : centredLoop r G (y, t) =
        (show ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
            [⋀^Fin (q + 1)]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
            𝓘(ℝ, CornerCoordinates k) F (chartReading s s' (loopIntegral G)) (y, t)) :=
      (Manifold.pullback_eq_of_eventuallyEq (loopIntegral G) heq).trans
        (pullback_pullback_at (g := F) (h := pc)
          ((contMDiffAt_pairChart hvt _).mdifferentiableAt (by simp))
          hFd.differentiableAt.mdifferentiableAt (loopIntegral G)).symm
    rw [e1]
    refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  rw [e, hFd.fderiv]
  refine hb (θ y) (hρU hy).2 t ht (centreHeights t) ⟨?_, ?_, rfl⟩ trivial _ fun i => ⟨?_, ?_⟩
  · show |5 * t| ≤ C' * t
    rw [abs_mul, abs_of_pos ht.1, show |(5 : ℝ)| = 5 by norm_num]
    exact mul_le_mul_of_nonneg_right
      (by simp only [C']; nlinarith [abs_nonneg L, abs_nonneg C]) ht.1.le
  · show |-(5 * t)| ≤ C' * t
    rw [abs_neg, abs_mul, abs_of_pos ht.1, show |(5 : ℝ)| = 5 by norm_num]
    exact mul_le_mul_of_nonneg_right
      (by simp only [C']; nlinarith [abs_nonneg L, abs_nonneg C]) ht.1.le
  · show ‖fderiv ℝ θ y (u i).1‖ ≤ C'
    refine ((fderiv ℝ θ y).le_opNorm _).trans ((mul_le_mul ((hL y hy).trans (le_abs_self L))
      ((hu i).1.trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg L)).trans ?_)
    simp only [C']
    nlinarith [abs_nonneg L, abs_nonneg C]
  · show ‖(u i).2 • ((5 : ℝ), -(5 : ℝ), (1 : ℝ))‖ ≤ C' * √t
    rw [norm_smul, Real.norm_eq_abs, show ‖((5 : ℝ), -(5 : ℝ), (1 : ℝ))‖ = 5 by
      simp [Prod.norm_def]]
    refine (mul_le_mul_of_nonneg_right ((hu i).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg t))) (by norm_num)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (by simp only [C']; nlinarith [abs_nonneg L, abs_nonneg C]) (Real.sqrt_nonneg t)

/-- **The primitive of the loop is small like the width** on the wrong quadrant, near distinct
feet. -/
theorem exists_nhds_isTameSmall_loopPrimitive (hδ : 0 < δ) (hG : IsClosedOffCorner δ G)
    (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι) (hrι : ∀ x, r (ι x) = x) (hA : IsCompact A)
    (hAU : A ⊆ U₀ ×ˢ U₀) (hιA : range (Prod.map ι ι) ⊆ interior A) (hmild : IsMildCorner r A δ G)
    {φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {w₁ : ℝ} (hw₁ : w₁ ∈ Ioo 0 (δ / 10))
    (hO : O ∈ 𝓝 (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s' s'))
    (hloop : IsTameSmall O univ Real.sqrt (chartReading s s' (loopIntegral G))) :
    ∃ O' ∈ 𝓝 (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s' s'), O' ⊆ O ∧
      IsTameSmall O' wrongHeights (fun w => w)
        (chartReading s s' (loopPrimitive ι r φ A w₁ G)) := by
  have hιU : ∀ x, ι x ∈ U₀ := fun x => (hAU (interior_subset (hιA ⟨(x, x), rfl⟩))).1
  obtain ⟨ρ₁, hρ₁, hρ₁b⟩ := exists_closedBall_centredLoop_le (G := G) hU₀ hr hO ⟨hιU s, hιU s'⟩
    hrι hloop
  obtain ⟨ρ₂, hρ₂, hρ₂A⟩ := nhds_basis_closedBall.mem_iff.1
    (isOpen_interior.mem_nhds (hιA ⟨(s, s'), rfl⟩))
  set ρ := min ρ₁ ρ₂
  obtain ⟨hcs, hcd⟩ := centredLoop_properties hG hU₀ hr
  have hP := exists_abs_smallPrimitive_le (X := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
    (μ := volume.prod volume) (c := 1) (hU₀.prod hU₀) hA hAU hw₁ hcs hcd
    (centredLoop_integrable hG hmild hU₀ hr hA hAU hw₁).1 hφ hsupp
    (lt_min hρ₁ hρ₂ : 0 < ρ) ((closedBall_subset_closedBall (min_le_right _ _)).trans
      (hρ₂A.trans interior_subset))
    fun C ε hε => by
      obtain ⟨σ, hσ, hb⟩ := hρ₁b C ε hε
      exact ⟨σ, hσ, fun y hy => hb y (closedBall_subset_closedBall (min_le_left _ _) hy)⟩
  set θ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) :=
    fun v => (ι ((extChartAt (𝓡 k) s).symm v.1), ι ((extChartAt (𝓡 k) s').symm v.2)) with hθ
  set T := (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target
  have hT : IsOpen T := (isOpen_extChartAt_target s).prod (isOpen_extChartAt_target s')
  have hθd : ∀ v ∈ T, ContDiffAt ℝ ∞ θ v := fun v hv =>
    ((((hι _).comp _ ((contMDiffOn_extChartAt_symm s).contMDiffAt
      ((isOpen_extChartAt_target s).mem_nhds hv.1))).contDiffAt).comp v contDiffAt_fst).prodMk
    ((((hι _).comp _ ((contMDiffOn_extChartAt_symm s').contMDiffAt
      ((isOpen_extChartAt_target s').mem_nhds hv.2))).contDiffAt).comp v contDiffAt_snd)
  have hv₀ : (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s' s') ∈ T :=
    ⟨mem_extChartAt_target s, mem_extChartAt_target s'⟩
  have hθ₀ : θ (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s' s') = (ι s, ι s') := by
    simp [hθ]
  have hnear : θ ⁻¹' closedBall (ι s, ι s') (min ρ₁ ρ₂ / 2) ∈
      𝓝 (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s' s') :=
    (hθd _ hv₀).continuousAt.preimage_mem_nhds (by
      rw [hθ₀]; exact closedBall_mem_nhds _ (half_pos (lt_min hρ₁ hρ₂)))
  obtain ⟨ρ₃, hρ₃, hρ₃T⟩ :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem (hT.mem_nhds hv₀) hO) hnear)
  set O' := closedBall (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s' s') ρ₃
  obtain ⟨L, hL⟩ := (isCompact_closedBall _ ρ₃).exists_bound_of_continuousOn
    (fun v hv => ((hθd v (hρ₃T hv).1.1).continuousAt_fderiv (by simp)).continuousWithinAt :
      ContinuousOn (fderiv ℝ θ) O')
  refine ⟨O', closedBall_mem_nhds _ hρ₃, fun v hv => (hρ₃T hv).1.2, ?_⟩
  rw [loopPrimitive, chartReading_add]
  refine IsTameSmall.add ?_ ?_
  · intro C ε hε
    obtain ⟨σ, hσ, hb⟩ := hP ((|L| + 1) * (|C| + 1)) hε
    refine ⟨σ, hσ, fun v hv w hw h hh _ u hu => ?_⟩
    set F : CornerCoordinates k → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ :=
      fun z => (θ z.1, z.2.2.2)
    have hvT := (hρ₃T hv).1.1
    have hFd : HasFDerivAt F (((fderiv ℝ θ v).comp (ContinuousLinearMap.fst ℝ _ (ℝ × ℝ × ℝ))).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))) (v, h) :=
      (HasFDerivAt.comp (g := θ) (f := Prod.fst) (v, h)
        ((hθd v hvT).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst).prodMk
        (show HasFDerivAt (fun z : CornerCoordinates k => z.2.2.2) _ (v, h) from
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))
              (ℝ × ℝ × ℝ))).hasFDerivAt)
    set P₀ := smallPrimitive φ (volume.prod volume) A w₁ (centredLoop r G)
    set pc : CornerCoordinates k → (S × S) × (ℝ × ℝ × ℝ) :=
      Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
    have hcp : MDifferentiableAt (cornerModel k)
        𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (centreProjection ι)
        (pc (v, h)) :=
      ((((hι _).comp _ (contMDiffAt_fst.comp _ contMDiffAt_fst)).prodMk_space
        ((hι _).comp _ (contMDiffAt_snd.comp _ contMDiffAt_fst))).prodMk_space
        (contDiffAt_snd.snd.contMDiffAt.comp _ contMDiffAt_snd) :
          ContMDiffAt (cornerModel k) 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
              ℝ)
            ∞ (centreProjection ι) (pc (v, h))).mdifferentiableAt (by simp)
    have e : chartReading s s' (Manifold.pullback _
        𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (centreProjection ι) P₀)
        (v, h) =
        (show CornerCoordinates k [⋀^Fin q]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, CornerCoordinates k)
            𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) F P₀ (v, h)) :=
      pullback_pullback_at (g := pc) (h := centreProjection ι) hcp
        ((contMDiffAt_pairChart hvT h).mdifferentiableAt (by simp)) P₀
    rw [e]
    refine le_of_eq_of_le (congrArg abs (Manifold.pullback_apply _ _ _ _)) ?_
    rw [mfderiv_eq_fderiv, hFd.fderiv]
    show |P₀ (θ v, h.2.2) _| ≤ _
    rw [hh.2.2]
    refine hb (θ v) (hρ₃T hv).2 w hw _ fun i => ⟨?_, ?_⟩
    · show ‖fderiv ℝ θ v (u i).1‖ ≤ _
      refine ((fderiv ℝ θ v).le_opNorm _).trans ((mul_le_mul ((hL v hv).trans (le_abs_self L))
        ((hu i).1.trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg L)).trans ?_)
      nlinarith [abs_nonneg L, abs_nonneg C]
    · show |(u i).2.2.2| ≤ _
      exact ((norm_snd_le (u i).2.2).trans ((norm_snd_le (u i).2).trans ((hu i).2.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self C, abs_nonneg L, abs_nonneg C])
          (Real.sqrt_nonneg w)))))
  · obtain ⟨hs₁, -⟩ := routeSecondFirst_properties hG
    obtain ⟨hs₂, -⟩ := routeFirstSecond_properties hG
    set W := {z : (S × S) × (ℝ × ℝ × ℝ) |
      z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.1| ∧ z.2.2.2 < |z.2.2.1|}
    have hW : IsSmoothFormOn (cornerModel k) W (loopIntegral G) :=
      (hs₁.mono (V := W) fun z hz => ⟨hz.1, hz.2.1⟩).sub
        (hs₂.mono (V := W) fun z hz => ⟨hz.1, hz.2.2⟩)
    refine (isTameSmall_stageIntegral (H' := univ) (fun v hv => (hρ₃T hv).1.1) hW
      (fun h _ τ => contDiff_contraction.contDiffAt)
      (fun w _ h _ τ => ?_) (fun h τ => rfl) (fun _ _ _ _ _ => mem_univ _) hδ
      (fun v _ h hh hw hH τ => contraction_mem hh hw hH.1 hH.2 τ)
      ((hloop.mono (fun v hv => (hρ₃T hv).1.2) subset_rfl).isVerticalSmall)).congr_rate
        fun w hw => Real.mul_self_sqrt hw.le
    simp only [contraction, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

omit [T2Space S] in
/-- **The form joining the ends of the band is small like the square root of the width** on the
wrong quadrant, if the loop is, and a primitive of it like the width. -/
theorem isTameSmall_loopCorrection {δ' : ℝ} (hδ' : 0 < δ')
    {K : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    (hK : IsSmoothFormOn (cornerModel k) (wrongQuadrant S δ') K)
    (hdK : ∀ z ∈ wrongQuadrant S δ',
      Manifold.extDeriv (cornerModel k) K z = loopIntegral G z)
    (hOt : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target)
    (hKs : IsTameSmall O wrongHeights (fun w => w) (chartReading s s' K))
    (hloop : IsTameSmall O univ Real.sqrt (chartReading s s' (loopIntegral G))) :
    IsTameSmall O wrongHeights Real.sqrt (chartReading s s' (loopCorrection K)) := by
  have hcut : IsCutBounded wrongCut :=
    isCutBounded_of_homogeneous (fun h hh => contDiffAt_wrongCut hh) fun w hw h _ => by
      simp only [wrongCut, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← mul_neg, mul_div_mul_left _ _ hw.ne', mul_div_mul_left _ _ hw.ne']
  refine (hKs.congr_rate fun w hw => (Real.mul_self_sqrt hw.le).symm).cutOff
    (hloop.mono subset_rfl (subset_univ _)) hcut (fun w _ => Real.sqrt_nonneg w) fun C => ?_
  obtain ⟨r, hr, -, hsub⟩ := exists_windowHeights_subset_heightDomain hδ' C
  refine ⟨r, hr, fun v hv w hw h hh hH u => ?_⟩
  have hpos : 0 < h.2.2 := by rw [hh.2.2]; exact hw.1
  have hmem : (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), h) ∈
      wrongQuadrant S δ' := ⟨hsub w hw hh, hH.1, hH.2⟩
  rw [loopCorrection, chartReading_extDeriv_smul (hOt hv) hK hmem
    ((contDiffAt_wrongCut hpos).differentiableAt (by simp)) u]
  refine congrArg (fun L : CornerCoordinates k [⋀^Fin (q + 1)]→L[ℝ] ℝ => _ + wrongCut h * L u) ?_
  exact Manifold.pullback_apply_congr (I := 𝓘(ℝ, CornerCoordinates k)) (hdK _ hmem)

end QuantisationTheory.BVBFV.SeamRegularisation

end
