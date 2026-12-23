/-
The integral over a holomorphic curve in a parametrisation.
-/
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscPoint
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable
import Canon.Lemmas.SeibergWitten.VortexSurface.TangentComponents

/-!
# The integral over a parametrised curve

The integral over a holomorphic curve is a limit of means over small normal discs. In a
parametrisation of the curve it is the integral for the area.

## Main results

* `SeibergWitten.VortexSurface.tendsto_curveIntegral`: the limit.
* `SeibergWitten.VortexSurface.curveIntegral_eq_integral`: the integral over the curve.
* `SeibergWitten.VortexSurface.curveIntegral_eq_sum_integral`: the integral as a sum over parts.
* `SeibergWitten.VortexSurface.curveIntegral_le_sum`: the integral for several parametrisations.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric SeibergWitten.LargeField Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Means over thin products converge. -/
private theorem tendsto_mean_prod_ball {G : ℂ × ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) (hG : ContinuousOn G (K ×ˢ closedBall 0 ε)) {A : Set ℂ} (hAK : A ⊆ K) :
    Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ x in A ×ˢ ball 0 r, G x) (𝓝[>] 0)
      (𝓝 (∫ a in A, G (a, 0))) := by
  have hc : IsCompact (K ×ˢ closedBall (0 : ℂ) ε) := hK.prod (isCompact_closedBall 0 ε)
  have hi : IntegrableOn G (K ×ˢ closedBall 0 ε) := hG.integrableOn_compact hc
  have h0 : ContinuousOn (fun a => G (a, 0)) K :=
    hG.comp (by fun_prop) fun a ha => ⟨ha, mem_closedBall_self hε.le⟩
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    (hc.uniformContinuousOn_of_continuous hG) (η / (volume.real A + 1)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hδ)] with r hr
  have hr1 : r < ε := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < δ := hr.2.trans_le (min_le_right _ _)
  have hb : volume.real (ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.1.le, mul_comm]
    rfl
  have h2 : ∫ x in A ×ˢ ball (0 : ℂ) r, G (x.1, 0) = (∫ a in A, G (a, 0)) * (Real.pi * r ^ 2) := by
    have h3 := setIntegral_prod_mul (μ := volume) (ν := volume) (fun a : ℂ => G (a, 0))
      (fun _ : ℂ => (1 : ℝ)) A (ball 0 r)
    rw [setIntegral_const, hb, smul_eq_mul, mul_one] at h3
    simp only [mul_one] at h3
    exact h3
  have h4 : A ×ˢ ball (0 : ℂ) r ⊆ K ×ˢ closedBall 0 ε :=
    prod_mono hAK ((ball_subset_ball hr1.le).trans ball_subset_closedBall)
  have h5 : IntegrableOn (fun x : ℂ × ℂ => G (x.1, 0)) (A ×ˢ ball (0 : ℂ) r) :=
    ((h0.comp continuousOn_fst fun x hx => hx.1).integrableOn_compact hc).mono_set h4
  have h6 : volume (A ×ˢ ball (0 : ℂ) r) < ⊤ := (measure_mono h4).trans_lt hc.measure_lt_top
  have h7 : volume.real (A ×ˢ ball (0 : ℂ) r) = volume.real A * (Real.pi * r ^ 2) := by
    rw [← hb]
    exact measureReal_prod_prod A (ball (0 : ℂ) r)
  have h8 : ‖∫ x in A ×ˢ ball (0 : ℂ) r, (G x - G (x.1, 0))‖ ≤
      η / (volume.real A + 1) * volume.real (A ×ˢ ball (0 : ℂ) r) := by
    refine norm_setIntegral_le_of_norm_le_const h6 fun x hx => (h1 _ (h4 hx) (x.1, 0)
      ⟨hAK hx.1, mem_closedBall_self hε.le⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hδ, (mem_ball.1 hx.2).trans hr2⟩
  rw [integral_sub (hi.mono_set h4) h5, h2, h7] at h8
  have h9 : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (pow_pos hr.1 2)
  rw [Real.dist_eq, ← mul_lt_mul_iff_right₀ h9, ← abs_of_pos h9, ← abs_mul, abs_of_pos h9, mul_sub,
    mul_inv_cancel_left₀ h9.ne', mul_comm _ (∫ a in A, G (a, 0))]
  refine h8.trans_lt ?_
  have h10 : η / (volume.real A + 1) * volume.real A < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  calc _ = η / (volume.real A + 1) * volume.real A * (Real.pi * r ^ 2) := by ring
    _ < η * (Real.pi * r ^ 2) := mul_lt_mul_of_pos_right h10 h9
    _ = _ := mul_comm _ _

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The points on normal discs of radius `r` with centre in `Z`. -/
private def discs (σ : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (Z : Set (ℝ × Y)) (r : ℝ) :
    Set (ℝ × Y) :=
  {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ Z}

/-- The means of `φ` over small normal discs with centre in `F '' A` converge to the integral of
`φ ∘ F` for the density `a`. -/
private def HasDiscMeans [MeasurableSpace Y] [BorelSpace Y]
    (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y)
    (φ : ℝ × Y → ℝ) (F : ℂ → ℝ × Y) (a : ℂ → ℝ) (A : Set ℂ) : Prop :=
  (∀ᶠ r in 𝓝[>] 0, MeasurableSet (discs σ foot (F '' A) r) ∧
    IntegrableOn (fun p => φ (foot p)) (discs σ foot (F '' A) r) (volume.prod (frameVolume e))) ∧
  Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ *
    ∫ p in discs σ foot (F '' A) r, φ (foot p) ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
    (𝓝 (∫ z in A, φ (F z) * a z))

section Local

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ], ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hn hn1 hv hv1 hσ hd hc

/-- Small normal discs are near their centres. -/
private theorem eventually_discs_subset {Z N : Set (ℝ × Y)} (hZ : IsCompact Z)
    (hZr : Z ⊆ regularSet e σ) (hN : IsOpen N) (hZN : Z ⊆ N) :
    ∀ᶠ r in 𝓝[>] 0, discs σ foot Z r ⊆ N := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  have hd0 := hd.pos
  have hS := (isCompact_disc hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hZ hZr
    (half_lt_self hd0)).diff hN
  obtain ⟨m, hm, h1⟩ := hS.exists_forall_le' (a := 0) hσ.contMDiff.continuous.norm.continuousOn
    fun p hp => norm_pos_iff.2 fun h0 => hp.2 (hZN (hd.eq_self p h0 ▸ hp.1.2))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hd0) hm)] with r hr p hp
  by_contra h2
  exact (h1 p ⟨⟨(hp.1.trans (hr.2.trans_le (min_le_left _ _))).le, hp.2⟩, h2⟩).not_gt
    (hp.1.trans (hr.2.trans_le (min_le_right _ _)))

variable [MeasurableSpace Y] [BorelSpace Y] {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ × Y}
  (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U) (hFi : InjOn F U)
  (hF0 : ∀ z ∈ U, F z ∈ Ω ∧ σ (F z).1 (F z).2 = 0) {h h' : ℂ → ℍ[ℝ]}
  (hh : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) (h z) ∧
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) (h' z) ∧
    LinearIndependent ℝ ![h z, h' z]) {φ : ℝ × Y → ℝ} (hφ : Continuous φ)
include hU hF hFi hF0 hh hφ

/-- The limit over a small part of the curve. -/
private theorem exists_mem_nhds_tendsto {z₀ : ℂ} (hz₀ : z₀ ∈ U) : ∃ K ∈ 𝓝 z₀, MeasurableSet K ∧
    ∀ A ⊆ K, MeasurableSet A → HasDiscMeans e σ foot φ F
      (fun z => √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2)) A := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := exists_discCoordinates hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hd
    hU hF (fun z hz => (hF0 z hz).2) hz₀
    (hσ.mem_regularSet hn1 hv1 (hF0 z₀ hz₀).1 (hF0 z₀ hz₀).2) (hh z₀ hz₀).1 (hh z₀ hz₀).2.1
    (hh z₀ hz₀).2.2
  obtain ⟨ε, hε, hεT⟩ := nhds_basis_closedBall.mem_iff.1
    (T.open_target.mem_nhds (t2 ▸ T.map_source t1))
  rw [← closedBall_prod_same] at hεT
  set K := closedBall z₀ ε
  have hK : IsCompact K := isCompact_closedBall z₀ ε
  have hT (x : ℂ × ℂ) (hx : x ∈ T.target) : ‖σ (T.symm x).1 (T.symm x).2‖ < d ∧ x.1 ∈ U ∧
      foot (T.symm x) = F x.1 ∧ ‖σ (T.symm x).1 (T.symm x).2‖ = ‖x.2‖ := by
    have h1 := t5 _ (T.map_target hx)
    rw [T.right_inv hx] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.symm⟩
  have hK0 (z : ℂ) (hz : z ∈ K) : (z, (0 : ℂ)) ∈ T.target := hεT ⟨hz, mem_closedBall_self hε.le⟩
  have hKU : K ⊆ U := fun z hz => (hT _ (hK0 z hz)).2.1
  have hTF (z : ℂ) (hz : z ∈ K) : T.symm (z, 0) = F z := by
    obtain ⟨-, -, h3, h4⟩ := hT _ (hK0 z hz)
    rw [norm_zero, norm_eq_zero] at h4
    exact (hd.eq_self _ h4).symm.trans h3
  have hnear := eventually_discs_subset hn hn1 hv hv1 hσ hd hc
    (hK.image_of_continuousOn (hF.continuousOn.mono hKU)) (by
      rintro _ ⟨z, hz, rfl⟩
      exact hσ.mem_regularSet hn1 hv1 (hF0 z (hKU hz)).1 (hF0 z (hKU hz)).2)
    T.open_source (by
      rintro _ ⟨z, hz, rfl⟩
      exact hTF z hz ▸ T.map_target (hK0 z hz))
  have hTs (x : ℂ × ℂ) (hx : x ∈ T.target) :=
    t4.contMDiffAt (T.open_target.mem_nhds hx)
  have himm (x : ℂ × ℂ) (hx : x ∈ T.target) : Function.Injective (boxDeriv T.symm x) := by
    have h1 := mfderiv_comp x ((t3.contMDiffAt (T.open_source.mem_nhds
      (T.map_target hx))).mdifferentiableAt (by simp)) ((hTs x hx).mdifferentiableAt (by simp))
    have h2 : T ∘ T.symm =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (T.open_target.mem_nhds hx) fun y hy => T.right_inv hy
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    intro a b hab
    rw [boxDeriv_eq_mfderiv ((hTs x hx).mdifferentiableAt (by simp)),
      boxDeriv_eq_mfderiv ((hTs x hx).mdifferentiableAt (by simp))] at hab
    exact (DFunLike.congr_fun h1 a).trans
      ((congrArg _ hab).trans (DFunLike.congr_fun h1 b).symm)
  let G : ℂ × ℂ → ℝ := fun x => |(boxMatrix he T.symm x).det| * φ (F x.1)
  have hG : ContinuousOn G T.target :=
    (continuousOn_det_boxMatrix he T.open_target t4).abs.mul (hφ.comp_continuousOn
      (hF.continuousOn.comp continuousOn_fst fun x hx => (hT x hx).2.1))
  refine ⟨K, closedBall_mem_nhds z₀ hε, measurableSet_closedBall, fun A hAK hA => ?_⟩
  have h1 : ∀ᶠ r in 𝓝[>] 0, A ×ˢ ball (0 : ℂ) r ⊆ K ×ˢ closedBall 0 ε ∧
      discs σ foot (F '' A) r = T.symm '' (A ×ˢ ball 0 r) := by
    filter_upwards [hnear, Ioo_mem_nhdsGT hε] with r hr hrε
    have h2 : A ×ˢ ball (0 : ℂ) r ⊆ K ×ˢ closedBall 0 ε :=
      prod_mono hAK ((ball_subset_ball hrε.2.le).trans ball_subset_closedBall)
    refine ⟨h2, Subset.antisymm (fun p hp => ?_) ?_⟩
    · have h3 := hr ⟨hp.1, image_mono hAK hp.2⟩
      obtain ⟨-, h4, h5, h6⟩ := t5 p h3
      obtain ⟨a, ha, hap⟩ := hp.2
      refine ⟨T p, ⟨?_, ?_⟩, T.left_inv h3⟩
      · rwa [← hFi (hKU (hAK ha)) h4 (hap.trans h5)]
      · rw [mem_ball_zero_iff, h6]
        exact hp.1
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨-, -, h5, h6⟩ := hT x (hεT (h2 hx))
      exact ⟨h6.trans_lt (mem_ball_zero_iff.1 hx.2), h5 ▸ mem_image_of_mem F hx.1⟩
  have h2 : ∀ᶠ r in 𝓝[>] 0, (MeasurableSet (discs σ foot (F '' A) r) ∧ IntegrableOn
      (fun p => φ (foot p)) (discs σ foot (F '' A) r) (volume.prod (frameVolume e))) ∧
      ∫ p in discs σ foot (F '' A) r, φ (foot p) ∂(volume.prod (frameVolume e)) =
        ∫ x in A ×ˢ ball 0 r, G x := by
    filter_upwards [h1] with r hr
    have hs := hr.1.trans hεT
    have hm : MeasurableSet (A ×ˢ ball (0 : ℂ) r) := hA.prod measurableSet_ball
    have hi : InjOn T.symm (A ×ˢ ball (0 : ℂ) r) := T.symm.injOn.mono hs
    have hm' : MeasurableSet (T.symm '' (A ×ˢ ball (0 : ℂ) r)) :=
      hm.image_of_continuousOn_injOn (t4.continuousOn.mono hs) hi
    have hg : AEStronglyMeasurable (fun p => φ (foot p))
        (((volume : Measure ℝ).prod (frameVolume e)).restrict
          (T.symm '' (A ×ˢ ball (0 : ℂ) r))) := by
      refine ContinuousOn.aestronglyMeasurable (hφ.comp_continuousOn
        (hd.contMDiffOn.continuousOn.mono ?_)) hm'
      rintro _ ⟨x, hx, rfl⟩
      exact (hT x (hs hx)).1
    have h3 (x : ℂ × ℂ) (hx : x ∈ A ×ˢ ball (0 : ℂ) r) :
        |(boxMatrix he T.symm x).det| • φ (foot (T.symm x)) = G x := by
      rw [(hT x (hs hx)).2.2.1]
      rfl
    rw [hr.2]
    refine ⟨⟨hm', ?_⟩, ?_⟩
    · rw [integrableOn_image_iff he T.open_target t4 hm hs hi (fun x hx => himm x (hs hx)) hg,
        integrableOn_congr_fun h3 hm]
      exact ((hG.mono hεT).integrableOn_compact (hK.prod (isCompact_closedBall 0 ε))).mono_set hr.1
    · rw [setIntegral_image_eq he T.open_target t4 hm hs hi (fun x hx => himm x (hs hx)) hg]
      exact setIntegral_congr_fun hm h3
  refine ⟨h2.mono fun r hr => hr.1, ?_⟩
  have h3 := tendsto_mean_prod_ball hK hε (hG.mono hεT) hAK
  have h4 : ∫ a in A, G (a, 0) =
      ∫ z in A, φ (F z) * √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) := by
    refine setIntegral_congr_fun hA fun a ha => ?_
    have ha' := hKU (hAK ha)
    show |(boxMatrix he T.symm (a, 0)).det| * φ (F a) = _
    rw [abs_det_boxMatrix_eq hn hv hσ hd (hTs _ (hK0 a (hAK ha)))
      ((hF.contMDiffAt (hU.mem_nhds ha')).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (T.open_target.mem_nhds (hK0 a (hAK ha))) fun x hx =>
        ⟨(hT x hx).2.2.2, (hT x hx).2.2.1⟩) (hF0 a ha').1 (hh a ha').1 (hh a ha').2.1, mul_comm]
  rw [← h4]
  exact h3.congr' (h2.mono fun r hr => congrArg _ hr.2.symm)

omit hn hn1 hv hv1 hσ hd hc hFi hF0 [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] in
include he in
private theorem integrableOn_area {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun z => φ (F z) * √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2)) K := by
  have h1 := continuousOn_of_mfderiv_eq he hU hF fun z hz => (hh z hz).1
  have h2 := continuousOn_of_mfderiv_eq he hU hF fun z hz => (hh z hz).2.1
  exact (((hφ.comp_continuousOn hF.continuousOn).mul (((h1.norm.pow 2).mul (h2.norm.pow 2)).sub
    ((h1.inner h2).pow 2)).sqrt).mono hKU).integrableOn_compact hK

/-- The limit over a bounded part of the curve. -/
private theorem hasDiscMeans {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {A₀ : Set ℂ}
    (hA₀ : MeasurableSet A₀) (hA₀K : A₀ ⊆ K) :
    HasDiscMeans e σ foot φ F (fun z => √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2)) A₀ := by
  have hi := integrableOn_area (he := he) hU hF hh hφ hK hKU
  obtain ⟨s, h1, -, h2⟩ : ∃ s, K ⊆ s ∧ MeasurableSet s ∧ ∀ A ⊆ s ∩ K, MeasurableSet A →
      HasDiscMeans e σ foot φ F (fun z => √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2)) A := by
    refine hK.induction_on (p := fun s => ∃ s', s ⊆ s' ∧ MeasurableSet s' ∧
      ∀ A ⊆ s' ∩ K, MeasurableSet A → HasDiscMeans e σ foot φ F
        (fun z => √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2)) A) ?_ ?_ ?_ fun z hz => ?_
    · refine ⟨∅, Subset.rfl, .empty, fun A hA _ => ?_⟩
      rw [empty_inter, subset_empty_iff] at hA
      have h1 (r : ℝ) : discs σ foot ∅ r = ∅ := eq_empty_of_forall_notMem fun p hp => hp.2
      simp [HasDiscMeans, h1, hA]
    · rintro s t hst ⟨s', h1, h2, h3⟩
      exact ⟨s', hst.trans h1, h2, h3⟩
    · rintro s t ⟨s', h1, h2, h3⟩ ⟨t', h4, h5, h6⟩
      refine ⟨s' ∪ t', union_subset_union h1 h4, h2.union h5, fun A hA hAm => ?_⟩
      have hAK : A ⊆ K := hA.trans inter_subset_right
      obtain ⟨k1, k2⟩ := h3 (A ∩ s') (fun z hz => ⟨hz.2, hAK hz.1⟩) (hAm.inter h2)
      obtain ⟨k3, k4⟩ := h6 (A \ s') (fun z hz => ⟨(hA hz.1).1.resolve_left hz.2, hAK hz.1⟩)
        (hAm.diff h2)
      have k5 (r : ℝ) : discs σ foot (F '' A) r =
          discs σ foot (F '' (A ∩ s')) r ∪ discs σ foot (F '' (A \ s')) r := by
        conv_lhs => rw [← inter_union_sdiff A s', image_union]
        exact ext fun p => and_or_left
      have k6 (r : ℝ) :
          Disjoint (discs σ foot (F '' (A ∩ s')) r) (discs σ foot (F '' (A \ s')) r) := by
        refine disjoint_left.2 ?_
        rintro p ⟨-, a, ha, hap⟩ ⟨-, b, hb, hbp⟩
        exact hb.2 (hFi (hKU (hAK ha.1)) (hKU (hAK hb.1)) (hap.trans hbp.symm) ▸ ha.2)
      refine ⟨?_, ?_⟩
      · filter_upwards [k1, k3] with r hr hr'
        rw [k5]
        exact ⟨hr.1.union hr'.1, hr.2.union hr'.2⟩
      · rw [← integral_inter_add_sdiff h2 (hi.mono_set hAK)]
        refine (k2.add k4).congr' ?_
        filter_upwards [k1, k3] with r hr hr'
        rw [k5, setIntegral_union (k6 r) hr'.1 hr.2 hr'.2, mul_add]
    · obtain ⟨N, hN, hNm, hNA⟩ :=
        exists_mem_nhds_tendsto hn hn1 hv hv1 hσ hd hc hU hF hFi hF0 hh hφ (hKU hz)
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, N, Subset.rfl, hNm,
        fun A hA hAm => hNA A (hA.trans inter_subset_left) hAm⟩
  exact h2 A₀ (subset_inter (hA₀K.trans h1) hA₀K) hA₀

end Local

omit [T2Space Y] in
/-- For a field that does not depend on the time, a normal section is a coordinate of the normal
discs in a smaller tube. -/
theorem IsNormalSection.exists_coordinate_const {v : Y → Fin 3 → ℝ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hd : IsRetraction e σ d foot R) :
    ∃ d', IsRetraction e σ d' foot R ∧ ∃ C, ∀ t y, ‖σ t y‖ < d' → ∀ h : ℍ[ℝ], ‖h‖ ≤ C *
      (‖R t y h‖ + ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖) := by
  obtain ⟨d', -, h⟩ := hd.exists_coordinate (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) (v := fun _ => v) (hv.comp contMDiff_snd)
    (exists_norm_pathDerivs_const_le he hv) (fun _ => hv1) hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1) hσ.imQ_mul
  exact ⟨d', h⟩

variable [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ], ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hu hu0 hv hv1 hσ hd hc

section Cover

variable {ι : Type*} [Fintype ι] {U K : ι → Set ℂ} (hU : ∀ j, IsOpen (U j))
  (hK : ∀ j, IsCompact (K j)) (hKU : ∀ j, K j ⊆ U j) {F : ι → ℂ → ℝ × Y}
  (hF : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F j) (U j))
  (hFi : ∀ j, InjOn (F j) (U j))
  (hF0 : ∀ j, ∀ z ∈ U j, F j z ∈ interior Ω ∧ σ (F j z).1 (F j z).2 = 0) {h h' : ι → ℂ → ℍ[ℝ]}
  (hh : ∀ j, ∀ z ∈ U j,
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F j) z (1 : ℂ) = tangentVector e (F j z) (h j z) ∧
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F j) z I = tangentVector e (F j z) (h' j z) ∧
    LinearIndependent ℝ ![h j z, h' j z]) {φ : ℝ → Y → ℝ}
include hU hK hKU hF hFi hF0 hh

private theorem integrableOn_foot_and_tendsto (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    {A : ι → Set ℂ} (hA : ∀ j, MeasurableSet (A j)) (hAK : ∀ j, A j ⊆ K j)
    (hAF : Pairwise fun i j => Disjoint (F i '' A i) (F j '' A j))
    (hφA : ∀ t y, σ t y = 0 → φ t y ≠ 0 → ∃ j, (t, y) ∈ F j '' A j) :
    (∀ᶠ r in 𝓝[>] 0, IntegrableOn
      (fun p => φ (foot p).1 (foot p).2) {p : ℝ × Y | ‖σ p.1 p.2‖ < r}
      (volume.prod (frameVolume e))) ∧
    Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      φ (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
      (𝓝 (∑ j, ∫ z in A j, φ (F j z).1 (F j z).2 *
        √(‖h j z‖ ^ 2 * ‖h' j z‖ ^ 2 - ⟪h j z, h' j z⟫ ^ 2))) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have h1 (j : ι) := hasDiscMeans hn hn1 hv hv1 hσ hd hc (hU j) (hF j) (hFi j)
    (fun z hz => ⟨interior_subset (hF0 j z hz).1, (hF0 j z hz).2⟩) (hh j) hφ (hK j) (hKU j) (hA j)
    (hAK j)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h2 : ∀ᶠ r in 𝓝[>] 0, ∀ j, MeasurableSet (discs σ foot (F j '' A j) r) ∧
      IntegrableOn (fun p => φ (foot p).1 (foot p).2) (discs σ foot (F j '' A j) r)
        (volume.prod (frameVolume e)) := eventually_all.2 fun j => (h1 j).1
  have h3 (r : ℝ) : MeasurableSet {p : ℝ × Y | ‖σ p.1 p.2‖ < r} :=
    (isOpen_lt hσ.contMDiff.continuous.norm continuous_const).measurableSet
  have h4 : ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ < r} \ ⋃ j, discs σ foot (F j '' A j) r,
      φ (foot p).1 (foot p).2 = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hd.pos] with r hr p hp
    by_contra h5
    obtain ⟨j, hj⟩ := hφA _ _ (hd.eq_zero p (lt_trans hp.1 hr.2)) h5
    exact hp.2 (mem_iUnion.2 ⟨j, hp.1, hj⟩)
  constructor
  · filter_upwards [h2, h4] with r hr hr'
    exact (integrableOn_finite_iUnion.2 fun j => (hr j).2).of_forall_sdiff_eq_zero (h3 r) hr'
  · refine (tendsto_finsetSum _ fun j _ => (h1 j).2).congr' ?_
    filter_upwards [h2, h4] with r hr hr'
    rw [← Finset.mul_sum, ← integral_iUnion_fintype (fun j => (hr j).1)
      (fun i j hij => disjoint_left.2 fun p hp hp' => disjoint_left.1 (hAF hij) hp.2 hp'.2)
      fun j => (hr j).2]
    exact congrArg _ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (h3 r)
      (iUnion_subset fun j p hp => hp.1) hr').symm

/-- **The integral over a curve** is the sum of the integrals over disjoint parts that cover it. -/
theorem curveIntegral_eq_sum_integral (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) {A : ι → Set ℂ}
    (hA : ∀ j, MeasurableSet (A j)) (hAK : ∀ j, A j ⊆ K j)
    (hAF : Pairwise fun i j => Disjoint (F i '' A i) (F j '' A j))
    (hφA : ∀ t y, σ t y = 0 → φ t y ≠ 0 → ∃ j, (t, y) ∈ F j '' A j) :
    (∀ j, IntegrableOn (fun z => φ (F j z).1 (F j z).2 *
      √(‖h j z‖ ^ 2 * ‖h' j z‖ ^ 2 - ⟪h j z, h' j z⟫ ^ 2)) (A j)) ∧
    curveIntegral e σ foot φ = ∑ j, ∫ z in A j, φ (F j z).1 (F j z).2 *
      √(‖h j z‖ ^ 2 * ‖h' j z‖ ^ 2 - ⟪h j z, h' j z⟫ ^ 2) :=
  ⟨fun j => (integrableOn_area (he := he) (hU j) (hF j) (hh j) hφ (hK j) (hKU j)).mono_set (hAK j),
    (integrableOn_foot_and_tendsto hu hu0 hv hv1 hσ hd hc hU hK hKU hF hFi hF0 hh hφ hA hAK hAF
      hφA).2.limUnder_eq⟩

/-- **The integral over a curve** is at most the sum of the integrals over parts that cover it. -/
theorem curveIntegral_le_sum (hφ0 : ∀ t y, 0 ≤ φ t y)
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (hφF : ∀ t y, σ t y = 0 → φ t y ≠ 0 → ∃ j, (t, y) ∈ F j '' K j) :
    curveIntegral e σ foot φ ≤ ∑ j, ∫ z in K j,
      φ (F j z).1 (F j z).2 * √(‖h j z‖ ^ 2 * ‖h' j z‖ ^ 2 - ⟪h j z, h' j z⟫ ^ 2) := by
  have hFK (i : ι) : IsClosed (F i '' K i) :=
    ((hK i).image_of_continuousOn ((hF i).continuousOn.mono (hKU i))).isClosed
  -- the points of each part that are in no earlier part
  let k := Fintype.equivFin ι
  let A (j : ι) : Set ℂ := K j \ ⋃ i ∈ {i | k i < k j}, K j ∩ F j ⁻¹' (F i '' K i)
  have h1 := (curveIntegral_eq_sum_integral hu hu0 hv hv1 hσ hd hc hU hK hKU hF hFi hF0 hh hφ
    (A := A) ?_ (fun j => sdiff_subset) ?_ ?_).2
  · rw [h1]
    refine Finset.sum_le_sum fun j _ => setIntegral_mono_set
      (integrableOn_area (he := he) (hU j) (hF j) (hh j) hφ (hK j) (hKU j))
      (Eventually.of_forall fun z => mul_nonneg (hφ0 _ _) (Real.sqrt_nonneg _))
      (Eventually.of_forall fun z hz => hz.1)
  · exact fun j => (hK j).measurableSet.diff (.biUnion (to_countable _) fun i _ =>
      (((hF j).continuousOn.mono (hKU j)).preimage_isClosed_of_isClosed (hK j).isClosed
        (hFK i)).measurableSet)
  · have h2 (i j : ι) (hij : k i < k j) : Disjoint (F i '' A i) (F j '' A j) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
      exact hx.2 (mem_biUnion hij ⟨hx.1, z, hz.1, hxz.symm⟩)
    exact fun i j hij =>
      (lt_or_gt_of_ne (k.injective.ne hij)).elim (h2 i j) fun h3 => (h2 j i h3).symm
  · intro t y h2 h3
    classical
    obtain ⟨i, hi⟩ := hφF t y h2 h3
    obtain ⟨j, hj, hjk⟩ :=
      Finset.exists_min_image {j | (t, y) ∈ F j '' K j} k ⟨i, by simpa using hi⟩
    obtain ⟨z, hz, hzt⟩ := (Finset.mem_filter.1 hj).2
    refine ⟨j, z, ⟨hz, fun h4 => ?_⟩, hzt⟩
    obtain ⟨i, h5, h6⟩ := mem_iUnion₂.1 h4
    exact (hjk i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hzt ▸ h6.2⟩)).not_gt h5

end Cover

variable {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {F : ℂ → ℝ × Y}
  (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U) (hFi : InjOn F U)
  (hF0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {h h' : ℂ → ℍ[ℝ]}
  (hh : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) (h z) ∧
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) (h' z) ∧
    LinearIndependent ℝ ![h z, h' z]) {φ : ℝ → Y → ℝ}
  (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
  (hφF : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ F '' K)
include hU hK hKU hF hFi hF0 hh hφ hφF

/-- Functions on a compact part of the curve are integrable on small normal discs. -/
theorem eventually_integrableOn_foot : ∀ᶠ r in 𝓝[>] 0, IntegrableOn
    (fun p => φ (foot p).1 (foot p).2) {p : ℝ × Y | ‖σ p.1 p.2‖ < r}
    (volume.prod (frameVolume e)) :=
  (integrableOn_foot_and_tendsto (ι := Unit) hu hu0 hv hv1 hσ hd hc (fun _ => hU) (fun _ => hK)
    (fun _ => hKU) (fun _ => hF) (fun _ => hFi) (fun _ => hF0) (fun _ => hh) hφ
    (fun _ => hK.measurableSet) (fun _ => Subset.rfl) Subsingleton.pairwise
    fun t y h1 h2 => ⟨(), hφF t y h1 h2⟩).1

/-- **The integral for the area** of the curve is the limit of means over normal discs. -/
theorem tendsto_curveIntegral :
    Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      φ (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
      (𝓝 (∫ z in K, φ (F z).1 (F z).2 * √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2))) := by
  have h1 := (integrableOn_foot_and_tendsto (ι := Unit) hu hu0 hv hv1 hσ hd hc (fun _ => hU)
    (fun _ => hK) (fun _ => hKU) (fun _ => hF) (fun _ => hFi) (fun _ => hF0) (fun _ => hh) hφ
    (fun _ => hK.measurableSet) (fun _ => Subset.rfl) Subsingleton.pairwise
    fun t y h1 h2 => ⟨(), hφF t y h1 h2⟩).2
  rwa [Fintype.sum_unique] at h1

/-- **The integral over the curve** in a parametrisation. -/
theorem curveIntegral_eq_integral : curveIntegral e σ foot φ =
    ∫ z in K, φ (F z).1 (F z).2 * √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) :=
  (tendsto_curveIntegral hu hu0 hv hv1 hσ hd hc hU hK hKU hF hFi hF0 hh hφ hφF).limUnder_eq

end SeibergWitten.VortexSurface
