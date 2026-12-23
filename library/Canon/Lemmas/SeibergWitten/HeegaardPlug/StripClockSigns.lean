/-
The signs of holomorphic discs with the clocks of their points.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.KernelClocks
import Canon.Lemmas.FloerAnalysis.SquareStrip.DiscSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscVelocity

/-!
# Signs of discs with clocks

The operator of a rigid holomorphic disc becomes invertible with a clock. If the clock is positive
on the velocity of the disc, then its sign is that of the disc. We show what this means for the
clocks that see one point of the tuples.

## Main result

* `SeibergWitten.HeegaardPlug.exists_clockForm`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer MeasureTheory Metric FurtherProofs.InstantonKnot Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (Weight)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- Operators with clocks that are bounded below on one vector have bounded inverses. -/
private theorem exists_forall_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : H →L[ℝ] H} {v : H}
    (hK : ∀ ℓ : H →L[ℝ] Fin 1 → ℝ, ℓ v 0 ≠ 0 → (K.prod ℓ ∘L .fst ℝ _ (Fin 0 → ℝ)).IsInvertible)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ A : ℝ, ∀ ℓ : H →L[ℝ] Fin 1 → ℝ, ‖ℓ‖ ≤ M → c ≤ |ℓ v 0| → ∀ x, ‖x‖ ≤ A * ‖K.prod ℓ x‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, fun ℓ _ h => (hc.not_ge (by simpa using h)).elim⟩
  have key (p : H) (hp : ⟪p, v⟫ ≠ 0) : ∃ e : (H × (Fin 0 → ℝ)) ≃L[ℝ] H × (Fin 1 → ℝ),
      ∀ x : H × (Fin 0 → ℝ), e x = (K x.1, fun _ => ⟪p, x.1⟫) := by
    obtain ⟨e, he⟩ := hK (.pi fun _ => innerSL ℝ p) (by simpa using hp)
    exact ⟨e, fun x => (DFunLike.congr_fun he x)⟩
  obtain ⟨e, he⟩ := key v (inner_self_ne_zero.2 hv)
  -- the solutions are the multiples of `v`
  obtain ⟨u, hu⟩ : ∃ u, u = (e.symm (0, fun _ => 1)).1 := ⟨_, rfl⟩
  have h1 (y : H × (Fin 1 → ℝ)) : (K (e.symm y).1, fun _ => ⟪v, (e.symm y).1⟫) = y := by
    rw [← he, e.apply_symm_apply]
  have hu1 : K u = 0 := hu ▸ congrArg Prod.fst (h1 _)
  have hu2 : ⟪v, u⟫ = 1 := hu ▸ congrFun (congrArg Prod.snd (h1 _)) 0
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu2
  obtain ⟨s, hu3⟩ : ∃ s : ℝ, v = s • u := by
    obtain ⟨w, hw⟩ : ∃ w, v = w + (⟪u, v⟫ / ‖u‖ ^ 2) • u := ⟨_, (sub_add_cancel _ _).symm⟩
    have h2 : ⟪w, u⟫ = 0 := by
      have h3 := congrArg (fun x => ⟪x, u⟫) hw
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hu0)), real_inner_comm] at h3
      linarith
    by_cases h3 : w = 0
    · exact ⟨_, hw.trans (by rw [h3, zero_add])⟩
    · have h4 : ⟪w, v⟫ ≠ 0 := by
        rw [hw, inner_add_right, real_inner_smul_right, h2, mul_zero, add_zero]
        exact inner_self_ne_zero.2 h3
      obtain ⟨e', he'⟩ := key w h4
      refine (hu0 (congrArg Prod.fst (e'.injective (a₁ := (u, 0)) (a₂ := 0) ?_))).elim
      rw [he', map_zero]
      exact Prod.ext hu1 (funext fun _ => h2)
  have hv1 : K v = 0 := by rw [hu3, map_smul, hu1, smul_zero]
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ y, ‖(e.symm y).1‖ ≤ C * ‖y‖ :=
    ⟨‖e.symm.toContinuousLinearMap‖, ContinuousLinearMap.opNorm_nonneg _, fun y =>
      (norm_fst_le _).trans (e.symm.toContinuousLinearMap.le_opNorm y)⟩
  refine ⟨C + (1 + M * C) / c * ‖v‖, fun ℓ hℓ hℓv x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (e.symm (K x, 0)).1 := ⟨_, rfl⟩
  have hy1 : ‖y‖ ≤ C * ‖K x‖ := by
    refine hy ▸ (hC _).trans_eq ?_
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have hy2 : K y = K x := hy ▸ congrArg Prod.fst (h1 _)
  have hy3 : ⟪v, y⟫ = 0 := hy ▸ congrFun (congrArg Prod.snd (h1 _)) 0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, x = y + t • v := by
    refine ⟨⟪v, x⟫ / ⟪v, v⟫, ?_⟩
    have h2 : (x, (0 : Fin 0 → ℝ)) = (y + (⟪v, x⟫ / ⟪v, v⟫) • v, 0) := e.injective (by
      rw [he, he]
      refine Prod.ext ?_ (funext fun _ => ?_)
      · simp [hv1, hy2]
      · simp [inner_add_right, hy3, real_inner_smul_right, hv])
    exact congrArg Prod.fst h2
  have h2 : ‖K x‖ ≤ ‖K.prod ℓ x‖ := norm_fst_le (K.prod ℓ x)
  have h3 : ‖ℓ x‖ ≤ ‖K.prod ℓ x‖ := norm_snd_le (K.prod ℓ x)
  have h4 : |t| * c ≤ (1 + M * C) * ‖K.prod ℓ x‖ := by
    have h5 : |t| * |ℓ v 0| = |ℓ x 0 - ℓ y 0| := by
      rw [ht, map_add, map_smul, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul,
        abs_mul]
    have h6 : |ℓ x 0| ≤ ‖ℓ x‖ := norm_le_pi_norm (ℓ x) 0
    have h7 : |ℓ y 0| ≤ M * (C * ‖K x‖) := (norm_le_pi_norm (ℓ y) 0).trans
      ((ℓ.le_of_opNorm_le hℓ y).trans (by gcongr))
    have h8 : M * (C * ‖K x‖) ≤ M * (C * ‖K.prod ℓ x‖) := by gcongr
    calc |t| * c ≤ |t| * |ℓ v 0| := by gcongr
      _ ≤ |ℓ x 0| + |ℓ y 0| := h5 ▸ abs_sub _ _
      _ ≤ _ := by linarith
  rw [← le_div_iff₀ hc] at h4
  calc ‖x‖ ≤ ‖y‖ + |t| * ‖v‖ := by
        rw [ht, ← Real.norm_eq_abs, ← norm_smul]
        exact norm_add_le _ _
    _ ≤ C * ‖K.prod ℓ x‖ + (1 + M * C) * ‖K.prod ℓ x‖ / c * ‖v‖ := by
        gcongr
        exact hy1.trans (by gcongr)
    _ = _ := by ring

section Products

variable {g : ℕ}

/-- Functions on the plane as paths of functions on the smaller interval. -/
private theorem isPlanePath_changeInterval {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g α β)}
    (hx : IsPlanePath a x) : IsPlanePath a ((changeInterval α β 0 1).compLpL 2 volume x) := by
  filter_upwards [hx, (changeInterval α β 0 1).coeFn_compLpL x] with t h1 h2
  rw [h2]
  have h3 := Icc_subset_Icc hα hβ
  filter_upwards [coeFn_changeInterval (a := α) (b := β) (α := 0) (β := 1) (x t),
    ae_restrict_of_ae_restrict_of_subset h3 h1, ae_restrict_mem measurableSet_Icc] with s h5 h6 hs
  rw [h5, indicator_of_mem (h3 hs), h6]

/-- The product with the function `w` in the coordinate `m + k z` on the strip. -/
private theorem exists_inner_eq {w : ℂ → EuclideanSpace ℂ (Fin g)} (hw : Continuous w)
    (hwc : HasCompactSupport w) {m k : ℝ} (hk : 1 / 2 ≤ k)
    (hmk : ∀ ζ ∈ tsupport w, m + k * ζ.re ∈ Icc (0 : ℝ) 1) :
    ∃ c : SquarePaths (IntervalFunctions g 0 1), ‖c‖ ^ 2 ≤ 4 * ∫ ζ, ‖w ζ‖ ^ 2 ∧
      ∀ a x, AEStronglyMeasurable a → IsPlanePath a x →
        ⟪c, x⟫ = ∫ ζ : ℂ, ⟪w ζ, a (m + k * ζ)⟫ := by
  have hk0 : k ≠ 0 := by linarith
  let f (z : ℂ) : EuclideanSpace ℂ (Fin g) := (k ^ 2)⁻¹ • w (k⁻¹ • (z - m))
  have hf : Continuous f := by fun_prop
  have hfs : Function.support f ⊆ (fun ζ : ℂ => m + k * ζ) '' tsupport w := fun z hz =>
    ⟨k⁻¹ • (z - m), subset_tsupport _ (smul_ne_zero_iff.1 hz).2, by
      simp [real_smul, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hk0)]⟩
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (hwc.isCompact.image (by fun_prop)) hfs
  obtain ⟨c, hc⟩ := exists_isPlanePath (α := 0) (β := 1) hf hfc
  have key (a x) (ha : AEStronglyMeasurable a) (hx : IsPlanePath a x) :
      ⟪c, x⟫ = ∫ ζ : ℂ, ⟪w ζ, a (m + k * ζ)⟫ := by
    rw [hc.inner_eq hx hf.aestronglyMeasurable ha, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · let F (ζ : ℂ) : ℝ := (k ^ 2)⁻¹ * ⟪w ζ, a (m + k * ζ)⟫
      have h1 (z : ℂ) : ⟪f z, a z⟫ = F (k⁻¹ • (z - m)) := by
        simp [F, f, real_inner_smul_left, real_smul, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hk0)]
      simp only [h1]
      rw [integral_sub_right_eq_self (fun z => F (k⁻¹ • z)) (m : ℂ),
        Measure.integral_comp_inv_smul, integral_const_mul, finrank_real_complex,
        abs_of_nonneg (sq_nonneg k), smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero 2 hk0)]
    · intro z hz
      have h1 : f z = 0 := by
        by_contra h
        obtain ⟨ζ, hζ, rfl⟩ := hfs h
        exact hz (by simpa using hmk ζ hζ)
      rw [h1, inner_zero_left]
  refine ⟨c, ?_, key⟩
  have h1 := key f c hf.aestronglyMeasurable hc
  have h2 (ζ : ℂ) : ⟪w ζ, f (m + k * ζ)⟫ = (k ^ 2)⁻¹ * ‖w ζ‖ ^ 2 := by
    simp [f, real_inner_smul_right, real_smul, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hk0)]
  simp only [h2] at h1
  rw [← real_inner_self_eq_norm_sq, h1, integral_const_mul]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => by positivity)
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  nlinarith

/-- Products of functions depend continuously on the coordinate `m + k z`. -/
private theorem tendsto_integral_inner {w a : ℂ → EuclideanSpace ℂ (Fin g)} (hw : Continuous w)
    (hwc : HasCompactSupport w) (ha : StronglyMeasurable a)
    (haw : ∀ ζ ∈ tsupport w, ContinuousAt a ζ) {C : ℝ} (hC : ∀ ζ, ‖a ζ‖ ≤ C) :
    Tendsto (fun q : ℝ × ℝ => ∫ ζ : ℂ, ⟪w ζ, a (q.1 + q.2 * ζ)⟫) (𝓝 (0, 1))
      (𝓝 (∫ ζ : ℂ, ⟪w ζ, a ζ⟫)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ‖w ζ‖ * C)
    (.of_forall fun q => hw.aestronglyMeasurable.inner
      (ha.comp_measurable (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun q => .of_forall fun ζ => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)))
    ((hw.norm.integrable_of_hasCompactSupport hwc.norm).mul_const C) (.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ tsupport w
  · have h1 : Tendsto (fun q : ℝ × ℝ => (q.1 + q.2 * ζ : ℂ)) (𝓝 (0, 1)) (𝓝 ζ) := by
      have h2 : Continuous fun q : ℝ × ℝ => (q.1 + q.2 * ζ : ℂ) := by fun_prop
      simpa using h2.tendsto (0, 1)
    exact tendsto_const_nhds.inner ((haw ζ hζ).tendsto.comp h1)
  · simp [image_eq_zero_of_notMem_tsupport hζ]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin g → ℂ) X] {r : StripRep g X}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
  {σ : BorderFunction (SquarePaths (IntervalFunctions g 0 1))
    (SquarePaths (IntervalFunctions g 0 1))} {ε : ℤ}
  {𝒟 : Set (SquarePaths (IntervalFunctions g 0 1) →L[ℝ] SquarePaths (IntervalFunctions g 0 1))}

/-- **Clocks of either sign.** -/
private theorem exists_forall_sign [IsManifold 𝓘(ℝ, Fin g → ℂ) ∞ X]
    (h : HasClockSign r G σ ε) (hσ : Orients 𝒟 σ) :
    ∃ ξ : sectionSubmodule g, (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      r.frame p (G p ((ξ : ℝ × ℝ → Fin g → ℂ) p)) =
        fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin g → ℂ) (r.map p) (r.map q)) p (0, 1)) ∧
      ∀ (B : ℝ →ᵇ IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1)
        (ℓ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ),
        (∀ t, IsSliceTerm (fun s => gaugePotential r G (s, t)) (B t)) →
        greenOperator (timeGreen (intervalInverse 0 1)) B ∈ 𝒟 → ℓ (squareEmb g ξ) 0 ≠ 0 →
        let K := (greenOperator (timeGreen (intervalInverse 0 1)) B).prod ℓ ∘L .fst ℝ _ (Fin 0 → ℝ)
        K.IsInvertible ∧ σ K = SignType.sign (ℓ (squareEmb g ξ) 0) * ε := by
  obtain ⟨ξ, hξ, h1⟩ := h
  refine ⟨ξ, hξ, fun B ℓ hB hL hℓ => ?_⟩
  intro K
  rcases hℓ.lt_or_gt with hℓ | hℓ
  · obtain ⟨h2, h3⟩ := h1 B (-ℓ) hB (by simpa using hℓ)
    let N : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ) := .neg ℝ
    have h4 : K = (ContinuousLinearMap.id ℝ _).prodMap (N : (Fin 1 → ℝ) →L[ℝ] _) ∘L
        ((greenOperator (timeGreen (intervalInverse 0 1)) B).prod (-ℓ) ∘L
          .fst ℝ _ (Fin 0 → ℝ)) ∘L (ContinuousLinearMap.id ℝ _).prodMap (.id ℝ _) := by
      ext x <;> simp [K, N]
    generalize hK' : (greenOperator (timeGreen (intervalInverse 0 1)) B).prod (-ℓ) ∘L
      .fst ℝ _ (Fin 0 → ℝ) = K' at h2 h3 h4
    have h5 : corner K' = greenOperator (timeGreen (intervalInverse 0 1)) B := by
      rw [← hK']
      rfl
    have h6 := sign_comp_id_prodMap h2 (isInvertible_id (Fin 0 → ℝ)) ⟨N, rfl⟩
    have h7 : K.IsInvertible := by
      rw [h4]
      exact ((isInvertible_id _).prodMap ⟨N, rfl⟩).comp (h2.comp
        ((isInvertible_id _).prodMap (isInvertible_id _)))
    have h8 := hσ.eq_mul_sign (S := K') (S' := K) (h5 ▸ hL) hL h2 h7
    have h9 : LinearMap.det ((N : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ) : (Fin 1 → ℝ) →ₗ[ℝ] Fin 1 → ℝ) =
        -1 := by
      have h10 : ((N : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ) : (Fin 1 → ℝ) →ₗ[ℝ] Fin 1 → ℝ) =
          (-1 : ℝ) • LinearMap.id := by
        ext x
        simp [N]
      rw [h10, LinearMap.det_smul]
      simp
    refine ⟨h7, h8.trans ?_⟩
    rw [h3, h4, h6, h9, sign_neg hℓ]
    simp
  · rw [sign_pos hℓ]
    simpa using h1 B ℓ hB hℓ

end Products

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g n : ℕ} {a b : Fin g → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {K : Set S}

/-- **The clock of a disc in a frame.** The product of the clock with the motions of the tuples in
the frame `G` is the product with a continuous function. -/
private theorem exists_frameClock (D : RegularDisc p a b z x y u n)
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContinuousOn G strip) :
    ∃ w : ℂ → EuclideanSpace ℂ (Fin g), Continuous w ∧
      tsupport w ⊆ tsupport C.re ×ℂ tsupport C.im ∧ ∀ (ζ : ℂ) (v : EuclideanSpace ℂ (Fin g)),
        ⟪w ζ, v⟫ = ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
          pointVelocity D.chart C.chart C.center C.radius
            ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im)) (G (ζ.re, ζ.im) v.ofLp)⟫ := by
  have hC := C.isStripClock
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
  let T (ζ : ℂ) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
    (pointVelocity D.chart C.chart C.center C.radius
      ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im))).comp ((G (ζ.re, ζ.im)).comp e)
  let w (ζ : ℂ) : EuclideanSpace ℂ (Fin g) :=
    (C.re ζ.re * C.im ζ.im) • ContinuousLinearMap.adjoint (T ζ) C.direction
  have hQ : IsClosed (tsupport C.re ×ℂ tsupport C.im) :=
    (isClosed_tsupport _).reProdIm (isClosed_tsupport _)
  have hw : tsupport w ⊆ tsupport C.re ×ℂ tsupport C.im := closure_minimal (fun ζ hζ => by
    have h1 := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hζ).1
    exact ⟨subset_tsupport _ h1.1, subset_tsupport _ h1.2⟩) hQ
  have hT (ζ : ℂ) (hζ : ζ ∈ tsupport C.re ×ℂ tsupport C.im) : ContinuousAt T ζ := by
    have h1 := hC.tsupport_subset hζ.1
    have h2 : ContinuousAt (fun ζ : ℂ => G (ζ.re, ζ.im)) ζ :=
      (hG.continuousAt (prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) Filter.univ_mem)).comp
        (f := fun ζ : ℂ => (ζ.re, ζ.im)) (by fun_prop)
    exact (continuousAt_pointVelocity D.isDiscChart D.isSectionOf hC.mem_maximalAtlas
      hC.closedBall_subset h1 (hC.mem_onePoint ζ hζ.1 hζ.2)).clm_comp
        (h2.clm_comp continuousAt_const)
  refine ⟨w, continuous_iff_continuousAt.2 fun ζ => ?_, hw, fun ζ v => ?_⟩
  · by_cases hζ : ζ ∈ tsupport C.re ×ℂ tsupport C.im
    · have h1 : Continuous fun ζ : ℂ => C.re ζ.re * C.im ζ.im :=
        (hC.contDiff_re.continuous.comp continuous_re).mul
          (hC.contDiff_im.continuous.comp continuous_im)
      exact h1.continuousAt.smul ((ContinuousLinearMap.adjoint.continuous.continuousAt.comp
        (hT ζ hζ)).clm_apply continuousAt_const)
    · exact continuousAt_const.congr_of_eventuallyEq (f := fun _ => 0) (by
        filter_upwards [hQ.isOpen_compl.mem_nhds hζ] with ζ' hζ'
        exact image_eq_zero_of_notMem_tsupport fun h => hζ' (hw h))
  · rw [real_inner_smul_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    rfl

/-- The slices of a section are given by its values. -/
private theorem isPlanePath_sectionPath (ξ : sectionSubmodule g) :
    IsPlanePath (fun ζ : ℂ => hermitian g ((ξ : ℝ × ℝ → Fin g → ℂ) (ζ.re, ζ.im)))
      (sectionPath g ξ) := by
  filter_upwards [coeFn_stripPath (Submodule.inclusion sectionSubmodule_le ξ)] with t ht
  change stripPath _ t =ᵐ[_] _
  rw [ht]
  exact coeFn_stripSlice _ t

/-- The values of a section are measurable and bounded. -/
private theorem section_props (ξ : sectionSubmodule g) :
    let a (ζ : ℂ) := hermitian g ((ξ : ℝ × ℝ → Fin g → ℂ) (ζ.re, ζ.im))
    StronglyMeasurable a ∧ (∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → ContinuousAt a ζ) ∧
      ∃ C, ∀ ζ, ‖a ζ‖ ≤ C := by
  intro a
  have h1 : ContinuousOn (ξ : ℝ × ℝ → Fin g → ℂ) strip := ξ.2.1.2.1.continuousOn
  have h2 (p : ℝ × ℝ) (hp : p ∉ strip) : (ξ : ℝ × ℝ → Fin g → ℂ) p = 0 := ξ.2.1.1 p hp
  refine ⟨?_, fun ζ hζ => ?_, ?_⟩
  · classical
    have h3 : Measurable (strip.piecewise (ξ : ℝ × ℝ → Fin g → ℂ) fun _ => 0) :=
      h1.measurable_piecewise continuousOn_const (measurableSet_Icc.prod .univ)
    have h4 : strip.piecewise (ξ : ℝ × ℝ → Fin g → ℂ) (fun _ => 0) = ξ := funext fun p => by
      by_cases hp : p ∈ strip
      · exact piecewise_eq_of_mem _ _ _ hp
      · exact (piecewise_eq_of_notMem _ _ _ hp).trans (h2 p hp).symm
    rw [h4] at h3
    exact (hermitian g).continuous.comp_stronglyMeasurable
      (h3.comp (measurable_re.prodMk measurable_im)).stronglyMeasurable
  · exact (hermitian g).continuous.continuousAt.comp ((h1.continuousAt (prod_mem_nhds
      (Icc_mem_nhds hζ.1 hζ.2) univ_mem)).comp (f := fun ζ : ℂ => (ζ.re, ζ.im)) (by fun_prop))
  · obtain ⟨k, hk, K, hK, h3⟩ := exists_norm_le_exp (Submodule.inclusion sectionSubmodule_le ξ)
    refine ⟨‖(hermitian g : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g))‖ * K, fun ζ =>
      ContinuousLinearMap.le_opNorm_of_le
        (hermitian g : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g)) ?_⟩
    by_cases hζ : (ζ.re, ζ.im) ∈ strip
    · exact (h3 _ hζ).trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hk.le) (abs_nonneg _))))
    · rwa [h2 _ hζ, norm_zero]

variable [CompactSpace S] {c : OpenPartialHomeomorph S ℂ}

/-- **The sign of a disc with the clock of one of its points.** The clock is a bounded linear form
on the functions on the strip `[0, 1] × ℝ`, also for functions in another coordinate `m + k ζ`, if
this is near `ζ`. The operator with this clock has the sign `ε` of the disc, up to the sign of the
clock on the velocity of the disc. The means along the disc give the latter. -/
theorem exists_clockForm (D : RegularDisc p a b z x y u n)
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContinuousOn G strip)
    {J : EndomorphismPath 𝓘(ℝ, Fin g → ℂ) (SymmetricProductSpace S g)}
    {σ : BorderFunction (SquarePaths (IntervalFunctions g 0 1))
      (SquarePaths (IntervalFunctions g 0 1))} {ε : ℤ}
    (h : HasClockSign (Transverse.chartRep D.chart J (CR.rep D.curve)) G σ ε)
    {𝒟 : Set (SquarePaths (IntervalFunctions g 0 1) →L[ℝ] SquarePaths (IntervalFunctions g 0 1))}
    (hσ : Orients 𝒟 σ) {B : ℝ →ᵇ IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1}
    (hB : ∀ t, IsSliceTerm (fun s => gaugePotential
      (Transverse.chartRep D.chart J (CR.rep D.curve)) G (s, t)) (B t))
    (hB' : greenOperator (timeGreen (intervalInverse 0 1)) B ∈ 𝒟)
    {k : Weight × PageFunction c} (hk : ∀ t, k.1.1 t = C.im (-t))
    (hk' : ∀ q, k.2.1 q = -(C.re (2 - q.2) * C.weight q.1)) {B₀ : PageFunction c → ℝ}
    (h0 : discMeans B₀ u 0 (Prod.map Weight.velocity id k) ≠ 0) :
    ∃ A : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1),
      ∃ θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ, ‖θ‖ ≤ A ∧
        (∀ {α β : ℝ} {f : ℂ → EuclideanSpace ℂ (Fin g)}
          {x : SquarePaths (IntervalFunctions g α β)}, α ≤ 0 → 1 ≤ β → AEStronglyMeasurable f →
          IsPlanePath f x → θ ((changeInterval α β 0 1).compLpL 2 volume x) 0 =
            ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
              pointVelocity D.chart C.chart C.center C.radius
                ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im))
                (G (ζ.re, ζ.im) (f (q.1 + q.2 * ζ)).ofLp)⟫) ∧
        (∀ x, ‖x‖ ≤ A * ‖clockOperator (timeGreen (intervalInverse 0 1)) B θ x‖) ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) B θ ∘L .fst ℝ _ (Fin 0 → ℝ)
        T.IsInvertible ∧ σ T =
          (if 0 < discMeans B₀ u 0 (Prod.map Weight.velocity id k) then -1 else 1) * ε := by
  have hC := C.isStripClock
  obtain ⟨w, hw, hws, hw'⟩ := exists_frameClock D C hG
  obtain ⟨ξ, hξ, hs⟩ := exists_forall_sign h hσ
  obtain ⟨ha, hac, C₁, hC₁⟩ := section_props ξ
  set a : ℂ → EuclideanSpace ℂ (Fin g) :=
    fun ζ => hermitian g ((ξ : ℝ × ℝ → Fin g → ℂ) (ζ.re, ζ.im)) with ha_def
  have hQ : IsCompact (tsupport C.re ×ℂ tsupport C.im) := (isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (hC.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm
      hC.hasCompactSupport
  have hwc : HasCompactSupport w := hQ.of_isClosed_subset (isClosed_tsupport _) hws
  have hwr (ζ : ℂ) (hζ : ζ ∈ tsupport w) : ζ.re ∈ Ioo (0 : ℝ) 1 := hC.tsupport_subset (hws hζ).1
  -- the velocity of the disc
  have hv : EqOn (fun p => G p ((ξ : ℝ × ℝ → Fin g → ℂ) p))
      (GLUB.chartVelocity D.inverse (stripForm u)) (Ioo 0 1 ×ˢ univ) := fun p hp => by
    obtain ⟨e, he⟩ := D.isDiscChart.isInvertible _ (Transverse.mk_mem_source D.isDiscChart
      (prod_mono_left Ioo_subset_Icc_self hp) (mem_ball_zero_iff.1 (D.isSectionOf.mem_ball p)))
    have h1 := (hξ p hp).trans (FarFloer.Signs.frame_chartVelocity (K := fun _ => J) D.isDiscChart
      D.isSectionOf.2 (fun _ hq => D.isSectionOf.eq_inverse D.isDiscChart hq)
      (contMDiffOn_stripForm_of_smooth D.isSmoothUpToBoundary) hp).symm
    rw [Transverse.frame_chartRep, Continuation.frame_memberRep, ← he] at h1
    exact e.injective h1
  have h1 := discMeans_velocity D C hk hk' B₀ hv
  have h2 : ∫ ζ : ℂ, ⟪w ζ, a ζ⟫ = ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
      pointVelocity D.chart C.chart C.center C.radius ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im))
        (G (ζ.re, ζ.im) ((ξ : ℝ × ℝ → Fin g → ℂ) (ζ.re, ζ.im)))⟫ :=
    integral_congr_ae (.of_forall fun ζ => hw' ζ (a ζ))
  rw [← h2] at h1
  have h3 := tendsto_integral_inner hw hwc ha (fun ζ hζ => hac ζ (hwr ζ hζ)) hC₁
  have h4 : ∫ ζ : ℂ, ⟪w ζ, a ζ⟫ ≠ 0 := fun h => h0 (by rw [h1, h, mul_zero, neg_zero])
  have h5 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1), SignType.sign (∫ ζ : ℂ, ⟪w ζ, a (q.1 + q.2 * ζ)⟫) =
      SignType.sign (∫ ζ : ℂ, ⟪w ζ, a ζ⟫) := by
    rcases h4.lt_or_gt with h | h
    · filter_upwards [h3.eventually_lt_const h] with q hq
      rw [sign_neg hq, sign_neg h]
    · filter_upwards [h3.eventually_const_lt h] with q hq
      rw [sign_pos hq, sign_pos h]
  have h6 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1), ∀ ζ ∈ tsupport w, q.1 + q.2 * ζ.re ∈ Icc (0 : ℝ) 1 := by
    refine hwc.isCompact.eventually_forall_of_forall_eventually fun ζ hζ => ?_
    have h6 : Continuous fun x : (ℝ × ℝ) × ℂ => x.1.1 + x.1.2 * x.2.re := by fun_prop
    refine h6.continuousAt.eventually_mem (Icc_mem_nhds ?_ ?_)
    · simpa using (hwr ζ hζ).1
    · simpa using (hwr ζ hζ).2
  have h7 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1), 1 / 2 ≤ q.2 :=
    continuousAt_snd.eventually_const_le (by norm_num)
  obtain ⟨A, hA⟩ := exists_forall_norm_le (v := squareEmb g ξ) (fun ℓ hℓ => (hs B ℓ hB hB' hℓ).1)
    (M := √(4 * ∫ ζ, ‖w ζ‖ ^ 2) *
      ‖timeGreen (intervalInverse 0 1 : IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1)‖)
    (by positivity) (half_pos (abs_pos.2 h4))
  refine ⟨max √(4 * ∫ ζ, ‖w ζ‖ ^ 2) A, ?_⟩
  filter_upwards [h5, h6, h7, h3.abs.eventually_const_le (half_lt_self (abs_pos.2 h4))]
    with q h5 h6 h7 h14
  obtain ⟨e, h8, h9⟩ := exists_inner_eq hw hwc h7 h6
  have h10 : innerSL ℝ e (timeGreen (intervalInverse 0 1) (squareEmb g ξ)) =
      ∫ ζ : ℂ, ⟪w ζ, a (q.1 + q.2 * ζ)⟫ := by
    rw [timeGreen_squareEmb]
    exact h9 _ _ ha.aestronglyMeasurable (isPlanePath_sectionPath ξ)
  have h15 : ‖(ContinuousLinearMap.pi fun _ => innerSL ℝ e :
      SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ)‖ ≤ √(4 * ∫ ζ, ‖w ζ‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => ?_
    exact (norm_inner_le_norm e x).trans (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le h8)
      (norm_nonneg _))
  refine ⟨.pi fun _ => innerSL ℝ e, h15.trans (le_max_left _ _), fun hα hβ hf hx => ?_,
    fun x => ?_, ?_⟩
  · exact (h9 _ _ hf (isPlanePath_changeInterval hα hβ hx)).trans
      (integral_congr_ae (.of_forall fun ζ => hw' ζ _))
  · refine (hA ((ContinuousLinearMap.pi fun _ => innerSL ℝ e) ∘L timeGreen (intervalInverse 0 1))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)) (h14.trans_eq
        (congrArg abs h10.symm)) x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (norm_nonneg _))
  · have h11 : SignType.sign (innerSL ℝ e (timeGreen (intervalInverse 0 1) (squareEmb g ξ))) =
        SignType.sign (∫ ζ : ℂ, ⟪w ζ, a ζ⟫) := by rw [h10, h5]
    obtain ⟨h12, h13⟩ := hs B ((ContinuousLinearMap.pi fun _ => innerSL ℝ e) ∘L
      timeGreen (intervalInverse 0 1)) hB hB' (sign_ne_zero.1 (h11.trans_ne (sign_ne_zero.2 h4)))
    refine ⟨h12, h13.trans (congrArg (· * ε) ((congrArg _ h11).trans ?_))⟩
    rw [h1]
    rcases h4.lt_or_gt with h | h
    · rw [if_pos (neg_pos.2 (mul_neg_of_pos_of_neg (by positivity) h)), sign_neg h]
      rfl
    · rw [if_neg (neg_nonpos.2 (by positivity)).not_gt, sign_pos h]
      rfl

end SeibergWitten.HeegaardPlug
