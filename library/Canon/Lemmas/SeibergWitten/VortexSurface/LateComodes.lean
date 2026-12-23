/-
Late fields and the modes of the second type along a curve and along its limit.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallAdjoints
import Canon.Lemmas.SeibergWitten.VortexSurface.LateModes

/-!
# Late fields and the modes of the second type

The modes of the second type of functions on a wide strip are a bounded operator.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsEnd.exists_norm_adjoint_sub_le`: **late modes of the
  second type.**
-/

open Complex ContinuousLinearMap Filter FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot FurtherProofs.PropertyP
open SeibergWitten.VortexLine Set Topology
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {X X' : WideCurve Y g} {Z : StripSize g}
  {ς κ ε ρ : ℝ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {N N₁ : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}

/-- The operator `N` has the products of the modes of the second type with fields. -/
private def IsComodeMap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (ρ : ℝ) (η : Fin g → ℝ → ℝ) (τ : ℂ → ℝ)
    (ι : (ℝ → Y → SpinorPair) → SquarePaths H)
    (N : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H) (X : WideCurve Y g) :
    Prop :=
  ∀ c x V, IsPlanePath c x → Continuous (cutStrip η τ c) → HasCompactSupport (cutStrip η τ c) →
    IsTestField univ V → ⟪ι V, N x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
      X.comode he u κ f ρ (cutStrip η τ c) p.1 p.2⟫ ∂(volume.prod (frameVolume e))

/-- The modes of the second type at a time see functions on the strip only near this time. -/
private theorem IsEnd.exists_comode_congr (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    ∃ M, ∀ X₁ ∈ ({X, X'} : Set (WideCurve Y g)), ∀ {κ : ℝ} {f : ℂ → ℝ} {ρ t : ℝ} {y : Y}
      {τ : ℂ → ℝ} {a a' : ℂ → EuclideanSpace ℂ (Fin g)},
      (∀ z : ℂ, |Z.c * z.im - t| ≤ M → a z = a' z) →
        X₁.comode he u κ f ρ (cutStrip η τ a) t y = X₁.comode he u κ f ρ (cutStrip η τ a') t y := by
  obtain ⟨Q, -, -, hQ⟩ := h.exists_liftEnd
  obtain ⟨M, hM⟩ := hX.exists_mode_congr (hQ X (by simp)).exists_abs_sub_le
  obtain ⟨M', hM'⟩ := h.isWide.exists_mode_congr (hQ X' (by simp)).exists_abs_sub_le
  have h0 (τ : ℂ → ℝ) (a a' : ℂ → EuclideanSpace ℂ (Fin g)) (z : ℂ) (j : Fin g)
      (hz : z.re ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) :
      cutStrip η τ a z j = 0 ∧ cutStrip η τ a' z j = 0 := by
    have h1 : η j z.re = 0 := hη.eq_zero fun h1 => hz
      ⟨by linarith [h1.1, (hX.hasBarriers.left j).2.1, Z.r_pos],
        by linarith [h1.2, (hX.hasBarriers.right j).2.2.1, Z.r_pos]⟩
    simp [cutStrip, h1]
  refine ⟨max M M', ?_⟩
  rintro X₁ (rfl | rfl) κ f ρ t y τ a a' h1
  · refine (hM (h0 τ a a') fun z hz => ?_).2
    rw [cutStrip, cutStrip, h1 z (hz.trans (le_max_left _ _))]
  · refine (hM' (h0 τ a a') fun z hz => ?_).2
    rw [cutStrip, cutStrip, h1 z (hz.trans (le_max_right _ _))]

/-- Functions on the strip that are cut off. -/
private theorem continuous_cutStrip {c : ℂ → EuclideanSpace ℂ (Fin g)} (hη : ∀ j, Continuous (η j))
    (hτ : Continuous τ) (hc : Continuous c) (hcc : HasCompactSupport c) :
    Continuous (cutStrip η τ c) ∧ HasCompactSupport (cutStrip η τ c) := by
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_), hcc.mono fun z hz h => hz ?_⟩
  · have := hη j
    fun_prop
  · exact PiLp.ext fun j => by simp [cutStrip, h]

omit [T2Space Y] [CompactSpace Y] in
/-- The products with fields at some times see functions on the strip only near these times. -/
private theorem IsComodeMap.inner_eq (hN : X.IsComodeMap he u κ f ρ η τ ι N) {M : ℝ}
    (hM : ∀ {t : ℝ} {y : Y} {a a' : ℂ → EuclideanSpace ℂ (Fin g)},
      (∀ z : ℂ, |Z.c * z.im - t| ≤ M → a z = a' z) →
        X.comode he u κ f ρ (cutStrip η τ a) t y = X.comode he u κ f ρ (cutStrip η τ a') t y)
    (hη : ∀ j, Continuous (η j)) (hτ : Continuous τ) {c c' : ℂ → EuclideanSpace ℂ (Fin g)}
    {x x' : SquarePaths (IntervalFunctions g Z.α Z.β)} (hx : IsPlanePath c x)
    (hx' : IsPlanePath c' x') (hc : Continuous c) (hcc : HasCompactSupport c) (hc' : Continuous c')
    (hcc' : HasCompactSupport c') {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V)
    (h : ∀ t y, V t y ≠ 0 → ∀ z : ℂ, |Z.c * z.im - t| ≤ M → c z = c' z) :
    ⟪ι V, N x⟫ = ⟪ι V, N x'⟫ := by
  obtain ⟨h1, h2⟩ := continuous_cutStrip hη hτ hc hcc
  obtain ⟨h3, h4⟩ := continuous_cutStrip hη hτ hc' hcc'
  rw [hN c x V hx h1 h2 hV, hN c' x' V hx' h3 h4 hV]
  refine integral_congr_ae (.of_forall fun p => ?_)
  by_cases hp : V p.1 p.2 = 0
  · simp [hp]
  · dsimp only
    rw [hM (h _ _ hp)]

/-- Late functions on the strip. -/
private theorem neckPath_eq_one {c M s t : ℝ} {z : ℂ} (hc : 0 < c) (hς : |ς| = 1)
    (ht : neckPath (-ς) s t ≠ 0) (hz : |c * z.im - t| ≤ M) :
    neckPath (-ς) ((s - 1 / 2 - M) / c - 1 / 2) z.im = 1 := by
  have h1 : s - 1 / 2 < ς * t := by
    by_contra! h1
    exact ht (neckLeft_eq_zero (by linarith))
  have h2 : |ς * (c * z.im - t)| ≤ M := by rwa [abs_mul, hς, one_mul]
  have h3 := (abs_le.1 h2).1
  refine neckLeft_eq_one ?_
  have h4 : (s - 1 / 2 - M) / c ≤ ς * z.im := by
    rw [div_le_iff₀ hc]
    linarith
  linarith

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- Functions of late times are smooth. -/
private theorem contMDiff_neckPath (s b : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => neckPath s b p.1 :=
  (contDiff_neckLeft.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).contMDiff.comp
    contMDiff_fst

/-- The slope of functions of late times. -/
private theorem deriv_neckPath (s b t : ℝ) :
    deriv (neckPath s b) t = deriv neckLeft (s * t + b) * s := by
  have h : HasDerivAt (neckPath s b) (deriv neckLeft (s * t + b) * (s * 1)) t :=
    (contDiff_neckLeft.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul s).add_const b)
  rw [h.deriv, mul_one]

omit [T2Space Y] in
/-- Late fields. -/
private theorem norm_neckPath_smul_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (s b : ℝ) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ (fun t y => neckPath s b t • V t y) ∧
      ‖ι fun t y => neckPath s b t • V t y‖ ≤ ‖ι V‖ := by
  have h1 : IsTestField univ fun t y => neckPath s b t • V t y :=
    hV.of_eq_zero ((contMDiff_neckPath s b).smul hV.1) fun t y h => by rw [h, smul_zero]
  refine ⟨h1, ?_⟩
  rw [norm_eq_pathMean_of_inner hι hV, norm_eq_pathMean_of_inner hι h1, ← one_mul (pathMean e V)]
  refine pathMean_le_mul he zero_le_one hV fun t y => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (abs_neckPath_le _ _ _) (norm_nonneg _)

/-- The coefficients of the derivative in the time are near each other at late times. -/
private theorem IsEnd.eventually_abs_inner_layer_le (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hαβ : Z.α < Z.β)
    (hς : |ς| = 1) (hη : IsEdgeCutoff Z.p₁ Z.q η)
    {b b' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hb : ∀ z a, b (z.re, z.im) a = X.A z a - a) (hb' : ∀ z a, b' (z.re, z.im) a = X'.A z a - a)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hN : X'.IsComodeMap he u κ f ρ η (fun _ => 1) ι N) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ {V : ℝ → Y → SpinorPair}, IsTestField univ V → ∀ x,
      |⟪ι fun t y => neckPath (-ς) s t • V t y,
        N (layerOperator Z.α Z.β b' x - layerOperator Z.α Z.β b x)⟫| ≤ ε * ‖ι V‖ * ‖x‖ := by
  obtain ⟨M, hM⟩ := h.exists_comode_congr hX hη
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε / (‖N‖ + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := hε' ▸ by positivity
  obtain ⟨T, hT⟩ := h.exists_norm_coefficient_le hε0
  filter_upwards [eventually_ge_atTop (Z.c * (T + 1) + 1 / 2 + M)] with s hs V hV x
  obtain ⟨B, hB⟩ : ∃ B, B = (s - 1 / 2 - M) / Z.c - 1 / 2 := ⟨_, rfl⟩
  have hTB : T ≤ B - 1 / 2 := by
    have h1 : T + 1 ≤ (s - 1 / 2 - M) / Z.c := by
      rw [le_div_iff₀' Z.c_pos]
      linarith
    linarith
  let b₂ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    (neckPath (-ς) B).compContinuous (⟨Prod.snd, continuous_snd⟩ : C(ℝ × ℝ, ℝ)) • (b' - b)
  have hb₂ (p : ℝ × ℝ) (a : EuclideanSpace ℂ (Fin g)) :
      b₂ p a = neckPath (-ς) B p.2 • (b' p a - b p a) := rfl
  have h1 (p : ℝ × ℝ) : ‖b₂ p‖ ≤ ε' := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε0.le fun a => ?_
    rw [hb₂]
    by_cases h1 : neckPath (-ς) B p.2 = 0
    · rw [h1, zero_smul, norm_zero]
      positivity
    have h2 : T ≤ ς * p.2 := by
      by_contra! h2
      exact h1 (neckLeft_eq_zero (by linarith))
    let z : ℂ := ⟨p.1, p.2⟩
    have h3 (j : Fin g) : ‖(b' p a - b p a) j‖ ≤ ε' * ‖a j‖ := by
      have h4 : b' p a - b p a = X'.A z a - X.A z a := by
        rw [← sub_sub_sub_cancel_right (X'.A z a) (X.A z a) a, ← hb z a, ← hb' z a]
      rw [h4]
      by_cases h5 : z.re ∈ Icc 0 1
      · rw [(hX.isWideLift.eq_page h5 a).1, (h.isWide.isWideLift.eq_page h5 a).1, sub_self,
          PiLp.zero_apply, norm_zero]
        positivity
      by_cases h6 : z.re ∈ Icc (Z.p j false) (Z.p j true)
      · rw [← neg_sub, PiLp.neg_apply, norm_neg]
        exact ((hT z h2).2 j).2 ⟨h6, h5⟩ a
      · have h7 := ((hX.isWideLift.norm_layer_le h5 j a).2.2 h6).1
        have h8 := ((h.isWide.isWideLift.norm_layer_le h5 j a).2.2 h6).1
        rw [← sub_sub_sub_cancel_right (X'.A z a) (X.A z a) a, PiLp.sub_apply, h7, h8, sub_self,
          norm_zero]
        positivity
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_neckPath_le _ _ _)).trans ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (h3 j) 2).trans_eq
      (mul_pow _ _ _)
  obtain ⟨h2, h3⟩ := norm_neckPath_smul_le he hι (-ς) s hV
  refine (dense_layerOperator hαβ).induction (P := fun x =>
    |⟪ι fun t y => neckPath (-ς) s t • V t y,
      N (layerOperator Z.α Z.β b' x - layerOperator Z.α Z.β b x)⟫| ≤ ε * ‖ι V‖ * ‖x‖) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro x ⟨a, ha, -, -, hbx⟩
  have h4 : ⟪ι fun t y => neckPath (-ς) s t • V t y,
      N (layerOperator Z.α Z.β b' x - layerOperator Z.α Z.β b x)⟫ =
        ⟪ι fun t y => neckPath (-ς) s t • V t y, N (layerOperator Z.α Z.β b₂ x)⟫ := by
    have h5 : Continuous fun z => fderiv ℝ a z I :=
      (ha.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have h6 (b : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) :
        Continuous fun z : ℂ => b (z.re, z.im) (fderiv ℝ a z I) :=
      (b.continuous.comp (by fun_prop)).clm_apply h5
    have h7 {z : ℂ} (hz : z ∉ tsupport (fderiv ℝ a)) : fderiv ℝ a z I = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hz]
      rfl
    have h8 := (hbx b').add ((hbx b).smul (-1))
    rw [neg_one_smul ℝ (layerOperator Z.α Z.β b x), ← sub_eq_add_neg] at h8
    refine hN.inner_eq (hM X' (by simp)) (fun j => (hη.contDiff j).continuous) continuous_const h8
      (hbx b₂) ((h6 b').add ((h6 b).const_smul (-1))) (.intro (ha.hasCompactSupport.fderiv ℝ)
      fun z hz => by simp [h7 hz]) (h6 b₂) (.intro (ha.hasCompactSupport.fderiv ℝ)
      fun z hz => by simp [h7 hz]) h2 fun t y h9 z hz => ?_
    rw [hb₂, hB, neckPath_eq_one Z.c_pos hς (left_ne_zero_of_smul h9) hz, one_smul, Pi.smul_apply,
      neg_smul, one_smul, sub_eq_add_neg]
  rw [h4]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖ι V‖ * (‖N‖ * (ε' * ‖x‖)) := by
        refine mul_le_mul h3 ((N.le_opNorm _).trans ?_) (norm_nonneg _) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (norm_layerOperator_le hαβ hε0.le h1 x) (norm_nonneg _)
    _ = ε' * ‖N‖ * ‖ι V‖ * ‖x‖ := by ring
    _ ≤ _ := by
        gcongr
        rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg N]

omit [T2Space Y] [CompactSpace Y] in
/-- Functions on the strip after the cut. -/
private theorem IsWide.isPlaneTest_cutStrip
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ) (hτZ : Disjoint (tsupport τ) X.Z)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (j : Fin g) : DiscSurface.IsPlaneTest (stripPart Z.r X.Z Z.q' j) fun z => cutStrip η τ a z j :=
  VortexSurface.isPlaneTest_cutStrip Z.r_pos hη.contDiff (fun j s hs => hη.eq_zero fun h1 => hs
    ⟨by linarith [h1.1, (hX.hasBarriers.left j).2.1, Z.r_pos],
      by linarith [h1.2, (hX.hasBarriers.right j).2.2.1, Z.r_pos]⟩) hτ hτZ ha hac j

omit [T2Space Y] in
/-- The products with late modes of the second type along a curve and along its limit. -/
private theorem IsComodeMap.inner_sub_le (hN : X.IsComodeMap he u κ f ρ η τ ι N)
    (hN₁ : X'.IsComodeMap he u κ f ρ η (fun _ => 1) ι N₁) {M : ℝ}
    (hM : ∀ X₁ ∈ ({X, X'} : Set (WideCurve Y g)), ∀ {κ : ℝ} {f : ℂ → ℝ} {ρ t : ℝ} {y : Y}
      {τ : ℂ → ℝ} {a a' : ℂ → EuclideanSpace ℂ (Fin g)},
      (∀ z : ℂ, |Z.c * z.im - t| ≤ M → a z = a' z) →
        X₁.comode he u κ f ρ (cutStrip η τ a) t y = X₁.comode he u κ f ρ (cutStrip η τ a') t y)
    (hη : ∀ j, Continuous (η j)) (hτ : Continuous τ)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : Continuous a) (hac : HasCompactSupport a) (ha' : Continuous a')
    (hac' : HasCompactSupport a')
    (h0 : ∀ t y, V t y ≠ 0 → ∀ z : ℂ, |Z.c * z.im - t| ≤ M → a z = a' z)
    (h1 : IsTestField univ (X.comode he u κ f ρ (cutStrip η τ a')))
    (h2 : IsTestField univ (X'.comode he u κ f ρ (cutStrip η (fun _ => 1) a')))
    {x : SquarePaths (IntervalFunctions g Z.α Z.β)} (hx : IsPlanePath a x) :
    ⟪ι V, (N - N₁) x⟫ ≤ ‖ι V‖ * pathMean e fun t y => X.comode he u κ f ρ (cutStrip η τ a') t y -
      X'.comode he u κ f ρ (cutStrip η (fun _ => 1) a') t y := by
  obtain ⟨x', hx'⟩ := exists_isPlanePath (α := Z.α) (β := Z.β) ha' hac'
  have e1 := hN.inner_eq (hM X (by simp)) hη hτ hx hx' ha hac ha' hac' hV h0
  have e2 := hN₁.inner_eq (hM X' (by simp)) hη continuous_const hx hx' ha hac ha' hac' hV h0
  obtain ⟨c1, c2⟩ := continuous_cutStrip hη hτ ha' hac'
  obtain ⟨c3, c4⟩ := continuous_cutStrip (τ := fun _ => 1) hη continuous_const ha' hac'
  rw [hN a' x' V hx' c1 c2 hV] at e1
  rw [hN₁ a' x' V hx' c3 c4 hV] at e2
  have h3 : IsTestField univ fun t y => X.comode he u κ f ρ (cutStrip η τ a') t y -
      X'.comode he u κ f ρ (cutStrip η (fun _ => 1) a') t y := h1.sub h2
  rw [sub_apply, inner_sub_right, e1, e2, ← integral_sub
    (IsCompactPath.integrable_inner he ⟨hV.1.continuous, hV.2.1⟩ ⟨h1.1.continuous, h1.2.1⟩)
    (IsCompactPath.integrable_inner he ⟨hV.1.continuous, hV.2.1⟩ ⟨h2.1.continuous, h2.2.1⟩),
    ← norm_eq_pathMean_of_inner hι h3]
  simp only [← inner_sub_right]
  rw [← hι _ _ hV h3]
  exact real_inner_le_norm _ _

/-- Functions on the strip at late times. -/
private theorem contDiff_neckPath_smul {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (ς B : ℝ) :
    ContDiff ℝ ∞ (fun z => neckPath (-ς) B z.im • a z) ∧
      HasCompactSupport (fun z => neckPath (-ς) B z.im • a z) ∧
        ∀ z ∈ tsupport (fun z => neckPath (-ς) B z.im • a z), B - 1 / 2 ≤ ς * z.im := by
  refine ⟨(contDiff_neckLeft.comp ((contDiff_const.mul imCLM.contDiff).add contDiff_const)).smul ha,
    hac.mono fun z hz h => hz ?_, closure_minimal (fun z hz => ?_)
      (isClosed_le continuous_const (continuous_const.mul continuous_im))⟩
  · simp [h]
  · by_contra h
    have h1 : ς * z.im < B - 1 / 2 := lt_of_not_ge h
    exact hz (by
      dsimp only
      rw [neckPath_apply, neckLeft_eq_zero (by linarith), zero_smul])

/-- The Green operator at the products with late modes of the second type. -/
private theorem IsEnd.exists_norm_timeGreen_le (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hαβ : Z.α < Z.β)
    (hς : |ς| = 1) {T : ℝ} (hT : ∀ z ∈ X.Z, ς * z.im ≤ T) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ) (hτZ : Disjoint (tsupport τ) X.Z)
    (hτT : ∀ z, T ≤ ς * z.im → τ z = 1) (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ {ρ : ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N N₁ : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}, ρ₀ ≤ ρ →
      X.IsNear he u κ f δ ρ A φ → X'.IsNear he u κ f δ ρ A' φ' →
      (∀ᶠ t in atTop, φ (ς * t) = φ' (ς * t)) →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsComodeMap he u κ f ρ η τ ι N → X'.IsComodeMap he u κ f ρ η (fun _ => 1) ι N₁ →
      ∀ᶠ s in atTop, ∀ {V : ℝ → Y → SpinorPair}, IsTestField univ V →
        ‖timeGreen (intervalInverse Z.α Z.β)
          (adjoint (N - N₁) (ι fun t y => neckPath (-ς) s t • V t y))‖ ≤ ε * ‖ι V‖ := by
  obtain ⟨D, -, hD⟩ := exists_abs_deriv_neck_le
  obtain ⟨C, hC, h1⟩ := FloerAnalysis.exists_norm_timeGreen_le g hαβ D
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε / (C + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := hε' ▸ by positivity
  obtain ⟨ρ₀, δ, hδ, h2⟩ := h.exists_pathMean_sub_le hX hς hT hf hκ hη hτT hε0
  obtain ⟨ρ₁, h3⟩ := hX.exists_pathMean_comode_le hf hκ
  obtain ⟨ρ₂, h4⟩ := h.isWide.exists_pathMean_comode_le hf hκ
  obtain ⟨M, hM⟩ := h.exists_comode_congr hX hη
  refine ⟨max ρ₀ (max ρ₁ ρ₂), δ, hδ, fun {ρ A φ A' φ' H _ _ _ ι N N₁} hρ hA hA' hφ hι hN hN₁ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨T', h2⟩ := h2 hρ.1 hA hA' hφ
  filter_upwards [eventually_ge_atTop (Z.c * (T' + 1) + 1 / 2 + M)] with s hs V hV
  obtain ⟨B, hB⟩ : ∃ B, B = (s - 1 / 2 - M) / Z.c - 1 / 2 := ⟨_, rfl⟩
  have hTB : T' ≤ B - 1 / 2 := by
    have h1 : T' + 1 ≤ (s - 1 / 2 - M) / Z.c := by
      rw [le_div_iff₀' Z.c_pos]
      linarith
    linarith
  obtain ⟨h5, h6⟩ := norm_neckPath_smul_le he hι (-ς) s hV
  refine (h1 (θ := neckPath (-ς) B) (ε := ε' * ‖ι V‖) (by positivity) ?_ (abs_neckPath_le _ _)
    (fun t => ?_) fun a x ha hx => ?_).trans ?_
  · exact contDiff_neckLeft.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  · rw [deriv_neckPath, abs_mul, abs_neg, hς, mul_one]
    exact (hD _).1
  · obtain ⟨c1, c2, c3⟩ := contDiff_neckPath_smul ha.contDiff ha.hasCompactSupport ς B
    rw [adjoint_inner_left]
    refine (hN.inner_sub_le hN₁ hM (fun j => (hη.contDiff j).continuous) hτ.continuous hι h5
      ha.contDiff.continuous ha.hasCompactSupport c1.continuous c2 (fun t y h7 z hz => ?_)
      (h3 ρ _ hρ.2.1 (hX.isPlaneTest_cutStrip hη hτ hτZ c1 c2)).1
      (h4 ρ _ hρ.2.2 (h.isWide.isPlaneTest_cutStrip hη contDiff_const
        (by rw [h.eq_empty]; exact disjoint_bot_right) c1 c2)).1 hx).trans ?_
    · rw [hB, neckPath_eq_one Z.c_pos hς (left_ne_zero_of_smul h7) hz, one_smul]
    · have h8 := (h2 _ c1 c2 fun z hz => hTB.trans (c3 z hz)).2
      calc _ ≤ ‖ι V‖ * _ := mul_le_mul h6 h8 (pathMean_nonneg _) (norm_nonneg _)
        _ = _ := by ring
  · rw [← mul_assoc]
    gcongr
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- The sum of three products. -/
private theorem abs_sub_sub_le {a b c v L L' C C' R x : ℝ} (hv : 0 ≤ v) (hL0 : 0 ≤ L)
    (hL : L ≤ L') (hR : 0 ≤ (C + C') * R) (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (ha : |a| ≤ (v + L) * (C * R + ε / 18 * x)) (hb : |b| ≤ (v + L) * (C' * R + ε / 18 * x))
    (hc : |c| ≤ ε / 18 * v * x) :
    |a - (b - c)| ≤ (v + L') * ((C + C') * R + ε / 6 * x) := by
  have h1 : |a - (b - c)| ≤ |a| + (|b| + |c|) := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  have h2 := mul_le_mul_of_nonneg_right hL hR
  have h3 := mul_le_mul_of_nonneg_right hL (mul_nonneg hε hx)
  have h4 := mul_nonneg hL0 (mul_nonneg hε hx)
  have h5 := mul_nonneg hv (mul_nonneg hε hx)
  linarith

/-- The size of a vector, from its products and its image under a weaker operator. -/
private theorem norm_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {R B : E →L[ℝ] E} {v : E} {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (hε : 0 < ε)
    (hB : ∀ f, ‖B f‖ ≤ ‖f‖ / 2) (h : ∀ f, |⟪v, f + B f⟫| ≤ S * (C * ‖R f‖ + ε / 6 * ‖f‖))
    (hR : ‖R v‖ ≤ ε ^ 2 / (36 * (C + 1)) * S) : ‖v‖ ≤ ε * S := by
  have h1 := norm_le_of_abs_inner_le (K := S * C) (η := S * (ε / 6)) (by positivity) (by positivity)
    hB (fun f => (h f).trans_eq (by ring)) hR
  have h2 : √(S * C * (ε ^ 2 / (36 * (C + 1)) * S)) ≤ S * (ε / 6) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc _ = (S * (ε / 6)) ^ 2 * (C / (C + 1)) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) h3
  linarith

/-- Cut-off functions near finitely many points are constant at late times. -/
theorem _root_.FloerAnalysis.IsPointCutoff.exists_late {δ : ℝ} {Z₁ : Set ℂ}
    (hτ : IsPointCutoff δ Z₁ τ) (hZ₁ : Z₁.Finite) (hς : |ς| = 1) : ∃ T D : ℝ,
      (∀ z, T ≤ ς * z.im → τ z = 1) ∧ (∀ z, τ z = 0 → ς * z.im ≤ T) ∧
        ∀ z, |τ z| ≤ 1 ∧ ‖fderiv ℝ τ z‖ ≤ D := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hZ₁.isBounded.thickening (δ := δ))
  have h1 {z : ℂ} (hz : R < ‖z‖) : τ z = 1 := hτ.eq_one fun h => (hR z h).not_gt hz
  have h2 (z : ℂ) : ς * z.im ≤ ‖z‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hς, one_mul]
    exact abs_im_le_norm z
  have h3 : HasCompactSupport (fderiv ℝ τ) := .intro (isCompact_closedBall (0 : ℂ) R) fun z hz => by
    have h4 : τ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with x hx
      exact h1 (by simpa using hx)
    rw [h4.fderiv_eq, fderiv_const_apply]
  obtain ⟨D, hD⟩ := (hτ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support h3
  refine ⟨R + 1, D, fun z hz => h1 (by linarith [h2 z]), fun z hz => ?_, fun z => ⟨?_, hD z⟩⟩
  · by_contra! h4
    rw [h1 (by linarith [h2 z])] at hz
    exact one_ne_zero hz
  · rw [abs_of_nonneg (hτ.mem_Icc z).1]
    exact (hτ.mem_Icc z).2

/-- **Late modes of the second type.** The operators `N` and `N₁` have the products of the modes
along a curve and along its limit. Their adjoints are near each other at late fields, if the
linearised equations at these are bounded near the curve. -/
theorem IsEnd.exists_norm_adjoint_sub_le (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hαβ : Z.α < Z.β)
    (hς : |ς| = 1) (hf : IsProfile κ f) (hκ : 0 < κ) (hη : IsEdgeCutoff Z.p₁ Z.q η) {δ₁ : ℝ}
    {Z₁ : Set ℂ} (hZ₁ : Z₁.Finite) (hτ : IsPointCutoff δ₁ Z₁ τ) (hτZ : Disjoint (tsupport τ) X.Z)
    (hXZ : X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ {ρ : ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N N₁ : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}, ρ₀ ≤ ρ →
      X.IsNear he u κ f δ ρ A φ → X'.IsNear he u κ f δ ρ A' φ' →
      (∀ᶠ t in atTop, A (ς * t) = A' (ς * t) ∧ φ (ς * t) = φ' (ς * t)) →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ c x V, IsPlanePath c x → Continuous (cutStrip η τ c) → HasCompactSupport (cutStrip η τ c) →
        IsTestField univ V → ⟪ι V, N x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
          X.comode he u κ f ρ (cutStrip η τ c) p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ c x V, IsPlanePath c x → Continuous (cutStrip η (fun _ => 1) c) →
        HasCompactSupport (cutStrip η (fun _ => 1) c) → IsTestField univ V →
          ⟪ι V, N₁ x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, X'.comode he u κ f ρ (cutStrip η (fun _ => 1) c)
            p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∀ᶠ s in atTop, ∀ {V : ℝ → Y → SpinorPair} {χ : ℝ → Y → ℝ}, IsTestField univ V →
        HasBoundedDerivs e χ → (∀ t y, χ t y ∈ Icc 0 1) → (∀ t y, 1 ≤ X.w t y → χ t y = 1) →
          ‖adjoint (N - N₁) (ι fun t y => neckPath (-ς) s t • V t y)‖ ≤
            ε * (‖ι V‖ + ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖) := by
  obtain ⟨T, D, hτT, hT, hD⟩ := hτ.exists_late hZ₁ hς
  have hT' : ∀ z ∈ X.Z, ς * z.im ≤ T := fun z hz =>
    hT z (image_eq_zero_of_notMem_tsupport fun h => hτZ.le_bot ⟨h, hz⟩)
  obtain ⟨k, -, hk⟩ := exists_abs_deriv_neck_le
  have hX' := h.isWide
  -- a function that is one near the curve
  obtain ⟨m, hmw⟩ : ∃ m : ℝ → Y → ℝ, m = fun t y => Real.smoothTransition (X.w t y - 1) := ⟨_, rfl⟩
  have hm : HasBoundedDerivs e m := hmw ▸ hX.weight.comp he
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hmI (t : ℝ) (y : Y) : m t y ∈ Icc 0 1 := by
    rw [hmw]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hm1 {t : ℝ} {y : Y} (hw : 4 ≤ X.w t y) : m t y = 1 := by
    rw [hmw]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hm0 {t : ℝ} {y : Y} (hw : m t y ≠ 0) : 1 ≤ X.w t y := by
    by_contra! h1
    exact hw (by
      rw [hmw]
      exact Real.smoothTransition.zero_of_nonpos (by linarith))
  -- the cut-off functions
  have hη0 (j : Fin g) (s : ℝ) (hs : s ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) :
      η j s = 0 := hη.eq_zero fun h1 => hs
    ⟨by linarith [h1.1, (hX.hasBarriers.left j).2.1, Z.r_pos],
      by linarith [h1.2, (hX.hasBarriers.right j).2.2.1, Z.r_pos]⟩
  have hη1 (j : Fin g) (s : ℝ) (hs : s ∈ Icc 0 1) : η j s = 1 := hη.eq_one
    ⟨by linarith [hs.1, (Z.le j).1, (hX.hasBarriers.left j).2.2.2],
      by linarith [hs.2, (Z.le j).2, (hX.hasBarriers.right j).1]⟩
  obtain ⟨M, hM⟩ := hη.exists_norm_fderiv_mul_le D
  obtain ⟨M', hM'⟩ := hη.exists_norm_fderiv_mul_le 0
  obtain ⟨b, hb1, hb⟩ := hX.exists_layerTerm Z.r_pos hXZ
  obtain ⟨b', hb1', hb'⟩ := hX'.exists_layerTerm Z.r_pos (by
    rw [h.eq_empty]
    exact empty_subset _)
  obtain ⟨T₁, hT₁⟩ := h.exists_four_le_weight hX hς hT' hη
  obtain ⟨θ, hθ, hθI, hθc, hθ0, hθ1⟩ :=
    exists_timeStep (ς := ς) (fun h0 => by simp [h0] at hς) (lt_add_one T₁)
  have hmX (t : ℝ) (y : Y) (c : ℂ → EuclideanSpace ℂ (Fin g)) (h0 : X.σ t y = 0)
      (h1 : X.L' (t, y) (cutStrip η τ c (X.π (t, y))) ≠ 0) : m t y = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, cutStrip η τ c (X.π (t, y)) j ≠ 0 := by
      by_contra! h2
      exact h1 (by rw [show cutStrip η τ c (X.π (t, y)) = 0 from PiLp.ext h2, map_zero])
    have h2 : η j (X.π (t, y)).re * τ (X.π (t, y)) ≠ 0 := left_ne_zero_of_smul hj
    have h3 := not_not.1 (mt (hη0 j _) (left_ne_zero_of_mul h2))
    exact hm1 (by linarith [hX.le_weight t y h0 j ⟨fun h4 => right_ne_zero_of_mul h2
      (image_eq_zero_of_notMem_tsupport fun h5 => hτZ.le_bot ⟨h5, h4⟩),
        by linarith [h3.1, Z.r_pos], by linarith [h3.2, Z.r_pos]⟩])
  obtain ⟨C₁, δ₁', ρ₁, hC₁, hδ₁, h1⟩ := hX.exists_abs_inner_local_comode_le Z.r_pos hαβ hf hκ
    (fun j => ⟨hη.contDiff j, hη.mem_Icc j, hη0 j⟩) hη1 hτ.contDiff hτ.mem_Icc hτZ
    (hM hτ.contDiff hD) hb1 hb hm hmI (θ₀ := fun _ _ => 1)
    (hasBoundedDerivs_const he contMDiff_const) (fun t y c h0 h1 _ => hmX t y c h0 h1) k
    (ε := ε / 18) (by positivity)
  obtain ⟨C₂, δ₂, ρ₂, hC₂, hδ₂, h2⟩ := hX'.exists_abs_inner_local_comode_le Z.r_pos hαβ hf hκ
    (fun j => ⟨hη.contDiff j, hη.mem_Icc j, hη0 j⟩) hη1 (τ := fun _ => 1) contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [h.eq_empty]; exact disjoint_bot_right)
    (hM' contDiff_const fun z => by simp) hb1' hb' hm hmI (θ₀ := fun t _ => θ t)
    (hasBoundedDerivs_time hθ (C := 1) (fun t => by
      rw [Real.norm_of_nonneg (hθI t).1]
      exact (hθI t).2) hθc) (fun t y c h0 h1 h2 => hm1 (hT₁ t y c (by
        by_contra! h3
        exact h2 (hθ0 t h3.le)) h0 h1)) k (ε := ε / 18) (by positivity)
  obtain ⟨ρ₃, δ₃, hδ₃, h3⟩ := h.exists_norm_timeGreen_le hX hαβ hς hT' hf hκ hη hτ.contDiff hτZ hτT
    (ε := ε ^ 2 / (36 * (C₁ + C₂ + 1))) (by positivity)
  refine ⟨max ρ₁ (max ρ₂ ρ₃), min δ₁' (min δ₂ δ₃), by positivity,
    fun {ρ A φ A' φ' H _ _ _ ι N N₁} hρ hA hA' hφ hι hN hN₁ => ?_⟩
  simp only [max_le_iff] at hρ
  have hmono {X : WideCurve Y g} {δ δ' : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (hδ : δ' ≤ δ)
      (hA : X.IsNear he u κ f δ' ρ A φ) : X.IsNear he u κ f δ ρ A φ :=
    { hA with
      norm_sub_le := fun p hp =>
        ⟨(hA.norm_sub_le p hp).1.trans hδ, (hA.norm_sub_le p hp).2.trans hδ⟩ }
  have h4 := h.eventually_abs_inner_layer_le (ε := ε / 18) hX hαβ hς hη hb hb' hι hN₁
    (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hφ
  filter_upwards [h3 hρ.2.2 (hmono ((min_le_right _ _).trans (min_le_right _ _)) hA)
    (hmono ((min_le_right _ _).trans (min_le_right _ _)) hA') (hφ.mono fun _ h => h.2) hι hN hN₁,
    h4, eventually_ge_atTop (max T₁ T₂ + 3 / 2)] with s h3 h4 hs V χ hV hχ hχI hχ1
  obtain ⟨hs1, hs2⟩ := max_le_iff.1 (le_sub_iff_add_le.2 hs)
  have hθs {t : ℝ} (ht : neckPath (-ς) s t ≠ 0) : s - 1 / 2 < ς * t := by
    by_contra! h1
    exact ht (neckLeft_eq_zero (by linarith))
  have hH := hV.pathHessian (he := he) hX.isCurveSetting.contMDiff_field
    hX.isCurveSetting.field_ne_zero hA.contMDiff_form hA.contMDiff_spinor (-1)
  have hL : ‖ι fun t y => (neckPath (-ς) s t * m t y) • pathHessian he u (-1) A φ V t y‖ ≤
      ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖ := by
    have h5 : IsTestField univ fun t y =>
        (neckPath (-ς) s t * m t y) • pathHessian he u (-1) A φ V t y :=
      hH.of_eq_zero (((contMDiff_neckPath _ _).mul hm.contMDiff).smul hH.1) fun t y h => by
        rw [h, smul_zero]
    have h6 : IsTestField univ fun t y => χ t y • pathHessian he u (-1) A φ V t y :=
      hH.of_eq_zero (hχ.contMDiff.smul hH.1) fun t y h => by rw [h, smul_zero]
    rw [norm_eq_pathMean_of_inner hι h5, norm_eq_pathMean_of_inner hι h6,
      ← one_mul (pathMean e fun t y => χ t y • _)]
    refine pathMean_le_mul he zero_le_one h6 fun t y => ?_
    by_cases h7 : m t y = 0
    · rw [h7, mul_zero, zero_smul, norm_zero]
      positivity
    · rw [hχ1 t y (hm0 h7), one_smul, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hmI t y).1]
      exact mul_le_mul_of_nonneg_right (mul_le_one₀ (abs_neckPath_le _ _ _) (hmI t y).1 (hmI t y).2)
        (norm_nonneg _)
  have hg (t : ℝ) (y : Y) : |neckPath (-ς) s t| ≤ 1 ∧
      ‖pathGradient e (fun t _ => neckPath (-ς) s t) t y‖ ≤ k := by
    refine ⟨abs_neckPath_le _ _ _, ?_⟩
    have h5 : pathGradient e (fun t _ => neckPath (-ς) s t) t y =
        (deriv (neckPath (-ς) s) t : ℝ) := by
      rw [pathGradient_eq]
      ext <;> simp [frameDeriv_fun_const, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h5, Quaternion.norm_coe, deriv_neckPath, norm_mul, norm_neg, Real.norm_eq_abs ς, hς,
      mul_one]
    exact (hk _).1
  have e1 (f) := h1 hρ.1 (hmono (min_le_left _ _) hA) hι hN (fun t _ => neckPath (-ς) s t)
    (contMDiff_neckPath _ _) hg (fun _ _ _ => rfl) V hV f
  have e2 (f) := h2 hρ.2.1 (hmono ((min_le_right _ _).trans (min_le_left _ _)) hA') hι hN₁
    (fun t _ => neckPath (-ς) s t) (contMDiff_neckPath _ _) hg
    (fun t _ ht => hθ1 t (by linarith [hθs ht])) V hV f
  have e3 : (fun t y => (neckPath (-ς) s t * m t y) • pathHessian he u (-1) A' φ' V t y) =
      fun t y => (neckPath (-ς) s t * m t y) • pathHessian he u (-1) A φ V t y := by
    refine funext₂ fun t y => ?_
    by_cases h5 : neckPath (-ς) s t = 0
    · rw [h5, zero_mul, zero_smul, zero_smul]
    · have h6 : ς * (ς * t) = t := by rw [← mul_assoc, ← abs_mul_abs_self, hς, one_mul, one_mul]
      obtain ⟨h7, h8⟩ := hT₂ (ς * t) (by linarith [hθs h5])
      rw [h6] at h7 h8
      rw [pathHessian, pathHessian, h7, h8]
  rw [e3] at e2
  refine norm_le_mul (R := timeGreen (intervalInverse Z.α Z.β)) (B := layerOperator Z.α Z.β b)
    (C := C₁ + C₂) (by positivity) (by positivity) hε (fun f => ?_) (fun f => ?_) ?_
  · linarith [norm_layerOperator_le hαβ (by norm_num) hb1 f, norm_nonneg f]
  · have h5 := h4 hV f
    have h6 := e1 f
    have h7 := e2 f
    have h8 : N₁ (f + layerOperator Z.α Z.β b f) = N₁ (f + layerOperator Z.α Z.β b' f) -
        N₁ (layerOperator Z.α Z.β b' f - layerOperator Z.α Z.β b f) := by
      rw [← map_sub]
      congr 1
      abel
    rw [adjoint_inner_left, sub_apply, inner_sub_right, h8, inner_sub_right]
    exact abs_sub_sub_le (norm_nonneg _) (norm_nonneg _) hL (by positivity) (norm_nonneg f) hε.le h6
      h7 h5
  · refine (h3 hV).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_nonneg_right (norm_nonneg _)

end SeibergWitten.VortexSurface.WideCurve
