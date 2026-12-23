import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameAction
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Constancy and naturality of weak primitives of degree zero

A locally integrable function on a connected open set whose weak derivative vanishes is almost
everywhere constant, and the weak derivative commutes with the isometries of the upper half-space.

## Main results

* `Canon.EquivariantForm.IsWeakPrimitive.exists_ae_eq_const`
* `Canon.EquivariantForm.IsWeakPrimitive.comp_chartMap`
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Convolution Pointwise

namespace Canon

section Constancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {U : Set E} {f : E → G}

/-- Near every point of its domain a function with vanishing weak derivative is almost everywhere
constant. -/
theorem exists_ball_ae_eq_const (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ u, ∫ x, fderiv ℝ φ x u • f x ∂μ = 0) {x : E} (hx : x ∈ U) :
    ∃ r > 0, ∃ C, ∀ᵐ y ∂μ, y ∈ ball x r → f y = C := by
  obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  set r := s / 3 with hr
  have hr0 : 0 < r := by positivity
  set g := (closedBall x s).indicator f with hg
  have hgi : LocallyIntegrable g μ :=
    ((hf.integrableOn_compact_subset hsU (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall).locallyIntegrable
  let ψ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨r / (2 * (n + 1)), r / (n + 1), by positivity, by
      apply div_lt_div_of_pos_left hr0 (by positivity)
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hrn : ∀ n, (ψ n).rOut ≤ r := fun n =>
    div_le_self hr0.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set F : ℕ → E → G := fun n => (ψ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g with hF
  have hd : ∀ n, ∀ y ∈ ball x r, HasFDerivAt (F n) (0 : E →L[ℝ] G) y := by
    intro n y hy
    set ρ := (ψ n).normed μ
    have hρ : ContDiff ℝ ∞ ρ := (ψ n).contDiff_normed
    set L : ℝ →L[ℝ] G →L[ℝ] G := ContinuousLinearMap.lsmul ℝ ℝ with hL
    have hD : HasFDerivAt (F n) ((fderiv ℝ ρ ⋆[L.precompL E, μ] g) y) y :=
      HasCompactSupport.hasFDerivAt_convolution_left L (ψ n).hasCompactSupport_normed
        (hρ.of_le (by simp)) hgi y
    have hint : Integrable (fun t => (L.precompL E) (fderiv ℝ ρ (y - t)) (g t)) μ :=
      (((ψ n).hasCompactSupport_normed.fderiv ℝ).convolutionExists_left (L.precompL E)
        (hρ.continuous_fderiv (by simp)) hgi y).integrable_swap
    refine hD.congr_fderiv ?_
    ext u
    rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hint]
    -- the derivative is tested against a translate of the bump
    set φ : E → ℝ := fun t => ρ (y - t) with hφdef
    have hsupp : tsupport φ ⊆ closedBall y (ψ n).rOut := by
      refine closure_minimal (fun t ht => ?_) isClosed_closedBall
      have ht' : y - t ∈ Function.support ρ := ht
      rw [show Function.support ρ = ball 0 (ψ n).rOut from (ψ n).support_normed_eq,
        mem_ball_zero_iff] at ht'
      exact mem_closedBall_iff_norm'.2 ht'.le
    have hball : closedBall y (ψ n).rOut ⊆ closedBall x s :=
      closedBall_subset_closedBall' (by
        rw [mem_ball] at hy
        linarith [hrn n, hr])
    have key := h φ (hρ.comp (contDiff_const.sub contDiff_id))
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp)
      (hsupp.trans (hball.trans hsU)) u
    show ∫ t, fderiv ℝ ρ (y - t) u • g t ∂μ = 0
    rw [← neg_eq_zero, ← integral_neg, ← key]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hder : fderiv ℝ φ t u = -(fderiv ℝ ρ (y - t) u) := by
      have hd' : HasFDerivAt φ
          ((fderiv ℝ ρ (y - t)).comp ((0 : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)) t :=
        ((hρ.differentiable (by simp)) (y - t)).hasFDerivAt.comp t
          ((hasFDerivAt_const y t).fun_sub (hasFDerivAt_id t))
      rw [hd'.fderiv]
      simp
    by_cases ht : t ∈ closedBall x s
    · simp [g, ht, hder]
    · have h0 : fderiv ℝ φ t u = 0 := by
        rw [fderiv_of_notMem_tsupport ℝ fun h' => ht (hball (hsupp h'))]
        rfl
      have h0' : fderiv ℝ ρ (y - t) u = 0 := by linarith
      simp [h0, h0']
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (g y)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_
      (Eventually.of_forall fun n => le_of_eq ?_) hgi
    · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · show r / (n + 1 : ℝ) = 2 * (r / (2 * (n + 1)))
      field_simp
  have hconst : ∀ n, ∀ y ∈ ball x r, ∀ z ∈ ball x r, F n y = F n z := fun n y hy z hz =>
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
      (fun w hw => (hd n w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd n w hw).fderiv) hy hz
  have hgf : ∀ y ∈ ball x r, g y = f y := fun y hy => indicator_of_mem
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr]))) hy) f
  by_cases hgood : ∃ z ∈ ball x r, Tendsto (fun n => F n z) atTop (𝓝 (g z))
  · obtain ⟨z, hz, hzl⟩ := hgood
    refine ⟨r, hr0, g z, hlim.mono fun y hy hyb => ?_⟩
    rw [← hgf y hyb]
    exact tendsto_nhds_unique hy (hzl.congr fun n => hconst n z hz y hyb)
  · exact ⟨r, hr0, 0, hlim.mono fun y hy hyb => absurd ⟨y, hyb, hy⟩ hgood⟩

/-- A function with vanishing weak derivative on a connected open set is almost everywhere
constant there. -/
theorem exists_ae_eq_const_of_integral_fderiv_smul_eq_zero (hU : IsOpen U)
    (hUc : IsPreconnected U) (hf : LocallyIntegrableOn f U μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ u, ∫ x, fderiv ℝ φ x u • f x ∂μ = 0) :
    ∃ C, f =ᵐ[μ.restrict U] fun _ => C := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by rw [Measure.restrict_empty, ae_zero]; exact trivial⟩
  choose! r hr C hC using fun x (hx : x ∈ U) => exists_ball_ae_eq_const hU hf h hx
  refine ⟨C x₀, ?_⟩
  -- the constants agree on overlapping balls
  have hagree : ∀ x ∈ U, ∀ y ∈ U, (ball x (r x) ∩ ball y (r y)).Nonempty → C x = C y := by
    intro x hx y hy hne
    by_contra hxy
    refine ((isOpen_ball.inter isOpen_ball).measure_pos μ hne).ne' ?_
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hC x hx, hC y hy] with z h1 h2 hz
    exact hxy ((h1 hz.1).symm.trans (h2 hz.2))
  have hall : ∀ x ∈ U, C x = C x₀ := fun x hx => by
    refine hUc.induction₂' (fun a b => C a = C b) (fun a ha => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) hx hx₀
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (hr a ha)),
      self_mem_nhdsWithin] with b hb hbU
    have he := hagree a ha b hbU ⟨b, hb, mem_ball_self (hr b hbU)⟩
    exact ⟨he, he.symm⟩
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  refine ⟨ball x (r x) ∩ {y | ¬(y ∈ U → f y = C x₀)}, inter_mem
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx.1))) self_mem_nhdsWithin, ?_⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hC x hx.1] with y hy hy'
  exact hy'.2 fun _ => (hy hy'.1).trans (hall x hx.1)

end Constancy

namespace EquivariantForm

/-- On a connected open set a weakly closed form of degree zero is almost everywhere constant. -/
theorem IsWeakPrimitive.exists_ae_eq_const {U : Set Space} (hU : IsOpen U)
    (hUc : IsPreconnected U) {η : Form 0} (h : IsWeakPrimitive U (0 : Form 1) η) :
    ∃ C : Sl2, (fun v => η v ![]) =ᵐ[volume.restrict U] fun _ => C := by
  refine exists_ae_eq_const_of_integral_fderiv_smul_eq_zero hU hUc (h.1 ![]) fun φ hφ hc hs u => ?_
  have := h.2 φ hφ hc hs ![u]
  rw [Fin.sum_univ_one, show (![u] : Fin 1 → Space) ∘ (0 : Fin 1).succAbove = ![] from
    Subsingleton.elim _ _] at this
  simpa using this

section Naturality

open UpperHalfSpace3

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An integrable function carried by an isometry, times the Jacobian, is integrable. -/
theorem integrableOn_smul_comp_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {g : Space → G}
    (hg : IntegrableOn g upperHalf) :
    IntegrableOn (fun w => (chartMap γ w 2 / w 2) ^ 3 • g (chartMap γ w)) upperHalf := by
  have h1 : Integrable (fun v => v 2 ^ 3 • g v) halfMeasure := integrable_halfMeasure_iff.2
    (hg.congr_fun (fun v (hv : 0 < v 2) => by simp [smul_smul, hv.ne'])
      isOpen_upperHalf.measurableSet)
  rw [← measurePreserving_toEuclidean.integrable_comp_emb measurableEmbedding_toEuclidean,
    ← (measurePreserving_isometryEquiv γ).integrable_comp_emb
      γ.toHomeomorph.measurableEmbedding] at h1
  have h2 : Integrable (fun w => chartMap γ w 2 ^ 3 • g (chartMap γ w)) halfMeasure := by
    rw [← measurePreserving_toEuclidean.integrable_comp_emb measurableEmbedding_toEuclidean]
    refine h1.congr (ae_of_all _ fun p => ?_)
    simp [chartMap_toEuclidean]
  exact (integrable_halfMeasure_iff.1 h2).congr_fun
    (fun v _ => by simp only [smul_smul, div_pow, inv_mul_eq_div]) isOpen_upperHalf.measurableSet

/-- Change of variables by an isometry in coordinates. -/
theorem integral_eq_integral_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {g : Space → G}
    (hg : ∀ v ∉ upperHalf, g v = 0) :
    ∫ v, g v =
      ∫ w, upperHalf.indicator (fun w => (chartMap γ w 2 / w 2) ^ 3 • g (chartMap γ w)) w := by
  have e1 : ∫ v, g v = ∫ v, v 2 ^ 3 • g v ∂halfMeasure := by
    rw [integral_halfMeasure fun v hv => by rw [hg v hv, smul_zero]]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ upperHalf
    · have : v 2 ≠ 0 := ne_of_gt hv
      simp [smul_smul, this]
    · simp [hg v hv]
  have e2 : ∫ w, upperHalf.indicator (fun w => chartMap γ w 2 ^ 3 • g (chartMap γ w)) w ∂halfMeasure
      = ∫ v, v 2 ^ 3 • g v ∂halfMeasure := by
    rw [← measurePreserving_toEuclidean.integral_comp measurableEmbedding_toEuclidean,
      ← measurePreserving_toEuclidean.integral_comp measurableEmbedding_toEuclidean,
      ← (measurePreserving_isometryEquiv γ).integral_comp γ.toHomeomorph.measurableEmbedding
        (fun p => p.toEuclidean 2 ^ 3 • g p.toEuclidean)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [indicator_of_mem (toEuclidean_mem_upperHalf p), chartMap_toEuclidean]
  rw [e1, ← e2, integral_halfMeasure fun v hv => indicator_of_notMem hv _]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ upperHalf
  · simp [indicator_of_mem hv, smul_smul, div_pow, inv_mul_eq_div]
  · simp [indicator_of_notMem hv]

/-- A locally integrable function carried by an isometry is locally integrable. -/
theorem locallyIntegrableOn_comp_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {U : Set Space}
    (hU : IsOpen U) {f : Space → G} (hf : LocallyIntegrableOn f U) :
    LocallyIntegrableOn (fun v => f (chartMap γ v)) (upperHalf ∩ chartMap γ ⁻¹' U) := by
  set Φ := chartMap γ
  have hcΦ : ContDiffOn ℝ ∞ Φ upperHalf := contDiffOn_chartMap γ
  have h2 : Continuous fun v : Space => v 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine (locallyIntegrableOn_iff (hcΦ.continuousOn.isOpen_inter_preimage isOpen_upperHalf
    hU).isLocallyClosed).2 fun K hKV hK => ?_
  have hK' : IsCompact (Φ '' K) :=
    hK.image_of_continuousOn (hcΦ.continuousOn.mono fun v hv => (hKV hv).1)
  set g := (Φ '' K).indicator f
  have hg : Integrable g := (hf.integrableOn_compact_subset
    (image_subset_iff.2 fun v hv => (hKV hv).2) hK').integrable_indicator hK'.measurableSet
  have hJ := (integrableOn_smul_comp_chartMap γ (g := g) hg.integrableOn).mono_set
    (s := K) fun v hv => (hKV hv).1
  have hc : ContinuousOn (fun w => (w 2 / Φ w 2) ^ 3) K :=
    ((h2.continuousOn.div (h2.comp_continuousOn hcΦ.continuousOn)
      fun w hw => ne_of_gt (mapsTo_chartMap γ hw)).pow 3).mono fun v hv => (hKV hv).1
  refine (hJ.continuousOn_smul hc hK).congr_fun (fun w hw => ?_) hK.measurableSet
  have h0 : w 2 ≠ 0 := ne_of_gt (hKV hw).1
  have h1 : Φ w 2 ≠ 0 := ne_of_gt (mapsTo_chartMap γ (hKV hw).1)
  show (w 2 / Φ w 2) ^ 3 • (Φ w 2 / w 2) ^ 3 • g (Φ w) = f (Φ w)
  rw [smul_smul, ← mul_pow, div_mul_div_comm, mul_comm (Φ w 2), div_self (mul_ne_zero h0 h1),
    one_pow, one_smul]
  exact indicator_of_mem (mem_image_of_mem Φ hw) _

/-- A form of degree one is linear in its argument. -/
theorem apply_eq_sum_coord (A : Space [⋀^Fin 1]→L[ℝ] Sl2) (X : Space) :
    A ![X] = ∑ k, X k • A ![EuclideanSpace.single k (1 : ℝ)] := by
  let L := (ContinuousAlternatingMap.ofSubsingleton ℝ Space Sl2 (0 : Fin 1)).symm A
  have hL : ∀ Y, A ![Y] = L Y := fun Y => by
    conv_lhs =>
      rw [← (ContinuousAlternatingMap.ofSubsingleton ℝ Space Sl2 (0 : Fin 1)).apply_symm_apply A]
    rfl
  simp only [hL, ← map_smul, ← map_sum]
  congr 1
  refine PiLp.ext fun i => ?_
  simp [Fin.sum_univ_three]
  fin_cases i <;> simp

/-- The weak derivative in degree zero commutes with the isometries of the upper half-space. -/
theorem IsWeakPrimitive.comp_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {U : Set Space}
    (hU : IsOpen U) (hUU : U ⊆ upperHalf) {θ : Form 1} {F : Form 0}
    (hθ : ∀ u, LocallyIntegrableOn (fun v => θ v u) U) (h : IsWeakPrimitive U θ F) :
    IsWeakPrimitive (upperHalf ∩ chartMap γ ⁻¹' U)
      (fun v => (θ (chartMap γ v)).compContinuousLinearMap (fderiv ℝ (chartMap γ) v))
      (fun v => F (chartMap γ v)) := by
  set Φ := chartMap γ with hΦdef
  set Ψ := chartMap γ⁻¹ with hΨdef
  have hΦΨ : ∀ w ∈ upperHalf, Φ (Ψ w) = w := fun w hw => by
    rw [hΦdef, hΨdef, ← chartMap_mul, mul_inv_cancel, chartMap_one hw]
  have hcΦ : ContDiffOn ℝ ∞ Φ upperHalf := contDiffOn_chartMap γ
  have hcΨ : ContDiffOn ℝ ∞ Ψ upperHalf := contDiffOn_chartMap γ⁻¹
  have h2 : ContDiff ℝ ∞ fun v : Space => v 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hVo : IsOpen (upperHalf ∩ Φ ⁻¹' U) :=
    hcΦ.continuousOn.isOpen_inter_preimage isOpen_upperHalf hU
  refine ⟨fun u => locallyIntegrableOn_comp_chartMap γ hU (h.1 u), fun φ hφ hφc hφs u => ?_⟩
  obtain ⟨u₀, rfl⟩ : ∃ x : Space, u = ![x] :=
    ⟨u 0, funext fun i => by fin_cases i; rfl⟩
  set e : Fin 3 → Space := fun k => EuclideanSpace.single k 1
  -- the test functions against which the equation on `U` is read
  set hh : Fin 3 → Space → ℝ := fun k => upperHalf.indicator fun w =>
    (Ψ w 2 / w 2) ^ 3 * φ (Ψ w) * (fderiv ℝ Φ (Ψ w) u₀) k
  set R : Space → ℝ := upperHalf.indicator fun w => (Ψ w 2 / w 2) ^ 3 * fderiv ℝ φ (Ψ w) u₀
  set K := Φ '' tsupport φ
  have hφU : tsupport φ ⊆ upperHalf := fun v hv => (hφs hv).1
  have hK : IsCompact K := hφc.image_of_continuousOn (hcΦ.continuousOn.mono hφU)
  have hKU : K ⊆ U := image_subset_iff.2 fun v hv => (hφs hv).2
  have hmem : ∀ w ∈ upperHalf, Ψ w ∈ tsupport φ → w ∈ K := fun w hw hv => ⟨_, hv, hΦΨ w hw⟩
  have hhK : ∀ k, tsupport (hh k) ⊆ K := fun k => closure_minimal (fun w hw => by
    by_cases hwU : w ∈ upperHalf
    · refine hmem w hwU (by_contra fun hn => hw ?_)
      simp [hh, indicator_of_mem hwU, image_eq_zero_of_notMem_tsupport hn]
    · exact absurd (indicator_of_notMem hwU _) hw) hK.isClosed
  have hRK : tsupport R ⊆ K := closure_minimal (fun w hw => by
    by_cases hwU : w ∈ upperHalf
    · refine hmem w hwU (by_contra fun hn => hw ?_)
      simp [R, indicator_of_mem hwU, fderiv_of_notMem_tsupport ℝ hn]
    · exact absurd (indicator_of_notMem hwU _) hw) hK.isClosed
  have hjac : ContDiffOn ℝ ∞ (fun w => (Ψ w 2 / w 2) ^ 3) upperHalf :=
    ((h2.comp_contDiffOn hcΨ).div h2.contDiffOn fun w hw => ne_of_gt hw).pow 3
  have hmaps : MapsTo Ψ upperHalf upperHalf := mapsTo_chartMap γ⁻¹
  have hhd : ∀ k, ContDiff ℝ ∞ (hh k) := fun k =>
    contDiff_of_tsupport_subset_upperHalf (((hjac.mul (hφ.comp_contDiffOn hcΨ)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
        (((hcΦ.fderiv_of_isOpen isOpen_upperHalf (by simp)).comp hcΨ hmaps).clm_apply
          contDiffOn_const))).congr fun w hw => indicator_of_mem hw _)
      ((hhK k).trans (hKU.trans hUU))
  have hhc : ∀ k, HasCompactSupport (hh k) := fun k =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hhK k)
  have hRc : ContDiff ℝ ∞ R := contDiff_of_tsupport_subset_upperHalf
    ((hjac.mul (((hφ.fderiv_right (by simp)).comp_contDiffOn hcΨ).clm_apply contDiffOn_const)).congr
      fun w hw => indicator_of_mem hw _) (hRK.trans (hKU.trans hUU))
  have hRs : HasCompactSupport R := hK.of_isClosed_subset (isClosed_tsupport _) hRK
  set S : Space → ℝ := fun w => ∑ k, fderiv ℝ (hh k) w (e k)
  have hdc : ∀ k, Continuous fun w => fderiv ℝ (hh k) w (e k) := fun k =>
    ((hhd k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : ∀ k, HasCompactSupport fun w => fderiv ℝ (hh k) w (e k) := fun k =>
    (hhc k).fderiv_apply ℝ (e k)
  -- the divergence of the pulled back test field is the pulled back derivative
  have hSR : ∀ᵐ w, S w = R w := by
    refine ae_eq_of_integral_contDiff_smul_eq
      (continuous_finsetSum _ fun k _ => hdc k).locallyIntegrable
      hRc.continuous.locallyIntegrable fun χ hχ hχc => ?_
    have hχd : ∀ k, Continuous fun w => fderiv ℝ χ w (e k) := fun k =>
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    have ibp : ∀ k, ∫ w, χ w * fderiv ℝ (hh k) w (e k) = -∫ w, fderiv ℝ χ w (e k) * hh k w :=
      fun k => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (((hχd k).mul (hhd k).continuous).integrable_of_hasCompactSupport (hhc k).mul_left)
        ((hχ.continuous.mul (hdc k)).integrable_of_hasCompactSupport (hds k).mul_left)
        ((hχ.continuous.mul (hhd k).continuous).integrable_of_hasCompactSupport (hhc k).mul_left)
        (fun x _ => hχ.differentiable (by simp) x) fun x _ => (hhd k).differentiable (by simp) x
    set ξ : Space → ℝ := fun v => χ (Φ v)
    have hξ : ContDiffOn ℝ ∞ ξ upperHalf := hχ.comp_contDiffOn hcΦ
    have hcs : ∀ {p : Space → ℝ}, ContinuousOn p upperHalf → tsupport p ⊆ tsupport φ →
        Integrable p := fun {p} hp hs =>
      ((hp.mono hφU).integrableOn_compact hφc).integrable_of_forall_notMem_eq_zero
        fun v hv => image_eq_zero_of_notMem_tsupport fun h' => hv (hs h')
    have hξd : ContinuousOn (fun v => fderiv ℝ ξ v u₀) upperHalf :=
      (hξ.continuousOn_fderiv_of_isOpen isOpen_upperHalf (by simp)).clm_apply continuousOn_const
    have key : ∫ v, φ v * fderiv ℝ ξ v u₀ = -∫ v, fderiv ℝ φ v u₀ * ξ v :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (hcs ((((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).mul
          hξ.continuousOn) ((tsupport_mul_subset_left).trans (tsupport_fderiv_apply_subset ℝ u₀)))
        (hcs (hφ.continuous.continuousOn.mul hξd) tsupport_mul_subset_left)
        (hcs (hφ.continuous.continuousOn.mul hξ.continuousOn) tsupport_mul_subset_left)
        (fun x _ => hφ.differentiable (by simp) x)
        fun x hx => (hξ.differentiableOn (by simp)).differentiableAt
          (isOpen_upperHalf.mem_nhds (hφU hx))
    calc ∫ w, χ w • S w = ∑ k, ∫ w, χ w * fderiv ℝ (hh k) w (e k) := by
          simp only [S, smul_eq_mul, Finset.mul_sum]
          exact integral_finsetSum _ fun k _ =>
            (hχ.continuous.mul (hdc k)).integrable_of_hasCompactSupport (hds k).mul_left
      _ = -∫ w, ∑ k, fderiv ℝ χ w (e k) * hh k w := by
          rw [integral_finsetSum (f := fun k w => fderiv ℝ χ w (e k) * hh k w) _ fun k _ =>
              ((hχd k).mul (hhd k).continuous).integrable_of_hasCompactSupport (hhc k).mul_left,
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => ibp k
      _ = -∫ v, φ v * fderiv ℝ ξ v u₀ := by
          rw [integral_eq_integral_chartMap γ⁻¹ (g := fun v => φ v * fderiv ℝ ξ v u₀) fun v hv => by
            rw [image_eq_zero_of_notMem_tsupport fun h' => hv (hφU h'), zero_mul]]
          refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun w => ?_))
          by_cases hw : w ∈ upperHalf
          · rw [indicator_of_mem hw]
            simp only [hh, indicator_of_mem hw, smul_eq_mul, ← hΨdef]
            have hd : fderiv ℝ ξ (Ψ w) = (fderiv ℝ χ w).comp (fderiv ℝ Φ (Ψ w)) := by
              have := ((hχ.differentiable (by simp) (Φ (Ψ w))).hasFDerivAt.comp (Ψ w)
                ((hcΦ.differentiableOn (by simp)).differentiableAt
                  (isOpen_upperHalf.mem_nhds (hmaps hw))).hasFDerivAt).fderiv
              rwa [hΦΨ w hw] at this
            rw [hd, ContinuousLinearMap.comp_apply]
            set X := fderiv ℝ Φ (Ψ w) u₀
            rw [show fderiv ℝ χ w X = ∑ k, X k * fderiv ℝ χ w (e k) by
              conv_lhs => rw [show X = ∑ k, X k • e k from PiLp.ext fun i => by
                simp [e, Fin.sum_univ_three]; fin_cases i <;> simp]
              simp [map_sum, map_smul], Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          · simp [indicator_of_notMem hw, hh]
      _ = ∫ v, fderiv ℝ φ v u₀ * ξ v := by rw [key, neg_neg]
      _ = ∫ w, χ w • R w := by
          rw [integral_eq_integral_chartMap γ⁻¹ (g := fun v => fderiv ℝ φ v u₀ * ξ v) fun v hv => by
            rw [fderiv_of_notMem_tsupport ℝ fun h' => hv (hφU h')]; simp]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          by_cases hw : w ∈ upperHalf
          · simp only [R, indicator_of_mem hw, ξ, ← hΨdef, hΦΨ w hw, smul_eq_mul]
            ring
          · simp [indicator_of_notMem hw, R]
  -- both sides are integrals over the image
  have hFi : ∀ {p : Space → ℝ}, Continuous p → tsupport p ⊆ K →
      Integrable fun w => p w • F w ![] := fun {p} hp hs =>
    (((h.1 ![]).integrableOn_compact_subset hKU hK).continuousOn_smul hp.continuousOn hK)
      |>.integrable_of_forall_notMem_eq_zero fun w hw => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hw (hs h'), zero_smul]
  have hθi : ∀ k, Integrable fun w => hh k w • θ w ![e k] := fun k =>
    (((hθ _).integrableOn_compact_subset hKU hK).continuousOn_smul (hhd k).continuous.continuousOn
      hK)
      |>.integrable_of_forall_notMem_eq_zero fun w hw => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hw (hhK k h'), zero_smul]
  have hsucc : ∀ x : Space, (![x] : Fin 1 → Space) ∘ (0 : Fin 1).succAbove = ![] := fun x =>
    Subsingleton.elim _ _
  rw [Fin.sum_univ_one, hsucc]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  calc ∫ v, φ v • θ (Φ v) (fderiv ℝ Φ v ∘ ![u₀])
      = ∑ k, ∫ w, hh k w • θ w ![e k] := by
        rw [← integral_finsetSum _ fun k _ => hθi k,
          integral_eq_integral_chartMap γ⁻¹ fun v hv => by
          rw [image_eq_zero_of_notMem_tsupport fun h' => hv (hφU h'), zero_smul]]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        by_cases hw : w ∈ upperHalf
        · rw [indicator_of_mem hw]
          dsimp only
          rw [← hΨdef, hΦΨ w hw, show ⇑(fderiv ℝ Φ (Ψ w)) ∘ ![u₀] = ![fderiv ℝ Φ (Ψ w) u₀] from
            funext fun i => by fin_cases i; rfl, apply_eq_sum_coord]
          simp only [hh, e, indicator_of_mem hw, Finset.smul_sum, smul_smul, mul_assoc]
        · simp [indicator_of_notMem hw, hh]
    _ = -∫ w, S w • F w ![] := by
        simp only [S, Finset.sum_smul]
        rw [integral_finsetSum _ fun k _ => hFi (hdc k)
            ((tsupport_fderiv_apply_subset ℝ (e k)).trans (hhK k)), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := h.2 (hh k) (hhd k) (hhc k) ((hhK k).trans hKU) ![e k]
        rw [Fin.sum_univ_one, hsucc] at this
        simpa using this
    _ = -∫ v, fderiv ℝ φ v u₀ • F (Φ v) ![] := by
        refine congrArg Neg.neg ?_
        rw [integral_eq_integral_chartMap γ⁻¹ (g := fun v => fderiv ℝ φ v u₀ • F (Φ v) ![])
          fun v hv => by rw [fderiv_of_notMem_tsupport ℝ fun h' => hv (hφU h')]; simp]
        refine integral_congr_ae (hSR.mono fun w hw' => ?_)
        by_cases hw : w ∈ upperHalf
        · simp [hw', R, indicator_of_mem hw, ← hΨdef, hΦΨ w hw, smul_smul]
        · simp [hw', R, indicator_of_notMem hw]

end Naturality

end EquivariantForm

end Canon

end
