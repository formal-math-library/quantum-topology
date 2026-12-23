/-
Approximate heat kernels of both halves from the centres of one chart.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.CentreFamily

/-!
# Approximate heat kernels of both halves in one chart

An operator read in smooth Dirac frame data with constant Clifford multiplication, whose halves
are the eigenspaces of a grading of the spinors, has over a compact set of centres approximate
heat solutions in both halves issued from the centres in the directions of a scaled orthonormal
basis.  The difference of their squared norms is bounded and tends to the index density.
-/

open Finset Set MeasureTheory Filter CliffordFour
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Riemannian

namespace Weitzenbock

/-- The operator `T` is read in smooth data `F` with constant Clifford multiplication `γ`, and
the density is that of the volume of the frame. -/
structure IsSmoothReading {E W S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] (T : Module.End ℝ S) (read : S →ₗ[ℝ] E → W)
    (F : DiracFrame (Fin 4) E W) (γ : Fin 4 → W →L[ℝ] W) (m : E → ℝ) (μ : Measure E) : Prop
    extends IsChartReading T read F m μ where
  /-- The data satisfy the conditions. -/
  isDiracFrame : IsDiracFrame F
  /-- The fields are smooth. -/
  contDiffOn_vec : ∀ a, ContDiffOn ℝ ∞ (F.vec a) F.domain
  /-- The coefficients are smooth. -/
  contDiffOn_coeff : ∀ a b c, ContDiffOn ℝ ∞ (F.coeff a b c) F.domain
  /-- The connection on spinors is smooth. -/
  contDiffOn_conn : ∀ a, ContDiffOn ℝ ∞ (F.conn a) F.domain
  /-- Clifford multiplication is constant. -/
  cliff_eq : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a
  /-- The density is that of the volume of the frame. -/
  map_frameMap : ∀ y ∈ F.domain,
    Measure.map (frameMap F y) volume = ENNReal.ofReal (m y) • μ

variable {E S P M : Type*} {W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- The directions at a centre: an orthonormal basis scaled by `1 / √2`. -/
def direction (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (k : Fin (Module.finrank ℝ W)) : W :=
  (Real.sqrt 2)⁻¹ • stdOrthonormalBasis ℝ W k

/-- The initial coordinate of a delta function at `y` along an element of a half. -/
def deltaCoord {P' : Type*} [AddCommGroup P'] [Module ℂ P'] [Module ℝ P'] (read : S →ₗ[ℝ] E → W)
    (iP : P' →ₗ[ℝ] S) (a : P') (y : E) (k : Fin (Module.finrank ℝ W)) : ℂ :=
  (⟪read (iP a) y, direction W k⟫_ℝ : ℂ)
    + Complex.I * ⟪read (iP (Complex.I • a)) y, direction W k⟫_ℝ

/-- The directions have norm at most one. -/
theorem norm_direction_le (k : Fin (Module.finrank ℝ W)) : ‖direction W k‖ ≤ 1 := by
  rw [direction, norm_smul, (stdOrthonormalBasis ℝ W).orthonormal.1 k, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- The squared coordinates in all directions add up to half the squared norms of the readings. -/
theorem sum_norm_deltaCoord_sq {P' : Type*} [AddCommGroup P'] [Module ℂ P'] [Module ℝ P']
    (read : S →ₗ[ℝ] E → W) (iP : P' →ₗ[ℝ] S) (a : P') (y : E) :
    ∑ k, ‖deltaCoord read iP a y k‖ ^ 2 =
      2⁻¹ * (‖read (iP a) y‖ ^ 2 + ‖read (iP (Complex.I • a)) y‖ ^ 2) := by
  have h : ∀ w : W, ∑ k, ⟪w, direction W k⟫_ℝ ^ 2 = 2⁻¹ * ‖w‖ ^ 2 := fun w => by
    simp only [direction, real_inner_smul_right, mul_pow, inv_pow,
      Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
    congr 1
    rw [← (stdOrthonormalBasis ℝ W).sum_sq_norm_inner_right w]
    exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_comm w, Real.norm_eq_abs, sq_abs]
  simp only [deltaCoord, Complex.sq_norm, Complex.normSq_add_mul_I, mul_comm Complex.I,
    Finset.sum_add_distrib, h, mul_add]

variable {T : Module.End ℝ S} {read : S →ₗ[ℝ] E → W} {F : DiracFrame (Fin 4) E W}
  {γ : Fin 4 → W →L[ℝ] W} {m : E → ℝ} {μ : Measure E} [μ.IsAddRightInvariant]
  [IsFiniteMeasureOnCompacts μ] {D : P →ₗ[ℂ] M} {D' : M →ₗ[ℂ] P} {iP : P →ₗ[ℝ] S}
  {iM : M →ₗ[ℝ] S}

/-- **Approximate heat kernels in both halves over a compact set of centres.** -/
theorem IsSmoothReading.exists_kernelPair [Nontrivial W] (h : IsSmoothReading T read F γ m μ)
    (hdim : Module.finrank ℝ E = 4) (hcl : IsClifford γ)
    (hskew : ∀ a u v, ⟪γ a u, v⟫_ℝ = -⟪u, γ a v⟫_ℝ)
    (hgr : HeatTrace.IsGradedOperator D D' T iP iM) {ε : W →L[ℝ] W}
    (hε : ∀ a, ε * γ a = -(γ a * ε)) (hεc : ∀ X, (∀ a, Commute X (γ a)) → Commute ε X)
    (hεP : ∀ a, ∀ y ∈ F.domain, ε (read (iP a) y) = read (iP a) y)
    (hεM : ∀ b, ∀ y ∈ F.domain, ε (read (iM b) y) = -read (iM b) y)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ F.domain)
    {κ κ' : Type*} {φ : κ → P} {eig : κ → ℝ} (hφ : Orthonormal ℂ φ)
    (hφe : ∀ i, D' (D (φ i)) = (eig i : ℂ) • φ i) (heig : ∀ i, 0 ≤ eig i)
    {ψ : κ' → M} {eig' : κ' → ℝ} (hψ : Orthonormal ℂ ψ)
    (hψe : ∀ i, D (D' (ψ i)) = (eig' i : ℂ) • ψ i) (heig' : ∀ i, 0 ≤ eig' i) :
    ∃ (u r : E → Fin (Module.finrank ℝ W) → ℝ → P) (u' r' : E → Fin (Module.finrank ℝ W) → ℝ → M)
      (A B : ℝ), 0 ≤ A ∧
      (∀ y ∈ K, ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1,
        (∀ A' : ℝ, A ≤ A' → HeatTrace.IsApproxSolution φ eig (u y k) (r y k)
            (fun i => deltaCoord read iP (φ i) y k) t (A' * Real.sqrt t ^ 3) ∧
          HeatTrace.IsApproxSolution ψ eig' (u' y k) (r' y k)
            (fun i => deltaCoord read iM (ψ i) y k) t (A' * Real.sqrt t ^ 3)) ∧
        ‖u y k t‖ ≤ A * (Real.sqrt t ^ 4)⁻¹ ∧ ‖u' y k t‖ ≤ A * (Real.sqrt t ^ 4)⁻¹) ∧
      (∀ y ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        |(∑ k, ‖u y k t‖ ^ 2) - ∑ k, ‖u' y k t‖ ^ 2| ≤ B) ∧
      ∀ y ∈ K, Tendsto (fun t => (∑ k, ‖u y k t‖ ^ 2) - ∑ k, ‖u' y k t‖ ^ 2) (𝓝[>] 0)
        (𝓝 (frameDensity ε γ F y)) := by
  classical
  obtain ⟨F', R, G, Ginv, hmod, hadapt⟩ := exists_adapted h.isDiracFrame
    (by simpa using hdim) h.contDiffOn_vec h.contDiffOn_coeff h.contDiffOn_conn h.cliff_eq hcl hskew
  have hinv : ∀ y ∈ F.domain, (frameMap F y).IsInvertible := fun y hy =>
    isInvertible_frameMap h.isDiracFrame (by simpa using hdim) hy
  obtain ⟨ρ₀, hρ₀, hball, Pk, Qk, C, hC, hcurve, hPle, hPbound, hPlim⟩ :=
    exists_heatCurves hmod h.isDiracFrame h.cliff_eq hinv hcl hskew hadapt hε hK hKsub
  set L : Set (Fin 4 → ℝ) := Metric.closedBall 0 ρ₀
  have hL : IsCompact L := isCompact_closedBall 0 ρ₀
  have hL0 : (0 : Fin 4 → ℝ) ∈ L := Metric.mem_closedBall_self hρ₀.le
  -- the density in the coordinates of the centres is bounded
  have hrel : ContinuousOn (fun q : E × (Fin 4 → ℝ) => m (centreMap F q) / m q.1) (K ×ˢ L) := by
    have hfr : ContinuousOn (fun q : E × (Fin 4 → ℝ) => frameMap F q.1) (K ×ˢ L) :=
      continuousOn_finsetSum _ fun a _ =>
        (ContinuousLinearMap.smulRightL ℝ (Fin 4 → ℝ) E _).continuous.comp_continuousOn
          ((h.contDiffOn_vec a).continuousOn.comp continuous_fst.continuousOn
            fun q hq => hKsub hq.1)
    exact (h.continuousOn_density.comp (continuous_fst.continuousOn.add
      (hfr.clm_apply continuous_snd.continuousOn)) fun q hq => (hball q.1 hq.1 hq.2).2).div
      (h.continuousOn_density.comp continuous_fst.continuousOn fun q hq => hKsub hq.1)
      fun q hq => (h.density_pos _ (hKsub hq.1)).ne'
  obtain ⟨M', hM'⟩ := (hK.prod hL).exists_bound_of_continuousOn hrel
  have hvol : ∀ y ∈ K, centreVolume F m y (m y) L ≤ |M'| * (volume L).toReal := fun y hy => by
    rw [centreVolume, ← integral_const_mul]
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((norm_setIntegral_le_of_norm_le_const hL.measure_lt_top fun z hz => ?_).trans le_rfl))
    rw [inv_mul_eq_div]
    exact (hM' (y, z) ⟨hy, hz⟩).trans (le_abs_self M')
  -- both halves at each centre
  have hsol : ∀ y ∈ K, ∀ k,
      ∃ (u r : ℝ → P) (u' r' : ℝ → M), (∀ t ∈ Ioc (0 : ℝ) 1,
        HeatTrace.IsApproxSolution φ eig u r (fun i => deltaCoord read iP (φ i) y k) t
          (C * ‖direction W k‖ * Real.sqrt t ^ 3 * Real.sqrt (centreVolume F m y (m y) L)) ∧
        HeatTrace.IsApproxSolution ψ eig' u' r' (fun i => deltaCoord read iM (ψ i) y k) t
          (C * ‖direction W k‖ * Real.sqrt t ^ 3 * Real.sqrt (centreVolume F m y (m y) L)) ∧
        ‖u t‖ ≤ C * (Real.sqrt t ^ 4)⁻¹ * ‖direction W k‖ *
          Real.sqrt (centreVolume F m y (m y) L) ∧
        ‖u' t‖ ≤ C * (Real.sqrt t ^ 4)⁻¹ * ‖direction W k‖ *
          Real.sqrt (centreVolume F m y (m y) L)) ∧
      ∀ t, ‖u t‖ ^ 2 - ‖u' t‖ ^ 2 = (m y)⁻¹ * ∫ z in L, m (centreMap F (y, z)) *
        ⟪ε (Pk y t z (direction W k)), Pk y t z (direction W k)⟫_ℝ := by
    intro y hy k
    have hy' := hKsub hy
    have hG : ∀ z, (y, z) ∈ centreSet F → Commute ε (G (y, z)) := fun z hz =>
      hmod.frame_even ε hε hεc _ hz
    obtain ⟨u, r, h1, h2, h3⟩ := exists_isApproxSolution hmod h.toIsChartReading
      (h.density_pos y hy') (hinv y hy') (h.map_frameMap y hy') hL (hball y hy) hgr hεP hεM hG
      hy' rfl hL0 (hcurve y hy (direction W k)) hφ hφe heig
    obtain ⟨u', r', h1', h2', h3'⟩ := exists_isApproxSolution hmod h.toIsChartReading
      (h.density_pos y hy') (hinv y hy') (h.map_frameMap y hy') hL (hball y hy) hgr.swap
      (ε := -ε) (fun b z hz => by simp [hεM b z hz]) (fun a z hz => by simp [hεP a z hz])
      (fun z hz => (hG z hz).neg_left) hy' rfl hL0 (hcurve y hy (direction W k)) hψ hψe heig'
    have hb : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, ‖Pk y t z (direction W k)‖ ≤
        C * (Real.sqrt t ^ 4)⁻¹ * ‖direction W k‖ := fun t ht z =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hPle y hy t ht z) (norm_nonneg _))
    refine ⟨u, r, u', r', fun t ht => ⟨h1 t ht, h1' t ht, h2 t _ (hb t ht), h2' t _ (hb t ht)⟩,
      fun t => ?_⟩
    have hp := hcurve y hy (direction W k)
    have h0 : ∀ z ∉ L, Pk y t z (direction W k) = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport (f := fun z => Pk y t z (direction W k))
        fun hm => hz (hp.subset t hm)
    have hm : ContinuousOn (fun z => m (centreMap F (y, z))) L :=
      h.continuousOn_density.comp (continuous_const.add (frameMap F y).continuous).continuousOn
        fun z hz => (hball y hy hz).2
    have hc := (hp.contDiff t).continuous
    rw [h3 t, h3' t, ← mul_sub]
    congr 1
    have hset : ∀ ε' : W →L[ℝ] W, ∫ z, m (centreMap F (y, z)) * ((‖Pk y t z (direction W k)‖ ^ 2
          + ⟪ε' (Pk y t z (direction W k)), Pk y t z (direction W k)⟫_ℝ) / 2) =
        ∫ z in L, m (centreMap F (y, z)) * ((‖Pk y t z (direction W k)‖ ^ 2
          + ⟪ε' (Pk y t z (direction W k)), Pk y t z (direction W k)⟫_ℝ) / 2) := fun ε' =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [h0 z hz]).symm
    rw [hset, hset, ← integral_sub]
    · refine setIntegral_congr_fun hL.measurableSet fun z _ => ?_
      simp only [neg_apply, inner_neg_left]
      ring
    · exact (hm.mul (((hc.norm.pow 2).add ((ε.continuous.comp hc).inner hc)).div_const 2
        ).continuousOn).integrableOn_compact hL
    · exact (hm.mul (((hc.norm.pow 2).add (((-ε).continuous.comp hc).inner hc)).div_const 2
        ).continuousOn).integrableOn_compact hL
  choose! u r u' r' hu hdiff using hsol
  -- the difference is the pairing
  set ρ : E → (Fin 4 → ℝ) → ℝ := fun y => L.piecewise (fun z => m (centreMap F (y, z)) / m y) 0
  have hρ : ∀ y ∈ K, StronglyMeasurable (ρ y) ∧ (∀ z, |ρ y z| ≤ |M'|) ∧ ContinuousAt (ρ y) 0 ∧
      ρ y 0 = 1 := by
    intro y hy
    have hcont : ContinuousOn (fun z => m (centreMap F (y, z)) / m y) L :=
      hrel.comp (Continuous.prodMk_right y).continuousOn fun z hz => ⟨hy, hz⟩
    refine ⟨(hcont.measurable_piecewise continuousOn_const hL.measurableSet).stronglyMeasurable,
      fun z => ?_, ?_, ?_⟩
    · by_cases hz : z ∈ L
      · simpa [ρ, hz] using ((Real.norm_eq_abs _).symm.trans_le (hM' (y, z) ⟨hy, hz⟩)).trans
          (le_abs_self M')
      · simp [ρ, hz]
    · refine (hcont.continuousAt (Metric.closedBall_mem_nhds 0 hρ₀)).congr ?_
      filter_upwards [Metric.closedBall_mem_nhds 0 hρ₀] with z hz
      simp [ρ, L, hz]
    · simp [ρ, hL0, centreMap, div_self (h.density_pos y (hKsub hy)).ne']
  have hpair : ∀ y ∈ K, ∀ t, (∑ k, ‖u y k t‖ ^ 2) - ∑ k, ‖u' y k t‖ ^ 2 =
      ∫ z, ρ y z * opPairing ε (Pk y t z) (Pk y t z) := by
    intro y hy t
    rw [← Finset.sum_sub_distrib, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)
      fun z hz => by simp [ρ, hz]]
    simp only [hdiff y hy]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => ?_, ← integral_const_mul]
    · refine setIntegral_congr_fun hL.measurableSet fun z hz => ?_
      simp only [ρ, Set.piecewise_eq_of_mem L _ _ hz,
        opPairing_self (stdOrthonormalBasis ℝ W), direction, map_smul, real_inner_smul_left,
        real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
      linear_combination ((m y)⁻¹ * m (centreMap F (y, z)) *
        ⟪ε (Pk y t z (stdOrthonormalBasis ℝ W k)), Pk y t z (stdOrthonormalBasis ℝ W k)⟫_ℝ) * h2
    · have hc := ((hcurve y hy (direction W k)).contDiff t).continuous
      exact ((h.continuousOn_density.comp
        (continuous_const.add (frameMap F y).continuous).continuousOn
          fun z hz => (hball y hy hz).2).mul
        ((ε.continuous.comp hc).inner hc).continuousOn).integrableOn_compact hL
  obtain ⟨B, hB⟩ := hPbound |M'|
  set V : ℝ := Real.sqrt (|M'| * (volume L).toReal)
  refine ⟨u, r, u', r', C * V, B, mul_nonneg hC (Real.sqrt_nonneg _),
    fun y hy k t ht => ?_, fun y hy t ht => ?_, fun y hy => ?_⟩
  · have hle : C * ‖direction W k‖ * Real.sqrt (centreVolume F m y (m y) L) ≤ C * V :=
      mul_le_mul (mul_le_of_le_one_right hC (norm_direction_le k))
        (Real.sqrt_le_sqrt (hvol y hy)) (Real.sqrt_nonneg _) hC
    obtain ⟨e1, e2, e3, e4⟩ := hu y hy k t ht
    have hw : ∀ a : ℝ, 0 ≤ a → C * a * ‖direction W k‖ *
        Real.sqrt (centreVolume F m y (m y) L) ≤ C * V * a := fun a ha => by
      calc C * a * ‖direction W k‖ * Real.sqrt (centreVolume F m y (m y) L)
          = C * ‖direction W k‖ * Real.sqrt (centreVolume F m y (m y) L) * a := by ring
        _ ≤ C * V * a := mul_le_mul_of_nonneg_right hle ha
    refine ⟨fun A' hA' => ?_, e3.trans (hw _ (by positivity)), e4.trans (hw _ (by positivity))⟩
    have hR : C * ‖direction W k‖ * Real.sqrt t ^ 3 * Real.sqrt (centreVolume F m y (m y) L) ≤
        A' * Real.sqrt t ^ 3 := by
      calc _ = C * ‖direction W k‖ * Real.sqrt (centreVolume F m y (m y) L) * Real.sqrt t ^ 3 := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hle.trans hA') (by positivity)
    exact ⟨{ e1 with norm_le := fun s hs => (e1.norm_le s hs).trans hR },
      { e2 with norm_le := fun s hs => (e2.norm_le s hs).trans hR }⟩
  · rw [hpair y hy]
    exact hB y hy (ρ y) (hρ y hy).1 (hρ y hy).2.1 t ht
  · simp only [hpair y hy]
    exact hPlim y hy (ρ y) (hρ y hy).1 |M'| (hρ y hy).2.1 (hρ y hy).2.2.1 (hρ y hy).2.2.2

end Weitzenbock

end Riemannian
