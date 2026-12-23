/-
Smoothing of Lipschitz functions on a manifold that keeps their growth.
-/
import Canon.Lemmas.Analysis.SmoothAverage
import Canon.Lemmas.Manifold.Largest.Growth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing keeps growth

A continuous function on a manifold, smooth outside a compact set inside, is the limit of smooth
functions that differ from it only near this set.  Near points where it is Lipschitz they grow along
vectors of the chart at almost the same rates.  They are averages in charts, put together by a
partition of unity.

## Main results

* `Manifold.exists_smoothing`
-/

open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace Manifold

private theorem eventually_forall_mem_ball {E α : Type*} [NormedAddCommGroup E] {l : Filter α}
    {P : E → α → Prop} (h : ∀ᶠ p in 𝓝 (0 : E) ×ˢ l, P p.1 p.2) :
    ∀ᶠ q : ℕ × α in atTop ×ˢ l, ∀ t ∈ Metric.ball (0 : E) (1 / (q.1 + 1)), P t q.2 := by
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h
  obtain ⟨ε, hε, hεa⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).prod_mk hpb] with
    q hq t ht
  exact hab (hεa t (Metric.ball_subset_ball hq.1.le ht)) hq.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : M → W}

/-- Smoothing in one chart, where `ρ` is the function of a partition of unity. -/
private theorem exists_localSmoothing (hF : Continuous F) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : IsCompact (tsupport ρ)) {x₀ : M}
    (hρs : tsupport ρ ⊆ (extChartAt I x₀).source) (hρi : tsupport ρ ⊆ I.interior M) :
    ∃ D : ℕ → M → W, (∀ n, ∀ x ∉ tsupport ρ, D n x = 0) ∧
      (∀ n, ContMDiff I 𝓘(ℝ, W) ∞ fun x => D n x + ρ x • F x) ∧
      (∀ x, Tendsto (fun p : ℕ × M => D p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 0)) ∧
      ∀ x ∈ I.interior M, IsLipschitzAt I F x → ∀ (c : W →L[ℝ] ℝ) (u : E) (κ κ' η : ℝ),
        κ' < κ → 0 < η → HasRateAt I (fun _ => c ∘ F) x u κ →
        ∀ᶠ q : ℕ × E × ℝ in atTop ×ˢ 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0,
          ρ ((extChartAt I x).symm q.2.1) * (κ' * q.2.2 -
            (c (F ((extChartAt I x).symm (q.2.1 + q.2.2 • u))) -
              c (F ((extChartAt I x).symm q.2.1)))) - η * q.2.2 ≤
          c (D q.1 ((extChartAt I x).symm (q.2.1 + q.2.2 • u))) -
            c (D q.1 ((extChartAt I x).symm q.2.1)) := by
  classical
  let e := extChartAt I x₀
  have hKc : IsCompact (e '' tsupport ρ) := hρc.image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono hρs)
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hKc isOpen_interior
    (image_subset_iff.2 fun x hx =>
      mem_interior_iff_mem_nhds.2 (target_mem_nhds (hρi hx) (hρs hx)))
  obtain ⟨χ, hχ1, hχc, hχO, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hL isOpen_interior hLO
  let G : E → W := fun z => χ z • F (e.symm z)
  have hG : Continuous G := continuous_of_tsupport fun z hz =>
    χ.continuous.continuousAt.smul (hF.continuousAt.comp
      ((continuousOn_extChartAt_symm x₀).continuousAt
        (mem_interior_iff_mem_nhds.1 (hχO (tsupport_smul_subset_left _ _ hz)))))
  choose T hT hTm using fun n : ℕ => hG.exists_contDiff_average_mem
    (r := 1 / (n + 1 : ℝ)) Nat.one_div_pos_of_nat
  have hGF : ∀ x ∈ tsupport ρ, ∀ᶠ z in 𝓝 (e x), G z = F (e.symm z) := fun x hx => by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKL (mem_image_of_mem _ hx))] with z hz
    simp [G, hχ1 hz]
  have hTF : ∀ x ∈ tsupport ρ,
      Tendsto (fun p : ℕ × M => T p.1 (e p.2) - F p.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := fun x hx => by
    have h1 : Tendsto (fun p : ℕ × E => T p.1 p.2) (atTop ×ˢ 𝓝 (e x)) (𝓝 (G (e x))) := by
      refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
      have h2 : Continuous fun p : E × E => G (p.2 - p.1) := by fun_prop
      have h3 := (h2.tendsto (0, e x)).eventually (Metric.closedBall_mem_nhds _ hε)
      rw [nhds_prod_eq, sub_zero] at h3
      filter_upwards [eventually_forall_mem_ball (P := fun t z => dist (G (z - t)) (G (e x)) ≤ ε)
        h3] with q hq
      simpa using hTm q.1 q.2 q.2 1 0 _ (convex_closedBall _ _) Metric.isClosed_closedBall
        fun t ht => by simpa using hq t ht
    have h2 := (h1.comp (tendsto_fst.prodMk
      ((continuousAt_extChartAt' (hρs hx)).tendsto.comp tendsto_snd))).sub
      (hF.continuousAt.tendsto.comp (tendsto_snd (f := atTop) (g := 𝓝 x)))
    rwa [(hGF x hx).self_of_nhds, e.left_inv (hρs hx), sub_self] at h2
  refine ⟨fun n x => ρ x • (T n (e x) - F x), fun n x hx => ?_, fun n => ?_, fun x => ?_, ?_⟩
  · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp only [smul_sub, sub_add_cancel]
    refine contMDiff_of_tsupport fun x hx => (hρ x).smul ((hT n).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' ?_))
    have := hρs (tsupport_smul_subset_left _ _ hx)
    rwa [extChartAt_source] at this
  · by_cases hx : x ∈ tsupport ρ
    · have := (hρ.continuous.continuousAt.tendsto.comp (tendsto_snd (f := atTop) (g := 𝓝 x))).smul
        (hTF x hx)
      rwa [smul_zero] at this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_snd.eventually
        ((isClosed_tsupport ρ).isOpen_compl.eventually_mem hx)] with p hp
      simp [image_eq_zero_of_notMem_tsupport hp]
  · rintro x hx ⟨C, t, ht, hC⟩ c u κ κ' η hκ hη hr
    let ex := extChartAt I x
    let l := 𝓝 (ex x) ×ˢ 𝓝[>] (0 : ℝ)
    have hs1 : Tendsto (fun q : E × ℝ => q.1 + q.2 • u) l (𝓝 (ex x)) := tendsto_add_smul _ u
    have hy1 : Tendsto (fun q : E × ℝ => ex.symm (q.1 + q.2 • u)) l (𝓝 x) :=
      tendsto_symm_add_smul x u
    have hy2 : Tendsto (fun q : E × ℝ => ex.symm q.1) l (𝓝 x) := by
      have := tendsto_symm_add_smul (I := I) x 0
      simp only [smul_zero, add_zero] at this
      exact this
    have h0 : ∀ᶠ q : E × ℝ in l, 0 < q.2 := tendsto_snd.eventually self_mem_nhdsWithin
    by_cases hxρ : x ∈ tsupport ρ
    swap
    · have hρ0 : ∀ᶠ y in 𝓝 x, ρ y = 0 :=
        ((isClosed_tsupport ρ).isOpen_compl.eventually_mem hxρ).mono fun y hy =>
          image_eq_zero_of_notMem_tsupport hy
      filter_upwards [tendsto_snd.eventually ((hy1.eventually hρ0).and (hy2.eventually hρ0)),
        tendsto_snd.eventually h0] with q ⟨h1, h2⟩ h3
      simp only [ex] at h1 h2
      simp only [h1, h2, zero_mul, zero_smul, map_zero, sub_self, zero_sub, neg_nonpos]
      positivity
    let ψ : E → E := e ∘ ex.symm
    let ψ' : E → E := ex ∘ e.symm
    have hxe := hρs hxρ
    have hxx := mem_extChartAt_source (I := I) x
    have hψx : ψ (ex x) = e x := congrArg e (extChartAt_to_inv x)
    have hψx' : ψ' (e x) = ex x := congrArg ex (e.left_inv hxe)
    have hψ : ContDiffAt ℝ ∞ ψ (ex x) := contDiffAt_coord_change hx hxx hxe
    have hψ' : ContDiffAt ℝ ∞ ψ' (e x) := contDiffAt_coord_change hx hxe hxx
    -- the translations of the chart at `x₀`, read in the chart at `x`
    let A : E × E →L[ℝ] E := (fderiv ℝ ψ' (e x)).comp
      ((fderiv ℝ ψ (ex x)).comp (ContinuousLinearMap.snd ℝ E E) - ContinuousLinearMap.fst ℝ E E)
    have hA : A (0, u) = u := by
      change fderiv ℝ ψ' (e x) (fderiv ℝ ψ (ex x) u - 0) = u
      rw [sub_zero]
      exact fderiv_coord_change hx hxx hxe u
    have hΦ : HasStrictFDerivAt (fun p : E × E => ψ' (ψ p.2 - p.1)) A (0, ex x) := by
      refine HasStrictFDerivAt.comp (g := ψ') (f := fun p : E × E => ψ p.2 - p.1) _ ?_
        (((hψ.hasStrictFDerivAt (by simp)).comp (f := Prod.snd) ((0 : E), ex x)
          hasStrictFDerivAt_snd).sub hasStrictFDerivAt_fst)
      simpa [hψx] using hψ'.hasStrictFDerivAt (by simp)
    have hΦ0 : ψ' (ψ (ex x) - 0) = ex x := by rw [sub_zero, hψx, hψx']
    have hrise := eventually_le_sub_comp (p₀ := (0 : E)) (z₀ := ex x) (u := u)
      (g := c ∘ F ∘ ex.symm) (by rw [hA, hΦ0]; exact hr.curry.exists.choose_spec) hκ hΦ (t := t)
      (by rw [hΦ0]; exact ht)
      (c.lipschitz.comp_lipschitzOnWith hC)
    have hGψ : ∀ᶠ w in 𝓝 (e x), c (F (ex.symm (ψ' w))) = c (G w) := by
      have : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm' hxe
      filter_upwards [hGF x hxρ, this.eventually (by
        rw [e.left_inv hxe]; exact extChartAt_source_mem_nhds (I := I) x)] with w hw hw'
      rw [hw]
      exact congrArg (c ∘ F) (ex.left_inv hw')
    have hrise' : ∀ᶠ q : E × E × ℝ in 𝓝 0 ×ˢ l, κ' * q.2.2 ≤
        c (G (ψ (q.2.1 + q.2.2 • u) - q.1)) - c (G (ψ q.2.1 - q.1)) := by
      have h1 {f : E × ℝ → E} (hf : Tendsto f l (𝓝 (ex x))) :
          Tendsto (fun q : E × E × ℝ => ψ (f q.2) - q.1) (𝓝 0 ×ˢ l) (𝓝 (e x)) := by
        simpa [hψx] using (hψ.continuousAt.tendsto.comp
          (hf.comp (tendsto_snd (f := 𝓝 (0 : E))))).sub tendsto_fst
      filter_upwards [hrise, (h1 hs1).eventually hGψ, (h1 tendsto_fst).eventually hGψ]
        with q hq hq1 hq2
      rw [← hq1, ← hq2]
      exact hq
    have hρx : ContDiffAt ℝ 1 (ρ ∘ ex.symm) (ex x) :=
      ((contMDiffAt_iff.1 (hρ x)).2.contDiffAt (range_mem_nhds_isInteriorPoint hx)).of_le (by simp)
    obtain ⟨B, s, hs, hB⟩ := hρx.exists_lipschitzOnWith
    have hpos : 0 < η / (B * ‖u‖ + 1) := by positivity
    have hsmall := ((c.continuous.tendsto 0).comp ((hTF x hxρ).comp
      (tendsto_fst.prodMk (hy1.comp tendsto_snd)))).eventually (Metric.ball_mem_nhds _ hpos)
    filter_upwards [eventually_forall_mem_ball (P := fun t (q : E × ℝ) => κ' * q.2 ≤
        c (G (ψ (q.1 + q.2 • u) - t)) - c (G (ψ q.1 - t))) hrise', tendsto_snd.eventually
      ((hs1.eventually_mem hs).and (tendsto_fst.eventually_mem hs)), hsmall,
      tendsto_snd.eventually h0] with q h1 ⟨h2, h3⟩ h4 h0
    have h1 := hTm q.1 (ψ (q.2.1 + q.2.2 • u)) (ψ q.2.1) 1 (-1) {w | κ' * q.2.2 ≤ c w}
      (convex_halfSpace_ge c.isLinear _) (isClosed_le continuous_const c.continuous)
      (by simpa [← sub_eq_add_neg] using h1)
    have h5 := hB.dist_le_mul _ h2 _ h3
    rw [dist_eq_norm (q.2.1 + q.2.2 • u), add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg h0.le, Real.dist_eq] at h5
    have h6 : |c (T q.1 (e (ex.symm (q.2.1 + q.2.2 • u)))) - c (F (ex.symm (q.2.1 + q.2.2 • u)))| ≤
        η / (B * ‖u‖ + 1) := by
      simpa using h4.le
    have h7 := mul_le_mul h5 h6 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h7
    have h8 : B * (q.2.2 * ‖u‖) * (η / (B * ‖u‖ + 1)) ≤ η * q.2.2 := by
      rw [show B * (q.2.2 * ‖u‖) * (η / (B * ‖u‖ + 1)) =
        η * q.2.2 * ((B * ‖u‖) / (B * ‖u‖ + 1)) by ring]
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))
    have h9 := mul_le_mul_of_nonneg_left h1 (hρ0 (ex.symm q.2.1))
    have h10 := neg_abs_le ((ρ (ex.symm (q.2.1 + q.2.2 • u)) - ρ (ex.symm q.2.1)) *
      (c (T q.1 (e (ex.symm (q.2.1 + q.2.2 • u)))) - c (F (ex.symm (q.2.1 + q.2.2 • u)))))
    simp only [map_smul, map_sub, map_add, map_neg, smul_eq_mul, one_smul, neg_smul] at h9 ⊢
    simp only [ψ, ex, Function.comp_apply] at *
    linarith

/-- **Smoothing keeps growth**: a continuous function that is smooth outside a compact set in the
open set `U` of interior points is the limit of smooth functions with the same values outside a
compact set in `U`; they grow at almost the same rates where it is Lipschitz. -/
theorem exists_smoothing [T2Space M] [SigmaCompactSpace M] {K₀ U : Set M} (hK₀ : IsCompact K₀)
    (hU : IsOpen U) (hKU : K₀ ⊆ U) (hUI : U ⊆ I.interior M) (hF : Continuous F)
    (hs : ∀ x ∉ K₀, ContMDiffAt I 𝓘(ℝ, W) ∞ F x) :
    ∃ G : ℕ → M → W, (∀ n, ContMDiff I 𝓘(ℝ, W) ∞ (G n)) ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ n, ∀ x ∉ K, G n x = F x) ∧
      (∀ x, Tendsto (fun p : ℕ × M => G p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F x))) ∧
      ∀ x ∈ I.interior M, IsLipschitzAt I F x → ∀ (c : W →L[ℝ] ℝ) (u : E) (κ κ' : ℝ), κ' < κ →
        HasRateAt I (fun _ => c ∘ F) x u κ → HasRateAt I (fun n => c ∘ G n) x u κ' := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K₁, hK₁, hK₀₁, hK₁U⟩ := exists_compact_between hK₀ hU hKU
  have hN : ∀ x ∈ K₁, ∃ N, IsCompact N ∧ N ∈ 𝓝 x ∧ N ⊆ U ∧ N ⊆ (extChartAt I x).source :=
    fun x hx => by
      obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds
        (inter_mem (hU.mem_nhds (hK₁U hx)) (extChartAt_source_mem_nhds (I := I) x))
      exact ⟨N, hNc, hN, fun y hy => (hNs hy).1, fun y hy => (hNs hy).2⟩
  choose! N hNc hNx hNU hNs using hN
  obtain ⟨J, hJ, hJK⟩ := hK₁.elim_nhds_subcover (fun x => interior (N x))
    fun x hx => interior_mem_nhds.2 (hNx x hx)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK₁.isClosed
    (fun i : J => interior (N i)) (fun i => isOpen_interior)
    (by simpa only [iUnion_subtype] using hJK)
  have hρN : ∀ i : J, tsupport (ρ i) ⊆ N i := fun i => (hρ i).trans interior_subset
  choose D hD0 hDs hDt hDr using fun i : J => exists_localSmoothing (I := I) (x₀ := (i : M)) hF
    (ρ i).contMDiff (ρ.nonneg i)
    ((hNc i (hJ i i.2)).of_isClosed_subset (isClosed_tsupport _) (hρN i))
    ((hρN i).trans (hNs i (hJ i i.2))) ((hρN i).trans ((hNU i (hJ i i.2)).trans hUI))
  refine ⟨fun n x => F x + ∑ i, D i n x, fun n => ?_, ⟨⋃ i ∈ J, N i, iUnion₂_subset fun i hi =>
    hNU i (hJ i hi), J.isCompact_biUnion fun i hi => hNc i (hJ i hi), fun n x hx => ?_⟩,
    fun x => ?_, fun x hx hL c u κ κ' hκ hr => ?_⟩
  · have h1 : ContMDiff I 𝓘(ℝ, W) ∞ fun x => (1 - ∑ i, ρ i x) • F x := fun x => by
      by_cases hx : x ∈ K₀
      · refine contMDiffAt_const (c := (0 : W)).congr_of_eventuallyEq ?_
        filter_upwards [mem_interior_iff_mem_nhds.1 (hK₀₁ hx)] with y hy
        rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hy, sub_self, zero_smul]
      · exact (contMDiffAt_const.sub (contMDiffAt_finsetSum fun i _ => (ρ i).contMDiff x)).smul
          (hs x hx)
    refine (h1.add (contMDiff_finsetSum (t := Finset.univ) fun i _ => hDs i n)).congr fun x => ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib, sub_smul, one_smul, Finset.sum_smul]
    abel
  · exact (congrArg (F x + ·) (Finset.sum_eq_zero fun i _ => hD0 i n x fun h =>
      hx (mem_biUnion i.2 (hρN i h)))).trans (add_zero _)
  · simpa using (hF.continuousAt.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ))
      (g := 𝓝 x))).add (tendsto_finsetSum Finset.univ fun i _ => hDt i x)
  · have hη : 0 < (κ - κ') / 2 / (J.card + 1) := by have := sub_pos.2 hκ; positivity
    filter_upwards [eventually_all.2 fun i => hDr i x hx hL c u κ ((κ + κ') / 2) _ (by linarith)
      hη hr, hr, tendsto_snd.eventually
      (tendsto_snd.eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)))] with
      q hq hq' (h0 : 0 < q.2.2)
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hq i
    have h3 : ∑ i, ρ i ((extChartAt I x).symm q.2.1) ≤ 1 := by
      rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_le_one _
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
    simp only [Function.comp_apply, map_add, map_sum] at hq' ⊢
    have h4 : J.card * ((κ - κ') / 2 / (J.card + 1) * q.2.2) ≤ (κ - κ') / 2 * q.2.2 := by
      rw [show J.card * ((κ - κ') / 2 / (J.card + 1) * q.2.2) =
        (κ - κ') / 2 * q.2.2 * (J.card / (J.card + 1)) by ring]
      exact mul_le_of_le_one_right (mul_nonneg (by linarith) h0.le)
        (div_le_one_of_le₀ (by linarith) (by positivity))
    have h5 : 0 ≤ (κ - κ') / 2 * q.2.2 := mul_nonneg (by linarith) h0.le
    have h6 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 (show (κ + κ') / 2 * q.2.2 ≤
      c (F ((extChartAt I x).symm (q.2.1 + q.2.2 • u))) - c (F ((extChartAt I x).symm q.2.1)) by
        linarith))
    linarith

end Manifold
