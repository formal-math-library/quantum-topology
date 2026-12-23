/-
Limits in the Sobolev spaces of sections over a four-dimensional cobordism.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Sobolev limits in dimension four

Four derivatives in square mean bound the values of a function of four variables, by the fundamental
theorem of calculus along each coordinate.  So a Cauchy sequence in `L²₅` over compact parts
converges with its first derivatives, uniformly on compact parts.  A sequence that is Cauchy in a
weighted Sobolev space and tends to zero at every point tends to zero in the space, since the
derivative is a closable operator.

## Main results

* `FarTopology.Excision.SobolevLimits.exists_enorm_sq_le`: Sobolev's inequality.
* `FarTopology.Excision.SobolevLimits.exists_limit`: the limit of a Cauchy sequence in `L²₄`.
* `FarTopology.Excision.SobolevLimits.tendstoUniformlyOn`: uniform convergence of the first
  derivatives.
* `FarTopology.Excision.SobolevLimits.tendsto_lintegral_fderiv_zero`: the derivative is closable.
* `FarTopology.Excision.SobolevLimits.tendsto_normSq_zero`: convergence to zero with weights.
-/

noncomputable section

namespace FarTopology.Excision.SobolevLimits

open scoped Manifold ContDiff Topology
open Set Filter Function MeasureTheory InstantonWeb FurtherProofs.MonopoleKnot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a compact set the derivatives of a product with a fixed smooth function are bounded by the
derivatives of the other factor. -/
theorem exists_enorm_smul_sq_le {Ω K : Set (Coord 4)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (h : K ⊆ Ω) {ρ : Coord 4 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (k : ℕ) :
    ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω → ∀ j ≤ k, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => ρ y • v y) z‖ₑ ^ 2 ≤
        c * ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i v z‖ₑ ^ 2 := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i ρ z‖)
    (continuous_finsetSum _ fun i _ =>
      (hρ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).norm).continuousOn
  refine ⟨(2 ^ k * R.toNNReal) ^ 2 * (k + 1), fun v hv j hj z hz => ?_⟩
  have hR0 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i ρ z‖ ≤ R.toNNReal := fun i hi =>
    (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i ρ z‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans
        ((le_abs_self _).trans ((hR z hz).trans (Real.le_coe_toNNReal R)))
  set S := ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i v z‖
  have hS : ∀ i ≤ k, ‖iteratedFDeriv ℝ i v z‖ ≤ S := fun i hi =>
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i v z‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have h1 : ‖iteratedFDeriv ℝ j (fun y => ρ y • v y) z‖ ≤ 2 ^ k * R.toNNReal * S := by
    have h2 := norm_iteratedFDerivWithin_smul_le hρ.contDiffOn hv hΩ.uniqueDiffOn (h hz)
      (n := j) (by exact_mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ hΩ (h hz)] at h2
    refine h2.trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (R.toNNReal * S) :=
          Finset.sum_le_sum fun i hi => by
            rw [mul_assoc]
            have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            gcongr
            exacts [hR0 i (hi'.trans hj), hS _ ((Nat.sub_le _ _).trans hj)]
      _ = 2 ^ j * (R.toNNReal * S) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          norm_cast
      _ ≤ 2 ^ k * (R.toNNReal * S) := by
          gcongr
          norm_num
      _ = _ := (mul_assoc _ _ _).symm
  have h3 : ‖iteratedFDeriv ℝ j (fun y => ρ y • v y) z‖₊ ^ 2 ≤
      (2 ^ k * R.toNNReal) ^ 2 * (k + 1) *
        ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i v z‖₊ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    calc _ ≤ (2 ^ k * (R.toNNReal : ℝ) * S) ^ 2 := by gcongr
      _ = (2 ^ k * (R.toNNReal : ℝ)) ^ 2 * S ^ 2 := mul_pow _ _ _
      _ ≤ (2 ^ k * (R.toNNReal : ℝ)) ^ 2 * ((k + 1) *
          ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i v z‖ ^ 2) := by
          gcongr
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))
            (f := fun i => ‖iteratedFDeriv ℝ i v z‖)
      _ = _ := by rw [mul_assoc]
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h3

/-- The mixed derivatives along unit vectors are bounded by the full derivative. -/
theorem norm_mixedDeriv_le {κ : Type*} {b : κ → Coord 4} (hb : ∀ i, ‖b i‖ ≤ 1) {w : Coord 4 → F}
    (hw : ContDiff ℝ ∞ w) (l : List κ) (j : ℕ) (y : Coord 4) :
    ‖iteratedFDeriv ℝ j (mixedDeriv b l w) y‖ ≤ ‖iteratedFDeriv ℝ (j + l.length) w y‖ := by
  induction l generalizing j with
  | nil => simp [mixedDeriv]
  | cons i l ih =>
    have hg := contDiff_mixedDeriv (b := b) l hw
    calc _ ≤ ‖b i‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ (mixedDeriv b l w)) y‖ :=
          norm_iteratedFDeriv_clm_apply_const
            (hg.fderiv_right (m := ∞) (by simp)).contDiffAt (by exact_mod_cast le_top)
      _ ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) (mixedDeriv b l w) y‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          gcongr
          exact hb i
      _ ≤ _ := by
          rw [one_mul, List.length_cons, Nat.add_comm l.length, ← add_assoc]
          exact ih _

/-- A smooth function with compact support is bounded by the integral of its fourth derivative. -/
theorem enorm_le_lintegral_iteratedFDeriv {w : Coord 4 → F} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (z : Coord 4) : ‖w z‖ₑ ≤ ∫⁻ y, ‖iteratedFDeriv ℝ 4 w y‖ₑ := by
  have h := enorm_le_lintegral_mixedDeriv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis hw hc z
  rw [OrthonormalBasis.addHaar_eq_volume] at h
  refine h.trans (lintegral_mono fun y => ?_)
  have h1 := norm_mixedDeriv_le (b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    (fun i => by simp) hw Finset.univ.toList 0 y
  rw [norm_iteratedFDeriv_zero, Finset.length_toList, Finset.card_univ, Fintype.card_fin,
    zero_add] at h1
  exact enorm_le_iff_norm_le.2 h1

/-- The square of an integral over a set of finite measure. -/
theorem sq_setLIntegral_le {K : Set (Coord 4)} {f : Coord 4 → ENNReal}
    (hf : AEMeasurable f (volume.restrict K)) :
    (∫⁻ z in K, f z) ^ 2 ≤ volume K * ∫⁻ z in K, f z ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K) Real.HolderConjugate.two_two
    (aemeasurable_const (b := 1)) hf
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one, Measure.restrict_apply_univ]
    at h
  calc _ ≤ (volume K ^ (1 / 2 : ℝ) * (∫⁻ z in K, f z ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

/-- The norm without weight. -/
theorem normSq_zero (k : ℕ) (C : Set (Coord 4)) (v : Coord 4 → F) :
    normSq 0 k C v = ∑ j ∈ Finset.range (k + 1), ∫⁻ z in C, ‖iteratedFDeriv ℝ j v z‖ₑ ^ 2 := by
  simp [normSq]

/-- The derivatives of a smooth function on an open set are continuous. -/
theorem continuousOn_iteratedFDeriv {Ω : Set (Coord 4)} (hΩ : IsOpen Ω) {v : Coord 4 → F}
    (hv : ContDiffOn ℝ ∞ v Ω) (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j v) Ω :=
  (hv.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hΩ.uniqueDiffOn).congr
    fun _ hz => (iteratedFDerivWithin_of_isOpen j hΩ hz).symm

/-- A smooth function on an open set times a smooth function with support there. -/
theorem contDiff_smul {Ω : Set (Coord 4)} (hΩ : IsOpen Ω) {v : Coord 4 → F}
    (hv : ContDiffOn ℝ ∞ v Ω) {χ : Coord 4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (h : tsupport χ ⊆ Ω) :
    ContDiff ℝ ∞ fun y => χ y • v y :=
  contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hv.contDiffAt (hΩ.mem_nhds (h hz)))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      simp [hy]

/-- The norm of a product with a fixed smooth function. -/
theorem exists_normSq_smul_le {Ω K : Set (Coord 4)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (h : K ⊆ Ω) {ρ : Coord 4 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (k : ℕ) :
    ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω →
      normSq 0 k K (fun y => ρ y • v y) ≤ c * normSq 0 k K v := by
  obtain ⟨c, hc⟩ := exists_enorm_smul_sq_le (F := F) hΩ hK h hρ k
  refine ⟨(k + 1) * c, fun v hv => ?_⟩
  have hm (j : ℕ) : AEMeasurable (fun z => ‖iteratedFDeriv ℝ j v z‖ₑ ^ 2) (volume.restrict K) :=
    (((continuousOn_iteratedFDeriv hΩ hv j).mono h).enorm.aemeasurable
      hK.measurableSet).pow_const _
  rw [normSq_zero, normSq_zero, ← lintegral_finsetSum' _ fun j _ => hm j]
  calc _ ≤ ∑ _j ∈ Finset.range (k + 1),
        ∫⁻ z in K, c * ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i v z‖ₑ ^ 2 :=
        Finset.sum_le_sum fun j hj => setLIntegral_mono' hK.measurableSet fun z hz =>
          hc v hv j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) z hz
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          nsmul_eq_mul, ENNReal.coe_mul, mul_assoc]
        push_cast
        rfl

/-- **Sobolev's inequality in dimension four** on a set inside a compact set. -/
theorem exists_enorm_sq_le_normSq {Ω C K : Set (Coord 4)} (hΩ : IsOpen Ω) (hC : IsClosed C)
    (hK : IsCompact K) (hCK : C ⊆ interior K) (hKΩ : K ⊆ Ω) :
    ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω →
      ∀ z ∈ C, ‖v z‖ₑ ^ 2 ≤ c * normSq 0 4 K v := by
  obtain ⟨χ, hχ, -, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) 𝓘(ℝ, Coord 4)
    isOpen_interior hC hCK
  rw [contMDiff_iff_contDiff] at hχ
  have hχK : tsupport χ ⊆ K := closure_minimal (hs.trans_subset interior_subset) hK.isClosed
  obtain ⟨c, hc⟩ := exists_normSq_smul_le (F := F) hΩ hK hKΩ hχ 4
  refine ⟨(volume K).toNNReal * c, fun v hv z hz => ?_⟩
  have hw := contDiff_smul hΩ hv hχ (hχK.trans hKΩ)
  have hsupp : support (fun y => ‖iteratedFDeriv ℝ 4 (fun y => χ y • v y) y‖ₑ) ⊆ K := fun y hy =>
    hχK (closure_mono (support_smul_subset_left _ _)
      (support_iteratedFDeriv_subset 4 (enorm_ne_zero.1 hy)))
  calc ‖v z‖ₑ ^ 2 = ‖χ z • v z‖ₑ ^ 2 := by rw [(h1 z).1 hz, one_smul]
    _ ≤ (∫⁻ y, ‖iteratedFDeriv ℝ 4 (fun y => χ y • v y) y‖ₑ) ^ 2 := by
        gcongr
        exact enorm_le_lintegral_iteratedFDeriv hw
          (HasCompactSupport.smul_right
            (hK.of_isClosed_subset (isClosed_tsupport χ) hχK : HasCompactSupport χ)) z
    _ = (∫⁻ y in K, ‖iteratedFDeriv ℝ 4 (fun y => χ y • v y) y‖ₑ) ^ 2 := by
        rw [← lintegral_indicator hK.measurableSet, indicator_eq_self.2 hsupp]
    _ ≤ volume K * ∫⁻ y in K, ‖iteratedFDeriv ℝ 4 (fun y => χ y • v y) y‖ₑ ^ 2 :=
        sq_setLIntegral_le (contDiff_infty.1 hw 4).continuous_iteratedFDeriv'.enorm.aemeasurable
    _ ≤ volume K * normSq 0 4 K (fun y => χ y • v y) := by
        rw [normSq_zero, Finset.sum_range_succ _ 4]
        gcongr
        exact le_add_self
    _ ≤ volume K * (c * normSq 0 4 K v) := by
        gcongr
        exact hc v hv
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hK.measure_lt_top.ne, mul_assoc]

/-- The norm depends only on the values near the set. -/
theorem normSq_congr {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) (hC : MeasurableSet C) (h : C ⊆ Ω)
    {v w : Coord 4 → F} (hvw : EqOn v w Ω) (k : ℕ) : normSq 0 k C v = normSq 0 k C w := by
  rw [normSq_zero, normSq_zero]
  refine Finset.sum_congr rfl fun j _ => setLIntegral_congr_fun hC fun z hz => ?_
  rw [((hvw.eventuallyEq_of_mem (hΩ.mem_nhds (h hz))).iteratedFDeriv ℝ j).eq_of_nhds]

/-- The norm of the derivative. -/
theorem normSq_fderiv_le (k : ℕ) (C : Set (Coord 4)) (v : Coord 4 → F) :
    normSq 0 k C (fderiv ℝ v) ≤ normSq 0 (k + 1) C v := by
  have h (j : ℕ) (z : Coord 4) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ v) z‖ₑ = ‖iteratedFDeriv ℝ (j + 1) v z‖ₑ := by
    simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
    exact NNReal.eq norm_iteratedFDeriv_fderiv
  rw [normSq_zero, normSq_zero, Finset.sum_range_succ' _ (k + 1)]
  simp only [h]
  exact le_self_add

/-- **Sobolev's inequality in dimension four**, with four derivatives. -/
theorem exists_enorm_sq_le {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) (hC : IsCompact C) (h : C ⊆ Ω) :
    ∃ K ⊆ Ω, IsCompact K ∧ ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω →
      ∀ z ∈ C, ‖v z‖ₑ ^ 2 ≤ c * normSq 0 4 K v ∧ ‖fderiv ℝ v z‖ₑ ^ 2 ≤ c * normSq 0 5 K v := by
  obtain ⟨K, hK, hCK, hKΩ⟩ := exists_compact_between hC hΩ h
  obtain ⟨c, hc⟩ := exists_enorm_sq_le_normSq (F := F) hΩ hC.isClosed hK hCK hKΩ
  obtain ⟨d, hd⟩ := exists_enorm_sq_le_normSq (F := Coord 4 →L[ℝ] F) hΩ hC.isClosed hK hCK hKΩ
  refine ⟨K, hKΩ, hK, c + d, fun v hv z hz => ⟨(hc v hv z hz).trans ?_, (hd _ ?_ z hz).trans ?_⟩⟩
  · gcongr
    exact le_self_add
  · exact hv.fderiv_of_isOpen hΩ (by simp)
  · exact mul_le_mul' (by exact_mod_cast le_add_self) (normSq_fderiv_le 4 K v)

/-- Functions whose differences are small form a uniform Cauchy sequence. -/
theorem uniformCauchySeqOn_of_tendsto {G : Type*} [NormedAddCommGroup G] {C : Set (Coord 4)}
    {g : ℕ → Coord 4 → G} {a : ℕ × ℕ → ENNReal} {c : NNReal} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, ∀ z ∈ C, ‖g n.1 z - g n.2 z‖ₑ ^ 2 ≤ c * a n) : UniformCauchySeqOn g atTop C := by
  have ha' : Tendsto (fun n => c * a n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.coe_ne_top)
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
  have hε' : 0 < ENNReal.ofReal ε ^ 2 := ENNReal.pow_pos (ENNReal.ofReal_pos.2 hε) 2
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 (ha'.eventually_lt_const hε')
  refine ⟨N, fun m hm n hn z hz => ?_⟩
  have h1 : ‖g m z - g n z‖ₑ < ENNReal.ofReal ε := lt_of_not_ge fun h' =>
    ((h (m, n) z hz).trans_lt (hN m hm n hn)).not_ge (pow_le_pow_left' h' 2)
  rwa [← edist_eq_enorm_sub, edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at h1

/-- A sequence of smooth functions that is Cauchy in `L²₄` over compact parts is a uniform Cauchy
sequence there. -/
theorem uniformCauchySeqOn {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) (hC : IsCompact C) (h : C ⊆ Ω)
    {φ : ℕ → Coord 4 → F} (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω)
    (hc : ∀ C ⊆ Ω, IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq 0 4 C (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    UniformCauchySeqOn φ atTop C := by
  obtain ⟨K, hKΩ, hK, c, hb⟩ := exists_enorm_sq_le (F := F) hΩ hC h
  exact uniformCauchySeqOn_of_tendsto (hc K hKΩ hK) fun n z hz =>
    (hb _ ((hφ n.1).sub (hφ n.2)) z hz).1

/-- A Cauchy sequence of smooth functions in `L²₄` over compact parts has a limit at every point. -/
theorem exists_limit [CompleteSpace F] {Ω : Set (Coord 4)} (hΩ : IsOpen Ω)
    {φ : ℕ → Coord 4 → F} (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω)
    (hc : ∀ C ⊆ Ω, IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq 0 4 C (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    ∃ u : Coord 4 → F, ContinuousOn u Ω ∧
      ∀ C ⊆ Ω, IsCompact C → TendstoUniformlyOn φ u atTop C := by
  have hu : ∀ C ⊆ Ω, IsCompact C →
      TendstoUniformlyOn φ (fun z => limUnder atTop fun n => φ n z) atTop C := fun C hC hCc =>
    (uniformCauchySeqOn hΩ hCc hC hφ hc).tendstoUniformlyOn_of_tendsto fun z hz =>
      CauchySeq.tendsto_limUnder ((uniformCauchySeqOn hΩ hCc hC hφ hc).cauchySeq hz)
  exact ⟨_, ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 hu).continuousOn
    (Frequently.of_forall fun n => (hφ n).continuousOn), hu⟩

/-- A sequence of smooth functions that is Cauchy in `L²₅` over compact parts and tends to `u` at
every point does so with the first derivatives, uniformly on compact parts. -/
theorem tendstoUniformlyOn [CompleteSpace F] {Ω : Set (Coord 4)} (hΩ : IsOpen Ω)
    {φ : ℕ → Coord 4 → F} (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω) {u : Coord 4 → F}
    (hu : ∀ z ∈ Ω, Tendsto (fun n => φ n z) atTop (𝓝 (u z)))
    (hc : ∀ C ⊆ Ω, IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq 0 5 C (φ n.1 - φ n.2)) atTop (𝓝 0)) {C : Set (Coord 4)}
    (h : C ⊆ Ω) (hC : IsCompact C) :
    TendstoUniformlyOn φ u atTop C ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (φ n)) (fderiv ℝ u) atTop C := by
  have h4 : ∀ C ⊆ Ω, IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq 0 4 C (φ n.1 - φ n.2)) atTop (𝓝 0) := fun C hC hCc =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc C hC hCc)
      (fun _ => zero_le) fun n => by
        rw [normSq_zero, normSq_zero, Finset.sum_range_succ _ 5]
        exact le_self_add
  have hd : ∀ n, ContDiffOn ℝ ∞ (fderiv ℝ (φ n)) Ω := fun n => (hφ n).fderiv_of_isOpen hΩ (by simp)
  have h4' : ∀ C ⊆ Ω, IsCompact C → Tendsto
      (fun n : ℕ × ℕ => normSq 0 4 C (fderiv ℝ (φ n.1) - fderiv ℝ (φ n.2))) atTop (𝓝 0) :=
    fun C hC hCc => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc C hC hCc)
      (fun _ => zero_le) fun n => by
        refine (normSq_congr hΩ hCc.measurableSet hC (fun z hz => ?_) 4).trans_le
          (normSq_fderiv_le 4 C (φ n.1 - φ n.2))
        exact (fderiv_sub (((hφ n.1).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
          (((hφ n.2).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))).symm
  obtain ⟨g, -, hg⟩ := exists_limit hΩ hd h4'
  have hug : ∀ z ∈ Ω, fderiv ℝ u z = g z := fun z hz =>
    (hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 hg)
      (fun n x hx => (((hφ n).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
      hu hz).fderiv
  exact ⟨(uniformCauchySeqOn hΩ hC h hφ h4).tendstoUniformlyOn_of_tendsto fun z hz => hu z (h hz),
    (hg C h hC).congr_right fun z hz => (hug z (h hz)).symm⟩

/-- Cauchy sequences in square mean that tend to zero at almost every point. -/
theorem tendsto_lintegral_sq_zero {G : Type*} [NormedAddCommGroup G] {μ : Measure (Coord 4)}
    {g : ℕ → Coord 4 → G} (hm : ∀ n, AEStronglyMeasurable (g n) μ)
    (h0 : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ × ℕ => ∫⁻ z, ‖g n.1 z - g n.2 z‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ‖g n z‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 (hc.eventually_le_const hε)
  refine ⟨N, fun n hn => ?_⟩
  calc ∫⁻ z, ‖g n z‖ₑ ^ 2 ∂μ = ∫⁻ z, liminf (fun m => ‖g n z - g m z‖ₑ ^ 2) atTop ∂μ := by
        refine lintegral_congr_ae (h0.mono fun z hz => ?_)
        have h1 : Tendsto (fun m => ‖g n z - g m z‖ₑ ^ 2) atTop (𝓝 (‖g n z - 0‖ₑ ^ 2)) :=
          ((ENNReal.continuous_pow 2).tendsto _).comp (hz.const_sub _).enorm
        dsimp only
        rw [h1.liminf_eq, sub_zero]
    _ ≤ liminf (fun m => ∫⁻ z, ‖g n z - g m z‖ₑ ^ 2 ∂μ) atTop :=
        lintegral_liminf_le' fun m => ((hm n).sub (hm m)).enorm.pow_const 2
    _ ≤ ε := liminf_le_of_frequently_le'
        ((eventually_ge_atTop N).frequently.mono fun m hm => hN n hn m hm)

/-- Limits in square mean under the integral. -/
theorem tendsto_setIntegral_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure (Coord 4)} {a : Coord 4 → ℝ} (ha : MemLp a 2 μ)
    {g : ℕ → Coord 4 → G} {g₀ : Coord 4 → G} (hg : ∀ n, MemLp (g n) 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (h : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, a z • g n z ∂μ) atTop (𝓝 (∫ z, a z • g₀ z ∂μ)) := by
  refine tendsto_integral_of_L1' _ (ha.1.smul hg₀.1)
    (Eventually.of_forall fun n => (memLp_one_iff_integrable.1 ((hg n).smul ha))) ?_
  have h1 : Tendsto (fun n => eLpNorm a 2 μ * eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ha.2.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  refine le_trans (le_of_eq ?_)
    (eLpNorm_smul_le_mul_eLpNorm (r := 1) ((hg n).1.sub hg₀.1) ha.1)
  congr 1
  funext z
  simp [smul_sub]

/-- A sequence tends to zero if its squares do. -/
theorem tendsto_zero_of_sq {a : ℕ → ENNReal} (h : Tendsto (fun n => a n ^ 2) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const (ENNReal.pow_pos hε 2))
  exact ⟨N, fun n hn => le_of_lt (lt_of_not_ge fun h' =>
    (hN n hn).not_ge (pow_le_pow_left' h' 2))⟩

/-- The square of the norm in `L²`. -/
theorem eLpNorm_two_sq {G : Type*} [NormedAddCommGroup G] {μ : Measure (Coord 4)}
    (g : Coord 4 → G) : eLpNorm g 2 μ ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := 2) two_ne_zero
  norm_num at h
  exact_mod_cast h

/-- A continuous function on a compact set is square integrable. -/
theorem memLp_of_continuousOn {G : Type*} [NormedAddCommGroup G] {K : Set (Coord 4)}
    (hK : IsCompact K) {g : Coord 4 → G} (hg : ContinuousOn g K) :
    MemLp g 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hg
  exact MemLp.of_bound (hg.aestronglyMeasurable hK.measurableSet) R
    ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hR))

/-- A continuous function on an open set times a continuous function with compact support there. -/
theorem integrable_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Set (Coord 4)}
    {a : Coord 4 → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (h : tsupport a ⊆ Ω)
    {g : Coord 4 → G} (hg : ContinuousOn g Ω) : Integrable fun z => a z • g z :=
  (integrableOn_iff_integrable_of_support_subset
    ((support_smul_subset_left a g).trans (subset_tsupport a))).1
      ((ha.continuousOn.smul (hg.mono h)).integrableOn_compact hac.isCompact)

/-- Integration by parts on an open set. -/
theorem integral_smul_fderiv {Ω : Set (Coord 4)} (hΩ : IsOpen Ω) {w : Coord 4 → F}
    (hw : ContDiffOn ℝ ∞ w Ω) {η : Coord 4 → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h : tsupport η ⊆ Ω) (e : Coord 4) :
    ∫ z, η z • fderiv ℝ w z e = -∫ z, fderiv ℝ η z e • w z := by
  have hd : ContinuousOn (fun z => fderiv ℝ w z e) Ω :=
    (hw.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (integrable_smul ((hη.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
      (hc.fderiv_apply ℝ e) ?_ hw.continuousOn)
    (integrable_smul hη.continuous hc h hd)
    (integrable_smul hη.continuous hc h hw.continuousOn)
    (fun z _ => (hη.differentiable (by simp)).differentiableAt)
    fun z hz => (hw.contDiffAt (hΩ.mem_nhds (h hz))).differentiableAt (by simp)
  exact (tsupport_fderiv_apply_subset ℝ e).trans h

/-- **The derivative is a closable operator**: if smooth functions tend to zero in square mean and
their derivatives form a Cauchy sequence, over compact parts, then the derivatives tend to zero. -/
theorem tendsto_lintegral_fderiv_zero [CompleteSpace F] {Ω : Set (Coord 4)} (hΩ : IsOpen Ω)
    {w : ℕ → Coord 4 → F} (hw : ∀ n, ContDiffOn ℝ ∞ (w n) Ω)
    (h0 : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ z in K, ‖w n z‖ₑ ^ 2) atTop (𝓝 0))
    (hc : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n : ℕ × ℕ =>
      ∫⁻ z in K, ‖fderiv ℝ (w n.1) z - fderiv ℝ (w n.2) z‖ₑ ^ 2) atTop (𝓝 0))
    {K : Set (Coord 4)} (h : K ⊆ Ω) (hK : IsCompact K) :
    Tendsto (fun n => ∫⁻ z in K, ‖fderiv ℝ (w n) z‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ h
  have hD (n : ℕ) : ContinuousOn (fderiv ℝ (w n)) Ω :=
    ((hw n).fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn
  have hDL (n : ℕ) := memLp_of_continuousOn hL ((hD n).mono hLΩ)
  have hwL (n : ℕ) := memLp_of_continuousOn hL ((hw n).continuousOn.mono hLΩ)
  have hcau : CauchySeq fun n => (hDL n).toLp := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1
      ((hc L hLΩ hL).eventually_lt_const (ENNReal.pow_pos hε 2))
    refine ⟨N, fun m hm n hn => lt_of_not_ge fun h' => (hN m hm n hn).not_ge ?_⟩
    rw [Lp.edist_toLp_toLp] at h'
    exact (pow_le_pow_left' h' 2).trans_eq (eLpNorm_two_sq _)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  rw [← Lp.toLp_coeFn G (Lp.memLp G), Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at hG
  have : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.2 hL.measure_lt_top.ne
  have hG0 : ∀ᵐ z ∂volume.restrict L, z ∈ interior L → G z = 0 := by
    refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp G).integrable one_le_two).locallyIntegrable.locallyIntegrableOn _)
      fun η hη hηc hηL => ContinuousLinearMap.ext fun e => ?_
    have hηL' := hηL.trans interior_subset
    have h1 := tendsto_setIntegral_smul (memLp_of_continuousOn hL hη.continuous.continuousOn) hDL
      (Lp.memLp G) hG
    have hde : Continuous fun z => fderiv ℝ η z e :=
      (hη.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
    have h2 := (tendsto_setIntegral_smul (memLp_of_continuousOn hL hde.continuousOn) hwL
      (MemLp.zero (μ := volume.restrict L)) (tendsto_zero_of_sq (by
        simpa only [eLpNorm_two_sq, sub_zero] using h0 L hLΩ hL))).neg
    refine tendsto_nhds_unique
      (((ContinuousLinearMap.apply ℝ F e).continuous.tendsto _).comp h1) ?_
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero] at h2
    refine h2.congr fun n => ?_
    have h3 : ∫ z in L, fderiv ℝ η z e • w n z = ∫ z, fderiv ℝ η z e • w n z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h =>
          hz (hηL' (tsupport_fderiv_apply_subset ℝ e h)), zero_smul]
    have h4 : ∫ z in L, η z • fderiv ℝ (w n) z e = ∫ z, η z • fderiv ℝ (w n) z e :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hηL' h), zero_smul]
    rw [h3, ← integral_smul_fderiv hΩ (hw n) hη hηc (hηL'.trans hLΩ), ← h4]
    exact (ContinuousLinearMap.integral_apply
      (integrable_smul hη.continuous hηc (hηL'.trans hLΩ) (hD n)).integrableOn e).symm
  have h1 : Tendsto (fun n => ∫⁻ z in L, ‖(fderiv ℝ (w n) - ⇑G) z‖ₑ ^ 2) atTop (𝓝 0) := by
    have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp hG
    simpa only [comp_def, eLpNorm_two_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have hKL' := hKL.trans interior_subset
  calc ∫⁻ z in K, ‖fderiv ℝ (w n) z‖ₑ ^ 2 = ∫⁻ z in K, ‖(fderiv ℝ (w n) - ⇑G) z‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hKL' hG0,
          ae_restrict_mem hK.measurableSet] with z hz hzK
        rw [Pi.sub_apply, hz (hKL hzK), sub_zero]
    _ ≤ _ := lintegral_mono_set hKL'

/-- The difference of two derivatives. -/
theorem enorm_fderiv_iteratedFDeriv_sub {Ω : Set (Coord 4)} (hΩ : IsOpen Ω) {v w : Coord 4 → F}
    (hv : ContDiffOn ℝ ∞ v Ω) (hw : ContDiffOn ℝ ∞ w Ω) (j : ℕ) {z : Coord 4} (hz : z ∈ Ω) :
    ‖fderiv ℝ (iteratedFDeriv ℝ j v) z - fderiv ℝ (iteratedFDeriv ℝ j w) z‖ₑ =
      ‖iteratedFDeriv ℝ (j + 1) (v - w) z‖ₑ := by
  rw [iteratedFDeriv_sub_apply (contDiffAt_infty.1 (hv.contDiffAt (hΩ.mem_nhds hz)) (j + 1))
    (contDiffAt_infty.1 (hw.contDiffAt (hΩ.mem_nhds hz)) (j + 1)), iteratedFDeriv_succ_eq_comp_left,
    iteratedFDeriv_succ_eq_comp_left]
  simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
  refine NNReal.eq ?_
  have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Coord 4) F).symm.norm_map
    (fderiv ℝ (iteratedFDeriv ℝ j v) z - fderiv ℝ (iteratedFDeriv ℝ j w) z)
  rw [LinearIsometryEquiv.map_sub] at h
  exact h.symm

/-- Smooth functions which form a Cauchy sequence in `L²_k` over compact parts and tend to zero at
every point tend to zero with their derivatives. -/
theorem tendsto_lintegral_iteratedFDeriv_zero [CompleteSpace F] {Ω : Set (Coord 4)}
    (hΩ : IsOpen Ω) {φ : ℕ → Coord 4 → F} (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω)
    (hu : ∀ z ∈ Ω, Tendsto (fun n => φ n z) atTop (𝓝 0)) {k : ℕ}
    (hl : ∀ K ⊆ Ω, IsCompact K →
      Tendsto (fun n : ℕ × ℕ => normSq 0 k K (φ n.1 - φ n.2)) atTop (𝓝 0)) {j : ℕ} (hj : j ≤ k)
    {K : Set (Coord 4)} (h : K ⊆ Ω) (hK : IsCompact K) :
    Tendsto (fun n => ∫⁻ z in K, ‖iteratedFDeriv ℝ j (φ n) z‖ₑ ^ 2) atTop (𝓝 0) := by
  have hl' {j : ℕ} (hj : j ≤ k) {K : Set (Coord 4)} (h : K ⊆ Ω) (hK : IsCompact K) : Tendsto
      (fun n : ℕ × ℕ => ∫⁻ z in K, ‖iteratedFDeriv ℝ j (φ n.1 - φ n.2) z‖ₑ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hl K h hK)
      (fun _ => zero_le) fun n => by
        rw [normSq_zero]
        exact Finset.single_le_sum
          (f := fun j => ∫⁻ z in K, ‖iteratedFDeriv ℝ j (φ n.1 - φ n.2) z‖ₑ ^ 2)
          (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  induction j generalizing K with
  | zero =>
    have h0 (v : Coord 4 → F) (z : Coord 4) : ‖iteratedFDeriv ℝ 0 v z‖ₑ = ‖v z‖ₑ := by
      simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
      exact NNReal.eq norm_iteratedFDeriv_zero
    have h1 := hl' hj h hK
    simp only [h0] at h1 ⊢
    exact tendsto_lintegral_sq_zero
      (fun n => ((hφ n).continuousOn.mono h).aestronglyMeasurable hK.measurableSet)
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun z hz => hu z (h hz))) h1
  | succ j ih =>
    have h1 (v : Coord 4 → F) (z : Coord 4) :
        ‖iteratedFDeriv ℝ (j + 1) v z‖ₑ = ‖fderiv ℝ (iteratedFDeriv ℝ j v) z‖ₑ := by
      simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
      exact NNReal.eq norm_fderiv_iteratedFDeriv.symm
    simp only [h1]
    refine tendsto_lintegral_fderiv_zero hΩ (fun n z hz => (((hφ n).contDiffAt
      (hΩ.mem_nhds hz)).iteratedFDeriv_right (m := ∞) (by exact_mod_cast le_top)).contDiffWithinAt)
      (fun K h hK => ih (Nat.le_of_succ_le hj) h hK) (fun K h hK => ?_) h hK
    refine (hl' hj h hK).congr fun n => setLIntegral_congr_fun hK.measurableSet fun z hz => ?_
    rw [enorm_fderiv_iteratedFDeriv_sub hΩ (hφ n.1) (hφ n.2) j (h hz)]

/-- Convergence to zero over the compact parts of an open set of a sequence that is Cauchy over a
measurable subset. -/
theorem tendsto_setLIntegral_sq_zero {G : Type*} [NormedAddCommGroup G] {Ω C : Set (Coord 4)}
    (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : MeasurableSet C) {g : ℕ → Coord 4 → G}
    (hg : ∀ n, ContinuousOn (g n) Ω)
    (h0 : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ z in K, ‖g n z‖ₑ ^ 2) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ × ℕ => ∫⁻ z in C, ‖g n.1 z - g n.2 z‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z in C, ‖g n z‖ₑ ^ 2) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1
    (hc.eventually_le_const (ENNReal.half_pos hε.ne'))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨T, hTc, hTΩ, hTU, hTm⟩ := hΩ.exists_iUnion_isClosed
  set K : ℕ → Set (Coord 4) := fun i => T i ∩ Metric.closedBall 0 i
  have hK (i : ℕ) : IsCompact (K i) := (isCompact_closedBall _ _).inter_left (hTc i)
  have hKΩ (i : ℕ) : K i ⊆ Ω := inter_subset_left.trans (hTΩ i)
  have hKm : Monotone K := fun i j hij =>
    inter_subset_inter (hTm hij) (Metric.closedBall_subset_closedBall (by exact_mod_cast hij))
  have hCK : ⋃ i, C ∩ K i = C := by
    rw [← inter_iUnion]
    refine inter_eq_left.2 fun z hz => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hTU.symm.subset (h hz))
    obtain ⟨j, hj⟩ := exists_nat_ge ‖z‖
    exact mem_iUnion.2 ⟨max i j, hTm (le_max_left i j) hi, by
      rw [mem_closedBall_zero_iff]
      exact hj.trans (by exact_mod_cast le_max_right i j)⟩
  have h2 (m : ℕ) (z : Coord 4) :
      ‖g n z‖ₑ ^ 2 ≤ 2 * ‖g n z - g m z‖ₑ ^ 2 + 2 * ‖g m z‖ₑ ^ 2 := by
    have h3 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖g n z - g m z‖ₑ ‖g m z‖ₑ (p := 2)
      one_le_two
    norm_num at h3
    rw [← mul_add]
    refine le_trans ?_ h3
    gcongr
    simpa using enorm_add_le (g n z - g m z) (g m z)
  rw [← hCK, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun i j hij =>
    inter_subset_inter_right C (hKm hij))]
  refine iSup_le fun i => ?_
  have h3 : Tendsto (fun m => ε + 2 * ∫⁻ z in K i, ‖g m z‖ₑ ^ 2) atTop (𝓝 (ε + 2 * 0)) :=
    (ENNReal.Tendsto.const_mul (h0 _ (hKΩ i) (hK i)) (Or.inr ENNReal.ofNat_ne_top)).const_add ε
  rw [mul_zero, add_zero] at h3
  refine ge_of_tendsto h3 ((eventually_ge_atTop N).mono fun m hm => ?_)
  calc ∫⁻ z in C ∩ K i, ‖g n z‖ₑ ^ 2
      ≤ ∫⁻ z in C ∩ K i, (2 * ‖g n z - g m z‖ₑ ^ 2 + 2 * ‖g m z‖ₑ ^ 2) :=
        lintegral_mono fun z => h2 m z
    _ = 2 * (∫⁻ z in C ∩ K i, ‖g n z - g m z‖ₑ ^ 2) + 2 * ∫⁻ z in C ∩ K i, ‖g m z‖ₑ ^ 2 := by
        rw [lintegral_add_right', lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        exact ((((hg m).mono (inter_subset_right.trans (hKΩ i))).enorm.aemeasurable
          (hC.inter (hK i).measurableSet)).pow_const _).const_mul _
    _ ≤ 2 * (ε / 2) + 2 * ∫⁻ z in K i, ‖g m z‖ₑ ^ 2 := by
        gcongr
        · exact (lintegral_mono_set inter_subset_left).trans (hN n hn m hm)
        · exact inter_subset_right
    _ = _ := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- A sequence of smooth functions that is Cauchy in `exp (-ε t) L²_k` over `C` and tends to zero at
every point of an open set around `C` tends to zero in this space. -/
theorem tendsto_normSq_zero [CompleteSpace F] {ε : ℝ} {k : ℕ}
    {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : MeasurableSet C)
    {φ : ℕ → Coord 4 → F} (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω)
    (hu : ∀ z ∈ Ω, Tendsto (fun n => φ n z) atTop (𝓝 0))
    (hl : ∀ K ⊆ Ω, IsCompact K →
      Tendsto (fun n : ℕ × ℕ => normSq 0 k K (φ n.1 - φ n.2)) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ × ℕ => normSq ε k C (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    Tendsto (fun n => normSq ε k C (φ n)) atTop (𝓝 0) := by
  have hρ : ContDiff ℝ ∞ fun y : Coord 4 => Real.exp (ε * y 0) := by fun_prop
  set ψ : ℕ → Coord 4 → F := fun n y => Real.exp (ε * y 0) • φ n y
  have hψ (n : ℕ) : ContDiffOn ℝ ∞ (ψ n) Ω := hρ.contDiffOn.smul (hφ n)
  have hs (n m : ℕ) : ψ n - ψ m = fun y => Real.exp (ε * y 0) • (φ n - φ m) y :=
    funext fun y => (smul_sub _ _ _).symm
  have hψ0 (z : Coord 4) (hz : z ∈ Ω) : Tendsto (fun n => ψ n z) atTop (𝓝 0) := by
    simpa using (hu z hz).const_smul (Real.exp (ε * z 0))
  have hψl (K : Set (Coord 4)) (h : K ⊆ Ω) (hK : IsCompact K) :
      Tendsto (fun n : ℕ × ℕ => normSq 0 k K (ψ n.1 - ψ n.2)) atTop (𝓝 0) := by
    obtain ⟨c, hc⟩ := exists_normSq_smul_le (F := F) hΩ hK h hρ k
    have h1 := ENNReal.Tendsto.const_mul (a := c) (hl K h hK) (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    simp only [hs]
    exact hc _ ((hφ n.1).sub (hφ n.2))
  have key : ∀ j ∈ Finset.range (k + 1),
      Tendsto (fun n => ∫⁻ z in C, ‖iteratedFDeriv ℝ j (ψ n) z‖ₑ ^ 2) atTop (𝓝 0) := fun j hj => by
    refine tendsto_setLIntegral_sq_zero hΩ h hC (fun n => continuousOn_iteratedFDeriv hΩ (hψ n) j)
      (fun K h hK => tendsto_lintegral_iteratedFDeriv_zero hΩ hψ hψ0 hψl
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) h hK)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
        fun n => ?_)
    refine (setLIntegral_congr_fun hC fun z hz => ?_).trans_le (Finset.single_le_sum
      (f := fun j => ∫⁻ z in C,
        ‖iteratedFDeriv ℝ j (fun y => Real.exp (ε * y 0) • (φ n.1 - φ n.2) y) z‖ₑ ^ 2)
      (fun _ _ => zero_le) hj)
    rw [← hs, iteratedFDeriv_sub_apply
      (contDiffAt_infty.1 ((hψ n.1).contDiffAt (hΩ.mem_nhds (h hz))) j)
      (contDiffAt_infty.1 ((hψ n.2).contDiffAt (hΩ.mem_nhds (h hz))) j)]
  have h1 := tendsto_finsetSum _ key
  rw [Finset.sum_const_zero] at h1
  exact h1

end FarTopology.Excision.SobolevLimits

end
