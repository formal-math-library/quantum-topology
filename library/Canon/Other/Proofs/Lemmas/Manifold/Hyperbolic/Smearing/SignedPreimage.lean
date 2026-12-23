import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Degree

/-!
# The pairing of a proper map on measurable sets

The measures pushed forward by a proper map of an open cone with the positive and with the negative
part of its Jacobian differ by the degree times Lebesgue measure, as they do on test functions. So
over a measurable set of finite volume the integral of the Jacobian on the preimage is the degree
times the volume.

## Main results

* `Canon.IsProperConeMap.setIntegral_det_preimage`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Manifold

namespace Canon

variable {U : Set (Fin 4 → ℝ)}

/-- Two measures finite on the compact subsets of an open set that give each of them the same mass
agree on its measurable subsets. -/
theorem measure_eq_of_forall_isCompact {μ ν : Measure (Fin 4 → ℝ)} (hU : IsOpen U)
    (hfin : ∀ K ⊆ U, IsCompact K → μ K ≠ ⊤) (h : ∀ K ⊆ U, IsCompact K → μ K = ν K) {N :
        Set (Fin 4 → ℝ)}
    (hN : MeasurableSet N) (hNU : N ⊆ U) : μ N = ν N := by
  -- an exhaustion by compact sets
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  set E := CompactExhaustion.choice U
  set F : ℕ → Set (Fin 4 → ℝ) := fun n => Subtype.val '' E n
  have hFc : ∀ n, IsCompact (F n) := fun n => (E.isCompact n).image continuous_subtype_val
  have hFU : ∀ n, F n ⊆ U := fun n x ⟨y, _, hy⟩ => hy ▸ y.2
  have hmono : Monotone fun n => N ∩ F n := fun m n hmn =>
    inter_subset_inter_right _ (image_mono (E.subset hmn))
  have hcover : N = ⋃ n, N ∩ F n := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => inter_subset_left)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (E.iUnion_eq.symm ▸ mem_univ (⟨x, hNU hx⟩ : U))
    exact mem_iUnion.2 ⟨n, hx, ⟨x, hNU hx⟩, hn, rfl⟩
  have hrestrict : ∀ n, μ.restrict (F n) = ν.restrict (F n) := fun n => by
    have : IsFiniteMeasure (μ.restrict (F n)) :=
      isFiniteMeasure_restrict.2 (hfin _ (hFU n) (hFc n))
    refine ext_of_generate_finite {s : Set (Fin 4 → ℝ) | IsClosed s}
      (by rw [BorelSpace.measurable_eq (α := (Fin 4 → ℝ)), borel_eq_generateFrom_isClosed])
      (fun s hs t ht _ => hs.inter ht) (fun s hs => ?_) ?_
    · rw [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet]
      exact h _ (inter_subset_right.trans (hFU n)) ((hFc n).inter_left hs)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact h _ (hFU n) (hFc n)
  rw [hcover, hmono.measure_iUnion, hmono.measure_iUnion]
  refine iSup_congr fun n => ?_
  rw [← Measure.restrict_apply hN, hrestrict n, Measure.restrict_apply hN]

namespace IsProperConeMap

variable {H : (Fin 4 → ℝ) → Fin 4 → ℝ} (hU : IsOpenCone U) (hH : IsProperConeMap U H)

include hU hH

/-- The integral of the Jacobian over the preimage of a measurable set is the degree times its
volume. -/
theorem setIntegral_det_preimage {k : ℝ}
    (hk : ∀ η : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
      pullbackIntegral U H η = k * ∫ y, η y)
    {N : Set (Fin 4 → ℝ)} (hN : MeasurableSet N) (hNU : N ⊆ U) (hNv : volume N ≠ ⊤)
    (hint : IntegrableOn (fun x => (fderiv ℝ H x).det) (U ∩ H ⁻¹' N)) :
    ∫ x in U ∩ H ⁻¹' N, (fderiv ℝ H x).det = k * (volume N).toReal := by
  classical
  set J : (Fin 4 → ℝ) → ℝ := fun x => (fderiv ℝ H x).det
  set H₁ : (Fin 4 → ℝ) → Fin 4 → ℝ := U.piecewise H id
  have hU' : MeasurableSet U := hU.isOpen.measurableSet
  have hH₁ : Measurable H₁ :=
    hH.contDiffOn.continuousOn.measurable_piecewise continuous_id.continuousOn hU'
  have hJm : Measurable (U.piecewise J fun _ => 0) :=
    (hH.continuousOn_det hU).measurable_piecewise continuousOn_const hU'
  set w : Bool → (Fin 4 → ℝ) → ℝ≥0∞ := fun s x =>
    ENNReal.ofReal (if s then U.piecewise J (fun _ => 0) x else -U.piecewise J (fun _ => 0) x)
  have hw : ∀ s, Measurable (w s) := fun s => by
    cases s <;> exact ENNReal.measurable_ofReal.comp (by first | exact hJm | exact hJm.neg)
  set μ : Bool → Measure (Fin 4 → ℝ) := fun s => ((volume.restrict U).withDensity (w s)).map H₁
  have hμ : ∀ s, ∀ M : Set (Fin 4 → ℝ), MeasurableSet M → μ s M = ∫⁻ x in U ∩ H ⁻¹' M, w s x := by
    intro s M hM
    rw [Measure.map_apply hH₁ hM, withDensity_apply _ (hH₁ hM),
      Measure.restrict_restrict (hH₁ hM), Set.inter_comm]
    congr 2
    ext x
    by_cases hx : x ∈ U <;> simp [H₁, hx]
  have hμfin : ∀ s, ∀ K ⊆ U, IsCompact K → μ s K ≠ ⊤ := by
    intro s K hKU hK
    obtain ⟨K', hK'U, hK', hp⟩ := hH.exists_compact K hKU hK
    obtain ⟨A, hA⟩ := hK'.exists_bound_of_continuousOn ((hH.continuousOn_det hU).mono hK'U)
    rw [hμ s K hK.measurableSet]
    refine ((lintegral_mono_set fun x hx => hp x hx.1 hx.2).trans_lt ?_).ne
    refine (setLIntegral_mono' hK'.measurableSet (g := fun _ => ENNReal.ofReal A)
      fun x hx => ?_).trans_lt ?_
    · simp only [w, Set.piecewise_eq_of_mem _ _ _ (hK'U hx)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hA x hx))
      rw [Real.norm_eq_abs]
      cases s
      · exact neg_le_abs _
      · exact le_abs_self _
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK'.measure_lt_top
  set νp : Measure (Fin 4 → ℝ) := μ true + ENNReal.ofReal (-k) • volume
  set νm : Measure (Fin 4 → ℝ) := μ false + ENNReal.ofReal k • volume
  have hνfin : ∀ K ⊆ U, IsCompact K → νp K ≠ ⊤ ∧ νm K ≠ ⊤ := fun K hKU hK => by
    refine ⟨?_, ?_⟩ <;> simp only [νp, νm, Measure.add_apply, Measure.smul_apply, smul_eq_mul] <;>
      exact ENNReal.add_ne_top.2
        ⟨hμfin _ K hKU hK, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne⟩
  have hcompact : ∀ K ⊆ U, IsCompact K → νp K = νm K := by
    intro K hKU hK
    obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU.isOpen hKU
    choose φ N' hφ hN' hKN' hφ1 hφs hφr using fun n : ℕ => exists_cutoff_of_isCompact (E :=
        (Fin 4 → ℝ)) hK
      (isOpen_interior.inter (Metric.isOpen_thickening (δ := ((n : ℝ) + 1)⁻¹) (E := K)))
      (subset_inter hKL (Metric.self_subset_thickening (by positivity) K))
    have hφd : ∀ n, ContDiff ℝ ∞ (φ n) := fun n => contMDiff_iff_contDiff.1 (hφ n)
    have hφc : ∀ n, HasCompactSupport (φ n) := fun n => hL.of_isClosed_subset (isClosed_tsupport _)
      ((hφs n).trans (inter_subset_left.trans interior_subset))
    have hφL : ∀ n, ∀ x ∉ L, φ n x = 0 := fun n x hx => image_eq_zero_of_notMem_tsupport
      fun h => hx (interior_subset (hφs n h).1)
    have hlim : ∀ (ν : Measure (Fin 4 → ℝ)), ν L ≠ ⊤ →
        Tendsto (fun n => ∫ x, φ n x ∂ν) atTop (𝓝 (ν K).toReal) := fun ν hν => by
      rw [← show ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂ν = (ν K).toReal from by
        rw [integral_indicator_const (μ := ν) (1 : ℝ) hK.measurableSet]; simp [Measure.real]]
      refine tendsto_integral_of_dominated_convergence (L.indicator fun _ => (1 : ℝ))
        (fun n => (hφd n).continuous.aestronglyMeasurable)
        ((integrableOn_const hν).integrable_indicator hL.measurableSet)
        (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
      · by_cases hx : x ∈ L
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hφr n x).1]
          exact (hφr n x).2
        · simp [hφL n x hx, hx]
      · by_cases hx : x ∈ K
        · simp [Set.indicator_of_mem hx, fun n => hφ1 n x (hKN' n hx)]
        · rcases K.eq_empty_or_nonempty with rfl | hne
          · refine tendsto_const_nhds.congr fun n => ?_
            rw [Set.indicator_empty]
            exact (image_eq_zero_of_notMem_tsupport fun h => by
              simpa [Metric.thickening_empty] using (hφs n h).2).symm
          rw [Set.indicator_of_notMem hx]
          have hd : 0 < Metric.infDist x K := (hK.isClosed.notMem_iff_infDist_pos hne).1 hx
          obtain ⟨m, hm⟩ := exists_nat_gt (Metric.infDist x K)⁻¹
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop m] with n hn
          refine (image_eq_zero_of_notMem_tsupport fun h => ?_).symm
          have h1 := Metric.mem_thickening_iff.1 (hφs n h).2
          obtain ⟨z, hz, hzd⟩ := h1
          have h2 := (Metric.infDist_le_dist_of_mem hz).trans_lt hzd
          rw [lt_inv_comm₀ hd (by positivity)] at h2
          linarith [show (m : ℝ) ≤ n by exact_mod_cast hn]
    have hpair : ∀ n, ∫ x, φ n x ∂νp = ∫ x, φ n x ∂νm := by
      intro n
      have hsU : tsupport (φ n) ⊆ U :=
        (hφs n).trans (inter_subset_left.trans (interior_subset.trans hLU))
      obtain ⟨K', -, -, -, hJφ, -⟩ := hH.exists_integrableOn hU (hφd n).continuous (hφc n) hsU
      have hμint : ∀ s, Integrable (φ n) (μ s) ∧ ∫ x, φ n x ∂μ s =
          ∫ x in U, max (if s then J x else -J x) 0 * φ n (H x) := by
        intro s
        refine ⟨(integrableOn_iff_integrable_of_support_subset (s := L)
          (Function.support_subset_iff'.2 (hφL n))).1 ?_, ?_⟩
        · exact IntegrableOn.of_bound (hμfin s L hLU hL).lt_top
            (hφd n).continuous.aestronglyMeasurable 1
            (.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hφr n x).1]; exact (hφr n x).2)
        · rw [integral_map hH₁.aemeasurable (hφd n).continuous.aestronglyMeasurable,
            integral_withDensity_eq_integral_toReal_smul (hw s)
              (.of_forall fun x => ENNReal.ofReal_lt_top)]
          refine setIntegral_congr_fun hU' fun x hx => ?_
          simp [w, H₁, hx, ENNReal.toReal_ofReal']
      have hvint : Integrable (φ n) volume :=
        (hφd n).continuous.integrable_of_hasCompactSupport (hφc n)
      rw [integral_add_measure (hμint true).1 (hvint.smul_measure ENNReal.ofReal_ne_top),
        integral_add_measure (hμint false).1 (hvint.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, (hμint true).2, (hμint false).2,
        ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', smul_eq_mul, smul_eq_mul]
      have hsplit : (∫ x in U, max (J x) 0 * φ n (H x)) - ∫ x in U, max (-J x) 0 * φ n (H x) =
          k * ∫ y, φ n y := by
        rw [← hk _ (hφd n) (hφc n) hsU, pullbackIntegral, ← integral_sub]
        · refine setIntegral_congr_fun hU' fun x _ => ?_
          rw [← sub_mul]
          congr 1
          simp only [J]
          rcases le_total (fderiv ℝ H x).det 0 with h | h
          · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
          · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
        all_goals
          have hφH : ContinuousOn (fun x => φ n (H x)) U :=
            (hφd n).continuous.comp_continuousOn hH.contDiffOn.continuousOn
          refine Integrable.mono' hJφ.norm ?_ (.of_forall fun x => ?_)
          · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ hφH) hU'
            first
            | exact continuous_max.comp_continuousOn
                ((hH.continuousOn_det hU).prodMk continuousOn_const)
            | exact continuous_max.comp_continuousOn
                ((hH.continuousOn_det hU).neg.prodMk continuousOn_const)
          · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [abs_of_nonneg (le_max_right _ _)]
            first
            | exact max_le (le_abs_self _) (abs_nonneg _)
            | exact max_le (neg_le_abs _) (abs_nonneg _)
      simp only [Bool.false_eq_true, if_true, if_false]
      rcases le_total k 0 with h | h <;>
        simp [h] at hsplit ⊢ <;> linarith
    exact (ENNReal.toReal_eq_toReal_iff' (hνfin K hKU hK).1 (hνfin K hKU hK).2).1
      (tendsto_nhds_unique (hlim νp (hνfin L hLU hL).1)
        ((tendsto_congr hpair).2 (hlim νm (hνfin L hLU hL).2)))
  have hmain := measure_eq_of_forall_isCompact hU.isOpen (fun K hKU hK => (hνfin K hKU hK).1)
    hcompact hN hNU
  have hset : MeasurableSet (U ∩ H ⁻¹' N) := by
    have : U ∩ H ⁻¹' N = U ∩ H₁ ⁻¹' N := by ext x; simp +contextual [H₁]
    rw [this]
    exact hU'.inter (hH₁ hN)
  have hval : ∀ s : Bool, μ s N = ∫⁻ x in U ∩ H ⁻¹' N, ENNReal.ofReal (if s then J x else -J x) :=
    fun s => (hμ s N hN).trans (setLIntegral_congr_fun hset fun x hx => by simp [w, hx.1])
  have hfinN : ∀ s : Bool, ∫⁻ x in U ∩ H ⁻¹' N, ENNReal.ofReal (if s then J x else -J x) ≠ ⊤ :=
      fun s =>
    (((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
      cases s
      · exact neg_le_abs _
      · exact le_abs_self _)).trans_eq (lintegral_congr fun x => ofReal_norm (J x))
        ).trans_lt hint.2).ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  simp only [νp, νm, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hval] at hmain
  have hp := hfinN true
  have hm := hfinN false
  simp only [Bool.false_eq_true, if_true, if_false] at hp hm hmain
  have h := congrArg ENNReal.toReal hmain
  rw [ENNReal.toReal_add hp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNv),
    ENNReal.toReal_add hm (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNv),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h
  have hkk : max k 0 - max (-k) 0 = k := by
    rcases le_total k 0 with h | h <;> simp [h]
  rw [← hkk]
  linarith

end IsProperConeMap

end Canon

end
