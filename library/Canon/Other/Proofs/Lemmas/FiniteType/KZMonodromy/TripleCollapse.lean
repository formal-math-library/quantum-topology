import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.TriplePair

/-!
# The associator between the two collapses of three points

If `G` collapses the left pair of three neighbours and then the merged pair to `G''`, and `Y`
collapses the right pair first, to `Φ * G''` for the associator `Φ` of the two chords, then
`G = Y`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_merge merge_mem merge_isInfinitesimalBraidFamily)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {I : Submodule ℂ 𝔸} {N : ℕ} {T : Fin (n + 2) → Fin (n + 2) → 𝔸}
  (i : Fin n) (i₁ : Fin (n + 1)) (β : Fin (n + 1) → ℝ)

/-- The regular part seen by the middle point: that of the two chords and what the outer points
add, conjugated. -/
def tripleRegular (T : Fin (n + 2) → Fin (n + 2) → 𝔸) (D : 𝔸) (p : Fin n → ℝ) (ε u : ℝ) : 𝔸 :=
  kzRegular D u + logExp (-clusterChord (i.predAbove ∘ i₁.predAbove) T) ε *
    crossForm (i.predAbove ∘ i₁.predAbove) T
      (p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β u)
      (ε • tripleVelocity i₁ β) * logExp (clusterChord (i.predAbove ∘ i₁.predAbove) T) ε

/-- The triple configuration is a pair configuration. -/
theorem splitPair_tripleShape (p : Fin n → ℝ) (ε u : ℝ) :
    splitPair i₁ (p ∘ i.predAbove + ε • (tripleBase i + u • β)) (ε * u) =
      p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β u := by
  ext a
  simp [splitPair, tripleShape]
  ring

/-- With the pair closed the three points are a pair about a moved centre. -/
theorem splitPair_tripleBase (p : Fin n → ℝ) (ε : ℝ) :
    splitPair i (p + ε • Pi.single i (2 : ℝ)⁻¹) ε = p ∘ i.predAbove + ε • tripleBase i := by
  ext a
  simp only [splitPair, tripleBase, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Fin.ext_iff, splitDir_val, predAbove_val, Fin.val_succ]
  repeat' split_ifs
  all_goals first | (exfalso; omega) | ring

/-- The shape is continuous in the parameter. -/
theorem continuous_tripleShape : Continuous (tripleShape i i₁ β) :=
  continuous_pi fun _ => (continuous_const.add (continuous_id.mul continuous_const)).add
    (continuous_id.mul continuous_const)

/-- The triple configuration moves with constant velocity. -/
theorem hasDerivAt_tripleShape (p : Fin n → ℝ) (ε u : ℝ) :
    HasDerivAt (fun v => p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β v)
      (ε • tripleVelocity i₁ β) u := by
  refine (hasDerivAt_pi.2 fun a => ?_).const_add _
  refine ((((((hasDerivAt_id' u).mul_const (β (i₁.predAbove a))).const_add
    (tripleBase i (i₁.predAbove a))).add
      ((hasDerivAt_id' u).mul_const (splitDir i₁ a)))).const_mul ε).congr_deriv ?_
  simp [tripleVelocity]

variable [CompleteSpace 𝔸] {C D : 𝔸} {p : Fin n → ℝ}

/-- Gauges at the two scales of a shrinking triple: the power of the product of the scales splits.
-/
theorem logExp_two_scales {C C' : 𝔸} (h : Commute C C') {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    logExp (-C') ε * logExp (-C) (ε * u) = logExp (-C) u * logExp (-(C + C')) ε := by
  have hc : Commute (logExp (-C') ε) (logExp (-C) u) :=
    ((h.symm.neg_left.neg_right.smul_left _).smul_right _).exp
  have hsplit : logExp (-C) (ε * u) = logExp (-C) u * logExp (-C) ε := by
    rw [logExp, Real.log_mul hε.ne' hu.ne', Complex.ofReal_add, add_comm, exp_smul_add]
    rfl
  rw [hsplit, ← mul_assoc, hc.eq, mul_assoc, ← logExp_add h.symm.neg_left.neg_right,
    show -C' + -C = -(C + C') by abel]

omit [CompleteSpace 𝔸] in
/-- The cluster chord of the three points commutes with the chords inside. -/
theorem commute_logExp_poleCoeff (hC : Commute C (clusterChord (i.predAbove ∘ i₁.predAbove) T))
    (hD : Commute D (clusterChord (i.predAbove ∘ i₁.predAbove) T)) (ε u : ℝ) :
    Commute (logExp (-clusterChord (i.predAbove ∘ i₁.predAbove) T) ε)
      (poleCoeff C (kzRegular D) u) :=
  (((hC.symm.neg_left.smul_left _).exp_left).smul_right _).add_right
    (((hD.symm.neg_left.smul_left _).exp_left).smul_right _)

/-- The gauged solution along the shape solves the equation of the middle point. -/
theorem isSolutionOn_tripleRegular {G : (Fin (n + 2) → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 2)))
    (hC : Commute C (clusterChord (i.predAbove ∘ i₁.predAbove) T))
    (hD : Commute D (clusterChord (i.predAbove ∘ i₁.predAbove) T))
    (hinner : ∀ ε u : ℝ, ε ≠ 0 → innerForm (i.predAbove ∘ i₁.predAbove) T
      (p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β u) (ε • tripleVelocity i₁ β) =
        poleCoeff C (kzRegular D) u)
    {ε : ℝ} (hε : ε ≠ 0) {s : Set ℝ}
    (hs : ∀ u ∈ s, p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β u ∈
      orderedConfigs (n + 2)) :
    IsSolutionOn (poleCoeff C (tripleRegular i i₁ β T D p ε))
      (fun u => logExp (-clusterChord (i.predAbove ∘ i₁.predAbove) T) ε *
        G (p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β u)) s := by
  intro u hu
  refine (((hG _ (hs u hu)).comp_hasDerivAt u (hasDerivAt_tripleShape i i₁ β p ε u)).const_mul
    _).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  rw [configForm_eq_inner_add_cross (i.predAbove ∘ i₁.predAbove), hinner ε u hε, add_mul, mul_add,
    ← mul_assoc, (commute_logExp_poleCoeff i i₁ hC hD ε u).eq]
  simp only [tripleRegular, poleCoeff, add_mul, ← add_assoc, mul_assoc]
  rw [← mul_assoc (logExp (clusterChord (i.predAbove ∘ i₁.predAbove) T) ε), logExp_mul_neg, one_mul]

/-- As the three points shrink at a fixed shape, the gauged solution tends to the base solution of
the two chords times the second limit. -/
theorem tendsto_tripleShape (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) (hi₁ : pairChord i₁ T = C) (hDI : D ∈ I)
    (hD : Commute D (clusterChord (i.predAbove ∘ i₁.predAbove) T))
    (hord : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ a b, a < b →
      (i.predAbove ∘ i₁.predAbove) a = (i.predAbove ∘ i₁.predAbove) b →
        tripleShape i i₁ β u a < tripleShape i i₁ β u b)
    (hinner : ∀ ε u : ℝ, ε ≠ 0 → innerForm (i.predAbove ∘ i₁.predAbove) T
      (p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β u) (ε • tripleVelocity i₁ β) =
        poleCoeff C (kzRegular D) u)
    {G : (Fin (n + 2) → ℝ) → 𝔸} {G' : (Fin (n + 1) → ℝ) → 𝔸} {G'' : (Fin n → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 2)))
    (hG' : IsJointSolutionOn (configForm (merge i₁.predAbove T)) G' (orderedConfigs (n + 1)))
    (hG'' : IsJointSolutionOn (configForm (merge i.predAbove (merge i₁.predAbove T))) G''
      (orderedConfigs n))
    (h : IsCollapse i₁ T G G') (h' : IsCollapse i (merge i₁.predAbove T) G' G'')
    (hp : p ∈ orderedConfigs n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => logExp (-clusterChord (i.predAbove ∘ i₁.predAbove) T) ε *
      G (p ∘ (i.predAbove ∘ i₁.predAbove) + ε • tripleShape i i₁ β t)) (𝓝[>] 0)
      (𝓝 (kzBase C D t * G'' p)) := by
  set f := i.predAbove ∘ i₁.predAbove with hf_def
  set T' := merge i₁.predAbove T
  set C' := pairChord i T'
  have hT' : IsInfinitesimalBraidFamily T' := merge_isInfinitesimalBraidFamily hT _
  have hI' : ∀ a b, T' a b ∈ I := merge_mem hI _
  have hCI : C ∈ I := hi₁ ▸ hI _ _
  have hCC : Commute C C' := hi₁ ▸ commute_pairChord_merge i₁ hT _ _
  have hchord : clusterChord f T = C + C' := by
    rw [hf_def, clusterChord_comp, clusterChord_pair i₁ hT, clusterChord_pair i hT', hi₁]
  have hC : Commute C (clusterChord f T) := hchord ▸ (Commute.refl C).add_right hCC
  -- small triples lie in the cluster domain, the outer points bounded away
  set F : ℝ × ℝ → Fin (n + 2) → ℝ := fun z => p ∘ f + z.1 • tripleShape i i₁ β z.2
  have hF : Continuous F := continuous_const.add
    (continuous_fst.smul ((continuous_tripleShape i i₁ β).comp continuous_snd))
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, F (ε, u) ∈ clusterDomain f :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
      hF.continuousAt.eventually_mem (isOpen_clusterDomain.mem_nhds
        (by simpa [F] using comp_mem_clusterDomain (f := f) hp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ' := min (δ / 2) 1
  have hδ' : 0 < δ' := lt_min (half_pos hδ) one_pos
  have hmem : ∀ ε ∈ Icc 0 δ', ∀ u ∈ Icc (0 : ℝ) 1, F (ε, u) ∈ clusterDomain f := fun ε hε =>
    hball (by simp [abs_of_nonneg hε.1]; linarith [hε.2, min_le_left (δ / 2) 1])
  have hford : ∀ ε ∈ Ioc 0 δ', ∀ u ∈ Ioo (0 : ℝ) 1, F (ε, u) ∈ orderedConfigs (n + 2) := by
    intro ε hε u hu a b hab
    rcases (show Monotone f from (Fin.predAbove_right_monotone i).comp
      (Fin.predAbove_right_monotone i₁)) hab.le |>.lt_or_eq with hlt | heq
    · exact hmem ε (Ioc_subset_Icc_self hε) u (Ioo_subset_Icc_self hu) a b hlt
    · simp only [F, Pi.add_apply, Function.comp_apply, Pi.smul_apply, heq, add_lt_add_iff_left]
      exact mul_lt_mul_of_pos_left (hord u hu a b hab heq) hε.1
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := δ')).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    ((continuousOn_crossForm (T := T) (tripleVelocity i₁ β)).comp hF.continuousOn
      fun z hz => hmem z.1 hz.1 z.2 hz.2)
  obtain ⟨L, hL0, hL⟩ := hN.exists_norm_logConj_le (clusterChord_mem (g := f) hI)
  -- at each size the tangential solution times the limit of the closed pair
  set a : ℝ → 𝔸 := fun ε => logExp (-C') ε * G' (p ∘ i.predAbove + ε • tripleBase i)
  have hcross : ∀ ε u, crossForm f T (F (ε, u)) (ε • tripleVelocity i₁ β) =
      ε • crossForm f T (F (ε, u)) (tripleVelocity i₁ β) := fun ε u => by
    simp only [crossForm, crossSum]
    rw [smul_comm ε, Finset.smul_sum (r := ε)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp
    · rw [smul_smul]
      congr 1
      simp only [dlogSub, Pi.smul_apply, smul_eq_mul]
      ring
  have hRc : ∀ ε ∈ Ioc 0 δ', ContinuousOn (tripleRegular i i₁ β T D p ε) (Ico 0 1) := fun ε hε => by
    refine (continuousOn_kzRegular D).add ((continuousOn_const.mul ?_).mul continuousOn_const)
    exact (continuousOn_crossForm _).comp
      (hF.comp (Continuous.prodMk_right ε)).continuousOn fun u hu => hmem ε (Ioc_subset_Icc_self hε)
          u (Ico_subset_Icc_self hu)
  have hRm : ∀ ε u, tripleRegular i i₁ β T D p ε u ∈ I := fun ε u => by
    refine I.add_mem (kzRegular_mem hDI u) ?_
    have hc : crossForm f T (F (ε, u)) (ε • tripleVelocity i₁ β) ∈ I := crossSum_mem hI _
    simpa [logExp_neg_eq, logExp] using hN.exp_conj_mem (clusterChord_mem (g := f) hI)
      (-(Real.log ε : ℂ)) (Real.log ε : ℂ) hc
  have hlim0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (fun u => logExp (-C) u *
      (logExp (-clusterChord f T) ε * G (F (ε, u)))) (𝓝[>] 0) (𝓝 (a ε)) := by
    have hc : Continuous fun ε : ℝ => p ∘ i.predAbove + ε • tripleBase i :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hp' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • Pi.single i (2 : ℝ)⁻¹ ∈ orderedConfigs n ∧
        splitPair i (p + ε • Pi.single i (2 : ℝ)⁻¹) ε ∈ clusterDomain i.predAbove := by
      have hc' : Tendsto (fun ε : ℝ => (p + ε • Pi.single i (2 : ℝ)⁻¹, ε)) (𝓝 0) (𝓝 (p, 0)) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_id).tendsto'
          0 _ (by simp)
      refine (Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds
      · exact ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          (x := (0 : ℝ))).eventually_mem (isOpen_orderedConfigs.mem_nhds (by simpa using hp))
      · exact hc'.eventually (eventually_splitPair_mem i hp)
    filter_upwards [hp', self_mem_nhdsWithin] with ε hε hεpos
    have hεpos : 0 < ε := hεpos
    have hord' : p ∘ i.predAbove + ε • tripleBase i ∈ orderedConfigs (n + 1) :=
      splitPair_tripleBase i p ε ▸ splitPair_mem_orderedConfigs i hε.2 hεpos
    have hw : Tendsto (fun u => ε * u) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu =>
        mul_pos hεpos hu⟩
      exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have hcentre : Tendsto (fun u : ℝ => p ∘ i.predAbove + ε • (tripleBase i + u • β)) (𝓝[>] 0)
        (𝓝 (p ∘ i.predAbove + ε • tripleBase i)) :=
      ((show Continuous fun u : ℝ => p ∘ i.predAbove + ε • (tripleBase i + u • β) by fun_prop
        ).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine ((h.tendsto_moving i₁ hN hT hI hG hG' hord' hcentre hw).const_mul
      (logExp (-C') ε)).congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
    have hu : 0 < u := hu
    simp only [splitPair_tripleShape, hi₁, hchord, ← mul_assoc,
      logExp_two_scales hCC hεpos hu, F, f]
  have hex : ∀ ε, ∃ g, ε ∈ Ioc 0 δ' →
      IsTangentialSolution C (tripleRegular i i₁ β T D p ε) g 1 := fun ε => by
    by_cases hε : ε ∈ Ioc 0 δ'
    · obtain ⟨g, hg⟩ :=
        exists_isTangentialSolution hN one_pos hCI (hRc ε hε) fun u _ => hRm ε u
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose g hg using hex
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      logExp (-clusterChord f T) ε * G (F (ε, t)) = g ε t * a ε := by
    filter_upwards [hlim0, Ioc_mem_nhdsGT hδ'] with ε hlim hε
    have hsol := isSolutionOn_tripleRegular i i₁ β hG hC hD hinner hε.1.ne'
      (s := Ioo 0 1) fun u hu => hford ε hε u hu
    have hgl := (hg ε hε).2.mul_const (a ε)
    rw [one_mul] at hgl
    have := hsol.logGauge.eqOn hN.pow_eq_bot ((hg ε hε).1.mul_const (a ε)).logGauge
      (fun u _ => logConj_mem hN hCI (hRm ε u)) isOpen_Ioo isPreconnected_Ioo (l := 𝓝[>] 0)
      (Ioo_mem_nhdsGT one_pos) hlim (hgl.congr fun u => mul_assoc _ _ _) ht
    simpa [F, ← mul_assoc, logExp_mul_neg] using congrArg (logExp C t * ·) this
  have hg0 : Tendsto (fun ε => g ε t) (𝓝[>] 0) (𝓝 (kzBase C D t)) := by
    refine tendsto_tangential hN hCI (e := fun ε => L * max M 0 * Real.sqrt ε)
      (R := fun ε => tripleRegular i i₁ β T D p ε)
      (eventually_of_mem (Ioc_mem_nhdsGT hδ') fun ε hε => hg ε hε)
      (isTangentialSolution_kzBase hN hCI hDI) (continuousOn_kzRegular D) ht ht.2.le ?_ ?_
    · simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
        (L * max M 0)
    · filter_upwards [Ioc_mem_nhdsGT hδ'] with ε hε u hu
      rw [show tripleRegular i i₁ β T D p ε u - kzRegular D u =
        logExp (-clusterChord f T) ε * crossForm f T (F (ε, u)) (ε • tripleVelocity i₁ β) *
          logExp (clusterChord f T) ε by rw [tripleRegular, add_sub_cancel_left], logExp_neg_eq,
        hcross]
      refine (hL ε hε.1 (hε.2.trans (min_le_right _ _)) _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hε.1.le]
      calc L * (ε * ‖crossForm f T (F (ε, u)) (tripleVelocity i₁ β)‖) * ε ^ (-(1 / 2) : ℝ)
          ≤ L * (ε * max M 0) * ε ^ (-(1 / 2) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ((hM (ε, u) ⟨Ioc_subset_Icc_self hε,
                hu.1.le, hu.2.trans ht.2.le⟩).trans (le_max_left _ _)) hε.1.le) hL0)
              (Real.rpow_nonneg hε.1.le _)
        _ = L * max M 0 * Real.sqrt ε := by
            rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num,
              Real.rpow_add_one hε.1.ne']
            ring_nf
  have ha : Tendsto a (𝓝[>] 0) (𝓝 (G'' p)) := by
    have hcentre : Tendsto (fun ε : ℝ => p + ε • Pi.single i (2 : ℝ)⁻¹) (𝓝[>] 0) (𝓝 p) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    simp only [a, ← splitPair_tripleBase]
    exact h'.tendsto_moving i hN hT' hI' hG' hG'' hp hcentre tendsto_id
  exact (hg0.mul ha).congr' (heq.mono fun ε hε => hε.symm)

/-- Collapsing the left pair first differs from collapsing the right pair first by the
associator. -/
theorem eqOn_triple_collapse (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {G Y : (Fin (n + 2) → ℝ) → 𝔸}
    {G' Y' : (Fin (n + 1) → ℝ) → 𝔸} {G'' Y'' : (Fin n → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 2)))
    (hY : IsJointSolutionOn (configForm T) Y (orderedConfigs (n + 2)))
    (hG' : IsJointSolutionOn (configForm (merge i.castSucc.predAbove T)) G'
      (orderedConfigs (n + 1)))
    (hY' : IsJointSolutionOn (configForm (merge i.succ.predAbove T)) Y' (orderedConfigs (n + 1)))
    (hG'' : IsJointSolutionOn (configForm (merge i.predAbove (merge i.castSucc.predAbove T))) G''
      (orderedConfigs n))
    (hY'' : IsJointSolutionOn (configForm (merge i.predAbove (merge i.succ.predAbove T))) Y''
      (orderedConfigs n))
    (cG : IsCollapse i.castSucc T G G') (cG' : IsCollapse i (merge i.castSucc.predAbove T) G' G'')
    (cY : IsCollapse i.succ T Y Y') (cY' : IsCollapse i (merge i.succ.predAbove T) Y' Y'')
    (hp : p ∈ orderedConfigs n)
    (hrel : Y'' p = phi (pairChord i.castSucc T) (pairChord i.succ T) * G'' p) :
    EqOn G Y (orderedConfigs (n + 2)) := by
  set A := pairChord i.castSucc T
  set B := pairChord i.succ T
  have hff := predAbove_triple i
  have hTotA : Commute A (clusterChord (i.predAbove ∘ i.castSucc.predAbove) T) := by
    rw [clusterChord_comp, clusterChord_pair _ hT,
      clusterChord_pair _ (merge_isInfinitesimalBraidFamily hT _)]
    exact (Commute.refl A).add_right (commute_pairChord_merge _ hT _ _)
  have hTotB : Commute B (clusterChord (i.predAbove ∘ i.castSucc.predAbove) T) := by
    rw [hff, clusterChord_comp, clusterChord_pair _ hT,
      clusterChord_pair _ (merge_isInfinitesimalBraidFamily hT _)]
    exact (Commute.refl B).add_right (commute_pairChord_merge _ hT _ _)
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hA : A ∈ I := hI _ _
  have hB : B ∈ I := hI _ _
  have l₁ := tendsto_tripleShape i i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹) hN hT hI rfl hB hTotB
    (fun u hu => tripleShape_lt_of_left i hu) (p := p)
    (fun ε u hε => innerForm_tripleVelocity_left hT i p hε) hG hG' hG'' cG cG' hp ht
  have l₂ := tendsto_tripleShape i i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹)) hN hT hI rfl hA
    (hff ▸ hTotA) (fun u hu => tripleShape_lt_of_right i hu) (p := p)
    (fun ε u hε => innerForm_tripleVelocity_right hT i p hε) hY hY' hY'' cY cY' hp ht
  rw [← hff, ← tripleShape_half, hrel, ← mul_assoc] at l₂
  have hphi : kzBase B A (1 / 2) * phi A B = kzBase A B (1 / 2) := by
    rw [kzBase_eq_reflect_mul_phi hN hA hB ht]
    norm_num
  rw [hphi] at l₂
  have hD : IsJointSolutionOn (configForm T) (fun x => G x - Y x) (orderedConfigs (n + 2)) :=
    fun x hx => ((hG x hx).sub (hY x hx)).congr_fderiv (by ext v; simp)
  intro x hx
  exact sub_eq_zero.1 (eqOn_zero_of_tendsto_ray hN hT hI hD
    ((Fin.predAbove_right_monotone i).comp (Fin.predAbove_right_monotone i.castSucc))
    (tripleShape_lt_of_left i ht) hp (by simpa [A, ← mul_sub] using l₁.sub l₂) hx)

end Canon.NilpotentODE
