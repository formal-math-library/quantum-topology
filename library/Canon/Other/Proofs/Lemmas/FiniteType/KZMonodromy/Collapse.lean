import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ClusterForm
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ContinuousDependence
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Phi

/-!
# Solutions collapsing a pair of neighbouring points

Let the neighbours `i, i + 1` of `n + 1` points have chord `C`. A solution `G` of the KZ form
collapses to a solution `G'` of the merged family on `n` points if `w ^ (-C) G` tends to `G'` as
the distance `w` of the pair tends to zero about any centre. Each `G'` is the collapse of exactly
one `G`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge)

variable {n : ℕ} (i : Fin n)

/-- The velocity with which the pair at `i` opens about its midpoint. -/
def splitDir : Fin (n + 1) → ℝ :=
  Pi.single i.succ (2 : ℝ)⁻¹ - Pi.single i.castSucc (2 : ℝ)⁻¹

/-- The configuration in which the pair at `i` has midpoint `p i` and distance `w`. -/
def splitPair (p : Fin n → ℝ) (w : ℝ) : Fin (n + 1) → ℝ :=
  p ∘ i.predAbove + w • splitDir i

/-- The left point of the pair goes to the merged point. -/
theorem predAbove_castSucc_pair : i.predAbove i.castSucc = i :=
  Fin.predAbove_castSucc_of_le _ _ le_rfl

/-- The right point of the pair goes to the merged point. -/
theorem predAbove_succ_pair : i.predAbove i.succ = i :=
  Fin.predAbove_succ_of_le _ _ le_rfl

/-- Two points in one cluster are the same or form the pair. -/
theorem eq_pair_of_predAbove_eq {a b : Fin (n + 1)} (h : i.predAbove a = i.predAbove b)
    (hab : a < b) : a = i.castSucc ∧ b = i.succ := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc] at h
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs at h <;> simp only [Fin.ext_iff, Fin.val_pred, Fin.coe_castPred] at h <;>
    simp only [Fin.lt_def] at hab <;> omega

/-- The left point of the pair moves left at half speed. -/
theorem splitDir_castSucc : splitDir i i.castSucc = -(2 : ℝ)⁻¹ := by
  simp [splitDir, (Fin.castSucc_lt_succ (i := i)).ne]

/-- The right point of the pair moves right at half speed. -/
theorem splitDir_succ : splitDir i i.succ = (2 : ℝ)⁻¹ := by
  simp [splitDir, (Fin.castSucc_lt_succ (i := i)).ne']

/-- At distance zero the pair is collapsed. -/
theorem splitPair_zero (p : Fin n → ℝ) : splitPair i p 0 = p ∘ i.predAbove := by
  simp [splitPair]

/-- The pair has distance `w`. -/
theorem splitPair_succ_sub (p : Fin n → ℝ) (w : ℝ) :
    splitPair i p w i.succ - splitPair i p w i.castSucc = w := by
  simp only [splitPair, Pi.add_apply, Function.comp_apply, predAbove_castSucc_pair,
    predAbove_succ_pair, Pi.smul_apply, smul_eq_mul, splitDir_castSucc, splitDir_succ]
  ring

/-- In the cluster domain only the order of the pair is left to check. -/
theorem mem_orderedConfigs_of_pair {x : Fin (n + 1) → ℝ} (hx : x ∈ clusterDomain i.predAbove)
    (h : x i.castSucc < x i.succ) : x ∈ orderedConfigs (n + 1) := by
  intro a b hab
  rcases (Fin.predAbove_right_monotone i hab.le).lt_or_eq with hlt | heq
  · exact hx a b hlt
  · obtain ⟨rfl, rfl⟩ := eq_pair_of_predAbove_eq i heq hab
    exact h

/-- A pair at positive distance gives an ordered configuration. -/
theorem splitPair_mem_orderedConfigs {p : Fin n → ℝ} {w : ℝ}
    (h : splitPair i p w ∈ clusterDomain i.predAbove) (hw : 0 < w) :
    splitPair i p w ∈ orderedConfigs (n + 1) :=
  mem_orderedConfigs_of_pair i h (sub_pos.1 (by rw [splitPair_succ_sub]; exact hw))

/-- The pair configuration depends continuously on centre and distance. -/
theorem continuous_splitPair : Continuous fun q : (Fin n → ℝ) × ℝ => splitPair i q.1 q.2 :=
  Continuous.add (f := fun q : (Fin n → ℝ) × ℝ => q.1 ∘ i.predAbove)
    (g := fun q : (Fin n → ℝ) × ℝ => q.2 • splitDir i)
    (continuous_pi fun a => (continuous_apply (i.predAbove a)).comp continuous_fst)
    (continuous_snd.smul continuous_const)

/-- Smaller distances stay in the cluster domain. -/
theorem splitPair_mem_clusterDomain_of_le {p : Fin n → ℝ} (hp : p ∈ orderedConfigs n) {w u : ℝ}
    (hw : splitPair i p w ∈ clusterDomain i.predAbove) (hu : 0 ≤ u) (huw : u ≤ w) :
    splitPair i p u ∈ clusterDomain i.predAbove := by
  rcases (hu.trans huw).lt_or_eq with h | h
  · have h0 : splitPair i p 0 ∈ clusterDomain i.predAbove := by
      rw [splitPair_zero]; exact comp_mem_clusterDomain hp
    have e : splitPair i p u =
        (1 - u / w) • splitPair i p 0 + (u / w) • splitPair i p w := by
      ext a
      simp [splitPair]
      field_simp
      ring
    rw [e]
    exact convex_clusterDomain h0 hw (sub_nonneg.2 ((div_le_one h).2 huw)) (div_nonneg hu h.le)
      (sub_add_cancel _ _)
  · rwa [show u = w from le_antisymm huw (h ▸ hu)]

/-- For centres near `p` and small distances the pair configuration stays in the cluster
domain. -/
theorem eventually_splitPair_mem {p : Fin n → ℝ} (hp : p ∈ orderedConfigs n) :
    ∀ᶠ q : (Fin n → ℝ) × ℝ in 𝓝 (p, 0), splitPair i q.1 q.2 ∈ clusterDomain i.predAbove :=
  (continuous_splitPair i).continuousAt.eventually_mem
    (isOpen_clusterDomain.mem_nhds (by rw [splitPair_zero]; exact comp_mem_clusterDomain hp))

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The chord of the pair. -/
abbrev pairChord (T : Fin (n + 1) → Fin (n + 1) → 𝔸) : 𝔸 := T i.castSucc i.succ

/-- The part of the KZ equation regular at the collision, along the opening of the pair. -/
def pairRegular (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (p : Fin n → ℝ) (w : ℝ) : 𝔸 :=
  crossForm i.predAbove T (splitPair i p w) (splitDir i)

variable {T : Fin (n + 1) → Fin (n + 1) → 𝔸}

/-- The regular part lies in any space containing the family. -/
theorem pairRegular_mem {I : Submodule ℂ 𝔸} (hI : ∀ a b, T a b ∈ I) (p : Fin n → ℝ) (w : ℝ) :
    pairRegular i T p w ∈ I :=
  crossSum_mem hI _

/-- For a pair the inner part is the pair chord times its logarithmic differential. -/
theorem innerForm_pair (hT : IsInfinitesimalBraidFamily T) (x v : Fin (n + 1) → ℝ) :
    innerForm i.predAbove T x v =
      ((v i.succ - v i.castSucc) / (x i.succ - x i.castSucc)) • pairChord i T := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have key : ∀ a b : Fin (n + 1), (if i.predAbove a = i.predAbove b then
        dlogSub x a b v • T a b else 0) =
      (if a = i.castSucc then if b = i.succ then
        dlogSub x i.castSucc i.succ v • T i.castSucc i.succ else 0 else 0) +
      (if a = i.succ then if b = i.castSucc then
        dlogSub x i.castSucc i.succ v • T i.castSucc i.succ else 0 else 0) := by
    intro a b
    by_cases h : i.predAbove a = i.predAbove b
    · rcases lt_trichotomy a b with hab | rfl | hab
      · obtain ⟨rfl, rfl⟩ := eq_pair_of_predAbove_eq i h hab
        simp [hne]
      · by_cases ha : a = i.castSucc
        · simp [ha, hne, hT.diag]
        · by_cases ha' : a = i.succ <;> simp [ha, ha', hne.symm, hT.diag]
      · obtain ⟨rfl, rfl⟩ := eq_pair_of_predAbove_eq i h.symm hab
        simp [hne.symm, dlogSub_comm x i.succ, hT.symm i.succ]
    · rw [if_neg h]
      split_ifs <;> simp_all
  simp only [innerForm, key, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  congr 1
  rw [dlogSub_comm, dlogSub]

variable {G : (Fin (n + 1) → ℝ) → 𝔸} {G' : (Fin n → ℝ) → 𝔸}

/-- Along the opening of the pair the equation has a simple pole with residue the pair chord. -/
theorem isSolutionOn_splitPair (hT : IsInfinitesimalBraidFamily T)
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1))) {p : Fin n → ℝ}
    {s : Set ℝ} (hs : ∀ w ∈ s, splitPair i p w ∈ orderedConfigs (n + 1)) :
    IsSolutionOn (poleCoeff (pairChord i T) (pairRegular i T p)) (fun w => G (splitPair i p w))
      s := by
  intro w hw
  have h := (hG _ (hs w hw)).comp_hasDerivAt w
    ((((hasDerivAt_id' w).smul_const (splitDir i)).const_add (p ∘ i.predAbove)))
  refine h.congr_deriv ?_
  simp only [one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  congr 1
  rw [configForm_eq_inner_add_cross i.predAbove, innerForm_pair i hT]
  simp only [splitPair_succ_sub, splitDir_castSucc, splitDir_succ, poleCoeff, pairRegular]
  rw [show ((2 : ℝ)⁻¹ - -(2 : ℝ)⁻¹) / w = w⁻¹ by ring, ← Complex.coe_smul, Complex.ofReal_inv]

/-- The regular part is continuous up to the collision. -/
theorem continuousOn_pairRegular (p : Fin n → ℝ) {s : Set ℝ}
    (hs : ∀ w ∈ s, splitPair i p w ∈ clusterDomain i.predAbove) :
    ContinuousOn (pairRegular i T p) s :=
  (continuousOn_crossForm _).comp
    ((continuous_splitPair i).comp (continuous_const.prodMk continuous_id)).continuousOn hs

omit [NormedAlgebra ℂ 𝔸] in
/-- The chord of the pair commutes with the merged family. -/
theorem commute_pairChord_merge (hT : IsInfinitesimalBraidFamily T) (a b : Fin n) :
    Commute (pairChord i T) (merge i.predAbove T a b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [merge]
  rw [IsInfinitesimalBraidFamily.merge_of_ne _ _ hab]
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have hfib : ∀ a : Fin n, a = i →
      (Finset.univ.filter fun k => i.predAbove k = a) = {i.castSucc, i.succ} := fun a ha => by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ha]
    refine ⟨fun h => ?_, fun h => by
      rcases h with rfl | rfl
      exacts [predAbove_castSucc_pair i, predAbove_succ_pair i]⟩
    rcases lt_trichotomy k i.castSucc with hk | hk | hk
    · exact absurd (eq_pair_of_predAbove_eq i (h.trans (predAbove_castSucc_pair i).symm) hk).2 hne
    · exact Or.inl hk
    · exact Or.inr
        (eq_pair_of_predAbove_eq i ((predAbove_castSucc_pair i).trans h.symm) hk).2
  have hout : ∀ {k a}, i.predAbove k = a → a ≠ i → i.castSucc ≠ k ∧ i.succ ≠ k := fun hk ha =>
    ⟨fun h => ha (by rw [← hk, ← h, predAbove_castSucc_pair]),
      fun h => ha (by rw [← hk, ← h, predAbove_succ_pair])⟩
  by_cases ha : a = i
  · rw [hfib a ha, Finset.sum_pair hne, ← Finset.sum_add_distrib]
    refine Commute.sum_right _ _ _ fun l hl => ?_
    obtain ⟨h₁, h₂⟩ := hout (Finset.mem_filter.1 hl).2 (ha ▸ hab.symm)
    exact hT.fourTerm hne h₁ h₂
  by_cases hb : b = i
  · rw [Finset.sum_comm, hfib b hb, Finset.sum_pair hne, ← Finset.sum_add_distrib]
    refine Commute.sum_right _ _ _ fun k hk => ?_
    obtain ⟨h₁, h₂⟩ := hout (Finset.mem_filter.1 hk).2 ha
    rw [hT.symm k, hT.symm k]
    exact hT.fourTerm hne h₁ h₂
  refine Commute.sum_right _ _ _ fun k hk => Commute.sum_right _ _ _ fun l hl => ?_
  obtain ⟨h₁, h₂⟩ := hout (Finset.mem_filter.1 hk).2 ha
  obtain ⟨h₃, h₄⟩ := hout (Finset.mem_filter.1 hl).2 hb
  refine hT.disjoint hne (fun h => hab ?_) h₁ h₃ h₂ h₄
  rw [← (Finset.mem_filter.1 hk).2, ← (Finset.mem_filter.1 hl).2, h]

/-- Powers with exponent the pair chord commute with the merged form. -/
theorem commute_logExp_configForm (hT : IsInfinitesimalBraidFamily T) (p u : Fin n → ℝ) (c : ℝ) :
    Commute (logExp (-pairChord i T) c) (configForm (merge i.predAbove T) p u) := by
  rw [configForm_apply]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    Commute.smul_right ?_ _) _
  exact ((commute_pairChord_merge i hT a b).neg_left.smul_left _).exp_left

/-- `G` collapses at the pair `i` to `G'`. -/
def IsCollapse (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (G : (Fin (n + 1) → ℝ) → 𝔸)
    (G' : (Fin n → ℝ) → 𝔸) : Prop :=
  ∀ p ∈ orderedConfigs n,
    Tendsto (fun w => logExp (-pairChord i T) w * G (splitPair i p w)) (𝓝[>] 0) (𝓝 (G' p))

/-- Collapse is compatible with constants on the right. -/
theorem IsCollapse.mul_const (h : IsCollapse i T G G') (c : 𝔸) :
    IsCollapse i T (fun x => G x * c) fun p => G' p * c :=
  fun p hp => by simpa [mul_assoc] using (h p hp).mul_const c

/-- Small distances about a given centre stay in the cluster domain. -/
theorem exists_splitPair_interval {p : Fin n → ℝ} (hp : p ∈ orderedConfigs n) :
    ∃ b > 0, ∀ w ∈ Ico 0 b, splitPair i p w ∈ clusterDomain i.predAbove := by
  have h := (Continuous.prodMk_right (Y := ℝ) p).continuousAt (x := 0)
    |>.eventually (eventually_splitPair_mem i hp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε, hε, fun w hw => hball (by simp [abs_of_nonneg hw.1, hw.2])⟩

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {N : ℕ}

/-- Moving the centres, the gauged solution is transported by the conjugated cross part. -/
theorem hasDerivAt_gauged_moving (hT : IsInfinitesimalBraidFamily T)
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1))) {p : ℝ → Fin n → ℝ}
    {u : Fin n → ℝ} {w s : ℝ} (hp : HasDerivAt p u s)
    (hx : splitPair i (p s) w ∈ orderedConfigs (n + 1)) :
    HasDerivAt (fun r => logExp (-pairChord i T) w * G (splitPair i (p r) w))
      (logExp (-pairChord i T) w * crossForm i.predAbove T (splitPair i (p s) w) (u ∘ i.predAbove) *
        logExp (pairChord i T) w * (logExp (-pairChord i T) w * G (splitPair i (p s) w))) s := by
  have hd : HasDerivAt (fun r => splitPair i (p r) w) (u ∘ i.predAbove) s :=
    (hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 hp (i.predAbove a)).add_const _
  refine (((hG _ hx).comp_hasDerivAt s hd).const_mul _).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  rw [configForm_eq_inner_add_cross i.predAbove, innerForm_pair i hT]
  simp only [Function.comp_apply, predAbove_castSucc_pair, predAbove_succ_pair, sub_self, zero_div,
    zero_smul, zero_add, mul_assoc]
  rw [← mul_assoc (logExp (pairChord i T) w), logExp_mul_neg, one_mul]

/-- The conjugated cross part tends to the form of the merged family as the square root of the
distance. -/
theorem norm_conj_crossForm_sub_le (hT : IsInfinitesimalBraidFamily T) {L S w : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ r : 𝔸, ‖NormedSpace.exp (-(Real.log w : ℂ) • pairChord i T) * r *
      NormedSpace.exp ((Real.log w : ℂ) • pairChord i T)‖ ≤ L * ‖r‖ * w ^ (-(1 / 2) : ℝ))
    (hw : 0 < w) {p u : Fin n → ℝ} (hp : p ∈ orderedConfigs n)
    (hm : splitPair i p w ∈ clusterDomain i.predAbove)
    (hS : ‖crossSlope i.predAbove T (splitDir i) (u ∘ i.predAbove) (p ∘ i.predAbove)
      (splitPair i p w)‖ ≤ S) :
    ‖logExp (-pairChord i T) w * crossForm i.predAbove T (splitPair i p w) (u ∘ i.predAbove) *
        logExp (pairChord i T) w - configForm (merge i.predAbove T) p u‖ ≤
      L * S * Real.sqrt w := by
  have e : configForm (merge i.predAbove T) p u = logExp (-pairChord i T) w *
      crossForm i.predAbove T (p ∘ i.predAbove) (u ∘ i.predAbove) * logExp (pairChord i T) w := by
    rw [crossForm_comp, (commute_logExp_configForm i hT p u w).eq, mul_assoc, logExp_neg_mul,
      mul_one]
  have hsub : crossForm i.predAbove T (splitPair i p w) (u ∘ i.predAbove) -
      crossForm i.predAbove T (p ∘ i.predAbove) (u ∘ i.predAbove) =
        w • crossSlope i.predAbove T (splitDir i) (u ∘ i.predAbove) (p ∘ i.predAbove)
          (splitPair i p w) :=
    crossForm_add_smul_sub (comp_mem_clusterDomain hp) hm _
  rw [e, ← sub_mul, ← mul_sub, hsub, logExp_neg_eq]
  refine (hL _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hw.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hS hw.le) hL0) (Real.rpow_nonneg hw.le _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num, Real.rpow_add_one hw.ne']
  ring_nf

/-- A solution with one collision limit collapses. -/
theorem isCollapse_of_tendsto (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I)
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1)))
    (hG' : IsJointSolutionOn (configForm (merge i.predAbove T)) G' (orderedConfigs n))
    {p₀ : Fin n → ℝ} (hp₀ : p₀ ∈ orderedConfigs n)
    (h₀ : Tendsto (fun w => logExp (-pairChord i T) w * G (splitPair i p₀ w)) (𝓝[>] 0)
      (𝓝 (G' p₀))) : IsCollapse i T G G' := by
  intro p₁ hp₁
  set u := p₁ - p₀ with hu_def
  set p : ℝ → Fin n → ℝ := fun s => p₀ + s • u with hp_def
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, p s ∈ orderedConfigs n := fun s hs =>
    convex_orderedConfigs.add_smul_sub_mem hp₀ hp₁ hs
  have hpd : ∀ s, HasDerivAt p u s := fun s => by
    simpa [hp_def] using ((hasDerivAt_id' s).smul_const u).const_add p₀
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun s => (hpd s).continuousAt
  have hev : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      splitPair i (p s) w ∈ clusterDomain i.predAbove :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (((hpc.comp continuous_snd).prodMk continuous_fst).tendsto (0, s)).eventually
        (eventually_splitPair_mem i (hp s hs))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ' := min (δ / 2) 1
  have hδ' : 0 < δ' := lt_min (half_pos hδ) one_pos
  have hmem : ∀ w ∈ Icc 0 δ', ∀ s ∈ Icc (0 : ℝ) 1,
      splitPair i (p s) w ∈ clusterDomain i.predAbove := fun w hw =>
    hball (by simp [abs_of_nonneg hw.1]; linarith [hw.2, min_le_left (δ / 2) 1])
  have hbase : ∀ s ∈ Icc (0 : ℝ) 1, p s ∘ i.predAbove ∈ clusterDomain i.predAbove := fun s hs =>
    comp_mem_clusterDomain (hp s hs)
  have hbc : Continuous fun s => p s ∘ i.predAbove :=
    continuous_pi fun a => (continuous_apply (i.predAbove a)).comp hpc
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := δ'))
    ).exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ => crossSlope i.predAbove T (splitDir i) (u ∘ i.predAbove)
      (p q.1 ∘ i.predAbove) (splitPair i (p q.1) q.2))
    (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 δ')
    ((continuousOn_crossSlope (T := T) (splitDir i) (u ∘ i.predAbove)).comp
      (f := fun q : ℝ × ℝ => (p q.1 ∘ i.predAbove, splitPair i (p q.1) q.2))
      ((hbc.comp continuous_fst).prodMk ((continuous_splitPair i).comp
        ((hpc.comp continuous_fst).prodMk continuous_snd))).continuousOn
      fun q hq => ⟨hbase q.1 hq.1, hmem q.2 hq.2 q.1 hq.1⟩)
  obtain ⟨L, hL0, hL⟩ := hN.exists_norm_logConj_le (hI i.castSucc i.succ)
  have key := tendsto_solution (l := 𝓝[>] (0 : ℝ)) (a := 0) (b := 1)
    (κ := fun w s => logExp (-pairChord i T) w *
      crossForm i.predAbove T (splitPair i (p s) w) (u ∘ i.predAbove) * logExp (pairChord i T) w)
    (G := fun w s => logExp (-pairChord i T) w * G (splitPair i (p s) w))
    (κ₀ := fun s => configForm (merge i.predAbove T) (p s) u) (G₀ := fun s => G' (p s))
    (e := fun w => L * (max S 0) * Real.sqrt w)
    ?_ ?_ ?_ ?_ ?_ (by simpa [hp_def] using h₀) (right_mem_Icc.2 zero_le_one)
  · simpa [hp_def, hu_def] using key
  · filter_upwards [Ioo_mem_nhdsGT hδ'] with w hw s hs
    exact hasDerivAt_gauged_moving i hT hG (hpd s)
      (splitPair_mem_orderedConfigs i (hmem w ⟨hw.1.le, hw.2.le⟩ s hs) hw.1)
  · exact fun s hs => (hG' _ (hp s hs)).comp_hasDerivAt s (hpd s)
  · simpa only [Function.comp_def, ← crossForm_comp] using
      (continuousOn_crossForm (T := T) (u ∘ i.predAbove)).comp hbc.continuousOn hbase
  · simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
      (L * max S 0)
  · filter_upwards [Ioo_mem_nhdsGT hδ'] with w hw s hs
    exact norm_conj_crossForm_sub_le i hT hL0
      (hL w hw.1 (hw.2.le.trans (min_le_right _ _))) hw.1 (hp s hs)
      (hmem w ⟨hw.1.le, hw.2.le⟩ s hs)
      ((hS (s, w) ⟨hs, hw.1.le, hw.2.le⟩).trans (le_max_left _ _))

omit [CompleteSpace 𝔸] in
/-- Solutions equal at one configuration are equal. -/
theorem eqOn_of_eq_at {k : ℕ} {T : Fin k → Fin k → 𝔸} {G₁ G₂ : (Fin k → ℝ) → 𝔸}
    (hN : I ^ N = ⊥) (hI : ∀ a b, T a b ∈ I)
    (h₁ : IsJointSolutionOn (configForm T) G₁ (orderedConfigs k))
    (h₂ : IsJointSolutionOn (configForm T) G₂ (orderedConfigs k))
    {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ orderedConfigs k) (h : G₁ x₀ = G₂ x₀) :
    EqOn G₁ G₂ (orderedConfigs k) := by
  intro x hx
  set γ : ℝ → Fin k → ℝ := fun s => x₀ + s • (x - x₀)
  have hline : ∀ {G}, IsJointSolutionOn (configForm T) G (orderedConfigs k) →
      IsSolutionOn (fun s => configForm T (γ s) (x - x₀)) (fun s => G (γ s))
        (γ ⁻¹' orderedConfigs k) := fun {G} hG s hs => by
    refine ((hG _ hs).comp_hasDerivAt s
      (((hasDerivAt_id' s).smul_const (x - x₀)).const_add x₀)).congr_deriv ?_
    simp [γ, sub_mul]
  have hconv : Convex ℝ (γ ⁻¹' orderedConfigs k) := by
    have : γ = AffineMap.lineMap x₀ x := by
      funext s; simp [γ, AffineMap.lineMap_apply_module']; abel
    rw [this]
    exact convex_orderedConfigs.affine_preimage _
  have key := (hline h₁).eqOn hN (hline h₂) (fun s _ => configForm_mem hI _ _)
    (isOpen_orderedConfigs.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    hconv.isPreconnected (l := pure (0 : ℝ)) (mem_pure.2 (by simpa [γ] using hx₀))
    (tendsto_pure_nhds _ 0) (by simpa [γ, h] using tendsto_pure_nhds (fun s => G₂ (γ s)) 0)
    (show (1 : ℝ) ∈ γ ⁻¹' orderedConfigs k by simpa [γ] using hx)
  simpa [γ] using key

/-- Every solution of the merged family is a collapse. -/
theorem exists_isCollapse (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I)
    (hG' : IsJointSolutionOn (configForm (merge i.predAbove T)) G' (orderedConfigs n))
    {p₀ : Fin n → ℝ} (hp₀ : p₀ ∈ orderedConfigs n) :
    ∃ G, IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1)) ∧ IsCollapse i T G G' := by
  obtain ⟨b, hb, hbmem⟩ := exists_splitPair_interval i hp₀
  have hord : ∀ w ∈ Ioo 0 b, splitPair i p₀ w ∈ orderedConfigs (n + 1) := fun w hw =>
    splitPair_mem_orderedConfigs i (hbmem w (Ioo_subset_Ico_self hw)) hw.1
  obtain ⟨g, hg⟩ := exists_isTangentialSolution hN hb (C := pairChord i T) (hI _ _)
    (continuousOn_pairRegular (T := T) i p₀ hbmem) fun w _ => pairRegular_mem i hI _ w
  have hm : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
  obtain ⟨G, hG, hG0⟩ := exists_configSolution hN.pow_eq_bot hT hI (hord _ hm)
    (g (b / 2) * G' p₀)
  refine ⟨G, hG, isCollapse_of_tendsto i hN hT hI hG hG' hp₀ ?_⟩
  have heq := (isSolutionOn_splitPair i hT hG hord).eqOn hN.pow_eq_bot (hg.1.mul_const (G' p₀))
    (fun w _ => poleCoeff_mem (hI _ _) (pairRegular_mem i hI _ w)) isOpen_Ioo isPreconnected_Ioo
    (l := pure (b / 2)) (mem_pure.2 hm) (tendsto_pure_nhds _ _)
    (by simpa [hG0] using tendsto_pure_nhds (fun w => g w * G' p₀) (b / 2))
  have := hg.2.mul_const (G' p₀)
  rw [one_mul] at this
  exact this.congr' (eventually_of_mem (Ioo_mem_nhdsGT hb) fun w hw => by
    show _ = logExp _ w * G (splitPair i p₀ w)
    rw [show G (splitPair i p₀ w) = g w * G' p₀ from heq hw, mul_assoc])

namespace IsCollapse

variable (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I)
  (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1)))
include hN hT hI hG

/-- Along the opening of the pair a collapsing solution is the tangential one times its limit. -/
theorem eq_mul_of_isTangentialSolution (h : IsCollapse i T G G') {p : Fin n → ℝ}
    (hp : p ∈ orderedConfigs n) {b : ℝ} {g : ℝ → 𝔸}
    (hb : ∀ w ∈ Ioo 0 b, splitPair i p w ∈ orderedConfigs (n + 1))
    (hg : IsTangentialSolution (pairChord i T) (pairRegular i T p) g b) {w : ℝ}
    (hw : w ∈ Ioo 0 b) : G (splitPair i p w) = g w * G' p := by
  have hlim := hg.2.mul_const (G' p)
  rw [one_mul] at hlim
  have heq := (isSolutionOn_splitPair i hT hG hb).logGauge.eqOn hN.pow_eq_bot
    (hg.1.mul_const (G' p)).logGauge
    (fun u _ => logConj_mem hN (hI _ _) (pairRegular_mem i hI _ u)) isOpen_Ioo isPreconnected_Ioo
    (l := 𝓝[>] 0) (Ioo_mem_nhdsGT (hw.1.trans hw.2)) (h p hp)
    (hlim.congr fun u => mul_assoc _ _ _) hw
  simpa [← mul_assoc, logExp_mul_neg] using congrArg (logExp (pairChord i T) w * ·) heq

/-- A solution is determined by its collapse. -/
theorem eqOn {G₂ : (Fin (n + 1) → ℝ) → 𝔸}
    (hG₂ : IsJointSolutionOn (configForm T) G₂ (orderedConfigs (n + 1)))
    (h : IsCollapse i T G G') (h₂ : IsCollapse i T G₂ G')
    {p : Fin n → ℝ} (hp : p ∈ orderedConfigs n) : EqOn G G₂ (orderedConfigs (n + 1)) := by
  obtain ⟨b, hb, hbmem⟩ := exists_splitPair_interval i hp
  have hord : ∀ w ∈ Ioo 0 b, splitPair i p w ∈ orderedConfigs (n + 1) := fun w hw =>
    splitPair_mem_orderedConfigs i (hbmem w (Ioo_subset_Ico_self hw)) hw.1
  obtain ⟨g, hg⟩ := exists_isTangentialSolution hN hb (C := pairChord i T) (hI _ _)
    (continuousOn_pairRegular (T := T) i p hbmem) fun w _ => pairRegular_mem i hI _ w
  have hm : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
  exact eqOn_of_eq_at hN.pow_eq_bot hI hG hG₂ (hord _ hm)
    ((h.eq_mul_of_isTangentialSolution i hN hT hI hG hp hord hg hm).trans
      (h₂.eq_mul_of_isTangentialSolution i hN hT hI hG₂ hp hord hg hm).symm)

omit hG in
/-- Near a collision the solution differs from its limit by the order of the square root of the
distance, uniformly as long as the regular part is bounded. -/
theorem exists_norm_sub_le (M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (G : (Fin (n + 1) → ℝ) → 𝔸)
    (G' : (Fin n → ℝ) → 𝔸), IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1)) →
      IsCollapse i T G G' → ∀ p ∈ orderedConfigs n, ∀ w, 0 < w → w ≤ 1 →
        splitPair i p w ∈ clusterDomain i.predAbove →
        (∀ u ∈ Ioc 0 w, ‖pairRegular i T p u‖ ≤ M) →
          ∃ r, ‖r‖ ≤ K * Real.sqrt w ∧
            logExp (-pairChord i T) w * G (splitPair i p w) = (1 + r) * G' p := by
  obtain ⟨K, hK⟩ := IsTangentialSolution.exists_norm_sub_one_le hN (hI i.castSucc i.succ) M
  refine ⟨max K 0, le_max_right _ _, fun G G' hG h p hp w hw hw1 hmem hbd => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (((continuous_splitPair i).comp (Continuous.prodMk_right p)).continuousAt.eventually_mem
      (isOpen_clusterDomain.mem_nhds hmem))
  have hbmem : ∀ u ∈ Ico 0 (w + ε), splitPair i p u ∈ clusterDomain i.predAbove := fun u hu => by
    rcases le_or_gt u w with huw | huw
    · exact splitPair_mem_clusterDomain_of_le i hp hmem hu.1 huw
    · exact hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 huw)]; linarith [hu.2])
  have hord : ∀ u ∈ Ioo 0 (w + ε), splitPair i p u ∈ orderedConfigs (n + 1) := fun u hu =>
    splitPair_mem_orderedConfigs i (hbmem u (Ioo_subset_Ico_self hu)) hu.1
  obtain ⟨g, hg⟩ := exists_isTangentialSolution hN (by linarith : 0 < w + ε) (C := pairChord i T)
    (hI _ _) (continuousOn_pairRegular (T := T) i p hbmem) fun u _ => pairRegular_mem i hI _ u
  have hw' : w ∈ Ioo 0 (w + ε) := ⟨hw, by linarith⟩
  refine ⟨logExp (-pairChord i T) w * g w - 1,
    (hK _ g (w + ε) w (continuousOn_pairRegular i p hbmem) (fun u _ => pairRegular_mem i hI _ u)
      hg hw' hw1 hbd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), ?_⟩
  rw [add_sub_cancel, h.eq_mul_of_isTangentialSolution i hN hT hI hG hp hord hg hw', mul_assoc]

/-- The collision limit along moving centres and distances. -/
theorem tendsto_moving (h : IsCollapse i T G G')
    (hG' : IsJointSolutionOn (configForm (merge i.predAbove T)) G' (orderedConfigs n))
    {ι : Type*} {l : Filter ι} {p : ι → Fin n → ℝ} {w : ι → ℝ} {p₀ : Fin n → ℝ}
    (hp₀ : p₀ ∈ orderedConfigs n) (hp : Tendsto p l (𝓝 p₀)) (hw : Tendsto w l (𝓝[>] 0)) :
    Tendsto (fun j => logExp (-pairChord i T) (w j) * G (splitPair i (p j) (w j))) l
      (𝓝 (G' p₀)) := by
  set S := {q : (Fin n → ℝ) × ℝ | splitPair i q.1 q.2 ∈ clusterDomain i.predAbove}
  have hcont : ContinuousOn (fun q : (Fin n → ℝ) × ℝ => ‖pairRegular i T q.1 q.2‖) S :=
    ((continuousOn_crossForm _).comp (continuous_splitPair i).continuousOn fun _ hq => hq).norm
  have hev : ∀ᶠ q : (Fin n → ℝ) × ℝ in 𝓝 (p₀, 0), q ∈ S ∧
      ‖pairRegular i T q.1 q.2‖ ≤ ‖pairRegular i T p₀ 0‖ + 1 :=
    (eventually_splitPair_mem i hp₀).and ((hcont.continuousAt
      (eventually_splitPair_mem i hp₀)).eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨K, hK0, hK⟩ := exists_norm_sub_le i hN hT hI (‖pairRegular i T p₀ 0‖ + 1)
  have hG'c : Tendsto (fun j => G' (p j)) l (𝓝 (G' p₀)) := ((hG' p₀ hp₀).continuousAt).tendsto.comp
      hp
  have hw0 := (tendsto_nhdsWithin_iff.1 hw).1
  have hsmall : Tendsto (fun j => logExp (-pairChord i T) (w j) * G (splitPair i (p j) (w j)) -
      G' (p j)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun j => K * Real.sqrt (w j) * ‖G' (p j)‖) ?_ ?_
    · filter_upwards [hp (Metric.ball_mem_nhds p₀ hε),
        (tendsto_nhdsWithin_iff.1 hw).2, hw0 (Iio_mem_nhds (lt_min hε one_pos)),
        hp (isOpen_orderedConfigs.mem_nhds hp₀)] with j hj hwj hwε hord
      have hwj : 0 < w j := hwj
      have hwε : w j < min ε 1 := hwε
      have hin : ∀ u ∈ Ioc 0 (w j), (p j, u) ∈ Metric.ball (p₀, (0 : ℝ)) ε := fun u hu => by
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt hj ?_
        simp [abs_of_pos hu.1, (hu.2.trans_lt hwε).trans_le (min_le_left _ _)]
      obtain ⟨r, hr, e⟩ := hK G G' hG h (p j) hord (w j) hwj (hwε.le.trans (min_le_right _ _))
        (hball (hin _ (right_mem_Ioc.2 hwj))).1 fun u hu => (hball (hin u hu)).2
      rw [e, add_mul, one_mul, add_sub_cancel_left]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    · simpa using (((Real.continuous_sqrt.tendsto 0).comp hw0).const_mul K).mul hG'c.norm
  simpa using hsmall.add hG'c

end IsCollapse

end Canon.NilpotentODE
