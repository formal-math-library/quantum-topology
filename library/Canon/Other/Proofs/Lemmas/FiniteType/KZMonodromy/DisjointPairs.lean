import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Ray
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.FiveTerm

/-!
# Collapsing two disjoint pairs

Two successive collapses of pairs without a common point have the same limit along the diagonal on
which both pairs shrink at one rate, so the order of the two collapses does not matter.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_merge merge_mem merge_isInfinitesimalBraidFamily)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {N : ℕ} {T : Fin (n + 2) → Fin (n + 2) → 𝔸}

/-- The direction in which two successive pairs open at one rate. -/
def doubleDir (i : Fin (n + 1)) (j : Fin n) : Fin (n + 2) → ℝ :=
  splitDir i + splitDir j ∘ i.predAbove

/-- The two-step pair configuration is a point of the ray. -/
theorem splitPair_splitPair (i : Fin (n + 1)) (j : Fin n) (p : Fin n → ℝ) (w : ℝ) :
    splitPair i (splitPair j p w) w = p ∘ (j.predAbove ∘ i.predAbove) + w • doubleDir i j := by
  ext a
  simp [splitPair, doubleDir]
  ring

/-- Along the diagonal two successive collapses tend to the second limit, if the second pair does
not contain the merged point of the first. -/
theorem tendsto_collapse_collapse (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {i : Fin (n + 1)} {j : Fin n}
    (hij : ∀ a b, i.predAbove a ≠ i.predAbove b →
      j.predAbove (i.predAbove a) = j.predAbove (i.predAbove b) → splitDir i a = splitDir i b)
    {G : (Fin (n + 2) → ℝ) → 𝔸} {G' : (Fin (n + 1) → ℝ) → 𝔸} {G'' : (Fin n → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 2)))
    (h : IsCollapse i T G G') (h' : IsCollapse j (merge i.predAbove T) G' G'')
    {p : Fin n → ℝ} (hp : p ∈ orderedConfigs n) :
    Tendsto (fun w => logExp (-clusterChord (j.predAbove ∘ i.predAbove) T) w *
      G (p ∘ (j.predAbove ∘ i.predAbove) + w • doubleDir i j)) (𝓝[>] 0) (𝓝 (G'' p)) := by
  set T' := merge i.predAbove T
  set C := pairChord i T
  set C' := pairChord j T'
  have hT' : IsInfinitesimalBraidFamily T' := merge_isInfinitesimalBraidFamily hT _
  have hCC : Commute C C' := commute_pairChord_merge i hT _ _
  have hchord : clusterChord (j.predAbove ∘ i.predAbove) T = C + C' := by
    rw [clusterChord_comp, clusterChord_pair i hT, clusterChord_pair j hT']
  set f := j.predAbove ∘ i.predAbove
  set F : (Fin n → ℝ) × ℝ × ℝ → Fin (n + 2) → ℝ :=
      fun z => splitPair i (splitPair j z.1 z.2.1) z.2.2
  have hF : Continuous F := (continuous_splitPair i).comp
    (((continuous_splitPair j).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have hF0 : F (p, 0, 0) = p ∘ f := by simp [F, f, splitPair_zero, Function.comp_assoc]
  have hbase : F (p, 0, 0) ∈ clusterDomain f := hF0 ▸ comp_mem_clusterDomain hp
  have hcont : ContinuousOn (fun z => ‖crossForm f T (F z) (splitDir i)‖) (F ⁻¹' clusterDomain f) :=
    ((continuousOn_crossForm (T := T) (splitDir i)).comp hF.continuousOn fun z hz => hz).norm
  have hev : ∀ᶠ z in 𝓝 (p, (0 : ℝ), (0 : ℝ)), F z ∈ clusterDomain f ∧
      ‖crossForm f T (F z) (splitDir i)‖ ≤ ‖crossForm f T (F (p, 0, 0)) (splitDir i)‖ + 1 :=
    (hF.continuousAt.eventually_mem (isOpen_clusterDomain.mem_nhds hbase)).and
      ((hcont.continuousAt ((isOpen_clusterDomain.preimage hF).mem_nhds hbase)).eventually
        (eventually_le_nhds (lt_add_one _)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set M := ‖crossForm f T (F (p, 0, 0)) (splitDir i)‖ + 1
  obtain ⟨K, hK0, hK⟩ := IsCollapse.exists_norm_sub_le i hN hT hI M
  obtain ⟨b, hb, -, hord⟩ := exists_ray_interval (g := j.predAbove) (η := splitDir j)
    (Fin.predAbove_right_monotone j) (fun a c hac he => by
      obtain ⟨rfl, rfl⟩ := eq_pair_of_predAbove_eq j he hac
      rw [splitDir_castSucc, splitDir_succ]
      norm_num) hp
  -- the error of the first collapse
  have herr : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ r, ‖r‖ ≤ K * Real.sqrt w ∧
      logExp (-C) w * G (p ∘ f + w • doubleDir i j) = (1 + r) * G' (splitPair j p w) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hb one_pos) hε)] with w hw
    have hwb : w < b := hw.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hw1 : w ≤ 1 := (hw.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hwε : w < ε := hw.2.trans_le (min_le_right _ _)
    have hin : ∀ u ∈ Ioc 0 w, dist (p, w, u) (p, (0 : ℝ), (0 : ℝ)) < ε := fun u hu => by
      simp [Prod.dist_eq, abs_of_pos hw.1, abs_of_pos hu.1, hwε, hu.2.trans_lt hwε, hε]
    have hp' : splitPair j p w ∈ orderedConfigs (n + 1) := hord w ⟨hw.1, hwb⟩
    have hmem : splitPair i (splitPair j p w) w ∈ clusterDomain i.predAbove := by
      intro a c hac
      rcases (Fin.predAbove_right_monotone j hac.le).lt_or_eq with hlt | heq
      · exact (hball (hin w (right_mem_Ioc.2 hw.1))).1 a c hlt
      · have hv := hij a c hac.ne heq
        have := hp' hac
        simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
            hv] at this ⊢
        linarith
    obtain ⟨r, hr, e⟩ := hK G G' hG h _ hp' w hw.1 hw1 hmem fun u hu => by
      rw [pairRegular, crossForm_eq_of_finer _ j.predAbove hij]
      exact (hball (hin u hu)).2
    exact ⟨r, hr, by rwa [splitPair_splitPair] at e⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ → 𝔸, ∀ᶠ w in 𝓝[>] (0 : ℝ), ‖r w‖ ≤ K * Real.sqrt w ∧
      logExp (-C) w * G (p ∘ f + w • doubleDir i j) = (1 + r w) * G' (splitPair j p w) :=
    ⟨fun w => Classical.epsilon fun y => ‖y‖ ≤ K * Real.sqrt w ∧
        logExp (-C) w * G (p ∘ f + w • doubleDir i j) = (1 + y) * G' (splitPair j p w),
      herr.mono fun w hw => Classical.epsilon_spec hw⟩
  have hconj := tendsto_logExp_conj_zero hN (C := C') (merge_mem hI _ _ _) (r := r)
    (hr.mono fun w hw => hw.1)
  have hlim := (hconj.const_add 1).mul (h' p hp)
  rw [add_zero, one_mul] at hlim
  refine hlim.congr' (hr.mono fun w hw => ?_)
  dsimp only
  rw [hchord, neg_add, add_comm (-C), logExp_add hCC.symm.neg_left.neg_right,
    mul_assoc (logExp (-C') w) (logExp (-C) w), hw.2]
  simp only [add_mul, mul_add, one_mul, mul_assoc]
  rw [← mul_assoc (logExp C' w) (logExp (-C') w), logExp_mul_neg, one_mul]

/-- Collapsing two disjoint pairs in either order gives the same solution. -/
theorem eqOn_collapse_collapse (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h₁ : ∀ a b, i₁.predAbove a ≠ i₁.predAbove b →
      j₁.predAbove (i₁.predAbove a) = j₁.predAbove (i₁.predAbove b) → splitDir i₁ a = splitDir i₁ b)
    (h₂ : ∀ a b, i₂.predAbove a ≠ i₂.predAbove b →
      j₂.predAbove (i₂.predAbove a) = j₂.predAbove (i₂.predAbove b) → splitDir i₂ a = splitDir i₂ b)
    (hf : j₁.predAbove ∘ i₁.predAbove = j₂.predAbove ∘ i₂.predAbove)
    (hd : doubleDir i₁ j₁ = doubleDir i₂ j₂)
    {G₁ G₂ : (Fin (n + 2) → ℝ) → 𝔸} {G₁' G₂' : (Fin (n + 1) → ℝ) → 𝔸} {G'' : (Fin n → ℝ) → 𝔸}
    (hG₁ : IsJointSolutionOn (configForm T) G₁ (orderedConfigs (n + 2)))
    (hG₂ : IsJointSolutionOn (configForm T) G₂ (orderedConfigs (n + 2)))
    (c₁ : IsCollapse i₁ T G₁ G₁') (c₁' : IsCollapse j₁ (merge i₁.predAbove T) G₁' G'')
    (c₂ : IsCollapse i₂ T G₂ G₂') (c₂' : IsCollapse j₂ (merge i₂.predAbove T) G₂' G'')
    {p : Fin n → ℝ} (hp : p ∈ orderedConfigs n) : EqOn G₁ G₂ (orderedConfigs (n + 2)) := by
  have l₁ := tendsto_collapse_collapse hN hT hI h₁ hG₁ c₁ c₁' hp
  have l₂ := tendsto_collapse_collapse hN hT hI h₂ hG₂ c₂ c₂' hp
  rw [← hf, ← hd] at l₂
  have hmono : Monotone (j₁.predAbove ∘ i₁.predAbove) :=
    (Fin.predAbove_right_monotone j₁).comp (Fin.predAbove_right_monotone i₁)
  have hη : ∀ a b, a < b → (j₁.predAbove ∘ i₁.predAbove) a = (j₁.predAbove ∘ i₁.predAbove) b →
      doubleDir i₁ j₁ a < doubleDir i₁ j₁ b := fun a b hab he => by
    simp only [doubleDir, Pi.add_apply, Function.comp_apply]
    rcases (Fin.predAbove_right_monotone i₁ hab.le).lt_or_eq with hlt | heq
    · obtain ⟨ea, eb⟩ := eq_pair_of_predAbove_eq j₁ he hlt
      rw [h₁ a b hlt.ne he, ea, eb, splitDir_castSucc, splitDir_succ]
      norm_num
    · obtain ⟨rfl, rfl⟩ := eq_pair_of_predAbove_eq i₁ heq hab
      rw [heq, splitDir_castSucc, splitDir_succ]
      norm_num
  have hD : IsJointSolutionOn (configForm T) (fun x => G₁ x - G₂ x) (orderedConfigs (n + 2)) :=
    fun x hx => ((hG₁ x hx).sub (hG₂ x hx)).congr_fderiv (by
      ext v; simp)
  intro x hx
  exact sub_eq_zero.1 (eqOn_zero_of_tendsto_ray hN hT hI hD hmono hη hp
    (by simpa [← mul_sub] using l₁.sub l₂) hx)

/-- The position of the image of a point when a pair is collapsed. -/
theorem predAbove_val {m : ℕ} (i : Fin m) (a : Fin (m + 1)) :
    (i.predAbove a : ℕ) = if (a : ℕ) ≤ i then (a : ℕ) else (a : ℕ) - 1 := by
  rcases le_or_gt (a : ℕ) i with h | h
  · rw [if_pos h, Fin.predAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp
  · rw [if_neg (not_le.2 h), Fin.predAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp

/-- The opening velocity of a pair by positions. -/
theorem splitDir_val {m : ℕ} (i : Fin m) (a : Fin (m + 1)) :
    splitDir i a = if (a : ℕ) = i + 1 then (2 : ℝ)⁻¹ else
      if (a : ℕ) = i then -(2 : ℝ)⁻¹ else 0 := by
  rcases eq_or_ne a i.succ with rfl | h₁
  · simp [splitDir_succ]
  rcases eq_or_ne a i.castSucc with rfl | h₂
  · simp [splitDir_castSucc]
  rw [if_neg (fun h => h₁ (Fin.ext (by simpa using h))),
    if_neg (fun h => h₂ (Fin.ext (by simpa using h)))]
  simp [splitDir, h₁, h₂]

variable {i j : Fin (n + 1)} {i' j' : Fin n}

/-- For separated pairs the velocity of the first is constant on the second. -/
theorem splitDir_eq_of_separated (hij : (i : ℕ) + 2 ≤ j) (hj : (j' : ℕ) + 1 = j)
    (a b : Fin (n + 2)) (h₁ : i.predAbove a ≠ i.predAbove b)
    (h₂ : j'.predAbove (i.predAbove a) = j'.predAbove (i.predAbove b)) :
    splitDir i a = splitDir i b := by
  simp only [ne_eq, Fin.ext_iff, predAbove_val] at h₁ h₂
  simp only [splitDir_val]
  repeat' split_ifs at *
  all_goals first | rfl | omega

/-- For separated pairs the velocity of the second is constant on the first. -/
theorem splitDir_eq_of_separated' (hij : (i : ℕ) + 2 ≤ j) (hi : (i' : ℕ) = i)
    (a b : Fin (n + 2)) (h₁ : j.predAbove a ≠ j.predAbove b)
    (h₂ : i'.predAbove (j.predAbove a) = i'.predAbove (j.predAbove b)) :
    splitDir j a = splitDir j b := by
  simp only [ne_eq, Fin.ext_iff, predAbove_val] at h₁ h₂
  simp only [splitDir_val]
  repeat' split_ifs at *
  all_goals first | rfl | omega

/-- Merging two separated pairs in either order gives the same map. -/
theorem predAbove_comm_of_separated (hij : (i : ℕ) + 2 ≤ j) (hj : (j' : ℕ) + 1 = j)
    (hi : (i' : ℕ) = i) : j'.predAbove ∘ i.predAbove = i'.predAbove ∘ j.predAbove := by
  funext a
  simp only [Function.comp_apply, Fin.ext_iff, predAbove_val]
  repeat' split_ifs
  all_goals omega

/-- For separated pairs the two diagonal directions agree. -/
theorem doubleDir_comm_of_separated (hij : (i : ℕ) + 2 ≤ j) (hj : (j' : ℕ) + 1 = j)
    (hi : (i' : ℕ) = i) : doubleDir i j' = doubleDir j i' := by
  funext a
  simp only [doubleDir, Pi.add_apply, Function.comp_apply, splitDir_val, predAbove_val]
  repeat' split_ifs
  all_goals first | (exfalso; omega) | ring

end Canon.NilpotentODE
