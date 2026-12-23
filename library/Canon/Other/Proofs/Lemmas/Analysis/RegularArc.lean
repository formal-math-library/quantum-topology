import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Smooth parametrisation of an arc of regular points of a level

An arc in the plane along which a smooth function is constant and regular is the image of a smooth
injective path with the same ends, constant before and after. The path need not be immersed: it
runs with all derivatives zero through finitely many points of the arc.

## Main results

* `Canon.exists_smooth_parametrisation_of_regular_arc`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon

/-- A smooth path runs over the piece of `e` between two parameters, flat at its ends. -/
private def HasFlatPath (e : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧ InjOn F (Icc 0 1) ∧ F '' Icc 0 1 = e '' Icc a b ∧
    (∀ t ≤ 0, F t = e a) ∧ ∀ t, 1 ≤ t → F t = e b

/-- Two successive pieces with flat paths give one. -/
private theorem HasFlatPath.trans {e : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hei : InjOn e (Icc a c)) (h₁ : HasFlatPath e a b) (h₂ : HasFlatPath e b c) :
    HasFlatPath e a c := by
  obtain ⟨F, hF, hFi, hFim, hF0, hF1⟩ := h₁
  obtain ⟨G, hG, hGi, hGim, hG0, hG1⟩ := h₂
  set J : ℝ → ℂ := fun t => F (2 * t) + G (2 * t - 1) - e b
  have hl : ∀ t ≤ (1 / 2 : ℝ), J t = F (2 * t) := fun t ht => by
    simp [J, hG0 _ (by linarith : 2 * t - 1 ≤ 0)]
  have hr : ∀ t, (1 / 2 : ℝ) ≤ t → J t = G (2 * t - 1) := fun t ht => by
    simp [J, hF1 _ (by linarith : 1 ≤ 2 * t)]
  have hmix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F s = G t → s = 1 ∧ t = 0 := by
    intro s hs t ht h
    obtain ⟨x, hx, hxe⟩ := hFim.subset (mem_image_of_mem F hs)
    obtain ⟨y, hy, hye⟩ := hGim.subset (mem_image_of_mem G ht)
    have hxy := hei ⟨hx.1, hx.2.trans hbc⟩ ⟨hab.trans hy.1, hy.2⟩ (hxe.trans (h.trans hye.symm))
    have hxb : x = b := le_antisymm hx.2 (hxy ▸ hy.1)
    refine ⟨hFi hs (right_mem_Icc.2 zero_le_one) ?_, hGi ht (left_mem_Icc.2 zero_le_one) ?_⟩
    · rw [hF1 1 le_rfl, ← hxe, hxb]
    · rw [hG0 0 le_rfl, ← hye, ← hxy, hxb]
  refine ⟨J, ((hF.comp (contDiff_const.mul contDiff_id)).add
    (hG.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const,
    fun s hs t ht h => ?_, subset_antisymm ?_ ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total s (1 / 2) with h1 | h1 <;> rcases le_total t (1 / 2) with h2 | h2
    · rw [hl s h1, hl t h2] at h
      linarith [hFi ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ h]
    · rw [hl s h1, hr t h2] at h
      obtain ⟨h3, h4⟩ := hmix _ ⟨by linarith [hs.1], by linarith⟩ _
        ⟨by linarith, by linarith [ht.2]⟩ h
      linarith
    · rw [hr s h1, hl t h2] at h
      obtain ⟨h3, h4⟩ := hmix _ ⟨by linarith [ht.1], by linarith⟩ _
        ⟨by linarith, by linarith [hs.2]⟩ h.symm
      linarith
    · rw [hr s h1, hr t h2] at h
      linarith [hGi ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ h]
  · rintro _ ⟨t, ht, rfl⟩
    rcases le_total t (1 / 2) with h | h
    · rw [hl t h]
      exact image_mono (Icc_subset_Icc le_rfl hbc)
        (hFim.subset (mem_image_of_mem F ⟨by linarith [ht.1], by linarith⟩))
    · rw [hr t h]
      exact image_mono (Icc_subset_Icc hab le_rfl)
        (hGim.subset (mem_image_of_mem G ⟨by linarith, by linarith [ht.2]⟩))
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x b with h | h
    · obtain ⟨t, ht, hte⟩ := hFim.superset (mem_image_of_mem e ⟨hx.1, h⟩)
      refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hl _ (by linarith [ht.2]), ← hte]
      ring_nf
    · obtain ⟨t, ht, hte⟩ := hGim.superset (mem_image_of_mem e ⟨h, hx.2⟩)
      refine ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hr _ (by linarith [ht.1]), ← hte]
      ring_nf
  · rw [hl t (by linarith), hF0 _ (by linarith)]
  · rw [hr t (by linarith), hG1 _ (by linarith)]

/-- A smooth function is one of two smooth coordinates near a regular point. -/
theorem exists_smoothChart_re {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : ℂ} (hx : x ∈ U) (hd : fderiv ℝ f x ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph ℂ (ℝ × ℝ), x ∈ ψ.source ∧ (∀ z ∈ ψ.source, (ψ z).1 = f z) ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  set A := fderiv ℝ f x
  let ℓ : ℂ →L[ℝ] ℝ := A 1 • Complex.imCLM - A Complex.I • Complex.reCLM
  have hA : HasFDerivAt (fun z => (f z, ℓ z)) (A.prod ℓ) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.prodMk ℓ.hasFDerivAt
  have hv : ∀ v : ℂ, A v = v.re * A 1 + v.im * A Complex.I := fun v => by
    rw [← smul_eq_mul, ← map_smul, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  have hinj : Injective (A.prod ℓ) := (injective_iff_map_eq_zero _).2 fun v h => by
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    rw [hv v] at h1
    simp only [ℓ, sub_apply, smul_apply,
      Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul] at h2
    have hne : 0 < A 1 ^ 2 + A Complex.I ^ 2 := by
      by_contra! hle
      refine hd (ContinuousLinearMap.ext fun w => ?_)
      have e1 : A 1 = 0 := by nlinarith [sq_nonneg (A 1), sq_nonneg (A Complex.I)]
      have e2 : A Complex.I = 0 := by nlinarith [sq_nonneg (A 1), sq_nonneg (A Complex.I)]
      simp [hv w, e1, e2]
    have e1 : v.re * (A 1 ^ 2 + A Complex.I ^ 2) = 0 := by
      linear_combination A 1 * h1 - A Complex.I * h2
    have e2 : v.im * (A 1 ^ 2 + A Complex.I ^ 2) = 0 := by
      linear_combination A Complex.I * h1 + A 1 * h2
    exact Complex.ext ((mul_eq_zero.1 e1).resolve_right hne.ne')
      ((mul_eq_zero.1 e2).resolve_right hne.ne')
  obtain ⟨ψ, hxψ, -, hψ, -, hsymm⟩ :=
    exists_smoothChart hU (hf.prodMk ℓ.contDiff.contDiffOn) hx (by
      rw [hA.fderiv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (A.prod ℓ : ℂ →ₗ[ℝ] ℝ × ℝ)) (by simp)).1 hinj⟩)
  exact ⟨ψ, hxψ, fun z hz => by rw [hψ hz], hsymm⟩

/-- A piece of a level arc in one such chart has a flat path. -/
private theorem hasFlatPath_of_chart {e : ℝ → ℂ} {a b c : ℝ} (hab : a < b)
    (he : ContinuousOn e (Icc a b)) (hei : InjOn e (Icc a b))
    {ψ : OpenPartialHomeomorph ℂ (ℝ × ℝ)} (hψ : ContDiffOn ℝ ∞ ψ.symm ψ.target)
    (hsub : MapsTo e (Icc a b) ψ.source) (hc : ∀ t ∈ Icc a b, (ψ (e t)).1 = c) :
    HasFlatPath e a b := by
  set μ : ℝ → ℝ := fun t => (ψ (e t)).2
  have hμ : ContinuousOn μ (Icc a b) := (ψ.continuousOn.comp he hsub).snd
  have hinv : ∀ t ∈ Icc a b, ψ.symm (c, μ t) = e t := fun t ht => by
    rw [show (c, μ t) = ψ (e t) from Prod.ext (hc t ht).symm rfl, ψ.left_inv (hsub ht)]
  have hμi : InjOn μ (Icc a b) := fun s hs t ht h =>
    hei hs ht (by rw [← hinv s hs, ← hinv t ht, h])
  have himg : μ '' Icc a b = uIcc (μ a) (μ b) := by
    rcases hμ.strictMonoOn_of_injOn_Icc' hab.le hμi with h | h
    · rw [uIcc_of_le (h.monotoneOn (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le),
        hμ.image_Icc_of_monotoneOn hab.le h.monotoneOn]
    · rw [uIcc_of_ge (h.antitoneOn (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le),
        hμ.image_Icc_of_antitoneOn hab.le h.antitoneOn]
  set σ : ℝ → ℝ := fun t => μ a + (μ b - μ a) * Real.smoothTransition t
  have hσ : ∀ t, σ t ∈ μ '' Icc a b := fun t => by
    rw [himg]
    have h := (convex_uIcc (μ a) (μ b)).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
      (t := Real.smoothTransition t)
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    rwa [smul_eq_mul, mul_comm] at h
  have htgt : ∀ t, (c, σ t) ∈ ψ.target := fun t => by
    obtain ⟨x, hx, hxe⟩ := hσ t
    rw [← hxe, show (c, μ x) = ψ (e x) from Prod.ext (hc x hx).symm rfl]
    exact ψ.map_source (hsub hx)
  have hne : μ b - μ a ≠ 0 := sub_ne_zero.2 fun h =>
    hab.ne' (hμi (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le) h)
  refine ⟨fun t => ψ.symm (c, σ t), hψ.comp_contDiff (contDiff_const.prodMk
    (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff))) htgt,
    fun s hs t ht h => ?_, subset_antisymm ?_ ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h' : σ s = σ t :=
      congrArg Prod.snd (ψ.symm.injOn (htgt s) (htgt t) h : ((c, σ s) : ℝ × ℝ) = (c, σ t))
    exact smoothTransition_strictMonoOn.injOn hs ht
      (mul_left_cancel₀ hne (add_left_cancel h'))
  · rintro _ ⟨t, -, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hσ t
    exact ⟨x, hx, by rw [← hinv x hx, hxe]⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : μ x ∈ σ '' Icc (0 : ℝ) 1 := by
      have h := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := σ)
        (continuous_const.add
          (continuous_const.mul Real.smoothTransition.continuous)).continuousOn
      rw [uIcc_of_le zero_le_one] at h
      exact h (by simpa [σ] using himg ▸ mem_image_of_mem μ hx)
    obtain ⟨t, ht, hte⟩ := hx'
    exact ⟨t, ht, by simp only [hte, hinv x hx]⟩
  · simp [σ, Real.smoothTransition.zero_of_nonpos ht, hinv a (left_mem_Icc.2 hab.le)]
  · simp [σ, Real.smoothTransition.one_of_one_le ht, hinv b (right_mem_Icc.2 hab.le)]

/-- An arc of regular points of a level has a smooth injective parametrisation with the same ends
that stays on it at all parameters. -/
theorem exists_smooth_parametrisation_of_regular_arc {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {e : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1))
    (hei : InjOn e (Icc 0 1)) (heU : MapsTo e (Icc 0 1) U) {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, f (e t) = c) (hd : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ f (e t) ≠ 0) :
    ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧ InjOn F (Icc 0 1) ∧ F '' Icc 0 1 = e '' Icc 0 1 ∧
      F 0 = e 0 ∧ F 1 = e 1 ∧ ∀ t, F t ∈ e '' Icc 0 1 := by
  choose ψ hmem hψf hψs using fun t ht => exists_smoothChart_re hU hf (heU ht) (hd t ht)
  set e' : ℝ → ℂ := fun t => e (projIcc 0 1 zero_le_one t)
  have he' : Continuous e' := he.comp_continuous (by fun_prop) fun t => (projIcc 0 1 _ t).2
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, e' t = e t := fun t ht => by simp [e', projIcc_of_mem _ ht]
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun i : Icc (0 : ℝ) 1 => e' ⁻¹' (ψ i.1 i.2).source)
    (fun i => (ψ i.1 i.2).open_source.preimage he')
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, by simpa [heq t ht] using hmem t ht⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hstep : ∀ k : ℕ, k ≤ n → HasFlatPath e (k / N) ((k + 1) / N) := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by simpa [N] using hk
    have ha : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN).2 (by linarith)⟩
    have hI : Icc ((k : ℝ) / N) ((k + 1) / N) ⊆ Icc 0 1 :=
      Icc_subset_Icc ha.1 ((div_le_one hN).2 hk')
    obtain ⟨⟨i, hi⟩, hb⟩ := hball _ ha
    refine hasFlatPath_of_chart (div_lt_div_of_pos_right (lt_add_one _) hN) (he.mono hI)
      (hei.mono hI) (hψs i hi) (c := c) (fun t ht => ?_) fun t ht => ?_
    · have hlen : ((k : ℝ) + 1) / N - k / N = 1 / N := by ring
      have := hb (show t ∈ Metric.ball ((k : ℝ) / N) δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2])
      rwa [mem_preimage, heq t (hI ht)] at this
    · rw [hψf i hi _ ?_, hc t (hI ht)]
      have hlen : ((k : ℝ) + 1) / N - k / N = 1 / N := by ring
      have := hb (show t ∈ Metric.ball ((k : ℝ) / N) δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2])
      rwa [mem_preimage, heq t (hI ht)] at this
  have hall : ∀ k : ℕ, k ≤ n → HasFlatPath e 0 ((k + 1) / N) := by
    intro k
    induction k with
    | zero => intro _; simpa using hstep 0 (Nat.zero_le n)
    | succ k ih =>
      intro hk
      have h := hstep (k + 1) hk
      push_cast at h ⊢
      refine (ih (by omega)).trans (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hN.le) (hei.mono (Icc_subset_Icc le_rfl ?_)) h
      rw [div_le_one hN]
      have : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
      simp only [N]
      linarith
  have h1 := hall n le_rfl
  rw [show ((n : ℝ) + 1) / N = 1 from div_self hN.ne'] at h1
  obtain ⟨F, hF, hFi, hFim, hF0, hF1⟩ := h1
  refine ⟨F, hF, hFi, hFim, hF0 0 le_rfl, hF1 1 le_rfl, fun t => ?_⟩
  rcases le_or_gt t 0 with h | h
  · exact ⟨0, left_mem_Icc.2 zero_le_one, (hF0 t h).symm⟩
  rcases le_or_gt 1 t with h' | h'
  · exact ⟨1, right_mem_Icc.2 zero_le_one, (hF1 t h').symm⟩
  exact hFim.subset (mem_image_of_mem F ⟨h.le, h'.le⟩)

end Canon

end
