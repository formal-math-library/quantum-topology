import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep

/-!
# Pushing a side into itself along a collar

In a collar of a level `H = 0` in which `H` is the second coordinate, a compact part of the level
is pushed to a small height by an injective map of the side `0 ≤ H` into itself, and a compact part
of the side meeting the level only there goes above that height.

## Main results

* `Canon.Smoothing.exists_collar_push`
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.Smoothing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A compact part `K₁ × 0` of the level is pushed to the height `η` by an injective map of the
side into itself that lowers no point; a compact part `C` of the side meeting the level only in it
goes above that height, off the level. -/
theorem exists_collar_push {A : Set ℂ} (hA : IsOpen A) {W : Set X} {H : X → ℝ}
    (ι : OpenPartialHomeomorph (ℂ × ℝ) X) (hsrc : ι.source = A ×ˢ Ioo (-1) 1) (hW : ι.target ⊆ W)
    (hH : ContinuousOn H W) (hιH : ∀ p ∈ ι.source, H (ι p) = p.2) {K₁ : Set ℂ} (hK₁ : IsCompact K₁)
    (hK₁A : K₁ ⊆ A) {C : Set X} (hC : IsCompact C) (hCS : ∀ y ∈ C, y ∈ W ∧ 0 ≤ H y)
    (hClev : ∀ y ∈ C, H y = 0 → ∃ z ∈ K₁, ι (z, 0) = y) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (η : ℝ) (σ : X → X), 0 < η ∧ η < η₀ ∧ η < 1 / 2 ∧
      ContinuousOn σ {y | y ∈ W ∧ 0 ≤ H y} ∧ InjOn σ {y | y ∈ W ∧ 0 ≤ H y} ∧
      MapsTo σ {y | y ∈ W ∧ 0 ≤ H y} {y | y ∈ W ∧ 0 ≤ H y} ∧
      (∀ z ∈ K₁, σ (ι (z, 0)) = ι (z, η)) ∧
      ∀ y ∈ C, η ≤ H (σ y) ∧ (H (σ y) = η → H y = 0) := by
  classical
  obtain ⟨χ₀, hχ₀, hχ₁, hχs, hχA⟩ := exists_contDiff_bump hK₁ hA hK₁A
  set χ : ℂ → ℝ := fun z => max 0 (min 1 (χ₀ z)) with hχ
  have hχc : Continuous χ := continuous_const.max (continuous_const.min hχ₀.continuous)
  have hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set Kχ := tsupport χ₀
  have hKχ : IsCompact Kχ := hχs
  have hχout : ∀ z, z ∉ Kχ → χ z = 0 := fun z hz => by
    simp [hχ, image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨N₁, hK₁N, hN₁, hN₁χ⟩ : ∃ N₁, K₁ ⊆ N₁ ∧ IsOpen N₁ ∧ ∀ z ∈ N₁, χ z = 1 := by
    obtain ⟨N₁, hN₁, hK, h⟩ := eventually_nhdsSet_iff_exists.1 hχ₁
    exact ⟨N₁, hK, hN₁, fun z hz => by simp [hχ, h z hz]⟩
  have hN₁A : N₁ ⊆ A := fun z hz => hχA (by
    by_contra hzK
    exact zero_ne_one ((hχout z hzK).symm.trans (hN₁χ z hz)))
  have hmem : ∀ z ∈ A, ∀ r ∈ Ioo (-1 : ℝ) 1, (z, r) ∈ ι.source := fun z hz r hr =>
    hsrc.symm ▸ ⟨hz, hr⟩
  -- the height of `C` away from the pushed part
  set U₁ := ι '' (N₁ ×ˢ Ioo (-1 : ℝ) (1 / 2))
  have hU₁ : IsOpen U₁ := ι.isOpen_image_of_subset_source (hN₁.prod isOpen_Ioo) fun p hp =>
    hmem _ (hN₁A hp.1) _ ⟨hp.2.1, hp.2.2.trans (by norm_num)⟩
  obtain ⟨m, hm, hmle⟩ := (hC.diff hU₁).exists_forall_le' (a := (0 : ℝ))
    (hH.mono fun y hy => (hCS y hy.1).1) fun y hy => (hCS y hy.1).2.lt_of_ne fun h0 => by
      obtain ⟨z, hz, rfl⟩ := hClev y hy.1 h0.symm
      exact hy.2 ⟨(z, 0), ⟨hK₁N hz, by norm_num⟩, rfl⟩
  set η := min (η₀ / 2) (min (m / 2) (1 / 4))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hη0 : η ≤ η₀ / 2 := min_le_left _ _
  have hηm : η ≤ m / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- the push
  set P : Set X := ι '' (Kχ ×ˢ Icc (0 : ℝ) (1 / 2))
  have hPsrc : Kχ ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ ι.source := fun p hp =>
    hmem _ (hχA hp.1) _ ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hP : IsClosed P := ((hKχ.prod isCompact_Icc).image_of_continuousOn
    (ι.continuousOn.mono hPsrc)).isClosed
  set f : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, p.2 + η * χ p.1 * (1 - 2 * p.2))
  have hf : ∀ p ∈ Kχ ×ˢ Icc (0 : ℝ) (1 / 2), f p ∈ Kχ ×ˢ Icc (0 : ℝ) (1 / 2) ∧
      p.2 ≤ (f p).2 := fun p ⟨hp1, hp2⟩ => by
    obtain ⟨h1, h2⟩ := hχ01 p.1
    have h3 : η * χ p.1 ≤ 1 / 4 := (mul_le_mul_of_nonneg_left h2 hη.le).trans (by linarith)
    have h4 : 0 ≤ η * χ p.1 := mul_nonneg hη.le h1
    have h5 : 0 ≤ η * χ p.1 * (1 - 2 * p.2) := mul_nonneg h4 (by linarith [hp2.2])
    have h6 : η * χ p.1 * (1 - 2 * p.2) ≤ 1 / 4 * (1 - 2 * p.2) :=
      mul_le_mul_of_nonneg_right h3 (by linarith [hp2.2])
    refine ⟨⟨hp1, ?_, ?_⟩, ?_⟩ <;> simp only [f] <;> linarith [hp2.1, hp2.2]
  set σ : X → X := fun y => if y ∈ P then ι (f (ι.symm y)) else y
  have hin : ∀ p ∈ Kχ ×ˢ Icc (0 : ℝ) (1 / 2), σ (ι p) = ι (f p) := fun p hp =>
    (if_pos (mem_image_of_mem ι hp)).trans (by rw [ι.left_inv (hPsrc hp)])
  have hout : ∀ y ∉ P, σ y = y := fun y hy => if_neg hy
  set S : Set X := {y | y ∈ W ∧ 0 ≤ H y}
  have hσP : ∀ y ∈ P, σ y ∈ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact hin p hp ▸ mem_image_of_mem ι (hf p hp).1
  have hPS : P ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hW (ι.map_source (hPsrc hp)), by rw [hιH _ (hPsrc hp)]; exact hp.2.1⟩
  have hup : ∀ y ∈ S, H y ≤ H (σ y) := fun y _ => by
    by_cases hy : y ∈ P
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hin p hp, hιH _ (hPsrc hp), hιH _ (hPsrc (hf p hp).1)]
      exact (hf p hp).2
    · rw [hout y hy]
  refine ⟨η, σ, hη, by linarith, by linarith, fun x hx => ?_, fun x _ y _ hxy => ?_,
    fun y hy => ?_, fun z hz => ?_, fun y hy => ?_⟩
  · -- continuity
    set U₀ := ι '' ({z | z ∈ A ∧ 0 < χ z} ×ˢ Ioo (-1 : ℝ) (1 / 2))
    have hU₀ : IsOpen U₀ := ι.isOpen_image_of_subset_source
      ((hA.inter (isOpen_lt continuous_const hχc)).prod isOpen_Ioo) fun p hp =>
        hmem _ hp.1.1 _ ⟨hp.2.1, hp.2.2.trans (by norm_num)⟩
    have hcover : S ⊆ P ∪ (S \ U₀) := fun y hy => by
      by_cases h0 : y ∈ U₀
      · obtain ⟨p, hp, rfl⟩ := h0
        have hps := hmem _ hp.1.1 _ ⟨hp.2.1, hp.2.2.trans (by norm_num : (1 : ℝ) / 2 < 1)⟩
        exact .inl ⟨p, ⟨by_contra fun hz => (hp.1.2).ne' (hχout _ hz),
          (hιH p hps ▸ hy.2 : (0 : ℝ) ≤ p.2), hp.2.2.le⟩, rfl⟩
      · exact .inr ⟨hy, h0⟩
    refine ContinuousWithinAt.mono ?_ hcover
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hxP : x ∈ P
      · have hc : ContinuousOn (fun y => ι (f (ι.symm y))) P := by
          have hP' : P ⊆ ι.target := by
            rintro _ ⟨p, hp, rfl⟩
            exact ι.map_source (hPsrc hp)
          refine ι.continuousOn.comp ((show Continuous f by fun_prop).comp_continuousOn
            (ι.continuousOn_symm.mono hP')) ?_
          rintro _ ⟨p, hp, rfl⟩
          simp only [ι.left_inv (hPsrc hp)]
          exact hPsrc (hf p hp).1
        exact (hc x hxP).congr (fun y hy => if_pos hy) (if_pos hxP)
      · exact continuousWithinAt_of_notMem_closure (hP.closure_eq.symm ▸ hxP)
    · by_cases hx0 : x ∈ U₀
      · refine continuousWithinAt_of_notMem_closure fun hcl => ?_
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl U₀ hU₀ hx0
        exact hy'.2 hy
      · refine continuousWithinAt_id.congr (fun y hy => ?_) ?_ <;>
          [skip; have hy : x ∈ S \ U₀ := ⟨hx, hx0⟩]
        all_goals
          obtain ⟨-, hy⟩ := hy
          show (if _ then _ else _) = _
          split_ifs with hyP
          swap
          · rfl
          obtain ⟨p, hp, rfl⟩ := hyP
          rw [ι.left_inv (hPsrc hp)]
          refine congrArg ι (Prod.ext rfl ?_)
          show p.2 + η * χ p.1 * (1 - 2 * p.2) = p.2
          rcases (hχ01 p.1).1.eq_or_lt with h0 | h0
          · rw [← h0]; ring
          · rcases hp.2.2.eq_or_lt with h1 | h1
            · rw [h1]; ring
            · exact absurd ⟨p, ⟨⟨hχA hp.1, h0⟩, by linarith [hp.2.1], h1⟩, rfl⟩ hy
  · -- injectivity
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
    · obtain ⟨p, hp, rfl⟩ := hxP
      obtain ⟨q, hq, rfl⟩ := hyP
      rw [hin p hp, hin q hq] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (ι.injOn (hPsrc (hf p hp).1) (hPsrc (hf q hq).1) hxy)
      refine congrArg ι (Prod.ext h1 ?_)
      rw [← h1] at h2
      have h3 : 0 < 1 - 2 * (η * χ p.1) := by
        linarith [(mul_le_mul_of_nonneg_left (hχ01 p.1).2 hη.le).trans (by linarith : η * 1 ≤ 1/4)]
      exact mul_left_cancel₀ h3.ne' (by linarith)
    · exact absurd (hout y hyP ▸ hxy ▸ hσP x hxP) hyP
    · exact absurd (hout x hxP ▸ hxy.symm ▸ hσP y hyP) hxP
    · rwa [hout x hxP, hout y hyP] at hxy
  · by_cases hyP : y ∈ P
    · exact hPS (hσP y hyP)
    · rwa [hout y hyP]
  · have hzK : z ∈ Kχ := by_contra fun h => zero_ne_one ((hχout z h).symm.trans (hN₁χ z (hK₁N hz)))
    rw [hin (z, 0) ⟨hzK, by norm_num⟩]
    simp [f, hN₁χ z (hK₁N hz)]
  · by_cases hy1 : y ∈ U₁
    · obtain ⟨p, hp, rfl⟩ := hy1
      have hps := hmem _ (hN₁A hp.1) _ ⟨hp.2.1, hp.2.2.trans (by norm_num : (1 : ℝ) / 2 < 1)⟩
      have hpK : p ∈ Kχ ×ˢ Icc (0 : ℝ) (1 / 2) :=
        ⟨by_contra fun h => zero_ne_one ((hχout _ h).symm.trans (hN₁χ _ hp.1)),
          (hιH p hps ▸ (hCS _ hy).2 : (0 : ℝ) ≤ p.2), hp.2.2.le⟩
      rw [hin p hpK, hιH _ (hPsrc (hf p hpK).1), hιH _ hps]
      simp only [f, hN₁χ _ hp.1, mul_one]
      have h1 : 0 ≤ p.2 := hpK.2.1
      refine ⟨?_, fun h => ?_⟩
      · linarith [mul_le_mul_of_nonneg_right hη4 h1]
      · have : p.2 * (1 - 2 * η) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
    · have h1 := hmle y ⟨hy, hy1⟩
      have h2 := hup y (hCS y hy)
      exact ⟨by linarith, fun h => by linarith⟩

end Canon.Smoothing

end
