import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Straightening

/-!
# Any two product-ended embeddings of a bordism are joined

Each of two embeddings with product ends is straightened with its ends at rest, and the straight
ones are joined along given paths of the ends. Run one after the other with pauses in between,
this is one smooth family of embeddings with product ends.

## Main definitions

* `Canon.Bordism.flatStep`: the schedule which the ends follow.

## Main results

* `Canon.Bordism.IsProductEnded.exists_family`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {M N : ClosedManifold d} {W : UnorientedBordism M N}

/-- The step from `0`, held up to `2/5`, to `1`, held from `3/5` on. -/
def flatStep (t : ℝ) : ℝ := Real.smoothTransition (5 * t - 2)

/-- The flat step lies in the unit interval. -/
theorem flatStep_mem (t : ℝ) : flatStep t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The flat step is smooth. -/
theorem contDiff_flatStep : ContDiff ℝ ∞ flatStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The flat step is `0` up to `2 / 5`. -/
theorem flatStep_of_le {t : ℝ} (h : t ≤ 2 / 5) : flatStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The flat step is `1` from `3 / 5` on. -/
theorem flatStep_of_ge {t : ℝ} (h : 3 / 5 ≤ t) : flatStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Product ends of a width are product ends of every smaller positive width. -/
theorem IsProductEnded.of_width_le {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ}
    {c₀ c₁ η ε : ℝ} {ι : W.carrier → (ℕ → ℝ) × ℝ} (h : IsProductEnded W e₀ e₁ c₀ c₁ η ι)
    (hε : 0 < ε) (hle : ε ≤ η) : IsProductEnded W e₀ e₁ c₀ c₁ ε ι where
  exists_immersed := h.exists_immersed
  injective := h.injective
  pos := hε
  separated := by linarith [h.separated]
  apply_in := h.apply_in
  apply_out := h.apply_out
  time_mem := h.time_mem
  product_in x t ht := h.product_in x t ⟨ht.1, by linarith [ht.2]⟩
  product_out y t ht := h.product_out y t ⟨by linarith [ht.1], ht.2⟩
  slice_in w hw := h.slice_in w (by linarith)
  slice_out w hw := h.slice_out w (by linarith)

variable {a₀ a₁ : M.carrier → ℕ → ℝ} {b₀ b₁ : N.carrier → ℕ → ℝ} {p₀ p₁ q₀ q₁ η₀ η₁ : ℝ}
  {ι₀ ι₁ : W.carrier → (ℕ → ℝ) × ℝ}

/-- Two embeddings with product ends are joined by embeddings with product ends, whose ends follow
given paths and whose times move linearly, both at the schedule `flatStep`. -/
theorem IsProductEnded.exists_family (h : IsProductEnded W a₀ b₀ p₀ q₀ η₀ ι₀)
    (h' : IsProductEnded W a₁ b₁ p₁ q₁ η₁ ι₁) {A : ℝ → M.carrier → ℕ → ℝ}
    {B : ℝ → N.carrier → ℕ → ℝ} (hA : IsEndPath A) (hB : IsEndPath B)
    (hA₀ : A 0 = a₀) (hA₁ : A 1 = a₁) (hB₀ : B 0 = b₀) (hB₁ : B 1 = b₁) :
    ∃ (F : (Fin 1 → ℝ) → W.carrier → (ℕ → ℝ) × ℝ) (ε : ℝ), IsSmoothFamily W F ∧
      (∀ s, s 0 = 0 → F s = ι₀) ∧ (∀ s, s 0 = 1 → F s = ι₁) ∧
      ∀ s, s 0 ∈ Icc (0 : ℝ) 1 →
        IsProductEnded W (A (flatStep (s 0))) (B (flatStep (s 0)))
          ((1 - flatStep (s 0)) * p₀ + flatStep (s 0) * p₁)
          ((1 - flatStep (s 0)) * q₀ + flatStep (s 0) * q₁) ε (F s) := by
  obtain ⟨F₀, ε₀, ⟨R₀, hz₀, hs₀⟩, hF₀, hp₀, hst₀⟩ := h.exists_family_isStraight
  obtain ⟨F₁, ε₁, ⟨R₁, hz₁, hs₁⟩, hF₁, hp₁, hst₁⟩ := h'.exists_family_isStraight
  set one : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨G, εG, ⟨R₂, hzG, hsG⟩, hG₀, hG₁, hpG⟩ :=
    (hst₀ one rfl).exists_family (hst₁ one rfl) hA hB hA₀ hA₁ hB₀ hB₁
  set u₀ : ℝ → ℝ := fun t ↦ Real.smoothTransition (5 * t)
  set u₁ : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition (5 * t - 4)
  set H : ℝ → W.carrier → (ℕ → ℝ) × ℝ := fun t ↦
    if t < 3 / 10 then F₀ (fun _ ↦ u₀ t)
    else if t < 7 / 10 then G (fun _ ↦ flatStep t) else F₁ fun _ ↦ u₁ t
  -- on the pauses the neighbouring pieces agree
  have hu₀ : ∀ t : ℝ, 1 / 5 ≤ t → u₀ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  have hu₁ : ∀ t : ℝ, t ≤ 4 / 5 → u₁ t = 1 := fun t ht ↦ by
    simp only [u₁, Real.smoothTransition.zero_of_nonpos (show 5 * t - 4 ≤ 0 by linarith), sub_zero]
  have h01 : ∀ t : ℝ, 1 / 5 ≤ t → t ≤ 2 / 5 → F₀ (fun _ ↦ u₀ t) = G fun _ ↦ flatStep t :=
    fun t ht ht' ↦ by rw [hu₀ t ht, hG₀ _ (flatStep_of_le ht')]
  have h12 : ∀ t : ℝ, 3 / 5 ≤ t → t ≤ 4 / 5 → G (fun _ ↦ flatStep t) = F₁ fun _ ↦ u₁ t :=
    fun t ht ht' ↦ by rw [hu₁ t ht', hG₁ _ (flatStep_of_ge ht)]
  set R := max R₀ (max R₁ R₂)
  have hle₀ : R₀ ≤ R := le_max_left _ _
  have hle₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hpiece : ∀ {F : (Fin 1 → ℝ) → W.carrier → (ℕ → ℝ) × ℝ} {r : ℕ} {u : ℝ → ℝ}, r ≤ R →
      (∀ s w j, r ≤ j → (F s w).1 j = 0) →
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞
        (fun q : (Fin 1 → ℝ) × W.carrier ↦ truncate r (F q.1 q.2)) → ContDiff ℝ ∞ u →
      ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
        fun q : ℝ × W.carrier ↦ truncate R (F (fun _ ↦ u q.1) q.2) := by
    intro F r u hr hz hs hu
    have h1 := (contMDiff_prod_module_iff _).1 (hs.comp
      (((contDiff_pi.2 fun _ ↦ hu).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    refine (contMDiff_prod_module_iff _).2 ⟨contMDiff_pi_space.2 fun j ↦ ?_, h1.2⟩
    by_cases hj : (j : ℕ) < r
    · exact contMDiff_pi_space.1 h1.1 ⟨j, hj⟩
    · exact (contMDiff_const (c := (0 : ℝ))).congr fun q ↦ hz _ q.2 j (not_lt.1 hj)
  have hc₀ := hpiece hle₀ hz₀ hs₀ (u := u₀)
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hc₂ := hpiece hle₂ hzG hsG (u := flatStep) contDiff_flatStep
  have hc₁ := hpiece hle₁ hz₁ hs₁ (u := u₁) (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hHs : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
      fun q : ℝ × W.carrier ↦ truncate R (H q.1 q.2) := by
    rintro ⟨t, w⟩
    rcases lt_or_ge t (3 / 10) with ht | ht
    · refine (hc₀ (t, w)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
        (show ((t, w) : ℝ × W.carrier) ∈ Prod.fst ⁻¹' Iio (3 / 10) from ht)] with q hq
      have hq' : q.1 < 3 / 10 := hq
      simp only [H, hq', if_true]
    rcases lt_or_ge t (13 / 20) with ht' | ht'
    · refine (hc₂ (t, w)).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_Ioo (a := (1 / 5 : ℝ)) (b := 7 / 10)).preimage
        continuous_fst).mem_nhds (show ((t, w) : ℝ × W.carrier) ∈ Prod.fst ⁻¹' Ioo (1 / 5) (7 / 10)
          from ⟨by linarith, by linarith⟩)] with q hq
      obtain ⟨hq₁, hq₂⟩ := hq
      by_cases hq' : q.1 < 3 / 10
      · simp only [H, hq', if_true, h01 q.1 hq₁.le (by linarith)]
      · simp only [H, hq', hq₂, if_true, if_false]
    · refine (hc₁ (t, w)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show ((t, w) : ℝ × W.carrier) ∈ Prod.fst ⁻¹' Ioi (3 / 5) from
          (show (3 / 5 : ℝ) < t by linarith))] with q hq
      have hq₁ : 3 / 5 < q.1 := hq
      have hn : ¬ q.1 < 3 / 10 := by linarith
      by_cases hq' : q.1 < 7 / 10
      · simp only [H, hn, hq', if_true, if_false, h12 q.1 hq₁.le (by linarith)]
      · simp only [H, hn, hq', if_false]
  set ε := min ε₀ (min εG ε₁)
  have he₀ : 0 < ε₀ := (hp₀ one ⟨zero_le_one, le_rfl⟩).pos
  have heG : 0 < εG := (hpG one ⟨zero_le_one, le_rfl⟩).pos
  have he₁ : 0 < ε₁ := (hp₁ one ⟨zero_le_one, le_rfl⟩).pos
  have hεpos : 0 < ε := lt_min he₀ (lt_min heG he₁)
  refine ⟨fun s ↦ H (s 0), ε, ⟨R, fun s w j hj ↦ ?_, hHs.comp
    (((contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩,
    fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [H]
    split_ifs
    · exact hz₀ _ w j (hle₀.trans hj)
    · exact hzG _ w j (hle₂.trans hj)
    · exact hz₁ _ w j (hle₁.trans hj)
  · simp only [H, hs, show (0 : ℝ) < 3 / 10 by norm_num, if_true]
    exact hF₀ _ (by simp [u₀])
  · simp only [H, hs, show ¬ (1 : ℝ) < 3 / 10 by norm_num, show ¬ (1 : ℝ) < 7 / 10 by norm_num,
      if_false]
    exact hF₁ _ (sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (by norm_num)).symm)
  simp only [H]
  split_ifs with ht ht'
  · rw [flatStep_of_le (by linarith), hA₀, hB₀]
    simpa using (hp₀ (fun _ ↦ u₀ (s 0))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).of_width_le hεpos
        (min_le_left _ _)
  · exact (hpG (fun _ ↦ flatStep (s 0)) (flatStep_mem _)).toIsProductEnded.of_width_le hεpos
      ((min_le_right _ _).trans (min_le_left _ _))
  · rw [flatStep_of_ge (by linarith), hA₁, hB₁]
    simpa using (hp₁ (fun _ ↦ u₁ (s 0))
      ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩).of_width_le hεpos
          ((min_le_right _ _).trans (min_le_right _ _))

end Canon.Bordism
