import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductEnded

/-!
# Disjoint unions of embeddings of bordisms

Product-ended embeddings of two bordisms with disjoint images give one of their disjoint union,
and the images continued by the products of their ends are disjoint.

## Main results

* `Canon.Bordism.IsProductEnded.sum`.
* `Canon.Bordism.extendedImage_sum`, `Canon.Bordism.IsProductEnded.disjoint_extendedImage`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {M N M' N' : ClosedManifold d} {W : UnorientedBordism M N}
  {W' : UnorientedBordism M' N'} {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ}
  {e₀' : M'.carrier → ℕ → ℝ} {e₁' : N'.carrier → ℕ → ℝ} {c₀ c₁ η η' : ℝ}
  {ι : W.carrier → (ℕ → ℝ) × ℝ} {ι' : W'.carrier → (ℕ → ℝ) × ℝ} {R R' : ℕ}

/-- Two maps immersed in the same coordinates give one immersed map on the disjoint union. -/
theorem IsImmersedIn.sum (h : IsImmersedIn W R ι) (h' : IsImmersedIn W' R ι') :
    IsImmersedIn (W.sum W') R (Sum.elim ι ι') := by
  have hs : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ (truncate R ∘ Sum.elim ι ι') := by
    rw [Sum.comp_elim]
    exact h.contMDiff.sumElim h'.contMDiff
  refine ⟨?_, hs, ?_⟩
  · rintro (w | w)
    exacts [h.eq_zero w, h'.eq_zero w]
  · rintro (w | w)
    · have hc := mfderiv_comp (I := collarModel d) (I' := collarModel d) w
        ((hs (Sum.inl w)).mdifferentiableAt (by simp))
        (hasMFDerivAt_inl (M' := W'.carrier) (q := w)).mdifferentiableAt
      rw [mfderiv_sumInl (p := Sum.inl w)] at hc
      have hi := h.injective_mfderiv w
      change Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ)
        ((truncate R ∘ Sum.elim ι ι') ∘ Sum.inl) w) at hi
      rw [hc] at hi
      exact hi
    · have hc := mfderiv_comp (I := collarModel d) (I' := collarModel d) w
        ((hs (Sum.inr w)).mdifferentiableAt (by simp))
        (hasMFDerivAt_inr (M := W.carrier) (q' := w)).mdifferentiableAt
      rw [(hasMFDerivAt_inr (M := W.carrier) (I := collarModel d)
        (q' := w)).mfderiv] at hc
      have hi := h'.injective_mfderiv w
      change Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ)
        ((truncate R ∘ Sum.elim ι ι') ∘ Sum.inr) w) at hi
      rw [hc] at hi
      exact hi

/-- Two product-ended embeddings with disjoint images form one of the disjoint union. -/
theorem IsProductEnded.sum (h : IsProductEnded W e₀ e₁ c₀ c₁ η ι)
    (h' : IsProductEnded W' e₀' e₁' c₀ c₁ η' ι') (hd : Disjoint (range ι) (range ι')) :
    IsProductEnded (W.sum W') (Sum.elim e₀ e₀') (Sum.elim e₁ e₁') c₀ c₁ (min η η')
      (Sum.elim ι ι') where
  exists_immersed := by
    obtain ⟨R, hR⟩ := h.exists_immersed
    obtain ⟨R', hR'⟩ := h'.exists_immersed
    exact ⟨max R R', (hR.mono (le_max_left _ _)).sum (hR'.mono (le_max_right _ _))⟩
  injective := h.injective.sumElim h'.injective fun a b ↦
    hd.ne_of_mem (mem_range_self a) (mem_range_self b)
  pos := lt_min h.pos h'.pos
  separated := by linarith [h.separated, min_le_left η η']
  apply_in := by
    rintro (x | x)
    exacts [h.apply_in x, h'.apply_in x]
  apply_out := by
    rintro (y | y)
    exacts [h.apply_out y, h'.apply_out y]
  time_mem := by
    rintro (w | w)
    exacts [h.time_mem w, h'.time_mem w]
  product_in := by
    rintro (x | x) t ht
    · obtain ⟨w, hw⟩ := h.product_in x t (Ico_subset_Ico_right (by simp) ht)
      exact ⟨Sum.inl w, hw⟩
    · obtain ⟨w, hw⟩ := h'.product_in x t (Ico_subset_Ico_right (by simp) ht)
      exact ⟨Sum.inr w, hw⟩
  product_out := by
    rintro (y | y) t ht
    · obtain ⟨w, hw⟩ := h.product_out y t
        (Ioc_subset_Ioc_left (sub_le_sub_left (min_le_left _ _) _) ht)
      exact ⟨Sum.inl w, hw⟩
    · obtain ⟨w, hw⟩ := h'.product_out y t
        (Ioc_subset_Ioc_left (sub_le_sub_left (min_le_right _ _) _) ht)
      exact ⟨Sum.inr w, hw⟩
  slice_in := by
    rintro (w | w) hw <;> rw [Sum.elim_range]
    · exact Or.inl (h.slice_in w (hw.trans_le (by simp)))
    · exact Or.inr (h'.slice_in w (hw.trans_le (by simp)))
  slice_out := by
    rintro (w | w) hw <;> rw [Sum.elim_range]
    · exact Or.inl
        (h.slice_out w (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hw))
    · exact Or.inr
        (h'.slice_out w (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) hw))

/-- The continued image of a disjoint union is the union of the continued images. -/
theorem extendedImage_sum :
    extendedImage (W := W.sum W') (Sum.elim e₀ e₀') (Sum.elim e₁ e₁') c₀ c₁ (Sum.elim ι ι') =
      extendedImage W e₀ e₁ c₀ c₁ ι ∪ extendedImage W' e₀' e₁' c₀ c₁ ι' := by
  simp only [extendedImage]
  erw [Sum.elim_range, Sum.elim_range, Sum.elim_range]
  rw [union_prod, union_prod]
  ac_rfl

/-- Continued images of product-ended embeddings with disjoint images are disjoint. -/
theorem IsProductEnded.disjoint_extendedImage (h : IsProductEnded W e₀ e₁ c₀ c₁ η ι)
    (h' : IsProductEnded W' e₀' e₁' c₀ c₁ η' ι') (hd : Disjoint (range ι) (range ι')) :
    Disjoint (extendedImage W e₀ e₁ c₀ c₁ ι) (extendedImage W' e₀' e₁' c₀ c₁ ι') := by
  have hc : c₀ < c₁ := by linarith [h.separated, h.pos]
  have hin : ∀ x, (e₀ x, c₀) ∈ range ι := fun x ↦ ⟨_, h.apply_in x⟩
  have hout : ∀ y, (e₁ y, c₁) ∈ range ι := fun y ↦ ⟨_, h.apply_out y⟩
  have hin' : ∀ x, (e₀' x, c₀) ∈ range ι' := fun x ↦ ⟨_, h'.apply_in x⟩
  have hout' : ∀ y, (e₁' y, c₁) ∈ range ι' := fun y ↦ ⟨_, h'.apply_out y⟩
  have htime : ∀ q ∈ range ι, q.2 ∈ Icc c₀ c₁ := by rintro _ ⟨w, rfl⟩; exact h.time_mem w
  have htime' : ∀ q ∈ range ι', q.2 ∈ Icc c₀ c₁ := by rintro _ ⟨w, rfl⟩; exact h'.time_mem w
  rw [disjoint_left]
  rintro ⟨p, t⟩ ((hq | ⟨⟨x, hx⟩, ht⟩) | ⟨⟨y, hy⟩, ht⟩)
    ((hq' | ⟨⟨x', hx'⟩, ht'⟩) | ⟨⟨y', hy'⟩, ht'⟩)
  all_goals (try simp only [mem_Iic, mem_Ici] at *)
  · exact disjoint_left.1 hd hq hq'
  · obtain rfl : t = c₀ := le_antisymm ht' (htime _ hq).1
    subst hx'
    exact disjoint_left.1 hd hq (hin' x')
  · obtain rfl : t = c₁ := le_antisymm (htime _ hq).2 ht'
    subst hy'
    exact disjoint_left.1 hd hq (hout' y')
  · obtain rfl : t = c₀ := le_antisymm ht (htime' _ hq').1
    subst hx
    exact disjoint_left.1 hd (hin x) hq'
  · subst hx
    exact disjoint_left.1 hd (hin x) (hx' ▸ hin' x')
  · exact absurd (ht'.trans ht) hc.not_ge
  · obtain rfl : t = c₁ := le_antisymm (htime' _ hq').2 ht
    subst hy
    exact disjoint_left.1 hd (hout y) hq'
  · exact absurd (ht.trans ht') hc.not_ge
  · subst hy
    exact disjoint_left.1 hd (hout y) (hy' ▸ hout' y')

end Canon.Bordism
