import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductEnded

/-!
# Composing straight embeddings

Two bordisms embedded between `c₀` and `c₁` and between `c₁` and `c₂`, with the same embedding of
their common boundary, together embed the composite bordism. If both embeddings are straight, so is
this one, also along the seam, and its continued image agrees before the middle time, and a little
beyond it, with that of the first, and after it with that of the second.

## Main results

* `Canon.Bordism.IsStraight.comp`: the glued embedding is straight.
* `Canon.Bordism.extendedImage_compEmbedding_inter_lt`,
  `Canon.Bordism.extendedImage_compEmbedding_inter_gt`: its continued image on either side.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold (halfLineCoord halfLineMk)

variable {d : ℕ} {M N P : ClosedManifold d}

variable {W : UnorientedBordism M N} {V : UnorientedBordism N P}
  {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {e₂ : P.carrier → ℕ → ℝ}
  {c₀ c₁ c₂ η η' : ℝ} {ι : W.carrier → (ℕ → ℝ) × ℝ} {κ : V.carrier → (ℕ → ℝ) × ℝ}

/-- The map of the composite bordism given on its two parts. -/
def compEmbedding (hι : IsProductEnded W e₀ e₁ c₀ c₁ η ι)
    (hκ : IsProductEnded V e₁ e₂ c₁ c₂ η' κ) : (W.comp V).carrier → (ℕ → ℝ) × ℝ :=
  (W.gluing V).desc ι κ fun y ↦ (hι.apply_out y).trans (hκ.apply_in y).symm

section ProductEnded

variable (hι : IsProductEnded W e₀ e₁ c₀ c₁ η ι) (hκ : IsProductEnded V e₁ e₂ c₁ c₂ η' κ)

/-- On the first bordism the composite of two embeddings is the first. -/
theorem compEmbedding_inl (w : W.carrier) :
    compEmbedding hι hκ ((W.gluing V).inl w) = ι w :=
  rfl

/-- On the second bordism the composite of two embeddings is the second. -/
theorem compEmbedding_inr (v : V.carrier) :
    compEmbedding hι hκ ((W.gluing V).inr v) = κ v :=
  rfl

/-- The image of the composite is that of its two parts. -/
theorem range_compEmbedding : range (compEmbedding hι hκ) = range ι ∪ range κ := by
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨z, rfl⟩
    rcases (W.gluing V).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
    exacts [.inl ⟨w, rfl⟩, .inr ⟨v, rfl⟩]
  · rintro _ ⟨w, rfl⟩
    exact ⟨(W.gluing V).inl w, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨(W.gluing V).inr v, rfl⟩

/-- The composite of two embeddings is injective. -/
theorem injective_compEmbedding : Injective (compEmbedding hι hκ) := by
  have key : ∀ w v, ι w = κ v → (W.gluing V).inl w = (W.gluing V).inr v := fun w v h ↦ by
    have ht : (ι w).2 = c₁ := le_antisymm (hι.time_mem w).2 (h ▸ (hκ.time_mem v).1)
    obtain ⟨y, hy⟩ := hι.slice_out w (by linarith [hι.pos])
    have hw : ι w = (e₁ y, c₁) := Prod.ext hy.symm ht
    exact (W.gluing V).inl_eq_inr_iff.2 ⟨y, hι.injective (hw.trans (hι.apply_out y).symm),
      hκ.injective ((h.symm.trans hw).trans (hκ.apply_in y).symm)⟩
  intro a b h
  rcases (W.gluing V).exists_inl_or_inr a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases (W.gluing V).exists_inl_or_inr b with ⟨b, rfl⟩ | ⟨b, rfl⟩
  exacts [congrArg _ (hι.injective h), key a b h, (key b a h.symm).symm,
    congrArg _ (hκ.injective h)]

/-- Until shortly after the middle time the continued image is that of the first part. -/
theorem extendedImage_compEmbedding_inter_lt :
    extendedImage (W.comp V) e₀ e₂ c₀ c₂ (compEmbedding hι hκ) ∩ {q | q.2 < c₁ + η'} =
      extendedImage W e₀ e₁ c₀ c₁ ι ∩ {q | q.2 < c₁ + η'} := by
  ext ⟨a, t⟩
  simp only [extendedImage, range_compEmbedding, mem_inter_iff, mem_union, mem_prod, mem_Iic,
    mem_Ici]
  refine and_congr_left fun (ht : t < c₁ + η') ↦ ⟨?_, ?_⟩
  · rintro (((h | ⟨v, hv⟩) | h) | ⟨-, h⟩)
    · exact .inl (.inl h)
    · have h₁ : (κ v).1 = a := congrArg Prod.fst hv
      have h₂ : (κ v).2 = t := congrArg Prod.snd hv
      exact .inr ⟨h₁ ▸ hκ.slice_in v (h₂ ▸ ht), h₂ ▸ (hκ.time_mem v).1⟩
    · exact .inl (.inr h)
    · linarith [hκ.pos, hκ.separated]
  · rintro ((h | h) | ⟨⟨y, rfl⟩, h⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr h)
    · exact .inl (.inl (.inr (hκ.product_in y t ⟨h, ht⟩)))

/-- From shortly before the middle time the continued image is that of the second part. -/
theorem extendedImage_compEmbedding_inter_gt :
    extendedImage (W.comp V) e₀ e₂ c₀ c₂ (compEmbedding hι hκ) ∩ {q | c₁ - η < q.2} =
      extendedImage V e₁ e₂ c₁ c₂ κ ∩ {q | c₁ - η < q.2} := by
  ext ⟨a, t⟩
  simp only [extendedImage, range_compEmbedding, mem_inter_iff, mem_union, mem_prod, mem_Iic,
    mem_Ici]
  refine and_congr_left fun (ht : c₁ - η < t) ↦ ⟨?_, ?_⟩
  · rintro (((⟨w, hw⟩ | h) | ⟨-, h⟩) | h)
    · have h₁ : (ι w).1 = a := congrArg Prod.fst hw
      have h₂ : (ι w).2 = t := congrArg Prod.snd hw
      exact .inl (.inr ⟨h₁ ▸ hι.slice_out w (h₂ ▸ ht), h₂ ▸ (hι.time_mem w).2⟩)
    · exact .inl (.inl h)
    · linarith [hι.pos, hι.separated]
    · exact .inr h
  · rintro ((h | ⟨⟨y, rfl⟩, h⟩) | h)
    · exact .inl (.inl (.inr h))
    · exact .inl (.inl (.inl (hι.product_out y t ⟨ht, h⟩)))
    · exact .inr h

end ProductEnded

namespace IsStraight

variable (hι : IsStraight W e₀ e₁ c₀ c₁ η ι) (hκ : IsStraight V e₁ e₂ c₁ c₂ η' κ)

/-- Along the seam the composite is the product of the middle embedding with time. -/
theorem compEmbedding_seam (y : N.carrier) {t : ℝ} (ht : |t| < min η η') :
    compEmbedding hι.toIsProductEnded hκ.toIsProductEnded ((W.gluing V).seam (y, t)) =
      (e₁ y, c₁ + t) := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 ht
  rcases le_or_gt t 0 with h | h
  · rw [(W.gluing V).seam_of_nonpos h, compEmbedding_inl]
    exact (hι.straight_out (y, halfLineMk (-t)) (by simp [h, abs_of_nonpos h ▸ h₁])).trans
      (by simp [h])
  · rw [(W.gluing V).seam_of_nonneg h.le, compEmbedding_inr]
    exact (hκ.straight_in (y, halfLineMk t) (by simp [abs_of_pos h ▸ h₂, hκ.pos])).trans
      (by simp [h.le])

/-- Straight embeddings compose to a straight embedding of the composite bordism. -/
theorem comp : IsStraight (W.comp V) e₀ e₂ c₀ c₂ (min η η')
    (compEmbedding hι.toIsProductEnded hκ.toIsProductEnded) := by
  obtain ⟨R₁, hR₁⟩ := hι.exists_immersed
  obtain ⟨R₂, hR₂⟩ := hκ.exists_immersed
  set R := max R₁ R₂
  have hιR := hR₁.mono (le_max_left R₁ R₂)
  have hκR := hR₂.mono (le_max_right R₁ R₂)
  set G := W.gluing V
  set γ : G.Space → (ℕ → ℝ) × ℝ := compEmbedding hι.toIsProductEnded hκ.toIsProductEnded
  set F : G.Space → (Fin R → ℝ) × ℝ := truncate R ∘ γ
  have hη : 0 < min η η' := lt_min hι.pos hκ.pos
  -- the two open pieces
  have hsl : ∀ w ∈ G.away₁, ContMDiffAt (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ F (G.inl w) :=
    fun w hw ↦ (G.isLocalDiffeomorphAt_inl hw).contMDiffAt_comp_iff_o.1 (hιR.contMDiff w)
  have hsr : ∀ v ∈ G.away₂, ContMDiffAt (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ F (G.inr v) :=
    fun v hv ↦ (G.isLocalDiffeomorphAt_inr hv).contMDiffAt_comp_iff_o.1 (hκR.contMDiff v)
  have hdl : ∀ w ∈ G.away₁,
      Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) F (G.inl w)) := fun w hw ↦
    (injective_mfderiv_comp_iff (G.isLocalDiffeomorphAt_inl hw)
      ((hsl w hw).mdifferentiableAt (by simp))).1 (hιR.injective_mfderiv w)
  have hdr : ∀ v ∈ G.away₂,
      Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) F (G.inr v)) := fun v hv ↦
    (injective_mfderiv_comp_iff (G.isLocalDiffeomorphAt_inr hv)
      ((hsr v hv).mdifferentiableAt (by simp))).1 (hκR.injective_mfderiv v)
  -- the seam
  have hnear : ∀ y : N.carrier, F ∘ G.seam =ᶠ[𝓝 (y, 0)]
      fun p ↦ (fun j : Fin R ↦ e₁ p.1 j, c₁ + p.2) := fun y ↦ by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
      (show |((y, (0 : ℝ)) : N.carrier × ℝ).2| < min η η' by simpa using hη)] with p hp
    exact congrArg (truncate R) (hι.compEmbedding_seam hκ p.1 hp)
  have hss : ∀ y, ContMDiffAt (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ F (G.seam (y, 0)) := by
    refine fun y ↦ (G.isLocalDiffeomorph_seam (y, 0)).contMDiffAt_comp_iff_o.1
      (ContMDiffAt.congr_of_eventuallyEq ?_ (hnear y))
    have he : ContMDiff (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ fun x (j : Fin R) ↦ e₁ x j := by
      refine ((contMDiff_prod_module_iff _).1 (hιR.contMDiff.comp
        (W.isLocalDiffeomorph_outCollar.contMDiff.comp
          (show ContMDiff (𝓡 d) (collarModel d) ∞
              fun x : N.carrier ↦ (x, (0 : EuclideanHalfSpace 1))
            from contMDiff_id.prodMk contMDiff_const)))).1.congr
        fun x ↦ ?_
      funext j
      simp [truncate, hι.apply_out]
    exact ((contMDiff_prod_module_iff _).2
      ⟨he.comp contMDiff_fst, (contDiff_const.add contDiff_id).contMDiff.comp contMDiff_snd⟩) _
  have hds : ∀ y, Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) F (G.seam (y, 0))) := by
    intro y
    set δ := min η η' / 2
    have hδ : 0 < δ := by simp [δ, hη]
    have hw : G.collar₁ (y, halfLineMk δ) ∈ G.away₁ := fun ⟨x, hx⟩ ↦ by
      have := congrArg (fun p ↦ halfLineCoord p.2) (G.injective₁ hx)
      simp [hδ.le, hδ.ne] at this
    have hz : G.seam (y, -δ) = G.inl (G.collar₁ (y, halfLineMk δ)) := by
      rw [G.seam_of_nonpos (neg_nonpos.2 hδ.le)]
      simp
    have hF : MDifferentiableAt (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) F (G.seam (y, -δ)) :=
      hz ▸ (hsl _ hw).mdifferentiableAt (by simp)
    have hFs := hF.comp (y, -δ) ((G.isLocalDiffeomorph_seam (y, -δ)).mdifferentiableAt (by simp))
    have hinj := (injective_mfderiv_comp_iff (G.isLocalDiffeomorph_seam (y, -δ)) hF).2
      (hz ▸ hdl _ hw)
    -- moving along the seam only moves the time
    let τ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
      { toEquiv := Equiv.addRight (-δ)
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
    have hτ : IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) ((𝓡 d).prod 𝓘(ℝ)) ∞
        (Prod.map id τ) (y, (0 : ℝ)) :=
      ((Diffeomorph.refl (𝓡 d) N.carrier ∞).isLocalDiffeomorph y).prodMap
        (τ.isLocalDiffeomorph 0)
    have hτ0 : Prod.map id τ (y, (0 : ℝ)) = (y, -δ) := Prod.ext rfl (zero_add _)
    have hev : (F ∘ G.seam) ∘ Prod.map id τ =ᶠ[𝓝 (y, (0 : ℝ))]
        (fun q ↦ q - (0, δ)) ∘ (F ∘ G.seam) := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show |((y, (0 : ℝ)) : N.carrier × ℝ).2| < δ by simpa using hδ)] with p hp
      obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (show |p.2| < δ from hp)
      have h2 : δ + δ = min η η' := add_halves _
      have ha : γ (G.seam (p.1, p.2 + -δ)) = (e₁ p.1, c₁ + (p.2 + -δ)) :=
        hι.compEmbedding_seam hκ p.1 (abs_lt.2 ⟨by linarith, by linarith⟩)
      have hb : γ (G.seam (p.1, p.2)) = (e₁ p.1, c₁ + p.2) :=
        hι.compEmbedding_seam hκ p.1 (abs_lt.2 ⟨by linarith, by linarith⟩)
      show truncate R (γ (G.seam (p.1, p.2 + -δ))) =
        truncate R (γ (G.seam (p.1, p.2))) - (0, δ)
      rw [ha, hb]
      ext1 <;> simp [truncate, sub_eq_add_neg, add_assoc]
    have hFs₀ := ((hss y).mdifferentiableAt (by simp)).comp (y, 0)
      ((G.isLocalDiffeomorph_seam (y, 0)).mdifferentiableAt (by simp))
    have h := (injective_mfderiv_comp_iff hτ (g := F ∘ G.seam) (by rw [hτ0]; exact hFs)).2
      (by rw [hτ0]; exact hinj)
    have hsub : MDifferentiableAt 𝓘(ℝ, (Fin R → ℝ) × ℝ) 𝓘(ℝ, (Fin R → ℝ) × ℝ)
        (fun q ↦ q - ((0 : Fin R → ℝ), δ)) ((F ∘ G.seam) (y, 0)) :=
      (differentiableAt_id.sub_const _).mdifferentiableAt
    rw [hev.mfderiv_eq, mfderiv_comp _ hsub hFs₀] at h
    exact (injective_mfderiv_comp_iff (G.isLocalDiffeomorph_seam (y, 0))
      ((hss y).mdifferentiableAt (by simp))).1 (Injective.of_comp h)
  -- every point lies in one of the three
  have hcases : ∀ z, (∃ w ∈ G.away₁, G.inl w = z) ∨ (∃ v ∈ G.away₂, G.inr v = z) ∨
      ∃ y, G.seam (y, 0) = z := fun z ↦ by
    rcases G.exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · by_cases hw : w ∈ G.away₁
      · exact .inl ⟨w, hw, rfl⟩
      · obtain ⟨y, rfl⟩ := not_not.1 hw
        exact .inr (.inr ⟨y, by simp [G.inl_collar₁]⟩)
    · by_cases hv : v ∈ G.away₂
      · exact .inr (.inl ⟨v, hv, rfl⟩)
      · obtain ⟨y, rfl⟩ := not_not.1 hv
        exact .inr (.inr ⟨y, by simp [G.inr_collar₂]⟩)
  have hle₁ := min_le_left η η'
  have hle₂ := min_le_right η η'
  refine ⟨⟨⟨R, fun z j hj ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩,
    injective_compEmbedding _ _, hη, ?_, fun x ↦ hι.apply_in x, fun y ↦ hκ.apply_out y,
    fun z ↦ ?_, fun x t ht ↦ ?_, fun y t ht ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun p hp ↦ hι.straight_in p (hp.trans_le hle₁),
    fun p hp ↦ hκ.straight_out p (hp.trans_le hle₂)⟩
  · rcases G.exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
    exacts [hιR.eq_zero w j hj, hκR.eq_zero v j hj]
  · rcases hcases z with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨y, rfl⟩
    exacts [hsl w hw, hsr v hv, hss y]
  · rcases hcases z with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨y, rfl⟩
    exacts [hdl w hw, hdr v hv, hds y]
  · linarith [hι.separated, hκ.separated, hι.pos, hκ.pos]
  · rcases G.exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · exact ⟨(hι.time_mem w).1,
        (hι.time_mem w).2.trans (by linarith [hκ.separated, hκ.pos])⟩
    · exact ⟨le_trans (by linarith [hι.separated, hι.pos]) (hκ.time_mem v).1, (hκ.time_mem v).2⟩
  · rw [range_compEmbedding]
    exact .inl (hι.product_in x t ⟨ht.1, ht.2.trans_le (by linarith)⟩)
  · rw [range_compEmbedding]
    exact .inr (hκ.product_out y t ⟨lt_of_le_of_lt (by linarith) ht.1, ht.2⟩)
  · rcases G.exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · exact hι.slice_in w (lt_of_lt_of_le hz (by linarith))
    · exact absurd (lt_of_le_of_lt (hκ.time_mem v).1 hz) (by linarith [hι.separated, hι.pos])
  · rcases G.exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · exact absurd (lt_of_lt_of_le hz (hι.time_mem w).2) (by linarith [hκ.separated, hκ.pos])
    · exact hκ.slice_out v (lt_of_le_of_lt (by linarith) hz)

end IsStraight

end Canon.Bordism
