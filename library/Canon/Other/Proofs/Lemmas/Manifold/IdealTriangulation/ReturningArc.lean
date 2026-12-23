import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimMatching
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Push

/-!
# Arcs inside a returning arc

An arc of the triangle with both ends on one side, and the part of the side between them, cut off
a disc. An arc that begins in this part of the side and avoids the first one ends there too.

## Main results

* `Canon.mem_image_sidePath_uIoo_of_disjoint`
-/

noncomputable section

open Set Metric Function

namespace Canon

/-- The rim runs along each open side by its parameter. -/
lemma rimPath_add_eq_sidePath (k : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    rimPath ((k : ℕ) + s) = sidePath k s := by
  obtain ⟨h₀, h₁⟩ := hs
  unfold rimPath
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_add] <;>
    split_ifs <;> first | (exfalso; linarith) | simp

/-- A path in the triangle from a point strictly between the ends of a returning arc on its side to
the rim, missing the arc, ends strictly between them. -/
theorem mem_image_sidePath_uIoo_of_disjoint {k : Fin 3} {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (h₂ : s₂ ∈ Ioo (0 : ℝ) 1) {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ContinuousOn u (Icc 0 1)) (hui : InjOn u (Icc 0 1))
    (hum : MapsTo u (Ioo 0 1) stdTriangleInterior) (hu0 : u 0 = sidePath k s₁)
    (hu1 : u 1 = sidePath k s₂) (hv : ContinuousOn v (Icc 0 1))
    (hvm : MapsTo v (Icc 0 1) stdTriangle) (hv0 : v 0 ∈ sidePath k '' uIoo s₁ s₂)
    (hv1 : v 1 ∈ stdTriangle \ stdTriangleInterior)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, v x ≠ u y) :
    v 1 ∈ sidePath k '' uIoo s₁ s₂ := by
  obtain ⟨H, hHb, hHcb, hHs⟩ := exists_homeomorph_complexTriangle
  set D : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := H.trans planeToComplex.toHomeomorph.symm
  have himg : ∀ {s : Set ℂ} {t : Set (EuclideanSpace ℝ (Fin 2))}, H '' s = planeToComplex '' t →
      D.symm ⁻¹' s = t := fun {s t} h => by
    ext z
    show H.symm (planeToComplex z) ∈ s ↔ z ∈ t
    rw [← planeToComplex.injective.mem_set_image (s := t), ← h,
      ← H.injective.mem_set_image (s := s), H.apply_symm_apply]
  have hb : D.symm ⁻¹' ball 0 1 = stdTriangleInterior := himg hHb
  have hcb : D.symm ⁻¹' closedBall 0 1 = stdTriangle := himg hHcb
  have hsp : D.symm ⁻¹' sphere 0 1 = stdTriangle \ stdTriangleInterior := himg <| by
    rw [hHs, image_sdiff planeToComplex.injective]
    rfl
  -- the two parts of the rim
  set c₁ : ℝ := (k : ℕ) + min s₁ s₂
  set c₂ : ℝ := (k : ℕ) + max s₁ s₂
  have hm : ∀ s ∈ Icc (min s₁ s₂) (max s₁ s₂), s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨(lt_min h₁.1 h₂.1).trans_le hs.1, hs.2.trans_lt (max_lt h₁.2 h₂.2)⟩
  have hk : (k : ℕ) ≤ (2 : ℕ) := by omega
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := by positivity
  have hk2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hk
  have hc₁ : 0 < c₁ := by linarith [(hm _ (left_mem_Icc.2 min_le_max)).1]
  have hc₂ : c₂ < 3 := by linarith [(hm _ (right_mem_Icc.2 min_le_max)).2]
  have hc : c₁ ≤ c₂ := by linarith [min_le_max (a := s₁) (b := s₂)]
  have hIoo : rimPath '' Ioo c₁ c₂ = sidePath k '' uIoo s₁ s₂ := by
    rw [show Ioo c₁ c₂ = (fun s => ((k : ℕ) : ℝ) + s) '' uIoo s₁ s₂ from
      (image_const_add_Ioo _ _ _).symm, image_image]
    exact image_congr fun s hs => rimPath_add_eq_sidePath k (hm s (Ioo_subset_Icc_self hs))
  have hends : ({u 0, u 1} : Set (EuclideanSpace ℝ (Fin 2))) = {rimPath c₁, rimPath c₂} := by
    rw [hu0, hu1, rimPath_add_eq_sidePath k (hm _ (left_mem_Icc.2 min_le_max)),
      rimPath_add_eq_sidePath k (hm _ (right_mem_Icc.2 min_le_max))]
    rcases le_total s₁ s₂ with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, pair_comm]
  have hsplit : rimPath '' Ioo c₁ c₂ ∪ (rimPath '' Ico 0 c₁ ∪ rimPath '' Ioc c₂ 3) =
      (stdTriangle \ stdTriangleInterior) \ {u 0, u 1} := by
    have hI : rimPath '' Icc 0 3 = rimPath '' Ico 0 3 := by
      refine Subset.antisymm ?_ (image_mono Ico_subset_Icc_self)
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | h
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, rimPath_three.symm⟩
      · exact mem_image_of_mem _ ⟨ht.1, h⟩
    have hp : ({rimPath c₁, rimPath c₂} : Set (EuclideanSpace ℝ (Fin 2))) =
        rimPath '' {c₁, c₂} := (image_pair _ _ _).symm
    rw [← range_rimPath, hI, hends, hp, ← injOn_rimPath.image_sdiff_subset (by
      rintro t (rfl | rfl) <;> constructor <;> linarith)]
    ext z
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact mem_image_of_mem _ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by
          rintro (rfl | rfl) <;> linarith [ht.1, ht.2]⟩
      · exact mem_image_of_mem _ ⟨⟨ht.1, by linarith [ht.2]⟩, by
          rintro (rfl | rfl) <;> linarith [ht.1, ht.2]⟩
      · rcases ht.2.eq_or_lt with rfl | h
        · exact ⟨0, ⟨⟨le_rfl, by norm_num⟩, by
            rintro (h | h) <;> linarith [show (0 : ℝ) = _ from h]⟩, rimPath_three.symm⟩
        · exact mem_image_of_mem _ ⟨⟨by linarith [ht.1], h⟩, by
            rintro (rfl | rfl) <;> linarith [ht.1, ht.2]⟩
    · rintro ⟨t, ⟨⟨ht₀, ht₃⟩, ht⟩, rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
      rcases lt_or_gt_of_ne ht.1 with h | h
      · exact .inr (.inl (mem_image_of_mem _ ⟨ht₀, h⟩))
      rcases lt_or_gt_of_ne ht.2 with h' | h'
      · exact .inl (mem_image_of_mem _ ⟨h, h'⟩)
      · exact .inr (.inr (mem_image_of_mem _ ⟨h', ht₃.le⟩))
  have hK₂ : IsPreconnected (rimPath '' Ico 0 c₁ ∪ rimPath '' Ioc c₂ 3) :=
    IsPreconnected.union (rimPath 0) ⟨0, ⟨le_rfl, hc₁⟩, rfl⟩ ⟨3, ⟨hc₂, le_rfl⟩, rimPath_three⟩
      (isPreconnected_Ico.image _ continuous_rimPath.continuousOn)
      (isPreconnected_Ioc.image _ continuous_rimPath.continuousOn)
  have hpre : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))}, IsPreconnected s → IsPreconnected (D ⁻¹' s) :=
    fun {s} hs => by
      rw [← D.image_symm]
      exact hs.image _ D.symm.continuous.continuousOn
  by_contra hcon
  have harc : IsDiscArc (D.symm ∘ u) :=
    ⟨D.symm.continuous.comp_continuousOn hu, D.symm.injective.comp_injOn hui,
      mem_sphere_zero_iff_norm.1 (hsp.superset (hu0 ▸ stdTriangleSide_subset_boundary k
        ((sidePath_image k).subset ⟨s₁, h₁, rfl⟩))),
      mem_sphere_zero_iff_norm.1 (hsp.superset (hu1 ▸ stdTriangleSide_subset_boundary k
        ((sidePath_image k).subset ⟨s₂, h₂, rfl⟩))),
      fun t ht => hb.superset (hum ht)⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_discArc_of_parts harc
    (K₁ := D ⁻¹' (rimPath '' Ioo c₁ c₂)) (K₂ := D ⁻¹' (rimPath '' Ico 0 c₁ ∪ rimPath '' Ioc c₂ 3))
    (hpre (isPreconnected_Ioo.image _ continuous_rimPath.continuousOn)) (hpre hK₂)
    (by
      rw [← preimage_union, hsplit, preimage_sdiff, ← hsp, ← preimage_comp, D.symm_comp_self,
        preimage_id, ← D.image_symm, image_pair]
      rfl)
    (v := D.symm ∘ v) (D.symm.continuous.comp_continuousOn hv) (fun t ht => hcb.superset (hvm ht))
    (by simpa [hIoo] using hv0)
    (by
      have h : v 1 ∈ (stdTriangle \ stdTriangleInterior) \ {u 0, u 1} := ⟨hv1, by
        rintro (h | h)
        exacts [hd 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h,
          hd 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) h]⟩
      rw [← hsplit] at h
      simpa using h.resolve_left (hIoo ▸ hcon))
  exact hd x hx y hy (D.symm.injective hxy.symm)

end Canon
