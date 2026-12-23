import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.LabelledRim
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected

/-!
# Free triangles

In a disc of more than one triangle some triangle has one side on the rim and the opposite
vertex off it, or two sides on the rim. Removing it leaves a disc.
-/

namespace Canon.TriangleSurface

open Finset

variable {α β : Type*} [DecidableEq α] [LinearOrder β] {T : Finset (Finset α)} {S : Finset β}
  {v : β → α}

/-- A side of an interval of the numbers is a side of all of them. -/
theorem IsCyclicSide.of_filter_interval {a b c d : β}
    (h : IsCyclicSide (S.filter fun z ↦ a ≤ z ∧ z ≤ b) c d) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (hne : ¬ (c = a ∧ d = b)) : IsCyclicSide S c d := by
  obtain ⟨hc, hd, hcd, hside⟩ := h
  simp only [mem_filter] at hc hd
  refine ⟨hc.1, hd.1, hcd, ?_⟩
  rcases hside with hside | hside
  · refine .inl fun z hz ↦ ?_
    by_cases hz' : a ≤ z ∧ z ≤ b
    · exact hside z (mem_filter.2 ⟨hz, hz'⟩)
    · rcases lt_or_ge z a with h | h
      · exact .inl (h.le.trans hc.2.1)
      · exact .inr (hd.2.2.trans (not_le.1 fun h' ↦ hz' ⟨h, h'⟩).le)
  · exact absurd ⟨(hside a (mem_filter.2 ⟨ha, le_rfl, hab⟩)).1.antisymm hc.2.1,
      hd.2.2.antisymm (hside b (mem_filter.2 ⟨hb, hab, le_rfl⟩)).2⟩ hne

/-- A disc of more than one triangle has a free triangle. -/
theorem IsLabelledRim.exists_free_triangle (hl : IsLabelledRim T S v) (hT : IsDisc T)
    (hcard : T.card ≠ 1) :
    ∃ x y w, ({x, y, w} : Finset α) ∈ T ∧ ({x, y} : Finset α) ∈ boundary T ∧
      (w ∉ vertices (boundary T) ∨ ({y, w} : Finset α) ∈ boundary T) := by
  classical
  let chords := (S ×ˢ S).filter fun q ↦
    q.1 < q.2 ∧ ({v q.1, v q.2} : Finset α) ∈ edges T ∧ ¬ IsCyclicSide S q.1 q.2
  by_cases hch : chords.Nonempty
  · obtain ⟨⟨a, b⟩, hmem, hmin⟩ :=
      chords.exists_min_image (fun q ↦ (S.filter fun z ↦ q.1 ≤ z ∧ z ≤ q.2).card) hch
    simp only [chords, mem_filter, mem_product] at hmem
    obtain ⟨⟨ha, hb⟩, hab, he, hns⟩ := hmem
    obtain ⟨A, B, hA, -, hAB, -, -, hV, hlA, hlB⟩ := hl.exists_chord_split hT ha hb hab hns he
    set SA := S.filter fun z ↦ a ≤ z ∧ z ≤ b with hSA
    obtain ⟨m, hm, hma, hmb⟩ : ∃ m ∈ SA, m ≠ a ∧ m ≠ b := by
      by_contra h
      push Not at h
      have : SA ⊆ {a, b} := fun z hz ↦ by
        rcases eq_or_ne z a with e | e
        · simp [e]
        · simp [h z hz e]
      have := (card_le_card this).trans card_le_two
      have := hlA.three_le
      omega
    obtain ⟨-, ham, hmb'⟩ := mem_filter.1 hm
    have hmlt := lt_of_le_of_ne hmb' hmb
    have hlt := lt_of_le_of_ne ham hma.symm
    have hsub : A ⊆ T := hAB ▸ subset_union_left
    by_cases hA1 : A.card = 1
    · obtain ⟨t, rfl⟩ := card_eq_one.1 hA1
      have himg : SA.image v ⊆ t := by
        rw [← hlA.vertices_boundary]
        exact fun z hz ↦ by simpa [vertices] using vertices_boundary_subset hz
      have ht : {v a, v m, v b} = t := eq_of_subset_of_card_le (by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨himg (mem_image_of_mem v (mem_filter.2 ⟨ha, le_rfl, hab.le⟩)),
            himg (mem_image_of_mem v hm),
            himg (mem_image_of_mem v (mem_filter.2 ⟨hb, hab.le, le_rfl⟩))⟩) (by
          rw [hA.card_eq t (mem_singleton_self t)]
          refine (card_eq_three.2 ⟨v a, v m, v b, ?_, ?_, ?_, rfl⟩).ge
          · exact fun e ↦ hlt.ne (hl.injOn ha (mem_filter.1 hm).1 e)
          · exact fun e ↦ hab.ne (hl.injOn ha hb e)
          · exact fun e ↦ hmlt.ne (hl.injOn (mem_filter.1 hm).1 hb e))
      have hthree : ∀ z ∈ SA, z = a ∨ z = m ∨ z = b := fun z hz ↦ by
        have := himg (mem_image_of_mem v hz)
        rw [← ht] at this
        simp only [mem_insert, mem_singleton] at this
        obtain ⟨hzS, -⟩ := mem_filter.1 hz
        exact this.imp (hl.injOn hzS ha)
          (Or.imp (hl.injOn hzS (mem_filter.1 hm).1) (hl.injOn hzS hb))
      have h₁ : IsCyclicSide SA a m := ⟨mem_filter.2 ⟨ha, le_rfl, hab.le⟩, hm, hlt,
        .inl fun z hz ↦ by rcases hthree z hz with rfl | rfl | rfl <;> simp [hmlt.le]⟩
      have h₂ : IsCyclicSide SA m b := ⟨hm, mem_filter.2 ⟨hb, hab.le, le_rfl⟩, hmlt,
        .inl fun z hz ↦ by rcases hthree z hz with rfl | rfl | rfl <;> simp [hlt.le]⟩
      refine ⟨v a, v m, v b, ht ▸ hsub (mem_singleton_self t), hl.mem_boundary
        (h₁.of_filter_interval ha hb hab.le fun e ↦ hmb e.2), .inr (hl.mem_boundary
        (h₂.of_filter_interval ha hb hab.le fun e ↦ hma e.1))⟩
    · obtain ⟨c, -, hside, hnext⟩ := exists_next (S := SA) (mem_filter.2 ⟨ha, le_rfl, hab.le⟩)
        hm hlt
      have hcb : c ≠ b := by
        rintro rfl
        rcases hnext m hm with h | h
        · exact absurd h (not_le.2 hlt)
        · exact absurd h (not_le.2 hmlt)
      have hS := hside.of_filter_interval ha hb hab.le fun e ↦ hcb e.2
      obtain ⟨w, hwA, htA, -⟩ := hlA.exists_ear hA hside hA1 fun p hp q hq hpq hpq' ↦ by
        by_contra hns'
        by_cases hpqab : p = a ∧ q = b
        · exact hns' ⟨hp, hq, hpq, .inr fun z hz ↦ hpqab.1 ▸ hpqab.2 ▸ (mem_filter.1 hz).2⟩
        have hpS := mem_filter.1 hp
        have hqS := mem_filter.1 hq
        have hnot : ¬ IsCyclicSide S p q := fun h ↦ hns' ⟨hp, hq, hpq, h.2.2.2.imp
          (fun h z hz ↦ h z (mem_filter.1 hz).1) fun h z hz ↦ h z (mem_filter.1 hz).1⟩
        have hle := hmin (p, q) (mem_filter.2 ⟨mem_product.2 ⟨hpS.1, hqS.1⟩, hpq,
          edges_mono hsub hpq', hnot⟩)
        refine absurd hle (not_le.2 (card_lt_card ⟨fun z hz ↦ ?_, fun h ↦ hpqab ?_⟩))
        · obtain ⟨hzS, h1, h2⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨hzS, hpS.2.1.trans h1, h2.trans hqS.2.2⟩
        · have h1 := (mem_filter.1 (h (mem_filter.2 ⟨ha, le_rfl, hab.le⟩))).2
          have h2 := (mem_filter.1 (h (mem_filter.2 ⟨hb, hab.le, le_rfl⟩))).2
          exact ⟨h1.1.antisymm hpS.2.1, hqS.2.2.antisymm h2.2⟩
      refine ⟨v a, v c, w, hsub htA, hl.mem_boundary hS, .inl fun hw ↦ hwA ?_⟩
      rw [hl.vertices_boundary] at hw
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
      by_contra hzA
      have hzB : v z ∈ vertices B := vertices_boundary_subset (hlB.vertices_boundary ▸
        mem_image_of_mem v (mem_filter.2 ⟨hz, by
          by_contra hz'
          push Not at hz'
          exact hzA (mem_image_of_mem v (mem_filter.2 ⟨hz, hz'.1.le, hz'.2.le⟩))⟩))
      have := mem_inter.2 ⟨mem_vertices.2 ⟨_, htA, by simp⟩, hzB⟩
      rw [hV] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with e | e
      · exact hzA (e ▸ mem_image_of_mem v (mem_filter.2 ⟨ha, le_rfl, hab.le⟩))
      · exact hzA (e ▸ mem_image_of_mem v (mem_filter.2 ⟨hb, hab.le, le_rfl⟩))
  · have hne : S.Nonempty := card_pos.1 (by have := hl.three_le; omega)
    have hlt : S.min' hne < S.max' hne :=
      min'_lt_max'_of_card S (by have := hl.three_le; omega)
    have hside : IsCyclicSide S (S.min' hne) (S.max' hne) := ⟨S.min'_mem hne, S.max'_mem hne, hlt,
      .inr fun z hz ↦ ⟨S.min'_le z hz, S.le_max' z hz⟩⟩
    obtain ⟨w, hw, htT, -⟩ := hl.exists_ear hT hside hcard fun p hp q hq hpq hpq' ↦ by
      by_contra hns
      exact hch ⟨(p, q), mem_filter.2 ⟨mem_product.2 ⟨hp, hq⟩, hpq, hpq', hns⟩⟩
    exact ⟨_, _, w, htT, hl.mem_boundary hside, .inl (hl.vertices_boundary ▸ hw)⟩

end Canon.TriangleSurface
