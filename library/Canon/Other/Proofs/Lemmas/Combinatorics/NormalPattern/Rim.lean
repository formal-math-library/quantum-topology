import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Basic

/-!
# The rim of a triangle

The places on the rim of a triangle are told apart by their keys, two neighbouring points of an
edge are neighbours on every rim through that edge, and the points of a face have incidences with
the two triangles of a tetrahedron at their edge.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- The side of the rim on which a point lies determines its edge. -/
theorem eq_of_rimKey_fst_eq {F : Finset V} (hF : F.card = 3) {x z : Finset V × ℤ}
    (hx : x.1 ⊆ F) (hx2 : x.1.card = 2) (hz : z.1 ⊆ F) (hz2 : z.1.card = 2)
    (h : (ofLex (rimKey F x)).1 = (ofLex (rimKey F z)).1) : x.1 = z.1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (F \ x.1).card = 1 by
    rw [Finset.card_sdiff_of_subset hx, hF, hx2])
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show (F \ z.1).card = 1 by
    rw [Finset.card_sdiff_of_subset hz, hF, hz2])
  have ha' : ∀ c, (c ∈ F ∧ c ∉ x.1) ↔ c = a := fun c => by
    rw [← Finset.mem_sdiff, ha, Finset.mem_singleton]
  have hb' : ∀ c, (c ∈ F ∧ c ∉ z.1) ↔ c = b := fun c => by
    rw [← Finset.mem_sdiff, hb, Finset.mem_singleton]
  have hab : a = b := by
    have hA : (∀ c ∈ F, c ∉ x.1 → ∀ d ∈ F, d ≤ c) ↔ ∀ d ∈ F, d ≤ a :=
      ⟨fun h => h a ((ha' a).2 rfl).1 ((ha' a).2 rfl).2,
        fun h c hc hc' => ((ha' c).1 ⟨hc, hc'⟩) ▸ h⟩
    have hA' : (∀ c ∈ F, c ∉ x.1 → ∀ d ∈ F, c ≤ d) ↔ ∀ d ∈ F, a ≤ d :=
      ⟨fun h => h a ((ha' a).2 rfl).1 ((ha' a).2 rfl).2,
        fun h c hc hc' => ((ha' c).1 ⟨hc, hc'⟩) ▸ h⟩
    have hB : (∀ c ∈ F, c ∉ z.1 → ∀ d ∈ F, d ≤ c) ↔ ∀ d ∈ F, d ≤ b :=
      ⟨fun h => h b ((hb' b).2 rfl).1 ((hb' b).2 rfl).2,
        fun h c hc hc' => ((hb' c).1 ⟨hc, hc'⟩) ▸ h⟩
    have hB' : (∀ c ∈ F, c ∉ z.1 → ∀ d ∈ F, c ≤ d) ↔ ∀ d ∈ F, b ≤ d :=
      ⟨fun h => h b ((hb' b).2 rfl).1 ((hb' b).2 rfl).2,
        fun h c hc hc' => ((hb' c).1 ⟨hc, hc'⟩) ▸ h⟩
    have haF : a ∈ F := ((ha' a).2 rfl).1
    have hbF : b ∈ F := ((hb' b).2 rfl).1
    simp only [rimKey, hA, hA', hB, hB'] at h
    by_cases h1 : ∀ d ∈ F, d ≤ a <;> by_cases h2 : ∀ d ∈ F, d ≤ b
    · exact le_antisymm (h2 a haF) (h1 b hbF)
    · rw [if_pos h1, if_neg h2] at h
      split_ifs at h <;> simp at h
    · rw [if_neg h1, if_pos h2] at h
      split_ifs at h <;> simp at h
    · rw [if_neg h1, if_neg h2] at h
      by_cases h3 : ∀ d ∈ F, a ≤ d <;> by_cases h4 : ∀ d ∈ F, b ≤ d
      · exact le_antisymm (h3 b hbF) (h4 a haF)
      · simp [if_pos h3, if_neg h4] at h
      · simp [if_neg h3, if_pos h4] at h
      · by_contra hne
        have hm₁ := Finset.max'_mem F ⟨a, haF⟩
        have hm₀ := Finset.min'_mem F ⟨a, haF⟩
        have hne₁ : F.max' ⟨a, haF⟩ ≠ a := fun he => h1 fun d hd => he ▸ F.le_max' d hd
        have hne₂ : F.max' ⟨a, haF⟩ ≠ b := fun he => h2 fun d hd => he ▸ F.le_max' d hd
        have hne₃ : F.min' ⟨a, haF⟩ ≠ a := fun he => h3 fun d hd => he ▸ F.min'_le d hd
        have hne₄ : F.min' ⟨a, haF⟩ ≠ b := fun he => h4 fun d hd => he ▸ F.min'_le d hd
        have hlt : F.min' ⟨a, haF⟩ ≠ F.max' ⟨a, haF⟩ :=
          (F.min'_lt_max'_of_card (by omega)).ne
        have hsub : ({a, b, F.max' ⟨a, haF⟩, F.min' ⟨a, haF⟩} : Finset V) ⊆ F := by
          simp [Finset.insert_subset_iff, haF, hbF, hm₀, hm₁]
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hne₁, Ne.symm hne₃]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hne₂, Ne.symm hne₄]),
          Finset.card_pair (Ne.symm hlt)] at this
        omega
  subst hab
  ext c
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> by_contra hc'
  · exact ((ha' a).2 rfl).2 (((hb' c).1 ⟨hx hc, hc'⟩) ▸ hc)
  · exact ((hb' a).2 rfl).2 (((ha' c).1 ⟨hz hc, hc'⟩) ▸ hc)

/-- Different points on a rim have different keys. -/
theorem rimKey_inj {F : Finset V} (hF : F.card = 3) {x z : Finset V × ℤ}
    (hx : x.1 ⊆ F) (hx2 : x.1.card = 2) (hz : z.1 ⊆ F) (hz2 : z.1.card = 2)
    (h : rimKey F x = rimKey F z) : x = z := by
  have he := eq_of_rimKey_fst_eq hF hx hx2 hz hz2 (by rw [h])
  refine Prod.ext he ?_
  simp only [rimKey, he] at h
  split_ifs at h <;> simpa using h

/-- A point with no point of its edge strictly between two others of that edge is on the same
side of both along every rim. -/
theorem before_eq_of_adjacent {F : Finset V} (hF : F.card = 3) {e : Finset V} {i j : ℤ}
    (he : e ⊆ F) (he2 : e.card = 2) {z : Finset V × ℤ} (hz : z.1 ⊆ F) (hz2 : z.1.card = 2)
    (hzi : z ≠ (e, i)) (hzj : z ≠ (e, j))
    (hout : z.1 = e → (z.2 < i ↔ z.2 < j)) :
    before F (e, i) z = before F (e, j) z := by
  have key : rimKey F (e, i) < rimKey F z ↔ rimKey F (e, j) < rimKey F z := by
    rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
    have hfst : (ofLex (rimKey F (e, i))).1 = (ofLex (rimKey F (e, j))).1 := by
      simp only [rimKey]; split_ifs <;> rfl
    rw [hfst]
    refine or_congr_right (and_congr_right fun h => ?_)
    have hze : z.1 = e := (eq_of_rimKey_fst_eq hF he he2 hz hz2 (hfst.trans h)).symm
    obtain ⟨z₁, z₂⟩ := z
    subst hze
    have hi : z₂ ≠ i := fun h => hzi (by rw [h])
    have hj : z₂ ≠ j := fun h => hzj (by rw [h])
    have := hout rfl
    simp only [rimKey]
    split_ifs <;> simp only [ofLex_toLex] <;> omega
  simp only [before, key]

/-- Of two different points on a rim one comes before the other. -/
theorem before_add_before {F : Finset V} (hF : F.card = 3) {x z : Finset V × ℤ}
    (hx : x.1 ⊆ F) (hx2 : x.1.card = 2) (hz : z.1 ⊆ F) (hz2 : z.1.card = 2) (hne : x ≠ z) :
    before F x z + before F z x = 1 := by
  have hk : rimKey F x ≠ rimKey F z := fun h => hne (rimKey_inj hF hx hx2 hz hz2 h)
  rcases hk.lt_or_gt with h | h <;> simp [before, h, h.not_gt]

/-- A triangle of the complex has three vertices. -/
theorem card_of_mem_triangles {F : Finset V} (hF : F ∈ K.triangles) : F.card = 3 :=
  let ⟨_, _, _, h⟩ := K.mem_triangles.1 hF; h

namespace Pattern

variable (P : K.Pattern)

/-- The edge of a point has two vertices. -/
theorem card_fst {x : Finset V × ℤ} (hx : x ∈ P.pts) : x.1.card = 2 :=
  let ⟨_, _, _, h⟩ := K.mem_edges.1 (P.mem_edges x hx); h

variable {P}

/-- The other end of an arc is an incidence of the same triangle. -/
theorem IsIncidence.partner {F : Finset V} {x : Finset V × ℤ} (h : P.IsIncidence F x) :
    P.IsIncidence F (P.partner F x) :=
  ⟨h.1, P.partner_mem F h.1 x h.2.1 h.2.2, P.partner_subset F h.1 x h.2.1 h.2.2⟩

/-- The other end of the arc at the other end is the point itself. -/
theorem IsIncidence.partner_partner {F : Finset V} {x : Finset V × ℤ} (h : P.IsIncidence F x) :
    P.partner F (P.partner F x) = x :=
  P.partner_partner F h.1 x h.2.1 h.2.2

/-- An arc has two ends. -/
theorem IsIncidence.partner_ne {F : Finset V} {x : Finset V × ℤ} (h : P.IsIncidence F x) :
    P.partner F x ≠ x :=
  P.partner_ne F h.1 x h.2.1 h.2.2

/-- Arcs at two different points of a triangle have different other ends. -/
theorem IsIncidence.partner_inj {F : Finset V} {x z : Finset V × ℤ} (hx : P.IsIncidence F x)
    (hz : P.IsIncidence F z) (h : P.partner F x = P.partner F z) : x = z := by
  rw [← hx.partner_partner, h, hz.partner_partner]

/-- An incidence of a triangle at the edge of a point. -/
theorem isIncidence_of_mem_trianglesAt {F : Finset V} {x : Finset V × ℤ} (hx : x ∈ P.pts)
    (hF : F ∈ K.trianglesAt x.1) : P.IsIncidence F x :=
  ⟨(Finset.mem_filter.1 hF).1, hx, (Finset.mem_filter.1 hF).2⟩

end Pattern

end Canon.TetraComplex
