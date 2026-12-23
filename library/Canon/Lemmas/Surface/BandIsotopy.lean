/-
Two bicollars with one centre have isotopic bands.
-/
import Canon.Lemmas.Surface.BandPush
import Mathlib.Analysis.Normed.Group.Real

/-!
# Uniqueness of bicollars

Two open embeddings of `C × ℝ` and `C' × ℝ`, for compact `C` and `C'`, with the same centre have
isotopic bands.  The first band is narrowed to its lower half, an edge of which is the centre
itself; this edge moves into the second bicollar, and then the other edge does.  On a surface, with
circles for `C`, two annuli about the same curves are isotopic.

## Main results

* `Surface.isotopicWithCompactSupport_bicollar`: the open bands.
* `Surface.isotopicWithCompactSupport_closedBand`: the closed bands.
-/

open Set Filter Topology

namespace Surface

variable {B C C' : Type*} [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace C]
  [TopologicalSpace C'] [CompactSpace C'] {c : C × ℝ → B} {c' : C' × ℝ → B}

/-- The part of a bicollar between heights of a set. -/
private def band {B C : Type*} (c : C × ℝ → B) (J : Set ℝ) : Set B := c '' (univ ×ˢ J)

section band

variable {B C : Type*} {c : C × ℝ → B} {J J' : Set ℝ} {b : B}

private theorem mem_band (hc : Function.Injective c) {x : C} {s : ℝ} :
    c (x, s) ∈ band c J ↔ s ∈ J := by
  rw [band, hc.mem_set_image]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private theorem exists_of_mem_band (h : b ∈ band c J) : ∃ x, ∃ s ∈ J, c (x, s) = b := by
  obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h
  exact ⟨x, s, hs, rfl⟩

/-- Off the part over `K` two bands whose heights agree off `K` are equal. -/
private theorem mem_band_congr {K : Set ℝ} (hb : b ∉ band c K)
    (h : ∀ s ∉ K, s ∈ J ↔ s ∈ J') : b ∈ band c J ↔ b ∈ band c J' := by
  have key : ∀ {J J' : Set ℝ}, (∀ s ∉ K, s ∈ J → s ∈ J') → b ∈ band c J → b ∈ band c J' := by
    rintro J J' h ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(x, s), ⟨trivial, h s (fun hK => hb ⟨(x, s), ⟨trivial, hK⟩, rfl⟩) hs⟩, rfl⟩
  exact ⟨key fun s hs => (h s hs).1, key fun s hs => (h s hs).2⟩

/-- The bicollar with the reflected heights. -/
private def reflect (c : C × ℝ → B) (a : C × ℝ) : B := c (a.1, -a.2)

private theorem band_reflect : band (reflect c) J = band c (-J) := by
  ext b
  constructor
  · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(x, -s), ⟨trivial, by simpa using hs⟩, rfl⟩
  · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(x, -s), ⟨trivial, hs⟩, by simp [reflect]⟩

private theorem isOpenEmbedding_reflect [TopologicalSpace B] [TopologicalSpace C]
    (hc : IsOpenEmbedding c) : IsOpenEmbedding (reflect c) :=
  hc.comp ((Homeomorph.refl C).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding

end band

/-- The uniqueness of bicollars whose sides agree. -/
private theorem isotopic_of_sides (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hpos : ∀ x, ∀ s ∈ Ioc 0 δ, c' (x, s) ∈ band c (Ioo 0 1))
    (hneg : ∀ x, ∀ s ∈ Ico (-δ) 0, c' (x, s) ∈ band c (Ioo (-1) 0))
    (hzero : band c' {0} = band c {0}) :
    IsotopicWithCompactSupport (band c (Ioo (-1) 1)) (band c' (Ioo (-1) 1)) := by
  have hi := hc.injective
  have hi' := hc'.injective
  set r := δ / 2 with hr
  have hr0 : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  have h0 : ∀ x, c' (x, 0) ∈ band c {0} := fun x => hzero ▸ ⟨(x, 0), ⟨trivial, rfl⟩, rfl⟩
  -- the heights in the two bicollars have the same signs
  have hsign : ∀ {y s x t}, c' (y, s) = c (x, t) → s ∈ Icc (-δ) δ →
      (0 < s ∧ t ∈ Ioo 0 1) ∨ (s = 0 ∧ t = 0) ∨ (s < 0 ∧ t ∈ Ioo (-1) 0) := by
    intro y s x t h hs
    rcases lt_trichotomy s 0 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨h', (mem_band hi).1 (h ▸ hneg y s ⟨hs.1, h'⟩)⟩)
    · subst h'
      exact Or.inr (Or.inl ⟨rfl, (mem_band hi (J := {0})).1 (h ▸ h0 y)⟩)
    · exact Or.inl ⟨h', (mem_band hi).1 (h ▸ hpos y s ⟨h', hs.2⟩)⟩
  have h₁ := isotopicWithCompactSupport_push hc (α := -(1 / 2)) (β := 2) (p := 1) (q := 0)
    (by norm_num) (by norm_num) (N := band c (Ioo (-1) 1)) (N' := band c (Ioo (-1) 0))
    (fun x s hs => by rw [mem_band hi]; exact ⟨fun h => h.2, fun h => ⟨by linarith [hs.1], h⟩⟩)
    (fun x s hs => by rw [mem_band hi]; exact ⟨fun h => h.2, fun h => ⟨by linarith [hs.1], h⟩⟩)
    fun b hb => mem_band_congr hb fun s hs => by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, not_le.1 fun h => hs ⟨by linarith, by linarith⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
  have h₂ := isotopicWithCompactSupport_push hc' (α := -r) (β := δ) (p := 0) (q := r)
    ⟨by linarith, hδ⟩ ⟨by linarith, hrδ⟩ (N := band c (Ioo (-1) 0))
    (N' := band c (Ioo (-1) 0) ∪ band c' (Ioo (-δ) r))
    (fun x s hs => by
      refine ⟨fun h => ?_, fun h => hneg x s ⟨by linarith [hs.1], h⟩⟩
      obtain ⟨y, t, ht, e⟩ := exists_of_mem_band h
      rcases hsign e.symm ⟨by linarith [hs.1], hs.2⟩ with h | h | h
      · exact absurd ht.2 h.2.1.le.not_gt
      · exact absurd ht.2 h.2.ge.not_gt
      · exact h.1)
    (fun x s hs => by
      refine ⟨fun h => ?_, fun h => Or.inr ((mem_band hi').2 ⟨by linarith [hs.1], h⟩)⟩
      rcases h with h | h
      · obtain ⟨y, t, ht, e⟩ := exists_of_mem_band h
        rcases hsign e.symm ⟨by linarith [hs.1], hs.2⟩ with h | h | h
        · exact absurd ht.2 h.2.1.le.not_gt
        · exact absurd ht.2 h.2.ge.not_gt
        · linarith
      · exact ((mem_band hi').1 h).2)
    fun b hb => by
      refine ⟨Or.inl, fun h => h.elim id fun h => ?_⟩
      obtain ⟨y, s, hs, rfl⟩ := exists_of_mem_band h
      refine hneg y s ⟨hs.1.le, not_le.1 fun h0 => hb ?_⟩
      exact ⟨(y, s), ⟨trivial, by linarith, by linarith [hs.2]⟩, rfl⟩
  -- short segments of the first bicollar over the centre lie in the second
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, ∀ x, ∀ s ∈ Icc 0 ε, c (x, s) ∈ band c' (Ioo (-δ) r) := by
    have hO : IsOpen (c ⁻¹' band c' (Ioo (-δ) r)) :=
      (hc'.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage hc.continuous
    obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := C))
      (isCompact_singleton (x := (0 : ℝ))) hO (fun a ha => by
        have h1 : c a ∈ band c' {0} := hzero ▸ ⟨a, ⟨trivial, ha.2⟩, rfl⟩
        obtain ⟨y, s, rfl, e⟩ := exists_of_mem_band h1
        exact ⟨(y, 0), ⟨trivial, by linarith, hr0⟩, e⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds (h0V rfl))
    refine ⟨ε, hε, fun x s hs => hUV ⟨hU (mem_univ x), hball ?_⟩⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have h₃ := isotopicWithCompactSupport_push (isOpenEmbedding_reflect hc) (α := -ε) (β := 2)
    (p := 1) (q := 0) ⟨by linarith, by norm_num⟩ ⟨by linarith, by norm_num⟩
    (N := band c (Ioo (-1) 0) ∪ band c' (Ioo (-δ) r)) (N' := band c' (Ioo 0 r))
    (fun x s hs => by
      show c (x, -s) ∈ _ ↔ _
      constructor
      · rintro (h | h)
        · linarith [((mem_band hi).1 h).1]
        · obtain ⟨y, t, ht, e⟩ := exists_of_mem_band h
          rcases hsign e ⟨ht.1.le, by linarith [ht.2]⟩ with h | h | h
          · linarith [h.2.1]
          · linarith [h.2]
          · linarith [h.2.1]
      · intro h
        rcases lt_or_ge 0 s with h' | h'
        · exact Or.inl ((mem_band hi).2 ⟨by linarith, by linarith⟩)
        · exact Or.inr (hεc x (-s) ⟨by linarith, by linarith [hs.1]⟩))
    (fun x s hs => by
      show c (x, -s) ∈ _ ↔ _
      constructor
      · intro h
        obtain ⟨y, t, ht, e⟩ := exists_of_mem_band h
        rcases hsign e ⟨by linarith [ht.1], by linarith [ht.2]⟩ with h | h | h
        · linarith [h.2.1]
        · exact absurd ht.1 h.1.le.not_gt
        · exact absurd ht.1 h.1.le.not_gt
      · intro h
        obtain ⟨y, t, ht, e⟩ := exists_of_mem_band (hεc x (-s) ⟨by linarith, by linarith [hs.1]⟩)
        rw [← e, mem_band hi']
        rcases hsign e ⟨ht.1.le, by linarith [ht.2]⟩ with h' | h' | h'
        · exact ⟨h'.1, ht.2⟩
        · linarith [h'.2]
        · linarith [h'.2.2])
    fun b hb => by
      have hb' : ∀ x, ∀ t ∈ Ioc (-1) 0, c (x, t) ≠ b := fun x t ht e =>
        hb ⟨(x, -t), ⟨trivial, by linarith [ht.2], by linarith [ht.1]⟩, by simpa [reflect] using e⟩
      refine ⟨fun h => ?_, fun h => Or.inr ?_⟩
      · rcases h with h | h
        · obtain ⟨x, t, ht, e⟩ := exists_of_mem_band h
          exact absurd e (hb' x t (Ioo_subset_Ioc_self ht))
        · obtain ⟨y, s, hs, rfl⟩ := exists_of_mem_band h
          refine (mem_band hi').2 ⟨not_le.1 fun hs0 => ?_, hs.2⟩
          rcases hs0.lt_or_eq with hs0 | rfl
          · obtain ⟨x, t, ht, e⟩ := exists_of_mem_band (hneg y s ⟨hs.1.le, hs0⟩)
            exact hb' x t (Ioo_subset_Ioc_self ht) e
          · obtain ⟨x, t, rfl, e⟩ := exists_of_mem_band (h0 y)
            exact hb' x 0 (by norm_num) e
      · obtain ⟨y, s, hs, rfl⟩ := exists_of_mem_band h
        exact (mem_band hi').2 ⟨by linarith [hs.1], hs.2⟩
  have h₄ := isotopicWithCompactSupport_push hc' (α := r / 2) (β := 2) (p := r) (q := 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by norm_num⟩ (N := band c' (Ioo 0 r))
    (N' := band c' (Ioo 0 1))
    (fun x s hs => by rw [mem_band hi']; exact ⟨fun h => h.2, fun h => ⟨by linarith [hs.1], h⟩⟩)
    (fun x s hs => by rw [mem_band hi']; exact ⟨fun h => h.2, fun h => ⟨by linarith [hs.1], h⟩⟩)
    fun b hb => mem_band_congr hb fun s hs => by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, not_le.1 fun h => hs ⟨by linarith, by linarith⟩⟩
  have h₅ := isotopicWithCompactSupport_push (isOpenEmbedding_reflect hc') (α := -(1 / 2))
    (β := 2) (p := 0) (q := 1) (by norm_num) (by norm_num) (N := band c' (Ioo 0 1))
    (N' := band c' (Ioo (-1) 1))
    (fun x s hs => by
      show c' (x, -s) ∈ _ ↔ _
      rw [mem_band hi']
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [hs.1]⟩⟩)
    (fun x s hs => by
      show c' (x, -s) ∈ _ ↔ _
      rw [mem_band hi']
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [hs.1]⟩⟩)
    fun b hb => by
      constructor
      · rintro ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
        exact (mem_band hi').2 ⟨by linarith [hs.1], hs.2⟩
      · rintro ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
        refine (mem_band hi').2 ⟨not_le.1 fun h0 => hb ?_, hs.2⟩
        exact ⟨(y, -s), ⟨trivial, by linarith, by linarith [hs.1]⟩, by simp [reflect]⟩
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

omit [T2Space B] [CompactSpace C] [CompactSpace C'] in
/-- Short segments of a bicollar on the two sides of its centre lie on different sides of another
bicollar with the same centre. -/
private theorem not_both_sides (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') {δ : ℝ}
    (hδ : 0 < δ) (hzero : band c' {0} = band c {0})
    (hside : ∀ (y : C') (J : Set ℝ), IsPreconnected J → J ⊆ Icc (-δ) δ → (0 : ℝ) ∉ J →
      (∀ s ∈ J, c' (y, s) ∈ band c (Ioo 0 1)) ∨ ∀ s ∈ J, c' (y, s) ∈ band c (Ioo (-1) 0)) (y : C') :
    ¬ (c' (y, δ) ∈ band c (Ioo 0 1) ∧ c' (y, -δ) ∈ band c (Ioo 0 1)) := by
  intro hy
  have hi := hc.injective
  have hopen : ∀ J : Set ℝ, IsOpen J → IsOpen (band c J) := fun J hJ =>
    hc.isOpenMap _ (isOpen_univ.prod hJ)
  set V : Set C' := {y | c' (y, δ) ∈ band c (Ioo 0 1) ∧ c' (y, -δ) ∈ band c (Ioo 0 1)}
  have hV : IsOpen V := ((hopen _ isOpen_Ioo).preimage (hc'.continuous.comp (by fun_prop))).inter
    ((hopen _ isOpen_Ioo).preimage (hc'.continuous.comp (by fun_prop)))
  have hdis : ∀ {b}, b ∈ band c (Ioo 0 1) → b ∉ band c (Ioo (-1) 0) := fun {b} hb hb' => by
    obtain ⟨x, s, hs, rfl⟩ := exists_of_mem_band hb
    exact absurd hs.1 ((mem_band hi).1 hb').2.le.not_gt
  have hall : ∀ v ∈ V, ∀ s ∈ Ioo (-δ) δ, s ≠ 0 → c' (v, s) ∈ band c (Ioo 0 1) := by
    intro v hv s hs hs0
    rcases hs0.lt_or_gt with h | h
    · refine (hside v (Ico (-δ) 0) isPreconnected_Ico (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
        (fun h => h.2.false)).elim (fun h' => h' s ⟨hs.1.le, h⟩) fun h' => ?_
      exact absurd (h' (-δ) ⟨le_rfl, by linarith⟩) (hdis hv.2)
    · refine (hside v (Ioc 0 δ) isPreconnected_Ioc (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
        (fun h => h.1.false)).elim (fun h' => h' s ⟨h, hs.2.le⟩) fun h' => ?_
      exact absurd (h' δ ⟨hδ, le_rfl⟩) (hdis hv.1)
  have hO : IsOpen (c' '' (V ×ˢ Ioo (-δ) δ)) := hc'.isOpenMap _ (hV.prod isOpen_Ioo)
  obtain ⟨x, t, rfl, e⟩ := exists_of_mem_band
    (hzero ▸ ⟨(y, 0), ⟨trivial, rfl⟩, rfl⟩ : c' (y, 0) ∈ band c {0})
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), c (x, t) ∈ c' '' (V ×ˢ Ioo (-δ) δ) := by
    refine nhdsWithin_le_nhds ((hc.continuous.comp (by fun_prop : Continuous fun t : ℝ =>
      (x, t))).continuousAt.preimage_mem_nhds (hO.mem_nhds ?_))
    exact ⟨(y, 0), ⟨hy, by linarith, hδ⟩, e.symm⟩
  obtain ⟨t, ⟨⟨v, s⟩, ⟨hv, hs⟩, e'⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht' : t < 0 := ht
  by_cases hs0 : s = 0
  · subst hs0
    have h1 : c (x, t) ∈ band c {0} := hzero ▸ ⟨(v, 0), ⟨trivial, rfl⟩, e'⟩
    exact ht'.ne ((mem_band hi (J := {0})).1 h1)
  · have h1 := hall v hv s hs hs0
    rw [e'] at h1
    exact absurd ((mem_band hi).1 h1).1 ht'.le.not_gt

/-- **Uniqueness of bicollars.**  The open bands of two bicollars with one centre are isotopic with
compact support. -/
theorem isotopicWithCompactSupport_bicollar (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (hzero : c' '' (univ ×ˢ {0}) = c '' (univ ×ˢ {0})) :
    IsotopicWithCompactSupport (c '' (univ ×ˢ Ioo (-1) 1)) (c' '' (univ ×ˢ Ioo (-1) 1)) := by
  have hi := hc.injective
  have hi' := hc'.injective
  have hzero' : band c' {0} = band c {0} := hzero
  have hopen : ∀ J : Set ℝ, IsOpen J → IsOpen (band c J) := fun J hJ =>
    hc.isOpenMap _ (isOpen_univ.prod hJ)
  -- short segments of the second bicollar lie in the first
  obtain ⟨δ, hδ, hδ1, hδc⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ y, ∀ s ∈ Icc (-δ) δ,
      c' (y, s) ∈ band c (Ioo (-1) 1) := by
    obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := C'))
      (isCompact_singleton (x := (0 : ℝ))) ((hopen _ isOpen_Ioo).preimage hc'.continuous)
      (fun a ha => by
        have h1 : c' a ∈ band c {0} := hzero' ▸ ⟨a, ⟨trivial, ha.2⟩, rfl⟩
        obtain ⟨x, s, rfl, e⟩ := exists_of_mem_band h1
        exact ⟨(x, 0), ⟨trivial, neg_one_lt_zero, one_pos⟩, e⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds (h0V rfl))
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun y s hs =>
      hUV ⟨hU (mem_univ y), hball ?_⟩⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (min_le_left _ _)).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hside : ∀ (y : C') (J : Set ℝ), IsPreconnected J → J ⊆ Icc (-δ) δ → (0 : ℝ) ∉ J →
      (∀ s ∈ J, c' (y, s) ∈ band c (Ioo 0 1)) ∨ ∀ s ∈ J, c' (y, s) ∈ band c (Ioo (-1) 0) := by
    intro y J hJ hJδ h0
    have h1 : IsPreconnected ((fun s => c' (y, s)) '' J) :=
      hJ.image _ (hc'.continuous.comp (by fun_prop)).continuousOn
    refine (h1.subset_or_subset (hopen _ isOpen_Ioo) (hopen _ isOpen_Ioo) ?_ ?_).imp
      (fun h s hs => h (mem_image_of_mem _ hs)) fun h s hs => h (mem_image_of_mem _ hs)
    · refine disjoint_left.2 fun b hb hb' => ?_
      obtain ⟨x, s, hs, rfl⟩ := exists_of_mem_band hb
      exact absurd hs.1 ((mem_band hi).1 hb').2.le.not_gt
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨x, t, ht, e⟩ := exists_of_mem_band (hδc y s (hJδ hs))
      simp only [← e]
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact Or.inr ((mem_band hi).2 ⟨ht.1, h⟩)
      · have h2 : c' (y, s) ∈ band c' {0} := hzero' ▸ ⟨(x, 0), ⟨trivial, rfl⟩, e⟩
        exact absurd ((mem_band hi' (J := {0})).1 h2 ▸ hs) h0
      · exact Or.inl ((mem_band hi).2 ⟨h, ht.2⟩)
  have hpos := not_both_sides hc hc' hδ hzero' hside
  have hneg := not_both_sides (isOpenEmbedding_reflect hc) hc' hδ
    (hzero'.trans (by rw [band_reflect]; simp)) fun y J hJ hJδ h0 => by
      simpa only [band_reflect, neg_Ioo, neg_zero, neg_neg] using (hside y J hJ hJδ h0).symm
  -- the sides of the two halves of each segment
  have hhalf : ∀ y, ((∀ s ∈ Ioc 0 δ, c' (y, s) ∈ band c (Ioo 0 1)) ∧
      ∀ s ∈ Ico (-δ) 0, c' (y, s) ∈ band c (Ioo (-1) 0)) ∨
      ((∀ s ∈ Ioc 0 δ, c' (y, s) ∈ band c (Ioo (-1) 0)) ∧
        ∀ s ∈ Ico (-δ) 0, c' (y, s) ∈ band c (Ioo 0 1)) := by
    intro y
    have h1 := hside y (Ioc 0 δ) isPreconnected_Ioc (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      fun h => h.1.false
    have h2 := hside y (Ico (-δ) 0) isPreconnected_Ico (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      fun h => h.2.false
    have hδm : δ ∈ Ioc 0 δ := ⟨hδ, le_rfl⟩
    have hδm' : -δ ∈ Ico (-δ) 0 := ⟨le_rfl, neg_neg_of_pos hδ⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd ⟨h1 _ hδm, h2 _ hδm'⟩ (hpos y)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · refine absurd ⟨?_, ?_⟩ (hneg y)
      · simpa only [band_reflect, neg_Ioo, neg_zero] using h1 _ hδm
      · simpa only [band_reflect, neg_Ioo, neg_zero] using h2 _ hδm'
  have hdis : ∀ {b}, b ∈ band c (Ioo 0 1) → b ∉ band c (Ioo (-1) 0) := fun {b} hb hb' => by
    obtain ⟨x, s, hs, rfl⟩ := exists_of_mem_band hb
    exact absurd hs.1 ((mem_band hi).1 hb').2.le.not_gt
  have hδm : δ ∈ Ioc 0 δ := ⟨hδ, le_rfl⟩
  -- reflecting the segments where the sides disagree
  classical
  let D : Set C' := {y | c' (y, δ) ∈ band c (Ioo 0 1)}
  have hDc : Continuous fun y : C' => c' (y, δ) := hc'.continuous.comp (by fun_prop)
  have hD : IsClopen D := by
    refine ⟨isOpen_compl_iff.1 ?_, (hopen _ isOpen_Ioo).preimage hDc⟩
    convert (hopen (Ioo (-1) 0) isOpen_Ioo).preimage hDc using 1
    ext y
    refine ⟨fun hy => ?_, fun hy hy' => hdis hy' hy⟩
    rcases hhalf y with h | h
    · exact absurd (h.1 _ hδm) hy
    · exact h.1 _ hδm
  let σ : C' → ℝ := D.piecewise (fun _ => 1) fun _ => -1
  have hσ : Continuous σ := continuous_const.piecewise
    (fun y hy => by simp [hD.frontier_eq] at hy) continuous_const
  have hσσ : ∀ y s, σ y * (σ y * s) = s := fun y s => by
    by_cases hy : y ∈ D <;> simp [σ, hy]
  let R : C' × ℝ ≃ₜ C' × ℝ :=
    { toFun := fun a => (a.1, σ a.1 * a.2)
      invFun := fun a => (a.1, σ a.1 * a.2)
      left_inv := fun a => Prod.ext rfl (hσσ _ _)
      right_inv := fun a => Prod.ext rfl (hσσ _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hband : ∀ J : Set ℝ, (∀ s ∈ J, -s ∈ J) → band (c' ∘ R) J = band c' J := by
    intro J hJ
    have hσJ : ∀ y, ∀ s ∈ J, σ y * s ∈ J := fun y s hs => by
      by_cases hy : y ∈ D
      · simpa [σ, hy] using hs
      · simpa [σ, hy] using hJ s hs
    ext b
    constructor
    · rintro ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨(y, σ y * s), ⟨trivial, hσJ y s hs⟩, rfl⟩
    · rintro ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨(y, σ y * s), ⟨trivial, hσJ y s hs⟩, congrArg c' (Prod.ext rfl (hσσ y s))⟩
  have key : ∀ y, (∀ s ∈ Ioc 0 δ, c' (y, σ y * s) ∈ band c (Ioo 0 1)) ∧
      ∀ s ∈ Ico (-δ) 0, c' (y, σ y * s) ∈ band c (Ioo (-1) 0) := by
    intro y
    by_cases hy : y ∈ D
    · have h := (hhalf y).resolve_right fun h => hdis hy (h.1 _ hδm)
      simpa [σ, hy] using h
    · have h := (hhalf y).resolve_left fun h => hy (h.1 _ hδm)
      have hσy : ∀ s, σ y * s = -s := fun s => by simp [σ, hy]
      simp only [hσy]
      exact ⟨fun s hs => h.2 _ ⟨neg_le_neg hs.2, neg_neg_of_pos hs.1⟩,
        fun s hs => h.1 _ ⟨neg_pos.2 hs.2, neg_le.1 hs.1⟩⟩
  have h := isotopic_of_sides hc (hc'.comp R.isOpenEmbedding) hδ hδ1 (fun y => (key y).1)
    (fun y => (key y).2) ((hband {0} fun s hs => by simpa using hs).trans hzero')
  rwa [hband (Ioo (-1) 1) fun s hs => ⟨neg_lt_neg hs.2, neg_lt.1 hs.1⟩] at h

omit [CompactSpace C'] in
private theorem closure_openBand (hc : IsOpenEmbedding c) :
    closure (c '' (univ ×ˢ Ioo (-1) 1)) = c '' (univ ×ˢ Icc (-1) 1) := by
  refine (closure_minimal (image_mono (prod_mono_right Ioo_subset_Icc_self))
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed).antisymm ?_
  refine Subset.trans (image_mono ?_) (image_closure_subset_closure_image hc.continuous)
  rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]

/-- **Uniqueness of closed bands.**  The closed bands of two bicollars with one centre are isotopic
with compact support. -/
theorem isotopicWithCompactSupport_closedBand (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (hzero : c' '' (univ ×ˢ {0}) = c '' (univ ×ˢ {0})) :
    IsotopicWithCompactSupport (c '' (univ ×ˢ Icc (-1) 1)) (c' '' (univ ×ˢ Icc (-1) 1)) := by
  obtain ⟨h, h1, h2, h3, h4⟩ := isotopicWithCompactSupport_bicollar hc hc' hzero
  exact ⟨h, h1, h2, h3, by
    rw [← closure_openBand hc, ← closure_openBand hc', (h 1).image_closure, h4]⟩

end Surface
