/-
A deck transformation fixing a cusp.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor
import Canon.Lemmas.Surface.FlatCover.StarLine

/-!
# Deck transformations fixing a cusp

A complete leaf crosses at most one axis of the half discs of a cusp near it, as two axes have no
small leaves in common, so it misses a whole small star of the cusp.  A deck transformation
fixing the cusp then keeps both its ends beside every leaf, separates none, and has the cusp as
its central point.  So it fixes no other cusp.

* `Surface.FlatCover.exists_pos_forall_quarter_notMem`: a leaf misses a small star of a cusp.
* `Surface.FlatCover.not_separates_of_fixes`: no leaf is separated.
* `Surface.FlatCover.central_of_fixes`, `Surface.FlatCover.eq_of_fixes`: the cusp is central and
  is the only one fixed.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G}
  {D : FlatCover G X} {q q' : D.Special} {j j' : ℤ} {l m : ℝ → X} {c c' d : ℝ}

/-- The axes of different half discs of a cusp are disjoint. -/
theorem eq_of_axis_eq (hq : D.point q = none) (hc : c ∈ Ioo 0 D.radius) (hd : d ∈ Ioo 0 D.radius)
    (h : D.halfMap q j ((c : ℂ) * I) = D.halfMap q j' ((d : ℂ) * I)) : j = j' := by
  have e : ∀ (k : ℤ) {t : ℝ}, t ∈ Ioo 0 D.radius →
      D.halfMap q k ((t : ℂ) * I) = D.quarter q (2 * k + 1) t := fun k t ht => by
    rw [halfMap, if_pos (by simp), D.quarter_glue q _ t ht.1 ht.2]
  rw [e j hc, e j' hd] at h
  obtain ⟨-, -, hdvd⟩ := D.quarter_injective q q (2 * j + 1) (2 * j' + 1) c d
    (ofReal_mem_quarterDisc hc) (ofReal_mem_quarterDisc hd) (by simpa using hc.1)
    (by simpa using hd.1) h
  rw [(D.period_eq_zero_iff q).2 hq, Nat.cast_zero, zero_dvd_iff] at hdvd
  omega

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A leaf below another one on an axis is below it on every axis which that one crosses. -/
theorem exists_lower_crossing (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hc : c ∈ Ioo 0 D.radius) (he : D.halfMap q j ((c : ℂ) * I) ∈ range l)
    (hd : d ∈ Ioo 0 D.radius) (hed : D.halfMap q j' ((d : ℂ) * I) ∈ range l)
    (hm : D.IsHSeg m univ) (hc' : c' ∈ Ioo 0 c)
    (hem : D.halfMap q j ((c' : ℂ) * I) ∈ range m) :
    ∃ d' ∈ Ioo 0 d, D.halfMap q j' ((d' : ℂ) * I) ∈ range m := by
  have hr := D.radius_pos
  have hne : Disjoint (range l) (range m) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨t, ht⟩ := he
    obtain ⟨t', ht'⟩ : D.halfMap q j ((c' : ℂ) * I) ∈ range l := hl.range_eq hm hne ▸ hem
    exact hc'.2.ne (meet_unique P ordConnected_univ ordConnected_Ioo hl (isVSeg_axis q j)
      (mem_univ t') (mem_univ t) ⟨hc'.1, hc'.2.trans hc.2⟩ hc ht' ht).2
  obtain ⟨h, hup, hdown⟩ := leaf_sides P hm ordConnected_Ioo (isVSeg_axis q j) (t := c')
    (t₁ := c' / 2) (t₂ := c) ⟨half_pos hc'.1, by linarith [hc'.2, hc.2, hc'.1]⟩ hc
    (half_lt_self hc'.1) hc'.2 hem
  set U := connectedComponentIn (range m)ᶜ (D.halfMap q j (((c' / 2 : ℝ) : ℂ) * I))
  set V := connectedComponentIn (range m)ᶜ (D.halfMap q j ((c : ℂ) * I))
  -- the germs are below and the larger leaf is above
  have hgerm : D.GermsIn q U := by
    refine (exists_germsIn P hm h q).resolve_left fun g => ?_
    obtain ⟨t, htV, ht⟩ := (((tendsto_axis_halfDisc hr).eventually (g j)).and
      (Ioo_mem_nhdsGT hc'.1)).exists
    exact Set.disjoint_left.1 h.disjoint htV (hdown t ⟨ht.1, ht.2.trans (hc'.2.trans hc.2)⟩ ht.2)
  have hVl : range l ⊆ V := h.subset_of_mem (isPreconnected_range hl.continuous) hne he
    (hup c hc hc'.2)
  obtain ⟨u, huU, hu⟩ := (((tendsto_axis_halfDisc hr).eventually (hgerm j')).and
    (Ioo_mem_nhdsGT hd.1)).exists
  by_contra! hmiss
  have hseg : D.halfMap q j' ((d : ℂ) * I) ∈ U := h.symm.subset_of_mem
    (isPreconnected_Icc.image _ ((isVSeg_axis q j').continuousOn.mono fun t ht =>
      ⟨hu.1.trans_le ht.1, ht.2.trans_lt hd.2⟩))
    (Set.disjoint_left.2 (forall_mem_image.2 fun t ht hmem => by
      rcases ht.2.lt_or_eq with hlt | rfl
      · exact hmiss t ⟨hu.1.trans_le ht.1, hlt⟩ hmem
      · exact Set.disjoint_left.1 hne hed hmem))
    (mem_image_of_mem _ ⟨le_rfl, hu.2.le⟩) huU (mem_image_of_mem _ ⟨hu.2.le, le_rfl⟩)
  exact Set.disjoint_left.1 h.disjoint (hVl hed) hseg

/-- **A leaf crosses one axis of a cusp.** -/
theorem eq_of_crossings (P : D.IsIrreducible) (hq : D.point q = none) (hl : D.IsHSeg l univ)
    (hc : c ∈ Ioo 0 (D.radius / 2)) (he : D.halfMap q j ((c : ℂ) * I) ∈ range l)
    (hd : d ∈ Ioo 0 (D.radius / 2)) (hed : D.halfMap q j' ((d : ℂ) * I) ∈ range l) : j = j' := by
  have hr := D.radius_pos
  have hlt : ∀ {t : ℝ}, t ∈ Ioo 0 (D.radius / 2) → t ∈ Ioo 0 D.radius := fun {t} ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  by_contra hne
  refine false_of_common_leaves (q := q) (j := j) (q' := q) (i := j') P
    (fun c hc d hd h => hne (eq_of_axis_eq hq (hlt hc) (hlt hd) h)) fun η hη => ?_
  obtain ⟨d₁, hd₁, m, hm, hm0⟩ := (isVSeg_axis q j').exists_complete (lt_min hη hd.1)
    fun t ht => hlt ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).trans hd.2⟩
  have hd₁d : d₁ < d := hd₁.2.trans_le (min_le_right _ _)
  obtain ⟨c₁, hc₁, hec₁⟩ := exists_lower_crossing P hl (hlt hd) hed (hlt hc) he hm
    ⟨hd₁.1, hd₁d⟩ ⟨0, hm0⟩
  obtain ⟨c₂, hc₂, m', hm', hm0'⟩ := (isVSeg_axis q j).exists_complete (lt_min hη hc₁.1)
    fun t ht => hlt ⟨ht.1, ((ht.2.trans_le (min_le_right _ _)).trans hc₁.2).trans hc.2⟩
  have hc₂c : c₂ < c₁ := hc₂.2.trans_le (min_le_right _ _)
  obtain ⟨d₂, hd₂, hed₂⟩ := exists_lower_crossing P hm (hlt ⟨hc₁.1, hc₁.2.trans hc.2⟩) hec₁
    (hlt ⟨hd₁.1, hd₁d.trans hd.2⟩) ⟨0, hm0⟩ hm' ⟨hc₂.1, hc₂c⟩ ⟨0, hm0'⟩
  exact ⟨c₂, ⟨hc₂.1, hc₂.2.trans_le (min_le_left _ _)⟩, d₂,
    ⟨hd₂.1, hd₂.2.trans (hd₁.2.trans_le (min_le_left _ _))⟩,
    (hc₂c.trans hc₁.2).trans hc.2, (hd₂.2.trans hd₁d).trans hd.2, m', hm', ⟨0, hm0'⟩, hed₂⟩

/-- **A leaf misses a small star of a cusp.** -/
theorem exists_pos_forall_quarter_notMem (P : D.IsIrreducible) (hq : D.point q = none)
    (hl : D.IsHSeg l univ) :
    ∃ η ∈ Ioc 0 D.radius, ∀ k, ∀ z ∈ quarterDisc η, D.quarter q k z ∉ range l := by
  have hr := D.radius_pos
  obtain ⟨η, hη, haxis⟩ : ∃ η ∈ Ioc 0 (D.radius / 2),
      ∀ j, ∀ t ∈ Ioo 0 η, D.halfMap q j ((t : ℂ) * I) ∉ range l := by
    by_cases h : ∃ j₀, ∃ c₀ ∈ Ioo 0 (D.radius / 2), D.halfMap q j₀ ((c₀ : ℂ) * I) ∈ range l
    · obtain ⟨j₀, c₀, hc₀, he₀⟩ := h
      refine ⟨c₀, ⟨hc₀.1, hc₀.2.le⟩, fun j t ht he => ht.2.ne ?_⟩
      obtain rfl := eq_of_crossings P hq hl ⟨ht.1, ht.2.trans hc₀.2⟩ he hc₀ he₀
      obtain ⟨s, hs⟩ := he
      obtain ⟨s₀, hs₀⟩ := he₀
      exact (meet_unique P ordConnected_univ ordConnected_Ioo hl (isVSeg_axis q j) (mem_univ s)
        (mem_univ s₀) ⟨ht.1, by linarith [ht.2, hc₀.2]⟩ ⟨hc₀.1, by linarith [hc₀.2]⟩ hs hs₀).2
    · exact ⟨D.radius / 2, ⟨half_pos hr, le_rfl⟩, fun j t ht he => h ⟨j, t, ht, he⟩⟩
  refine ⟨η, ⟨hη.1, by linarith [hη.2]⟩, fun k z hz hmem => ?_⟩
  obtain ⟨j, w, hw, e⟩ := D.exists_halfMap_eq q k (r := η) (by linarith [hη.2]) hz
  obtain ⟨him, hcross⟩ := hl.cross_axis (q := q) (j := j)
    ⟨hw.1, hw.2.1, hw.2.2.trans_le hη.2⟩ (e ▸ hmem)
  exact haxis j w.im ⟨him, ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt hw.2.2⟩ hcross

variable [ContinuousConstSMul G X]

/-- **A transformation fixing a cusp separates no leaf.** -/
theorem not_separates_of_fixes (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ)
    (hq : D.point q = none) (hfix : D.Fixes γ q) (hl : D.IsHSeg l univ) :
    ¬ Separates γ (range l) := by
  intro hsep
  obtain ⟨η, hη, hmiss⟩ := exists_pos_forall_quarter_notMem P hq hl
  obtain ⟨L, hL, hLγ, hval⟩ := hfix.exists_line (half_pos hη.1)
    ((half_lt_self hη.1).trans_le hη.2)
  have hout : ∀ t, L t ∉ range l := fun t => by
    obtain ⟨k, z, hz, hn, e⟩ := hval t
    exact e ▸ hmiss k z ⟨hz.1, hz.2.1, hz.2.2.1, hn.trans_lt (half_lt_self hη.1)⟩
  have horbit : ∀ n : ℕ, γ ^ n • L 0 ∈ range L ∧ γ⁻¹ ^ n • L 0 ∈ range L := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨s, hs⟩, ⟨u, hu⟩⟩ := ih
      refine ⟨⟨s + 1, by rw [hLγ, hs, pow_succ', mul_smul]⟩, ⟨u - 1, ?_⟩⟩
      rw [pow_succ', mul_smul, ← hu, eq_inv_smul_iff, ← hLγ, sub_add_cancel]
  obtain ⟨U, V, h⟩ := exists_isSidePair P hl
  have key : ∀ {A B : Set X}, IsSidePair (range l) A B → range L ⊆ A → False := fun {A B} h' hA => by
    rcases (separates_iff_endsIn P hl hγ h' (L 0)).1 hsep with g | g
    · obtain ⟨n, hn⟩ := g.2.exists
      exact Set.disjoint_left.1 h'.disjoint (hA (horbit n).2) hn
    · obtain ⟨n, hn⟩ := g.1.exists
      exact Set.disjoint_left.1 h'.disjoint (hA (horbit n).1) hn
  exact (h.subset_or_subset (isPreconnected_range hL)
    (Set.disjoint_left.2 (forall_mem_range.2 hout))).elim (key h) (key h.symm)

/-- **A fixed cusp is central.** -/
theorem central_of_fixes (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) (hq : D.point q = none)
    (hfix : D.Fixes γ q) : D.Central γ q := by
  have hno := fun l hl => not_separates_of_fixes (l := l) P hγ hq hfix hl
  intro l hl hg
  obtain ⟨q', s, ⟨t, ht⟩, -, hmv⟩ := D.smul_quarter γ q
  obtain ⟨s', hs'⟩ := hfix
  have hz : ((D.radius / 2 : ℝ) : ℂ) ∈ quarterDisc D.radius :=
    ofReal_mem_quarterDisc ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩
  obtain ⟨rfl, -⟩ := quarter_eq_quarter hz hz ((hmv 0 _ hz).symm.trans (hs' 0 _ hz))
  obtain ⟨w, ⟨hw, hwt⟩, hwd⟩ := (((tendsto_axis_halfDisc D.radius_pos).eventually
    ((hg 0).and (hg t))).and ((tendsto_axis_halfDisc D.radius_pos).eventually
      (eventually_mem_nhdsWithin))).exists
  have hmoved := smul_halfMap ht hmv 0 hwd
  rw [zero_add] at hmoved
  have hsmul : range (fun u => γ • l u) = (γ • ·) '' range l := range_comp _ _
  have hne : (outer γ (range l) ∩ outer γ (range fun u => γ • l u)).Nonempty :=
    ⟨_, hwt, hsmul ▸ image_outer_subset _ ⟨_, hw, hmoved⟩⟩
  refine not_joined_smul hno P hl hγ ?_
  rcases outer_nested hno P hl (hl.smul γ) hγ hne with g | g
  exacts [joined_of_subset (hl.smul γ) g, (joined_of_subset hl g).symm]

/-- **At most one cusp is fixed.** -/
theorem eq_of_fixes (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) (hq : D.point q = none)
    (hfix : D.Fixes γ q) (hq' : D.point q' = none) (hfix' : D.Fixes γ q') : q = q' :=
  (central_of_fixes P hγ hq hfix).eq (fun _ hl => not_separates_of_fixes P hγ hq hfix hl) P hγ
    (central_of_fixes P hγ hq' hfix')

end Surface.FlatCover
