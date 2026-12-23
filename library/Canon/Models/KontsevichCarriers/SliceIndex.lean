import Canon.Models.KontsevichCarriers.SliceIntervals

noncomputable section

namespace SliceCutting

open Set Filter Topology

variable {f : ℝ → ℝ} {a b u v : ℝ} {F : Finset ℝ}

/-- The parameters of the slice `a ≤ f ≤ b`. -/
def sliceSet (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {x | f x ∈ Icc a b}

/-- Between two cut points with no cut point between them, the slice is all or nothing, when
every level point off the cut points is interior to the slice. -/
theorem Ioo_subset_sliceSet (hf : Continuous f)
    (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∉ F → t ∈ interior (sliceSet f a b))
    {s s' : ℝ} (hss : Icc s s' ⊆ Icc u v) (hgap : ∀ x ∈ F, x ∉ Ioo s s') {x : ℝ}
    (hx : x ∈ Ioo s s') (hfx : f x ∈ Icc a b) : Ioo s s' ⊆ sliceSet f a b := by
  have hU : ∀ t ∈ Ioo s s', f t ∈ Icc a b → t ∈ interior (sliceSet f a b) := by
    intro t ht hft
    have htF : t ∉ F := fun h => hgap t h ht
    by_cases hl : f t = a ∨ f t = b
    · exact hlev t (hss (Ioo_subset_Icc_self ht)) hl htF
    · rw [not_or] at hl
      have hI : f t ∈ Ioo a b := ⟨lt_of_le_of_ne hft.1 (Ne.symm hl.1), lt_of_le_of_ne hft.2 hl.2⟩
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset ((isOpen_Ioo.preimage hf).mem_nhds hI)
        fun y hy => Ioo_subset_Icc_self hy)
  have hcover : Ioo s s' ⊆ interior (sliceSet f a b) ∪ (sliceSet f a b)ᶜ := by
    intro t ht
    by_cases hft : f t ∈ Icc a b
    · exact Or.inl (hU t ht hft)
    · exact Or.inr hft
  have hopen : IsOpen (sliceSet f a b)ᶜ := (isClosed_Icc.preimage hf).isOpen_compl
  have hdisj : Disjoint (interior (sliceSet f a b)) (sliceSet f a b)ᶜ :=
    disjoint_compl_right.mono_left interior_subset
  exact (isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior hopen hdisj hcover
    ⟨x, hx, hU x hx hfx⟩).trans interior_subset

/-- The closed interval of a nondegenerate slice pair lies in the slice. -/
theorem Icc_subset_sliceSet (hf : Continuous f)
    (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∉ F → t ∈ interior (sliceSet f a b))
    (hF : ∀ x ∈ F, x ∈ Icc u v) {p : ℝ × ℝ} (hp : p ∈ consecutivePairs F)
    (hm : f ((p.1 + p.2) / 2) ∈ Icc a b) : Icc p.1 p.2 ⊆ sliceSet f a b := by
  obtain ⟨⟨hsF, hs'F⟩, hlt, hgap⟩ := mem_consecutivePairs.1 hp
  have hss : Icc p.1 p.2 ⊆ Icc u v := Icc_subset_Icc (hF _ hsF).1 (hF _ hs'F).2
  have hmI : (p.1 + p.2) / 2 ∈ Ioo p.1 p.2 := ⟨by linarith, by linarith⟩
  have hsub := Ioo_subset_sliceSet hf hlev hss hgap hmI hm
  rw [← closure_Ioo hlt.ne]
  exact closure_minimal hsub (isClosed_Icc.preimage hf)

/-- The slice set as a finite union of closed intervals, for cut points that hold the ends and
every level point not interior to the slice. -/
theorem sliceSet_eq_biUnion' (hf : Continuous f) (hu : u ∈ F) (hv : v ∈ F)
    (hF : ∀ x ∈ F, x ∈ Icc u v)
    (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∉ F → t ∈ interior (sliceSet f a b)) :
    {t ∈ Icc u v | f t ∈ Icc a b} = ⋃ p ∈ slicePairs f a b F, Icc p.1 p.2 := by
  ext t
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ht, hft⟩
    by_cases htF : t ∈ F
    · exact ⟨(t, t), mem_slicePairs.2 (Or.inl ⟨htF, hft, rfl⟩), le_rfl, le_rfl⟩
    have hut : u < t := lt_of_le_of_ne ht.1 fun h => htF (h ▸ hu)
    have htv : t < v := lt_of_le_of_ne ht.2 fun h => htF (h ▸ hv)
    classical
    have hne₁ : (F.filter (· < t)).Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, hut⟩⟩
    have hne₂ : (F.filter (t < ·)).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, htv⟩⟩
    set s := (F.filter (· < t)).max' hne₁ with hs_def
    set s' := (F.filter (t < ·)).min' hne₂ with hs'_def
    have hsF := Finset.mem_filter.1 (Finset.max'_mem _ hne₁)
    have hs'F := Finset.mem_filter.1 (Finset.min'_mem _ hne₂)
    have hgap : ∀ x ∈ F, x ∉ Ioo s s' := by
      intro x hx hxI
      rcases lt_trichotomy x t with hxt | rfl | hxt
      · exact absurd (Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, hxt⟩)) (not_le.2 hxI.1)
      · exact htF hx
      · exact absurd (Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx, hxt⟩)) (not_le.2 hxI.2)
    have htI : t ∈ Ioo s s' := ⟨hsF.2, hs'F.2⟩
    have hss : Icc s s' ⊆ Icc u v := Icc_subset_Icc (hF s hsF.1).1 (hF s' hs'F.1).2
    have hmI : (s + s') / 2 ∈ Ioo s s' := ⟨by linarith [htI.1, htI.2], by linarith [htI.1, htI.2]⟩
    have hfm : f ((s + s') / 2) ∈ Icc a b := Ioo_subset_sliceSet hf hlev hss hgap htI hft hmI
    exact ⟨(s, s'), mem_slicePairs.2 (Or.inr ⟨mem_consecutivePairs.2
      ⟨⟨hsF.1, hs'F.1⟩, htI.1.trans htI.2, hgap⟩, hfm⟩), htI.1.le, htI.2.le⟩
  · rintro ⟨⟨s, s'⟩, hp, ht⟩
    rcases mem_slicePairs.1 hp with ⟨hsF, hfs, hss⟩ | ⟨hc, hfm⟩
    · have hts : t = s := le_antisymm (ht.2.trans_eq hss) ht.1
      rw [hts]
      exact ⟨hF s hsF, hfs⟩
    · obtain ⟨⟨hsF, hs'F⟩, -, -⟩ := mem_consecutivePairs.1 hc
      exact ⟨Icc_subset_Icc (hF s hsF).1 (hF s' hs'F).2 ht,
        Icc_subset_sliceSet hf hlev hF hc hfm ht⟩

open scoped Classical in
/-- The boundary cut points: the ends `u`, `v` and the points of `F` not interior to the slice. -/
def boundaryCuts (f : ℝ → ℝ) (a b u v : ℝ) (F : Finset ℝ) : Finset ℝ :=
  F.filter fun s => s = u ∨ s = v ∨ s ∉ interior (sliceSet f a b)

/-- Membership in the boundary cut points. -/
theorem mem_boundaryCuts {s : ℝ} : s ∈ boundaryCuts f a b u v F ↔
    s ∈ F ∧ (s = u ∨ s = v ∨ s ∉ interior (sliceSet f a b)) := by
  classical
  simp [boundaryCuts]

/-- Step (ii), maximal form: cutting only at the boundary cut points, the slice set is the union
of the closed intervals of their slice pairs. -/
theorem sliceSet_eq_biUnion_boundary (hf : Continuous f) (hu : u ∈ F) (hv : v ∈ F)
    (hF : ∀ x ∈ F, x ∈ Icc u v) (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∈ F) :
    {t ∈ Icc u v | f t ∈ Icc a b} =
      ⋃ p ∈ slicePairs f a b (boundaryCuts f a b u v F), Icc p.1 p.2 := by
  refine sliceSet_eq_biUnion' hf (mem_boundaryCuts.2 ⟨hu, Or.inl rfl⟩)
    (mem_boundaryCuts.2 ⟨hv, Or.inr (Or.inl rfl)⟩)
    (fun x hx => hF x (mem_boundaryCuts.1 hx).1) fun t ht hl htG => ?_
  by_contra hint
  exact htG (mem_boundaryCuts.2 ⟨hlev t ht hl, Or.inr (Or.inr hint)⟩)

/-- Two consecutive pairs of a finite set are equal or follow one another. -/
theorem consecutivePairs_le_or_le {G : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ consecutivePairs G)
    (hq : q ∈ consecutivePairs G) (hpq : p ≠ q) : p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  obtain ⟨⟨hp1, hp2⟩, hplt, hpgap⟩ := mem_consecutivePairs.1 hp
  obtain ⟨⟨hq1, hq2⟩, hqlt, hqgap⟩ := mem_consecutivePairs.1 hq
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · left
    by_contra hc
    exact hpgap q.1 hq1 ⟨h, lt_of_not_ge hc⟩
  · exfalso
    apply hpq
    have h2 : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with h' | h' | h'
      · exact absurd ⟨h ▸ hplt, h'⟩ (hqgap p.2 hp2)
      · exact h'
      · exact absurd ⟨h ▸ hqlt, h'⟩ (hpgap q.2 hq2)
    exact Prod.ext h h2
  · right
    by_contra hc
    exact hqgap p.1 hp1 ⟨h, lt_of_not_ge hc⟩

/-- Distinct nondegenerate slice intervals of the boundary cut points are disjoint: the
intervals are the maximal parameter intervals of the slice. -/
theorem disjoint_of_mem_boundary (hf : Continuous f) (hF : ∀ x ∈ F, x ∈ Icc u v)
    (hlev : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∈ F)
    {p q : ℝ × ℝ} (hp : p ∈ consecutivePairs (boundaryCuts f a b u v F))
    (hq : q ∈ consecutivePairs (boundaryCuts f a b u v F))
    (hpm : f ((p.1 + p.2) / 2) ∈ Icc a b) (hqm : f ((q.1 + q.2) / 2) ∈ Icc a b) (hpq : p ≠ q) :
    Disjoint (Icc p.1 p.2) (Icc q.1 q.2) := by
  have hG : ∀ x ∈ boundaryCuts f a b u v F, x ∈ Icc u v := fun x hx =>
    hF x (mem_boundaryCuts.1 hx).1
  have hlev' : ∀ t ∈ Icc u v, f t = a ∨ f t = b → t ∉ boundaryCuts f a b u v F →
      t ∈ interior (sliceSet f a b) := by
    intro t ht hl htG
    by_contra hint
    exact htG (mem_boundaryCuts.2 ⟨hlev t ht hl, Or.inr (Or.inr hint)⟩)
  have key : ∀ {p q : ℝ × ℝ}, p ∈ consecutivePairs (boundaryCuts f a b u v F) →
      q ∈ consecutivePairs (boundaryCuts f a b u v F) → f ((p.1 + p.2) / 2) ∈ Icc a b →
      f ((q.1 + q.2) / 2) ∈ Icc a b → p.2 ≤ q.1 → Disjoint (Icc p.1 p.2) (Icc q.1 q.2) := by
    intro p q hp hq hpm hqm hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Set.disjoint_left.2 fun x hx hx' => absurd (hx.2.trans_lt hlt) (not_lt.2 hx'.1)
    exfalso
    obtain ⟨⟨hp1, hp2⟩, hplt, -⟩ := mem_consecutivePairs.1 hp
    obtain ⟨⟨hq1, hq2⟩, hqlt, -⟩ := mem_consecutivePairs.1 hq
    have hPs := Icc_subset_sliceSet hf hlev' hG hp hpm
    have hQs := Icc_subset_sliceSet hf hlev' hG hq hqm
    have hsub : Ioo p.1 q.2 ⊆ sliceSet f a b := by
      intro x hx
      rcases le_or_gt x p.2 with h | h
      · exact hPs ⟨hx.1.le, h⟩
      · exact hQs ⟨heq ▸ h.le, hx.2.le⟩
    have hint : p.2 ∈ interior (sliceSet f a b) :=
      mem_interior_iff_mem_nhds.2 (mem_of_superset (isOpen_Ioo.mem_nhds
        ⟨hplt, heq ▸ hqlt⟩) hsub)
    rcases (mem_boundaryCuts.1 hp2).2 with h | h | h
    · exact absurd (hG _ hp1).1 (not_le.2 (h ▸ hplt))
    · exact absurd (hG _ hq2).2 (not_le.2 (h ▸ heq ▸ hqlt))
    · exact h hint
  rcases consecutivePairs_le_or_le hp hq hpq with h | h
  · exact key hp hq hpm hqm h
  · exact (key hq hp hqm hpm h).symm

end SliceCutting

end

noncomputable section

namespace SliceCutting

open Set

variable {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ}
  (h : KontsevichCarriers.SliceLevelsAdmissible K a b)

/-- The height of an arc of `K` along its parameter. -/
def arcHeight (j : Fin X₀.arcs) (t : ℝ) : ℝ := (K.arc j t) 2

/-- The height of a circle of `K` along its angle. -/
def circHeight (i : Fin X₀.circles) (t : ℝ) : ℝ := (K.circ i (Circle.exp t)) 2

open scoped Classical in
/-- The maximal slice intervals of an arc: the nondegenerate slice pairs of its boundary cut
points on `[0, 1]`. -/
def arcPieces (j : Fin X₀.arcs) : Finset (ℝ × ℝ) :=
  (consecutivePairs (boundaryCuts (arcHeight K j) a b 0 1 (arcCutPoints K h j))).filter
    fun p => arcHeight K j ((p.1 + p.2) / 2) ∈ Icc a b

open scoped Classical in
/-- The boundary points of the slice on a circle, on the angles `[0, 2π]`. -/
def circBoundary (i : Fin X₀.circles) : Finset ℝ :=
  (((circ_levelSets_finite K h i 0 (2 * Real.pi)).1.union
    (circ_levelSets_finite K h i 0 (2 * Real.pi)).2).toFinset).filter
      fun s => s ∉ interior (sliceSet (circHeight K i) a b)

/-- The circles of `K` that meet the boundary of the slice: they are cut into arcs. -/
def CutCircle : Type := {i : Fin X₀.circles // (circBoundary K h i).Nonempty}

open scoped Classical in
/-- The cut circles are finitely many. -/
instance : Fintype (CutCircle K h) := Subtype.fintype _

/-- The first boundary point of a cut circle: the start of its window. -/
def windowStart (i : CutCircle K h) : ℝ := (circBoundary K h i.1).min' i.2

open scoped Classical in
/-- The maximal slice intervals of a cut circle on its window `[t₀, t₀ + 2π]`. -/
def circPieces (i : CutCircle K h) : Finset (ℝ × ℝ) :=
  (consecutivePairs (boundaryCuts (circHeight K i.1) a b (windowStart K h i)
      (windowStart K h i + 2 * Real.pi)
      (circCutPoints K h i.1 (windowStart K h i) (windowStart K h i + 2 * Real.pi)))).filter
    fun p => circHeight K i.1 ((p.1 + p.2) / 2) ∈ Icc a b

/-- The circles of `K` that stay circles of the slice: no boundary point, and in the slice. -/
def WholeCircle : Type :=
  {i : Fin X₀.circles // circBoundary K h i = ∅ ∧ circHeight K i 0 ∈ Icc a b}

open scoped Classical in
/-- The whole circles are finitely many. -/
instance : Fintype (WholeCircle K h) := Subtype.fintype _

/-- The arcs of the slice: the pieces of the arcs and of the cut circles of `K`. -/
def SliceArc : Type :=
  (Σ j : Fin X₀.arcs, {p // p ∈ arcPieces K h j}) ⊕
    (Σ i : CutCircle K h, {p // p ∈ circPieces K h i})

open scoped Classical in
/-- The arcs of the slice are finitely many. -/
instance : Fintype (SliceArc K h) := instFintypeSum _ _

/-- The parameter interval of an arc of the slice. -/
def SliceArc.interval : SliceArc K h → ℝ × ℝ
  | Sum.inl x => x.2.1
  | Sum.inr x => x.2.1

/-- The height of `K` at a parameter of the component an arc of the slice is cut from. -/
def SliceArc.height : SliceArc K h → ℝ → ℝ
  | Sum.inl x => arcHeight K x.1
  | Sum.inr x => circHeight K x.1.1

/-- An end of an arc of the slice is a top end when its height is `b`. -/
def IsTopEnd (e : SliceArc K h × Bool) : Prop :=
  e.1.height K h (if e.2 then (e.1.interval K h).2 else (e.1.interval K h).1) = b

open scoped Classical in
/-- The skeleton of the slice of `K` between `a` and `b`. -/
def sliceSkeleton : TangleSkeleton :=
  skeletonOf (SliceArc K h) (Fintype.card (WholeCircle K h)) (IsTopEnd K h)

end SliceCutting

end

