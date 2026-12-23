/-
Acyclicity of complexes of pairwise interleaved loops at one gap.
-/
import Canon.Lemmas.StableMappingClass.Connectivity.Bipartite
import Canon.Lemmas.StableMappingClass.Connectivity.Ordered

/-!
# Interleaved loops

Loops at one gap with no sequential pair are ordered twice: by their lower and by their upper
ends.  A cell of a system of such loops is a complex of bipartite systems between two gaps of the
surface cut along it, or of loops with no sequential pair at one gap, so the criterion for ordered
complexes applies: systems of pairwise interleaved loops are acyclic up to `⌊(g - 3) / 2⌋`.

## Main definitions

* `ArcModel.lowEnd`, `ArcModel.highEnd`: the two ends of an arc in increasing order.
* `ArcModel.LowBefore`, `ArcModel.HighBefore`: the orders of loops by these ends.
-/

namespace StableMappingClass.Connectivity

open Finset
open scoped Classical

universe u

namespace ArcModel

open ArcData

variable (M : ArcModel.{u})

/-- The lower end of an arc. -/
noncomputable def lowEnd (v : M.Arc) : M.Dart :=
  (exists_lt_rev v).choose

/-- The upper end of an arc. -/
noncomputable def highEnd (v : M.Arc) : M.Dart :=
  M.rev (M.lowEnd v)

/-- The order of arcs by their lower ends. -/
def LowBefore (v w : M.Arc) : Prop :=
  M.lowEnd v < M.lowEnd w

/-- The order of arcs by their upper ends. -/
def HighBefore (v w : M.Arc) : Prop :=
  M.highEnd v < M.highEnd w

variable {M} {ρ σ τ : Finset M.Arc} {c : M.Gap} {v w : M.Arc} {d : M.Dart}

/-- The lower end is an end of the arc. -/
theorem arc_lowEnd : M.arc (M.lowEnd v) = v :=
  (exists_lt_rev v).choose_spec.1

/-- The upper end is an end of the arc. -/
theorem arc_highEnd : M.arc (M.highEnd v) = v := by
  rw [highEnd, M.arc_rev, arc_lowEnd]

/-- The lower end is below the upper one. -/
theorem lowEnd_lt_highEnd : M.lowEnd v < M.highEnd v :=
  (exists_lt_rev v).choose_spec.2

/-- Every end is the lower or the upper one. -/
theorem eq_lowEnd_or_eq_highEnd (h : M.arc d = v) : d = M.lowEnd v ∨ d = M.highEnd v :=
  M.eq_or_eq_rev _ _ (arc_lowEnd.trans h.symm)

/-- An end below the other end of its arc is the lower one. -/
theorem eq_lowEnd (h : M.arc d = v) (hd : d < M.rev d) : d = M.lowEnd v := by
  refine (eq_lowEnd_or_eq_highEnd h).resolve_right fun he => ?_
  rw [he, highEnd, M.rev_rev] at hd
  exact lt_asymm hd lowEnd_lt_highEnd

/-- Sequential pairs in terms of lower and upper ends. -/
theorem inSeq_iff :
    M.InSeq v w ↔ M.highEnd w < M.lowEnd v ∨ M.highEnd v < M.lowEnd w := by
  constructor
  · rintro ⟨d, e, hd, he, h₁, h₂, h⟩
    rwa [eq_lowEnd hd h₁, eq_lowEnd he h₂] at h
  · exact fun h => ⟨_, _, arc_lowEnd, arc_lowEnd, lowEnd_lt_highEnd, lowEnd_lt_highEnd, h⟩

/-- Two different arcs have different lower ends. -/
theorem lowEnd_injective : Function.Injective M.lowEnd := fun v w h => by
  rw [← arc_lowEnd (v := v), h, arc_lowEnd]

/-- Two different arcs have different upper ends. -/
theorem highEnd_injective : Function.Injective M.highEnd := fun v w h => by
  rw [← arc_highEnd (v := v), h, arc_highEnd]

/-- A strict order pulled back along an injection orders every family. -/
theorem isOrderedBy_end (T : Set (Finset M.Arc)) {f : M.Arc → M.Dart} (hf : Function.Injective f) :
    Ordered.IsOrderedBy T (fun v w => f v < f w) :=
  ⟨fun _ => lt_irrefl _, fun _ _ _ _ _ _ _ _ => lt_trans,
    fun _ _ _ _ _ _ h => lt_or_gt_of_ne (hf.ne h)⟩

/-- Nonseparating systems of loops without sequential pair form a complex. -/
theorem isComplex_noSeqSystems (hρ : M.IsSystem ρ) : IsComplex (M.noSeqSystems ρ c) :=
  ⟨⟨(isComplex_nonseparatingSystems hρ).empty_mem, by simp⟩, fun τ hτ τ' h =>
    ⟨(isComplex_nonseparatingSystems hρ).down_closed τ hτ.1 τ' h,
      fun v hv w hw => hτ.2 v (h hv) w (h hw)⟩⟩

/-- Every cell of a system without sequential pair is acyclic up to the bound of the cut
surface. -/
theorem acyclic_cellComplex (hloop : M.LoopsAcyclic AcyclicUpTo)
    (hpairs : M.PairsAcyclicOrSlide) (hc : M.IsGap ρ c)
    (hσ : σ ∈ M.noSeqSystems ρ c) {A₀ A₁ : Finset M.Arc}
    (hA₀ : Ordered.IsInitial M.LowBefore σ A₀) (hA₁ : Ordered.IsInitial M.HighBefore σ A₁) :
    AcyclicUpTo (Ordered.cellComplex (M.noSeqSystems ρ c) M.LowBefore M.HighBefore σ (A₀, A₁))
      (bound (M.genus ρ (M.region ρ c) - σ.card)) := by
  set ρ' := ρ ∪ σ with hρ'
  have hs : M.IsSystem ρ' := hσ.1.1.2.1
  have hsub : ρ ⊆ ρ' := subset_union_left
  have hcard : ρ' \ ρ = σ := union_sdiff_cancel_left hσ.1.1.1.symm
  have hcin : M.IsInRegion ρ (M.region ρ c) {c} := ⟨by simpa using hc, by simp⟩
  -- ends of `σ` at the gap
  have hgapσ : ∀ {d}, M.arc d ∈ σ → M.gapOf ρ d = c := fun hd =>
    (gapOf_eq_of_joins (hσ.1.1.2.2 _ hd)).1
  have horig : ∀ {d}, M.gapOf ρ d = c → M.origin d = c.1 := fun h => by rw [← h]; rfl
  have hendσ : ∀ {d}, M.arc d ∈ σ → d ∈ M.ends ρ' c.1 := fun hd =>
    mem_ends.2 ⟨mem_union_right _ hd, horig (hgapσ hd)⟩
  have hlowhigh : ∀ {u u'}, u ∈ σ → u' ∈ σ → M.lowEnd u < M.highEnd u' := by
    intro u u' hu hu'
    refine lt_of_le_of_ne (not_lt.1 fun h => hσ.2 u hu u' hu' (inSeq_iff.2 (Or.inl h))) fun he => ?_
    have : u = u' := by rw [← arc_lowEnd (v := u), he, arc_highEnd]
    subst this
    exact lowEnd_lt_highEnd.ne he
  -- the two gaps
  set L₀ := A₀.image M.lowEnd
  set L₁ := σ.image M.lowEnd ∪ A₁.image M.highEnd
  set G₀ : M.Gap := (c.1, c.2 ∪ L₀)
  set G₁ : M.Gap := (c.1, c.2 ∪ L₁)
  have hcbase : ∀ {e}, e ∈ c.2 → M.arc e ∈ ρ := fun he => (mem_ends.1 (hc.1 he)).1
  have hgap : ∀ L : Finset M.Dart, (∀ e ∈ L, M.arc e ∈ σ) →
      (∀ e ∈ L, ∀ f, M.arc f ∈ σ → f ≤ e → f ∈ L) → M.IsGap ρ' (c.1, c.2 ∪ L) := by
    intro L hL hlow
    refine ⟨union_subset (fun e he => ends_mono hsub _ (hc.1 he)) fun e he => hendσ (hL e he),
      fun e he f hf hfe => mem_union.2 ?_⟩
    obtain ⟨hfarc, hforig⟩ := mem_ends.1 hf
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 hfarc with hfρ | hfσ
    · exact Or.inl (hc.2 e he f (mem_ends.2 ⟨hfρ, hforig⟩) hfe)
    · have h := he
      rw [← hgapσ hfσ] at h
      exact absurd (mem_filter.1 h).2 (not_lt.2 hfe)
    · refine Or.inl ?_
      rw [← hgapσ (hL e he), gapOf, mem_filter, horig (hgapσ (hL e he))]
      refine ⟨mem_ends.2 ⟨hfρ, hforig⟩, lt_of_le_of_ne hfe fun hef => ?_⟩
      exact disjoint_left.1 hσ.1.1.1 (hL e he) (hef ▸ hfρ)
    · exact Or.inr (hlow e he f hfσ hfe)
  have hG₀ : M.IsGap ρ' G₀ := by
    refine hgap L₀ (fun e he => ?_) fun e he f hf hfe => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
    · rw [arc_lowEnd]; exact hA₀.1 hu
    · rcases eq_lowEnd_or_eq_highEnd (d := f) rfl with h | h
      · refine mem_image.2 ⟨M.arc f, ?_, h.symm⟩
        rcases eq_or_lt_of_le hfe with he' | he'
        · rw [he', arc_lowEnd]; exact hu
        · exact hA₀.2 _ hf u hu (by rwa [LowBefore, ← h])
      · exact absurd hfe (not_le.2 (h ▸ hlowhigh (hA₀.1 hu) hf))
  have hG₁ : M.IsGap ρ' G₁ := by
    refine hgap L₁ (fun e he => ?_) fun e he f hf hfe => ?_
    · rcases mem_union.1 he with he | he <;> obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      · rwa [arc_lowEnd]
      · rw [arc_highEnd]; exact hA₁.1 hu
    · rcases eq_lowEnd_or_eq_highEnd (d := f) rfl with h | h
      · exact mem_union_left _ (mem_image.2 ⟨_, hf, h.symm⟩)
      · rcases mem_union.1 he with he | he <;> obtain ⟨u, hu, rfl⟩ := mem_image.1 he
        · exact absurd hfe (not_le.2 (h ▸ hlowhigh hu hf))
        · refine mem_union_right _ (mem_image.2 ⟨M.arc f, ?_, h.symm⟩)
          rcases eq_or_lt_of_le hfe with he' | he'
          · rw [he', arc_highEnd]; exact hu
          · exact hA₁.2 _ hf u hu (by rwa [HighBefore, ← h])
  have hprojG : ∀ L : Finset M.Dart, (∀ e ∈ L, M.arc e ∈ σ) → M.proj ρ (c.1, c.2 ∪ L) = c := by
    intro L hL
    refine Prod.ext rfl (Finset.ext fun e => ?_)
    simp only [proj, mem_inter, mem_union]
    refine ⟨fun ⟨he, he'⟩ => he.resolve_right fun h => ?_, fun he => ⟨Or.inl he, hc.1 he⟩⟩
    exact disjoint_left.1 hσ.1.1.1 (hL e h) (mem_ends.1 he').1
  have hL₀σ : ∀ e ∈ L₀, M.arc e ∈ σ := by
    intro e he; obtain ⟨u, hu, rfl⟩ := mem_image.1 he; rw [arc_lowEnd]; exact hA₀.1 hu
  have hL₁σ : ∀ e ∈ L₁, M.arc e ∈ σ := by
    intro e he
    rcases mem_union.1 he with he | he <;> obtain ⟨u, hu, rfl⟩ := mem_image.1 he
    · rwa [arc_lowEnd]
    · rw [arc_highEnd]; exact hA₁.1 hu
  obtain ⟨R', hR', hgen⟩ := exists_region_of_stays hs hsub hσ.1.2 hc
  rw [hcard] at hgen
  have hin₀ : M.IsInRegion ρ' R' {G₀} := ⟨by simpa using hG₀, by
    simpa using (hR' _ hcin).region_eq G₀ (mem_liftGaps.2 ⟨hG₀, by simp [G₀, hprojG L₀ hL₀σ]⟩)⟩
  have hin₁ : M.IsInRegion ρ' R' {G₁} := ⟨by simpa using hG₁, by
    simpa using (hR' _ hcin).region_eq G₁ (mem_liftGaps.2 ⟨hG₁, by simp [G₁, hprojG L₁ hL₁σ]⟩)⟩
  -- where the ends of a new loop lie
  have key₀ : ∀ {x}, M.arc x ∉ σ → M.gapOf ρ x = c →
      (M.gapOf ρ' x = G₀ ↔ ∀ f, M.arc f ∈ σ → (f < x ↔ f ∈ L₀)) := by
    intro x _ hx
    constructor
    · intro h f hf
      have h2 := congrArg (fun G : M.Gap => f ∈ G.2) h
      simp only [G₀, gapOf, mem_filter, mem_union, horig hx, hendσ hf, true_and, eq_iff_iff] at h2
      refine h2.trans (or_iff_right fun hfc => ?_)
      exact disjoint_left.1 hσ.1.1.1 hf (hcbase hfc)
    · intro h
      refine Prod.ext (horig hx) (Finset.ext fun f => ?_)
      simp only [gapOf, G₀, mem_filter, mem_union, horig hx]
      constructor
      · rintro ⟨hf, hfx⟩
        rcases mem_union.1 (mem_ends.1 hf).1 with hfρ | hfσ
        · refine Or.inl ?_
          rw [← hx]
          exact mem_filter.2 ⟨mem_ends.2 ⟨hfρ, by rw [(mem_ends.1 hf).2, horig hx]⟩, hfx⟩
        · exact Or.inr ((h f hfσ).1 hfx)
      · rintro (hf | hf)
        · have h2 := hf
          rw [← hx] at h2
          exact ⟨ends_mono hsub _ (hc.1 hf), (mem_filter.1 h2).2⟩
        · exact ⟨hendσ (hL₀σ f hf), (h f (hL₀σ f hf)).2 hf⟩
  have key₁ : ∀ {x}, M.arc x ∉ σ → M.gapOf ρ x = c →
      (M.gapOf ρ' x = G₁ ↔ ∀ f, M.arc f ∈ σ → (f < x ↔ f ∈ L₁)) := by
    intro x _ hx
    constructor
    · intro h f hf
      have h2 := congrArg (fun G : M.Gap => f ∈ G.2) h
      simp only [G₁, gapOf, mem_filter, mem_union, horig hx, hendσ hf, true_and, eq_iff_iff] at h2
      refine h2.trans (or_iff_right fun hfc => ?_)
      exact disjoint_left.1 hσ.1.1.1 hf (hcbase hfc)
    · intro h
      refine Prod.ext (horig hx) (Finset.ext fun f => ?_)
      simp only [gapOf, G₁, mem_filter, mem_union, horig hx]
      constructor
      · rintro ⟨hf, hfx⟩
        rcases mem_union.1 (mem_ends.1 hf).1 with hfρ | hfσ
        · refine Or.inl ?_
          rw [← hx]
          exact mem_filter.2 ⟨mem_ends.2 ⟨hfρ, by rw [(mem_ends.1 hf).2, horig hx]⟩, hfx⟩
        · exact Or.inr ((h f hfσ).1 hfx)
      · rintro (hf | hf)
        · have h2 := hf
          rw [← hx] at h2
          exact ⟨ends_mono hsub _ (hc.1 hf), (mem_filter.1 h2).2⟩
        · exact ⟨hendσ (hL₁σ f hf), (h f (hL₁σ f hf)).2 hf⟩
  -- membership of a loop in the cell, by the gaps of its ends
  have hcell : ∀ {v}, v ∉ σ → M.gapOf ρ (M.lowEnd v) = c → M.gapOf ρ (M.highEnd v) = c →
      (((∀ w ∈ σ, ¬M.InSeq v w) ∧
          Ordered.cellOf M.LowBefore M.HighBefore σ v = (A₀, A₁)) ↔
        M.gapOf ρ' (M.lowEnd v) = G₀ ∧ M.gapOf ρ' (M.highEnd v) = G₁) := by
    intro v hv hvl hvh
    rw [key₀ (by rwa [arc_lowEnd]) hvl, key₁ (by rwa [arc_highEnd]) hvh]
    constructor
    · rintro ⟨hno, hcl⟩
      rw [Ordered.cellOf, Prod.mk.injEq] at hcl
      constructor <;> intro f hf <;> rcases eq_lowEnd_or_eq_highEnd (d := f) rfl with h | h
      · simp only [L₀, ← hcl.1, mem_image, Ordered.mem_below, LowBefore]
        exact ⟨fun hlt => ⟨_, ⟨hf, h ▸ hlt⟩, h.symm⟩, fun ⟨u, hu, hue⟩ => hue ▸ hu.2⟩
      · refine iff_of_false (fun hlt => hno _ hf (inSeq_iff.2 (Or.inl (h ▸ hlt)))) fun hmem => ?_
        obtain ⟨u, hu, hue⟩ := mem_image.1 hmem
        exact (hlowhigh (hA₀.1 hu) hf).ne (hue.trans h)
      · refine iff_of_true ?_ (mem_union_left _ (mem_image.2 ⟨_, hf, h.symm⟩))
        refine lt_of_le_of_ne (not_lt.1 fun hlt => hno _ hf (inSeq_iff.2 (Or.inr (h ▸ hlt))))
          fun he => hv ?_
        rwa [he, arc_highEnd] at hf
      · simp only [L₁, ← hcl.2, mem_union, mem_image, Ordered.mem_below, HighBefore]
        refine ⟨fun hlt => Or.inr ⟨_, ⟨hf, h ▸ hlt⟩, h.symm⟩, ?_⟩
        rintro (⟨u, hu, hue⟩ | ⟨u, hu, hue⟩)
        · exact absurd (hue.trans h) (hlowhigh hu hf).ne
        · exact hue ▸ hu.2
    · rintro ⟨k₀, k₁⟩
      refine ⟨fun w hw h => ?_, ?_⟩
      · rcases inSeq_iff.1 h with h | h
        · obtain ⟨u, hu, hue⟩ := mem_image.1 ((k₀ _ (by rwa [arc_highEnd])).1 h)
          exact (hlowhigh (hA₀.1 hu) hw).ne hue
        · exact lt_asymm h ((k₁ _ (by rwa [arc_lowEnd])).2
            (mem_union_left _ (mem_image_of_mem _ hw)))
      · rw [Ordered.cellOf, Prod.mk.injEq]
        constructor <;> ext u <;> simp only [Ordered.mem_below, LowBefore, HighBefore]
        · constructor
          · rintro ⟨hu, hlt⟩
            obtain ⟨u', hu', he⟩ := mem_image.1 ((k₀ _ (by rwa [arc_lowEnd])).1 hlt)
            rwa [← lowEnd_injective he]
          · exact fun hu => ⟨hA₀.1 hu,
              (k₀ _ (by rw [arc_lowEnd]; exact hA₀.1 hu)).2 (mem_image_of_mem _ hu)⟩
        · constructor
          · rintro ⟨hu, hlt⟩
            rcases mem_union.1 ((k₁ _ (by rwa [arc_highEnd])).1 hlt) with h | h
            · obtain ⟨u', hu', he⟩ := mem_image.1 h
              exact absurd he (hlowhigh hu' hu).ne
            · obtain ⟨u', hu', he⟩ := mem_image.1 h
              rwa [← highEnd_injective he]
          · exact fun hu => ⟨hA₁.1 hu, (k₁ _ (by rw [arc_highEnd]; exact hA₁.1 hu)).2
              (mem_union_right _ (mem_image_of_mem _ hu))⟩
  -- the order of the two ends of a loop between the gaps
  have hLsub : L₀ ⊆ L₁ := fun e he => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 he
    exact mem_union_left _ (mem_image_of_mem _ (hA₀.1 hu))
  have hjoin : ∀ {v}, v ∉ ρ' → (M.Joins ρ' {G₀} {G₁} v ↔
      M.gapOf ρ' (M.lowEnd v) = G₀ ∧ M.gapOf ρ' (M.highEnd v) = G₁) := by
    intro v _
    refine ⟨?_, fun h => ⟨_, arc_lowEnd, mem_singleton.2 h.1, mem_singleton.2 h.2⟩⟩
    rintro ⟨e, he, e₀, e₁⟩
    rw [mem_singleton] at e₀ e₁
    rcases eq_lowEnd_or_eq_highEnd he with rfl | rfl
    · exact ⟨e₀, e₁⟩
    · rw [highEnd, M.rev_rev] at e₁
      -- the lower end would lie in the higher gap
      by_cases heq : G₀ = G₁
      · exact ⟨by rw [e₁, heq], by rw [← heq]; exact e₀⟩
      · exfalso
        obtain ⟨f, hf, hfn⟩ : ∃ f ∈ G₁.2, f ∉ G₀.2 := by
          by_contra hall
          simp only [not_exists, not_and, not_not] at hall
          exact heq (Prod.ext rfl (Subset.antisymm (union_subset_union_right hLsub) hall))
        have hfe : f < M.lowEnd v := by
          rw [← e₁] at hf
          exact (mem_filter.1 hf).2
        have hfend : f ∈ M.ends ρ' (M.origin (M.highEnd v)) := by
          have h1 := congrArg Prod.fst e₀
          simp only [gapOf] at h1
          rw [h1]
          exact hG₁.1 hf
        exact hfn (e₀ ▸ mem_filter.2 ⟨hfend, hfe.trans lowEnd_lt_highEnd⟩)
  -- no loop of the cell is sequential with another
  have hnoseq : ∀ {v w}, v ∉ σ → w ∉ σ → G₀ ≠ G₁ →
      M.gapOf ρ' (M.lowEnd v) = G₀ → M.gapOf ρ' (M.highEnd w) = G₁ →
      ¬M.highEnd w < M.lowEnd v := by
    intro v w _ _ hne hv hw hlt
    obtain ⟨f, hf, hfn⟩ : ∃ f ∈ G₁.2, f ∉ G₀.2 := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      exact hne (Prod.ext rfl (Subset.antisymm (union_subset_union_right hLsub) hall))
    have hfe : f < M.highEnd w := by
      rw [← hw] at hf
      exact (mem_filter.1 hf).2
    have hfend : f ∈ M.ends ρ' (M.origin (M.lowEnd v)) := by
      have h1 := congrArg Prod.fst hv
      simp only [gapOf] at h1
      rw [h1]
      exact hG₁.1 hf
    exact hfn (hv ▸ mem_filter.2 ⟨hfend, hfe.trans hlt⟩)
  -- translate the cell
  have hcellEq : Ordered.cellComplex (M.noSeqSystems ρ c) M.LowBefore M.HighBefore σ (A₀, A₁) =
      {τ | τ ∈ M.nonseparatingSystems ρ' {G₀} {G₁} ∧ ∀ v ∈ τ, ∀ w ∈ τ, ¬M.InSeq v w} := by
    ext τ
    simp only [Ordered.cellComplex, noSeqSystems, nonseparatingSystems, allSystems,
      Set.mem_ofPred_eq, ρ', disjoint_union_left, disjoint_union_right]
    have hperm : ρ ∪ σ ∪ τ = ρ ∪ (τ ∪ σ) := by rw [union_assoc, union_comm σ]
    rw [hperm]
    have h₂ : ρ ∪ σ ⊆ ρ ∪ (τ ∪ σ) := union_subset_union_right subset_union_right
    constructor
    · rintro ⟨⟨⟨⟨⟨hd', -⟩, hs', hj⟩, hst⟩, hno⟩, hd, hcl⟩
      refine ⟨⟨⟨⟨hd', hd⟩, hs', fun v hv => ?_⟩, hst.right hs' subset_union_left h₂⟩,
        fun v hv w hw => hno v (mem_union_left _ hv) w (mem_union_left _ hw)⟩
      have hvσ := disjoint_left.1 hd hv
      have hvρ : v ∉ ρ ∪ σ := notMem_union.2 ⟨disjoint_left.1 hd' hv, hvσ⟩
      have hjv := hj v (mem_union_left _ hv)
      rw [← arc_lowEnd (v := v)] at hjv
      obtain ⟨hl, hh⟩ := gapOf_eq_of_joins hjv
      exact (hjoin hvρ).2 ((hcell hvσ hl hh).1
        ⟨fun w hw => hno v (mem_union_left _ hv) w (mem_union_right _ hw), hcl v hv⟩)
    · rintro ⟨⟨⟨⟨hd', hd⟩, hs', hj⟩, hst⟩, hno⟩
      have hk : ∀ v ∈ τ, (M.gapOf ρ (M.lowEnd v) = c ∧ M.gapOf ρ (M.highEnd v) = c) ∧
          (∀ w ∈ σ, ¬M.InSeq v w) ∧
            Ordered.cellOf M.LowBefore M.HighBefore σ v = (A₀, A₁) := by
        intro v hv
        have hvσ := disjoint_left.1 hd hv
        obtain ⟨hl, hh⟩ :=
          (hjoin (notMem_union.2 ⟨disjoint_left.1 hd' hv, hvσ⟩)).1 (hj v hv)
        have hp := congrArg (M.proj ρ) hl
        rw [proj_gapOf hsub] at hp
        have hp' := congrArg (M.proj ρ) hh
        rw [proj_gapOf hsub] at hp'
        simp only [G₀, G₁, hprojG L₀ hL₀σ, hprojG L₁ hL₁σ] at hp hp'
        exact ⟨⟨hp, hp'⟩, (hcell hvσ hp hp').2 ⟨hl, hh⟩⟩
      refine ⟨⟨⟨⟨⟨hd', hσ.1.1.1⟩, hs', fun v hv => ?_⟩,
        hσ.1.2.trans hst subset_union_left h₂⟩, fun v hv w hw => ?_⟩, hd, fun v hv => (hk v hv).2.2⟩
      · rcases mem_union.1 hv with hv | hv
        · exact ⟨_, arc_lowEnd, mem_singleton.2 (hk v hv).1.1,
            mem_singleton.2 (hk v hv).1.2⟩
        · exact hσ.1.1.2.2 v hv
      · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
        · exact hno v hv w hw
        · exact (hk v hv).2.1 w hw
        · exact fun h => (hk w hw).2.1 v hv h.symm
        · exact hσ.2 v hv w hw
  rw [hcellEq]
  have hb : bound (M.genus ρ (M.region ρ c) - σ.card) ≤ bound (M.genus ρ' R') := by
    simp only [bound]
    omega
  refine acyclicityTools.mono _ hb ?_
  by_cases heq : G₀ = G₁
  · have hnoseqSys := acyclic_noSeqSystems hloop hpairs hs hG₀
    rw [(hin₀.region_eq G₀ (mem_singleton_self _))] at hnoseqSys
    rw [← heq]
    exact hnoseqSys
  · convert acyclic_bipartite hloop hpairs hs hin₀ hin₁ (singleton_nonempty _)
      (singleton_nonempty _) (disjoint_singleton.2 heq) using 1
    ext τ
    refine ⟨fun h => h.1, fun h => ⟨h, fun v hv w hw hseq => ?_⟩⟩
    have hk : ∀ {u}, u ∈ τ → u ∉ σ ∧ M.gapOf ρ' (M.lowEnd u) = G₀ ∧
        M.gapOf ρ' (M.highEnd u) = G₁ := fun hu => by
      have hun := disjoint_left.1 h.1.1 hu
      exact ⟨fun hu' => hun (mem_union_right _ hu'), (hjoin hun).1 (h.1.2.2 _ hu)⟩
    rcases inSeq_iff.1 hseq with h' | h'
    · exact hnoseq (hk hv).1 (hk hw).1 heq (hk hv).2.1 (hk hw).2.2 h'
    · exact hnoseq (hk hw).1 (hk hv).1 heq (hk hw).2.1 (hk hv).2.2 h'

/-- Pairwise interleaved loops at one gap are acyclic up to `⌊(g - 3) / 2⌋`. -/
theorem acyclic_interleaved (hloop : M.LoopsAcyclic AcyclicUpTo)
    (hpairs : M.PairsAcyclicOrSlide) (hρ : M.IsSystem ρ) (hc : M.IsGap ρ c) :
    Acyclic {τ | τ ∈ M.noSeqSystems ρ c ∧
        ∀ u ∈ τ, ∀ v ∈ τ, Ordered.InOrder M.LowBefore M.HighBefore u v}
      ((M.genus ρ (M.region ρ c) + 1) / 2) := by
  have hX := isComplex_noSeqSystems (c := c) hρ
  refine Ordered.acyclic_inOrder hX.isLowerSet hX.empty_mem
    (isOrderedBy_end _ lowEnd_injective) (isOrderedBy_end _ highEnd_injective)
    fun σ hσ A h₀ h₁ => ?_
  refine Acyclic.mono (acyclic_cellComplex hloop hpairs hc hσ h₀ h₁) ?_
  simp only [bound]
  omega

end ArcModel

end StableMappingClass.Connectivity
