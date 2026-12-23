/-
Acyclicity of bipartite complexes of nonseparating arc systems.
-/
import Canon.Lemmas.StableMappingClass.Connectivity.Tools
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Function.Basic

/-!
# Bipartite systems and loops with no sequential pair

For two sets of gaps of a region of genus `g` the complex of nonseparating systems of arcs from
one set to the other is acyclic up to degree `d g = ⌊(g - 3) / 2⌋`, and so is the complex of
nonseparating systems of loops at one gap in which no loop lies entirely before another.

Both are proved by one induction on the uncut part: loops at one gap are obtained from all
nonseparating systems by discarding those with a sequential pair; two single gaps either reduce
to that by sliding, or have an acyclic complex of all systems, from which the separating ones are
discarded; further gaps are added one at a time.

## Main definitions

* `ArcModel.InSeq`, `ArcModel.noSeqSystems`: sequential pairs and systems without them.
* `ArcModel.IsSlide`, `ArcModel.PairsAcyclicOrSlide`: the geometric input for two single gaps.
-/

namespace StableMappingClass.Connectivity

open Finset
open scoped Classical

universe u

/-- The connectivity bound `⌊(g - 3) / 2⌋`. -/
def bound (g : ℕ) : ℤ :=
  ((g : ℤ) - 3) / 2

namespace ArcModel

open ArcData

variable (M : ArcModel.{u})

/-- One of the two loops lies entirely before the other. -/
def InSeq (v w : M.Arc) : Prop :=
  ∃ d e, M.arc d = v ∧ M.arc e = w ∧ d < M.rev d ∧ e < M.rev e ∧ (M.rev e < d ∨ M.rev d < e)

/-- Nonseparating systems of loops at the gap `c` with no sequential pair. -/
def noSeqSystems (ρ : Finset M.Arc) (c : M.Gap) : Set (Finset M.Arc) :=
  {τ | τ ∈ M.nonseparatingSystems ρ {c} {c} ∧ ∀ v ∈ τ, ∀ w ∈ τ, ¬M.InSeq v w}

/-- The arcs of `τ` in a sequential pair of `τ`. -/
noncomputable def seqPart (τ : Finset M.Arc) : Finset M.Arc :=
  τ.filter (fun v => ∃ w ∈ τ, M.InSeq v w)

/-- Sliding the end at `c₁` to `c₀` identifies the nonseparating systems of arcs from `c₀` to
`c₁` with the systems of loops at `c₀` with no sequential pair. -/
structure IsSlide (ρ : Finset M.Arc) (c₀ c₁ : M.Gap) (φ : M.Arc → M.Arc) : Prop where
  /-- Different arcs slide to different loops. -/
  injOn : Set.InjOn φ {v | {v} ∈ M.nonseparatingSystems ρ {c₀} {c₁}}
  /-- Systems correspond. -/
  mem_iff : ∀ τ : Finset M.Arc, (∀ v ∈ τ, {v} ∈ M.nonseparatingSystems ρ {c₀} {c₁}) →
    (τ ∈ M.nonseparatingSystems ρ {c₀} {c₁} ↔ τ.image φ ∈ M.noSeqSystems ρ c₀)
  /-- Every loop is slid from an arc. -/
  exists_eq : ∀ w, {w} ∈ M.noSeqSystems ρ c₀ →
    ∃ v, {v} ∈ M.nonseparatingSystems ρ {c₀} {c₁} ∧ φ v = w

/-- The input for two different gaps of one region: they admit a slide, in one of the two
directions, or the complex of all systems between them is acyclic. -/
def PairsAcyclicOrSlide : Prop :=
  ∀ ρ, M.IsSystem ρ → ∀ c₀ c₁, M.IsGap ρ c₀ → M.IsGap ρ c₁ → c₀ ≠ c₁ →
    M.region ρ c₀ = M.region ρ c₁ → 1 ≤ M.genus ρ (M.region ρ c₀) →
      (∀ n, AcyclicUpTo (M.allSystems ρ {c₀} {c₁}) n) ∨ (∃ φ, M.IsSlide ρ c₀ c₁ φ) ∨
        ∃ φ, M.IsSlide ρ c₁ c₀ φ

variable {M} {ρ σ τ : Finset M.Arc} {c : M.Gap} {v w : M.Arc} {Δ₀ Δ₁ : Finset M.Gap}
  {R : M.Region}

/-- Being sequential is symmetric. -/
theorem InSeq.symm (h : M.InSeq v w) : M.InSeq w v := by
  obtain ⟨d, e, hd, he, h₁, h₂, h⟩ := h
  exact ⟨e, d, he, hd, h₂, h₁, h.symm⟩

/-- No loop is sequential with itself. -/
theorem InSeq.ne (h : M.InSeq v w) : v ≠ w := by
  rintro rfl
  obtain ⟨d, e, rfl, he, h₁, h₂, h⟩ := h
  rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
  · exact h.elim (fun h => lt_asymm h₁ h) fun h => lt_asymm h₁ h
  · rw [M.rev_rev] at h₂
    exact lt_asymm h₁ h₂

/-- Every arc has a lower end. -/
theorem exists_lt_rev (v : M.Arc) : ∃ d, M.arc d = v ∧ d < M.rev d := by
  obtain ⟨d, rfl⟩ := M.arc_surjective v
  rcases lt_or_gt_of_ne (M.rev_ne d) with h | h
  · exact ⟨M.rev d, M.arc_rev d, by rwa [M.rev_rev]⟩
  · exact ⟨d, rfl, h⟩

/-- The sequential part of the sequential part is itself. -/
theorem seqPart_seqPart : M.seqPart (M.seqPart τ) = M.seqPart τ := by
  refine filter_eq_self.2 fun v hv => ?_
  obtain ⟨hv, w, hw, h⟩ := mem_filter.1 hv
  exact ⟨w, mem_filter.2 ⟨hw, v, hv, h.symm⟩, h⟩

/-- The sequential part grows with the system. -/
theorem seqPart_mono (h : σ ⊆ τ) : M.seqPart σ ⊆ M.seqPart τ := fun v hv => by
  obtain ⟨hv, w, hw, hvw⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨h hv, w, h hw, hvw⟩

/-- A loop at a gap has both ends there. -/
theorem gapOf_eq_of_joins {d : M.Dart} (h : M.Joins ρ {c} {c} (M.arc d)) :
    M.gapOf ρ d = c ∧ M.gapOf ρ (M.rev d) = c := by
  obtain ⟨e, he, h₀, h₁⟩ := h
  rw [mem_singleton] at h₀ h₁
  rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
  · exact ⟨h₀, h₁⟩
  · rw [M.rev_rev] at h₁
    exact ⟨h₁, h₀⟩

/-- Loops with no sequential pair, one step: the bound follows from that for bipartite complexes
of larger systems. -/
theorem acyclic_noSeqSystems_step (hloop : M.LoopsAcyclic AcyclicUpTo) (hρ : M.IsSystem ρ)
    (hc : M.IsGap ρ c)
    (hih : ∀ ρ', M.IsSystem ρ' → ρ ⊂ ρ' → ∀ R' Δ₀ Δ₁, M.IsInRegion ρ' R' Δ₀ →
      M.IsInRegion ρ' R' Δ₁ → Δ₀.Nonempty → Δ₁.Nonempty → Disjoint Δ₀ Δ₁ →
      AcyclicUpTo (M.nonseparatingSystems ρ' Δ₀ Δ₁) (bound (M.genus ρ' R'))) :
    AcyclicUpTo (M.noSeqSystems ρ c) (bound (M.genus ρ (M.region ρ c))) := by
  have hN := isComplex_nonseparatingSystems (Δ₀ := {c}) (Δ₁ := {c}) hρ
  have heq : M.noSeqSystems ρ c =
      {τ | τ ∈ M.nonseparatingSystems ρ {c} {c} ∧ M.seqPart τ = ∅} := by
    ext τ
    simp [noSeqSystems, seqPart, filter_eq_empty_iff]
  rcases Nat.eq_zero_or_pos (M.genus ρ (M.region ρ c)) with h0 | hpos
  · refine acyclicityTools.vac (M.noSeqSystems ρ c)
      ⟨⟨hN.empty_mem, by simp⟩, fun σ hσ τ h => ?_⟩ ?_
    · exact ⟨hN.down_closed σ hσ.1 τ h, fun v hv w hw => hσ.2 v (h hv) w (h hw)⟩
    · simp [bound, h0]
  have hcin : M.IsInRegion ρ (M.region ρ c) {c} := ⟨by simpa using hc, by simp⟩
  rw [heq]
  refine acyclicityTools.bad _ _ _ hN (fun τ _ => filter_subset _ _) (fun τ _ => seqPart_seqPart)
    (fun τ _ τ' h => seqPart_mono h) ?_ fun σ hσ hne hbad => ?_
  · refine acyclicityTools.mono _ ?_ (acyclic_nonseparatingSystems acyclicityTools hloop hρ hcin
      (singleton_nonempty c))
    simp only [bound]
    omega
  set ρ' := ρ ∪ σ with hρ'
  have hs : M.IsSystem ρ' := hσ.1.2.1
  have hsub : ρ ⊆ ρ' := subset_union_left
  have hnot : ∀ {d}, M.arc d ∈ σ → M.arc d ∉ ρ := fun hd => disjoint_left.1 hσ.1.1 hd
  have hends : ∀ {d}, M.arc d ∈ σ → M.gapOf ρ d = c ∧ M.gapOf ρ (M.rev d) = c :=
    fun hd => gapOf_eq_of_joins (hσ.1.2.2 _ hd)
  have horig : ∀ {d}, M.gapOf ρ d = c → M.origin d = c.1 := fun h => by rw [← h]; rfl
  -- a sequential pair of `σ`
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨w₀, hw₀, hseq⟩ : ∃ w ∈ σ, M.InSeq v₀ w := by
    rw [← hbad] at hv₀
    exact (mem_filter.1 hv₀).2
  have hcard : 2 ≤ σ.card := Finset.one_lt_card.2 ⟨v₀, hv₀, w₀, hw₀, hseq.ne⟩
  set lows := (M.darts σ).filter (fun d => d < M.rev d) with hlows
  set highs := (M.darts σ).filter (fun d => M.rev d < d) with hhighs
  have hmemlow : ∀ {d}, d ∈ lows ↔ M.arc d ∈ σ ∧ d < M.rev d := by simp [lows, mem_darts]
  have hmemhigh : ∀ {d}, d ∈ highs ↔ M.arc d ∈ σ ∧ M.rev d < d := by simp [highs, mem_darts]
  have hhighne : highs.Nonempty := by
    obtain ⟨d, hd, hlt⟩ := exists_lt_rev v₀
    exact ⟨M.rev d, hmemhigh.2 ⟨by rwa [M.arc_rev, hd], by rwa [M.rev_rev]⟩⟩
  have hlowne : lows.Nonempty := by
    obtain ⟨d, hd, hlt⟩ := exists_lt_rev v₀
    exact ⟨d, hmemlow.2 ⟨by rwa [hd], hlt⟩⟩
  set m := highs.min' hhighne with hm
  set n := lows.max' hlowne with hn
  have hmσ : M.arc m ∈ σ := (hmemhigh.1 (min'_mem _ _)).1
  have hnσ : M.arc n ∈ σ := (hmemlow.1 (max'_mem _ _)).1
  have hmn : m < n := by
    obtain ⟨d, e, hd, he, h₁, h₂, h⟩ := hseq
    have hdσ : M.arc d ∈ σ := hd ▸ hv₀
    have heσ : M.arc e ∈ σ := he ▸ hw₀
    have k₁ : ∀ {f}, M.arc f ∈ σ → f < M.rev f → m ≤ M.rev f ∧ f ≤ n := fun hf hlt =>
      ⟨min'_le _ _ (hmemhigh.2 ⟨by rwa [M.arc_rev], by rwa [M.rev_rev]⟩),
        le_max' _ _ (hmemlow.2 ⟨hf, hlt⟩)⟩
    rcases h with h | h
    · exact ((k₁ heσ h₂).1.trans_lt h).trans_le (k₁ hdσ h₁).2
    · exact ((k₁ hdσ h₁).1.trans_lt h).trans_le (k₁ heσ h₂).2
  set D₀ := (M.liftGaps ρ ρ' {c}).filter (fun G => m ∉ G.2) with hD₀
  set D₁ := (M.liftGaps ρ ρ' {c}).filter (fun G => n ∈ G.2) with hD₁
  -- which loops may be added
  have hjoins : ∀ v, v ∉ σ →
      (M.Joins ρ' D₀ D₁ v ↔ M.Joins ρ {c} {c} v ∧ ∀ w ∈ σ, ¬M.InSeq v w) := by
    intro v hv
    constructor
    · rintro ⟨e, rfl, he₀, he₁⟩
      simp only [D₀, D₁, mem_filter, mem_liftGaps, mem_singleton, proj_gapOf hsub] at he₀ he₁
      obtain ⟨⟨-, hge⟩, hme⟩ := he₀
      obtain ⟨⟨-, hgr⟩, hne'⟩ := he₁
      refine ⟨⟨e, rfl, by simp [hge], by simp [hgr]⟩, fun w hw => ?_⟩
      have hem : e < m := by
        simp only [gapOf, mem_filter, not_and, not_lt] at hme
        refine lt_of_le_of_ne (hme (mem_ends.2 ⟨mem_union_right _ hmσ, ?_⟩)) fun he => ?_
        · rw [horig hge, horig (hends hmσ).1]
        · exact hv (he ▸ hmσ)
      have hnr : n < M.rev e := (mem_filter.1 hne').2
      have helt : e < M.rev e := hem.trans (hmn.trans hnr)
      rintro ⟨d, f, hd, hf, h₁, h₂, h⟩
      obtain rfl : d = e := by
        rcases M.eq_or_eq_rev e d hd.symm with rfl | rfl
        · rfl
        · rw [M.rev_rev] at h₁
          exact absurd h₁ (lt_asymm helt)
      have hfσ : M.arc f ∈ σ := hf ▸ hw
      rcases h with h | h
      · exact lt_asymm h (hem.trans_le (min'_le _ _
          (hmemhigh.2 ⟨by rwa [M.arc_rev], by rwa [M.rev_rev]⟩)))
      · exact lt_asymm h ((le_max' _ _ (hmemlow.2 ⟨hfσ, h₂⟩)).trans_lt hnr)
    · rintro ⟨hj, hno⟩
      obtain ⟨e, rfl, hlt⟩ := exists_lt_rev v
      obtain ⟨hge, hgr⟩ := gapOf_eq_of_joins hj
      refine ⟨e, rfl, ?_, ?_⟩
      · simp only [D₀, mem_filter, mem_liftGaps, mem_singleton, proj_gapOf hsub]
        refine ⟨⟨isGap_gapOf _ _, hge⟩, fun hmem => ?_⟩
        have hme : m < e := (mem_filter.1 hmem).2
        have hmhigh := hmemhigh.1 (highs.min'_mem hhighne)
        exact hno (M.arc m) hmσ ⟨e, M.rev m, rfl, M.arc_rev m, hlt,
          by rw [M.rev_rev]; exact hmhigh.2, Or.inl (by rwa [M.rev_rev])⟩
      · simp only [D₁, mem_filter, mem_liftGaps, mem_singleton, proj_gapOf hsub]
        refine ⟨⟨isGap_gapOf _ _, hgr⟩, ?_⟩
        simp only [gapOf, mem_filter]
        refine ⟨mem_ends.2 ⟨mem_union_right _ hnσ, by rw [horig hgr, horig (hends hnσ).1]⟩, ?_⟩
        have hnlow := hmemlow.1 (lows.max'_mem hlowne)
        by_contra hle
        have hne' : M.rev e ≠ n := fun h => hv (by rwa [← M.arc_rev e, h])
        exact hno (M.arc n) hnσ ⟨e, n, rfl, rfl, hlt, hnlow.2,
          Or.inr (lt_of_le_of_ne (not_lt.1 hle) hne')⟩
  -- the link
  have hlink : {τ | Disjoint τ σ ∧ τ ∪ σ ∈ M.nonseparatingSystems ρ {c} {c} ∧
      M.seqPart (τ ∪ σ) = σ} = M.nonseparatingSystems ρ' D₀ D₁ := by
    ext τ
    simp only [Set.mem_ofPred_eq, nonseparatingSystems, allSystems, ρ', disjoint_union_left,
      disjoint_union_right]
    have hperm : ρ ∪ σ ∪ τ = ρ ∪ (τ ∪ σ) := by rw [union_assoc, union_comm σ]
    rw [hperm]
    have h₂ : ρ ∪ σ ⊆ ρ ∪ (τ ∪ σ) := union_subset_union_right subset_union_right
    constructor
    · rintro ⟨hd, ⟨⟨⟨hd', -⟩, hs', hj⟩, hst⟩, he⟩
      refine ⟨⟨⟨hd', hd⟩, hs', fun v hv => ?_⟩, hst.right hs' subset_union_left h₂⟩
      refine (hjoins v (disjoint_left.1 hd hv)).2 ⟨hj v (mem_union_left _ hv), fun w hw h => ?_⟩
      exact disjoint_left.1 hd hv
        (he ▸ mem_filter.2 ⟨mem_union_left _ hv, w, mem_union_right _ hw, h⟩)
    · rintro ⟨⟨⟨hd', hd⟩, hs', hj⟩, hst⟩
      have hj' := fun v hv => (hjoins v (disjoint_left.1 hd hv)).1 (hj v hv)
      refine ⟨hd, ⟨⟨⟨hd', hσ.1.1⟩, hs',
        fun v hv => (mem_union.1 hv).elim (fun h => (hj' v h).1) (hσ.1.2.2 v)⟩,
        hσ.2.trans hst subset_union_left h₂⟩, Subset.antisymm (fun v hv => ?_) ?_⟩
      · obtain ⟨hv, w, hw, hvw⟩ := mem_filter.1 hv
        refine (mem_union.1 hv).resolve_left fun hvτ => ?_
        rcases mem_union.1 hw with hwτ | hwσ
        · -- two new loops both pass over the middle
          obtain ⟨e, rfl, e₀, e₁⟩ := hj v hvτ
          obtain ⟨f, rfl, f₀, f₁⟩ := hj w hwτ
          simp only [D₀, D₁, mem_filter, mem_liftGaps, mem_singleton, ρ',
            proj_gapOf (subset_union_left : ρ ⊆ ρ ∪ σ)] at e₀ e₁ f₀ f₁
          have low : ∀ {x}, M.gapOf ρ x = c → M.arc x ∉ σ → m ∉ (M.gapOf ρ' x).2 → x < m := by
            intro x hx hxσ hmx
            simp only [gapOf, mem_filter, not_and, not_lt] at hmx
            refine lt_of_le_of_ne (hmx (mem_ends.2 ⟨mem_union_right _ hmσ, ?_⟩))
              fun he => hxσ (he ▸ hmσ)
            rw [horig hx, horig (hends hmσ).1]
          have he' : e < m := low e₀.1.2 (disjoint_left.1 hd hvτ) e₀.2
          have hf' : f < m := low f₀.1.2 (disjoint_left.1 hd hwτ) f₀.2
          have her : n < M.rev e := (mem_filter.1 e₁.2).2
          have hfr : n < M.rev f := (mem_filter.1 f₁.2).2
          obtain ⟨x, y, hx, hy, hx', hy', h⟩ := hvw
          obtain rfl : x = e := by
            rcases M.eq_or_eq_rev e x hx.symm with rfl | rfl
            · rfl
            · rw [M.rev_rev] at hx'
              exact absurd hx' (lt_asymm (he'.trans (hmn.trans her)))
          obtain rfl : y = f := by
            rcases M.eq_or_eq_rev f y hy.symm with rfl | rfl
            · rfl
            · rw [M.rev_rev] at hy'
              exact absurd hy' (lt_asymm (hf'.trans (hmn.trans hfr)))
          rcases h with h | h
          · exact lt_asymm h (he'.trans (hmn.trans hfr))
          · exact lt_asymm h (hf'.trans (hmn.trans her))
        · exact (hj' v hvτ).2 w hwσ hvw
      · conv_lhs => rw [← hbad]
        exact seqPart_mono subset_union_right
  rw [hlink]
  obtain ⟨R', hR', hgen⟩ := exists_region_of_stays hs hsub hσ.2 hc
  have hlift := hR' _ hcin
  have hin : ∀ {D}, D ⊆ M.liftGaps ρ ρ' {c} → M.IsInRegion ρ' R' D := fun h =>
    ⟨fun G hG => hlift.isGap G (h hG), fun G hG => hlift.region_eq G (h hG)⟩
  have hss : ρ ⊂ ρ' := hsub.ssubset_of_ne fun he => hnot hmσ (he ▸ mem_union_right _ hmσ)
  refine acyclicityTools.mono _ ?_ (hih ρ' hs hss R' D₀ D₁ (hin (filter_subset _ _))
    (hin (filter_subset _ _)) ⟨M.gapOf ρ' m, ?_⟩ ⟨M.gapAbove ρ' n, ?_⟩ ?_)
  · rw [show ρ' \ ρ = σ from union_sdiff_cancel_left hσ.1.1.symm] at hgen
    simp only [bound]
    omega
  · simp only [D₀, mem_filter, mem_liftGaps, mem_singleton, proj_gapOf hsub]
    exact ⟨⟨isGap_gapOf _ _, (hends hmσ).1⟩, fun h => lt_irrefl m (mem_filter.1 h).2⟩
  · simp only [D₁, mem_filter, mem_liftGaps, mem_singleton,
      proj_gapAbove_of_notMem hsub (hnot hnσ)]
    refine ⟨⟨isGap_gapAbove (mem_union_right _ hnσ), (hends hnσ).1⟩, ?_⟩
    simp [gapAbove]
  · refine disjoint_left.2 fun G hG₀ hG₁ => ?_
    obtain ⟨hG, hmG⟩ := mem_filter.1 hG₀
    obtain ⟨-, hnG⟩ := mem_filter.1 hG₁
    obtain ⟨hgap, hproj⟩ := mem_liftGaps.1 hG
    rw [mem_singleton] at hproj
    refine hmG (hgap.2 n hnG m (mem_ends.2 ⟨mem_union_right _ hmσ, ?_⟩) hmn.le)
    rw [horig (hends hmσ).1, ← hproj]
    rfl

/-- A slide carries acyclicity of loop systems to arcs between two gaps. -/
theorem IsSlide.acyclicUpTo {c₀ c₁ : M.Gap} {φ : M.Arc → M.Arc} (h : M.IsSlide ρ c₀ c₁ φ)
    (hρ : M.IsSystem ρ) {n : ℤ} (hX : AcyclicUpTo (M.noSeqSystems ρ c₀) n) :
    AcyclicUpTo (M.nonseparatingSystems ρ {c₀} {c₁}) n := by
  rcases isEmpty_or_nonempty M.Arc with hA | hA
  · convert hX using 2
    ext τ
    rw [Subsingleton.elim τ ∅]
    simp [(isComplex_nonseparatingSystems hρ).empty_mem, noSeqSystems]
  set S : Set M.Arc := {v | {v} ∈ M.nonseparatingSystems ρ {c₀} {c₁}}
  set ψ := Function.invFunOn φ S
  have hvert : ∀ {τ}, τ ∈ M.noSeqSystems ρ c₀ → ∀ w ∈ τ, {w} ∈ M.noSeqSystems ρ c₀ := by
    intro τ hτ w hw
    exact ⟨(isComplex_nonseparatingSystems hρ).down_closed τ hτ.1 _ (singleton_subset_iff.2 hw),
      by simpa using hτ.2 w hw w hw⟩
  have hψ : ∀ {τ}, τ ∈ M.noSeqSystems ρ c₀ → ∀ w ∈ τ, ψ w ∈ S ∧ φ (ψ w) = w := by
    intro τ hτ w hw
    obtain ⟨v, hv, hvw⟩ := h.exists_eq w (hvert hτ w hw)
    exact ⟨Function.invFunOn_mem ⟨v, hv, hvw⟩, Function.invFunOn_eq ⟨v, hv, hvw⟩⟩
  have himg : M.nonseparatingSystems ρ {c₀} {c₁} =
      Finset.image ψ '' M.noSeqSystems ρ c₀ := by
    ext τ
    constructor
    · intro hτ
      have hv : ∀ v ∈ τ, v ∈ S := fun v hv =>
        (isComplex_nonseparatingSystems hρ).down_closed τ hτ _ (singleton_subset_iff.2 hv)
      refine ⟨τ.image φ, (h.mem_iff τ hv).1 hτ, ?_⟩
      rw [image_image]
      conv_rhs => rw [← image_id (s := τ)]
      exact image_congr fun v hv' => h.injOn (Function.invFunOn_mem ⟨v, hv v hv', rfl⟩)
        (hv v hv') (Function.invFunOn_eq ⟨v, hv v hv', rfl⟩)
    · rintro ⟨τ', hτ', rfl⟩
      refine (h.mem_iff _ fun v hv => ?_).2 ?_
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        exact (hψ hτ' w hw).1
      · convert hτ'
        rw [image_image]
        conv_rhs => rw [← image_id (s := τ')]
        exact image_congr fun w hw => (hψ hτ' w hw).2
  rw [himg]
  refine Acyclic.image hX fun a ⟨τ, hτ, ha⟩ b ⟨τ', hτ', hb⟩ hab => ?_
  rw [← (hψ hτ a ha).2, ← (hψ hτ' b hb).2, hab]

/-- Bipartite complexes of nonseparating systems are acyclic up to `⌊(g - 3) / 2⌋`. -/
theorem acyclic_bipartite (hloop : M.LoopsAcyclic AcyclicUpTo) (hpairs : M.PairsAcyclicOrSlide)
    (hρ : M.IsSystem ρ) (h₀ : M.IsInRegion ρ R Δ₀) (h₁ : M.IsInRegion ρ R Δ₁)
    (hne₀ : Δ₀.Nonempty) (hne₁ : Δ₁.Nonempty) (hdisj : Disjoint Δ₀ Δ₁) :
    AcyclicUpTo (M.nonseparatingSystems ρ Δ₀ Δ₁) (bound (M.genus ρ R)) := by
  obtain ⟨B, hB⟩ := M.exists_bound
  induction hm : B - ρ.card using Nat.strong_induction_on generalizing ρ R Δ₀ Δ₁ with
  | _ m ih =>
    subst hm
    have hlt : ∀ ρ', M.IsSystem ρ' → ρ ⊂ ρ' → B - ρ'.card < B - ρ.card := fun ρ' hs h => by
      have := card_lt_card h
      have := hB ρ' hs
      omega
    have hih : ∀ ρ', M.IsSystem ρ' → ρ ⊂ ρ' → ∀ R' D₀ D₁, M.IsInRegion ρ' R' D₀ →
        M.IsInRegion ρ' R' D₁ → D₀.Nonempty → D₁.Nonempty → Disjoint D₀ D₁ →
        AcyclicUpTo (M.nonseparatingSystems ρ' D₀ D₁) (bound (M.genus ρ' R')) :=
      fun ρ' hs hss R' D₀ D₁ a b c d e => ih _ (hlt ρ' hs hss) hs a b c d e rfl
    have hlift_disj : ∀ {A B : Finset M.Gap} (ρ' : Finset M.Arc), Disjoint A B →
        Disjoint (M.liftGaps ρ ρ' A) (M.liftGaps ρ ρ' B) := fun ρ' h =>
      disjoint_left.2 fun G hA hB => disjoint_left.1 h (mem_liftGaps.1 hA).2 (mem_liftGaps.1 hB).2
    -- two single gaps
    have single : ∀ c₀ c₁, M.IsInRegion ρ R {c₀} → M.IsInRegion ρ R {c₁} → c₀ ≠ c₁ →
        AcyclicUpTo (M.nonseparatingSystems ρ {c₀} {c₁}) (bound (M.genus ρ R)) := by
      intro c₀ c₁ k₀ k₁ hne
      have g₀ := k₀.isGap c₀ (mem_singleton_self _)
      have g₁ := k₁.isGap c₁ (mem_singleton_self _)
      have r₀ := k₀.region_eq c₀ (mem_singleton_self _)
      have r₁ := k₁.region_eq c₁ (mem_singleton_self _)
      subst r₀
      rcases Nat.eq_zero_or_pos (M.genus ρ (M.region ρ c₀)) with h0 | hpos
      · exact acyclicityTools.vac _ (isComplex_nonseparatingSystems hρ) (by simp [bound, h0])
      rcases hpairs ρ hρ c₀ c₁ g₀ g₁ hne r₁.symm hpos with hall | ⟨φ, hφ⟩ | ⟨φ, hφ⟩
      · refine acyclic_nonseparating_of_all acyclicityTools hρ g₀ k₀ k₁ bound (hall _) ?_ ?_
        · intro ρ' hs hss R' _ hn₀ hn₁
          refine hih ρ' hs hss R' _ _ ?_ ?_ hn₀ hn₁ ?_
          · exact ⟨fun G hG => (mem_liftGaps.1 (mem_filter.1 hG).1).1,
              fun G hG => mem_singleton.1 (mem_filter.1 hG).2⟩
          · exact ⟨fun G hG => (mem_liftGaps.1 (mem_filter.1 hG).1).1,
              fun G hG => mem_singleton.1 (mem_filter.1 hG).2⟩
          · exact (hlift_disj ρ' (disjoint_singleton.2 hne)).mono (filter_subset _ _)
              (filter_subset _ _)
        · intro F γ g p hF hsum
          have hle : (∑ R ∈ F, ((γ R : ℤ))) ≤ 2 * ∑ R ∈ F, (bound (γ R) + 2) := by
            rw [mul_sum]
            exact sum_le_sum fun i _ => by simp only [bound]; omega
          have h2 : ∑ R ∈ F, ((γ R : ℤ) - 1) = (∑ R ∈ F, (γ R : ℤ)) - F.card := by
            rw [card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
            simp
          rw [h2] at hsum
          generalize (∑ R ∈ F, (bound (γ R) + 2)) = X at hle ⊢
          generalize (∑ R ∈ F, (γ R : ℤ)) = Y at hle hsum
          simp only [bound]
          omega
      · exact hφ.acyclicUpTo hρ (acyclic_noSeqSystems_step hloop hρ g₀ hih)
      · rw [nonseparatingSystems_comm, ← r₁]
        exact hφ.acyclicUpTo hρ (acyclic_noSeqSystems_step hloop hρ g₁ hih)
    -- adding gaps
    induction hk : Δ₀.card + Δ₁.card using Nat.strong_induction_on generalizing Δ₀ Δ₁ with
    | _ k ihk =>
      subst hk
      have addGap : ∀ A D x, D.Nonempty → A.Nonempty → x ∉ D → x ∉ A →
          M.IsInRegion ρ R A → M.IsInRegion ρ R (insert x D) → Disjoint A D →
          AcyclicUpTo (M.nonseparatingSystems ρ A D) (bound (M.genus ρ R)) →
          AcyclicUpTo (M.nonseparatingSystems ρ A (insert x D)) (bound (M.genus ρ R)) := by
        intro A D x hD hA hxD hxA kA kD hAD hbase
        obtain ⟨G, hGD⟩ := hD
        have hGR := kD.region_eq G (mem_insert_of_mem hGD)
        have hG := kD.isGap G (mem_insert_of_mem hGD)
        subst hGR
        refine acyclic_insert_gap acyclicityTools hρ hG kA kD (x := x) bound (Δ₀' := A)
          (Δ₁' := D) ?_ Subset.rfl (subset_insert _ _) hbase ?_ ?_
        · intro v
          constructor
          · rintro ⟨d, rfl, a, b⟩
            refine ⟨⟨d, rfl, a, mem_insert_of_mem b⟩, ?_⟩
            rintro ⟨e, he, hex⟩
            rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
            exacts [hxA (hex ▸ a), hxD (hex ▸ b)]
          · rintro ⟨⟨d, rfl, a, b⟩, hno⟩
            exact ⟨d, rfl, a,
              (mem_insert.1 b).resolve_left fun h => hno ⟨M.rev d, M.arc_rev d, h⟩⟩
        · intro ρ' hs hss R' _ e₀ e₁
          exact hih ρ' hs hss R' _ _ e₀ e₁ (liftGaps_nonempty kA hss.subset hA)
            (liftGaps_nonempty ⟨fun K hK => kD.isGap K (mem_insert_of_mem hK),
              fun K hK => kD.region_eq K (mem_insert_of_mem hK)⟩ hss.subset ⟨G, hGD⟩)
            (hlift_disj ρ' hAD)
        · intro g g' p h
          simp only [bound]
          omega
      by_cases h2 : 2 ≤ Δ₁.card
      · obtain ⟨x, hx⟩ := hne₁
        have hne' : (Δ₁.erase x).Nonempty := by
          rw [← card_pos, card_erase_of_mem hx]
          omega
        have := addGap Δ₀ (Δ₁.erase x) x hne' hne₀ (notMem_erase _ _) (disjoint_right.1 hdisj hx)
          h₀ (by rwa [insert_erase hx]) (hdisj.mono_right (erase_subset _ _))
          (ihk _ (by rw [card_erase_of_mem hx]; omega) h₀
            ⟨fun K hK => h₁.isGap K (mem_of_mem_erase hK),
              fun K hK => h₁.region_eq K (mem_of_mem_erase hK)⟩ hne₀ hne'
            (hdisj.mono_right (erase_subset _ _)) rfl)
        rwa [insert_erase hx] at this
      by_cases h3 : 2 ≤ Δ₀.card
      · obtain ⟨x, hx⟩ := hne₀
        have hne' : (Δ₀.erase x).Nonempty := by
          rw [← card_pos, card_erase_of_mem hx]
          omega
        have hbase := ihk _ (by rw [card_erase_of_mem hx]; omega)
          (Δ₀ := Δ₀.erase x) ⟨fun K hK => h₀.isGap K (mem_of_mem_erase hK),
            fun K hK => h₀.region_eq K (mem_of_mem_erase hK)⟩ h₁ hne' hne₁
          (hdisj.mono_left (erase_subset _ _)) rfl
        rw [nonseparatingSystems_comm] at hbase ⊢
        have := addGap Δ₁ (Δ₀.erase x) x hne' hne₁ (notMem_erase _ _) (disjoint_left.1 hdisj hx)
          h₁ (by rwa [insert_erase hx]) (hdisj.symm.mono_right (erase_subset _ _)) hbase
        rwa [insert_erase hx] at this
      have c₀ := hne₀.card_pos
      have c₁ := hne₁.card_pos
      obtain ⟨x₀, rfl⟩ := card_eq_one.1 (show Δ₀.card = 1 by omega)
      obtain ⟨x₁, rfl⟩ := card_eq_one.1 (show Δ₁.card = 1 by omega)
      exact single x₀ x₁ h₀ h₁ (disjoint_singleton.1 hdisj)

/-- Loops at one gap with no sequential pair are acyclic up to `⌊(g - 3) / 2⌋`. -/
theorem acyclic_noSeqSystems (hloop : M.LoopsAcyclic AcyclicUpTo) (hpairs : M.PairsAcyclicOrSlide)
    (hρ : M.IsSystem ρ) (hc : M.IsGap ρ c) :
    AcyclicUpTo (M.noSeqSystems ρ c) (bound (M.genus ρ (M.region ρ c))) :=
  acyclic_noSeqSystems_step hloop hρ hc fun _ hs _ _ _ _ a b c d e =>
    acyclic_bipartite hloop hpairs hs a b c d e

end ArcModel

end StableMappingClass.Connectivity
