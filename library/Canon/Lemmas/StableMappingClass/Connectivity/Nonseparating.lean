/-
Acyclicity of complexes of nonseparating arc systems.
-/
import Canon.Lemmas.StableMappingClass.Connectivity.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonseparating systems

Complexes of systems of arcs with ends in given sets of gaps, relative to a system of an arc
model.  The subcomplex of systems that cut no region is acyclic up to degree `g - 2` when all
gaps are allowed at both ends: it is obtained from the complex of all systems at one gap by
discarding separating systems, and further gaps are added one at a time.

## Main definitions

* `AcyclicityTools`: what is used of an acyclicity predicate on simplicial complexes.
* `ArcModel.allSystems`, `ArcModel.nonseparatingSystems`: the complexes.
-/

namespace StableMappingClass.Connectivity

open Finset
open scoped Classical

universe u

/-- A family of finite sets is a simplicial complex with the empty simplex. -/
structure IsComplex {V : Type u} (K : Set (Finset V)) : Prop where
  /-- The empty simplex is there. -/
  empty_mem : ∅ ∈ K
  /-- Faces of simplices are simplices. -/
  down_closed : ∀ σ ∈ K, ∀ τ, τ ⊆ σ → τ ∈ K

/-- What the connectivity arguments use of a predicate `Ac K n`, to be read as the vanishing of
the reduced homology of `K` in degrees up to `n`. -/
structure AcyclicityTools {V : Type u} (Ac : Set (Finset V) → ℤ → Prop) : Prop where
  /-- Less is weaker. -/
  mono : ∀ K {a b : ℤ}, a ≤ b → Ac K b → Ac K a
  /-- Up to degree `-2` there is nothing to check. -/
  vac : ∀ K, IsComplex K → ∀ {a : ℤ}, a ≤ -2 → Ac K a
  /-- Discarding the simplices with a nonempty bad part. -/
  bad : ∀ (K : Set (Finset V)) (badPart : Finset V → Finset V) (d : ℤ), IsComplex K →
    (∀ τ ∈ K, badPart τ ⊆ τ) → (∀ τ ∈ K, badPart (badPart τ) = badPart τ) →
    (∀ τ ∈ K, ∀ τ', τ' ⊆ τ → badPart τ' ⊆ badPart τ) → Ac K d →
    (∀ σ ∈ K, σ.Nonempty → badPart σ = σ →
      Ac {τ | Disjoint τ σ ∧ τ ∪ σ ∈ K ∧ badPart (τ ∪ σ) = σ} (d - ((σ.card : ℤ) - 1))) →
    Ac {τ | τ ∈ K ∧ badPart τ = ∅} d
  /-- Adding the vertices in `U`. -/
  add : ∀ (K : Set (Finset V)) (U : V → Prop) (d : ℤ), IsComplex K →
    Ac {τ | τ ∈ K ∧ ∀ v ∈ τ, ¬U v} d →
    (∀ σ ∈ K, σ.Nonempty → (∀ v ∈ σ, U v) →
      Ac {τ | (∀ v ∈ τ, ¬U v) ∧ τ ∪ σ ∈ K} (d - σ.card)) →
    Ac K d
  /-- The join of two complexes on disjoint sets of vertices. -/
  join : ∀ (K₁ K₂ : Set (Finset V)) (A : V → Prop) (a b : ℤ), IsComplex K₁ → IsComplex K₂ →
    (∀ τ ∈ K₁, ∀ v ∈ τ, A v) → (∀ τ ∈ K₂, ∀ v ∈ τ, ¬A v) → Ac K₁ a → Ac K₂ b →
    Ac {τ | τ.filter A ∈ K₁ ∧ τ.filter (fun v => ¬A v) ∈ K₂} (a + b + 2)

namespace ArcModel

open ArcData

variable (M : ArcModel.{u})

/-- The arc has an end in `Δ₀` and its other end in `Δ₁`. -/
def Joins (ρ : Finset M.Arc) (Δ₀ Δ₁ : Finset M.Gap) (v : M.Arc) : Prop :=
  ∃ d, M.arc d = v ∧ M.gapOf ρ d ∈ Δ₀ ∧ M.gapOf ρ (M.rev d) ∈ Δ₁

/-- The systems of arcs outside `ρ` that join `Δ₀` to `Δ₁`. -/
def allSystems (ρ : Finset M.Arc) (Δ₀ Δ₁ : Finset M.Gap) : Set (Finset M.Arc) :=
  {τ | Disjoint τ ρ ∧ M.IsSystem (ρ ∪ τ) ∧ ∀ v ∈ τ, M.Joins ρ Δ₀ Δ₁ v}

/-- Those systems that cut no region of `ρ`. -/
def nonseparatingSystems (ρ : Finset M.Arc) (Δ₀ Δ₁ : Finset M.Gap) : Set (Finset M.Arc) :=
  {τ | τ ∈ M.allSystems ρ Δ₀ Δ₁ ∧ M.Stays ρ (ρ ∪ τ)}

/-- A set of gaps inside one region of a system. -/
structure IsInRegion (ρ : Finset M.Arc) (R : M.Region) (Δ : Finset M.Gap) : Prop where
  /-- Its members are gaps. -/
  isGap : ∀ G ∈ Δ, M.IsGap ρ G
  /-- They lie in the region. -/
  region_eq : ∀ G ∈ Δ, M.region ρ G = R

/-- The gaps of a larger system over a set of gaps. -/
noncomputable def liftGaps (ρ ρ' : Finset M.Arc) (Δ : Finset M.Gap) : Finset M.Gap :=
  (M.gaps ρ').filter (fun G => M.proj ρ G ∈ Δ)

/-- The part of a set of gaps in some of the regions. -/
noncomputable def gapsIn (ρ : Finset M.Arc) (F : Finset M.Region) (Δ : Finset M.Gap) :
    Finset M.Gap :=
  Δ.filter (fun G => M.region ρ G ∈ F)

/-- The arcs of `τ` that separate in `ρ` with `τ`. -/
noncomputable def separatingPart (ρ τ : Finset M.Arc) : Finset M.Arc :=
  τ.filter (M.Separates (ρ ∪ τ))

variable {M} {ρ ρ' τ σ : Finset M.Arc} {Δ Δ₀ Δ₁ : Finset M.Gap} {R : M.Region} {v : M.Arc}
  {G : M.Gap}

/-- Membership in the lifted set of gaps. -/
theorem mem_liftGaps : G ∈ M.liftGaps ρ ρ' Δ ↔ M.IsGap ρ' G ∧ M.proj ρ G ∈ Δ := by
  simp [liftGaps, mem_gaps]

/-- An arc joins lifted sets exactly when it joins the sets. -/
theorem joins_liftGaps (h : ρ ⊆ ρ') :
    M.Joins ρ' (M.liftGaps ρ ρ' Δ₀) (M.liftGaps ρ ρ' Δ₁) v ↔ M.Joins ρ Δ₀ Δ₁ v := by
  simp only [Joins, mem_liftGaps, proj_gapOf h, isGap_gapOf, true_and]

/-- The systems form a complex. -/
theorem isComplex_allSystems (hρ : M.IsSystem ρ) : IsComplex (M.allSystems ρ Δ₀ Δ₁) := by
  exact ⟨⟨disjoint_empty_left _, by simpa using hρ, by simp⟩, fun σ hσ τ h =>
    ⟨hσ.1.mono_left h, hσ.2.1.mono (union_subset_union_right h), fun v hv => hσ.2.2 v (h hv)⟩⟩

/-- The nonseparating systems form a complex. -/
theorem isComplex_nonseparatingSystems (hρ : M.IsSystem ρ) :
    IsComplex (M.nonseparatingSystems ρ Δ₀ Δ₁) := by
  refine ⟨⟨(isComplex_allSystems hρ).empty_mem, by simpa using stays_refl ρ⟩, fun σ hσ τ h =>
    ⟨(isComplex_allSystems hρ).down_closed σ hσ.1 τ h, ?_⟩⟩
  exact hσ.2.left hσ.1.2.1 subset_union_left (union_subset_union_right h)

/-- The order of the two sets of gaps does not matter. -/
theorem joins_comm : M.Joins ρ Δ₀ Δ₁ v ↔ M.Joins ρ Δ₁ Δ₀ v :=
  ⟨fun ⟨d, h, h₀, h₁⟩ => ⟨M.rev d, by rw [M.arc_rev, h], h₁, by rwa [M.rev_rev]⟩,
    fun ⟨d, h, h₀, h₁⟩ => ⟨M.rev d, by rw [M.arc_rev, h], h₁, by rwa [M.rev_rev]⟩⟩

/-- The complexes are symmetric in the two sets of gaps. -/
theorem nonseparatingSystems_comm :
    M.nonseparatingSystems ρ Δ₀ Δ₁ = M.nonseparatingSystems ρ Δ₁ Δ₀ := by
  ext τ
  simp only [nonseparatingSystems, allSystems, Set.mem_ofPred_eq, joins_comm (Δ₀ := Δ₀)]

/-- The lift of a nonempty set of gaps is nonempty. -/
theorem liftGaps_nonempty (hΔ : M.IsInRegion ρ R Δ) (h : ρ ⊆ ρ') (hne : Δ.Nonempty) :
    (M.liftGaps ρ ρ' Δ).Nonempty := by
  obtain ⟨G, hG⟩ := hne
  obtain ⟨H, hH, hHG⟩ := exists_proj_eq (hΔ.isGap G hG) h
  exact ⟨H, mem_liftGaps.2 ⟨hH, by rwa [hHG]⟩⟩

/-- A system that cuts nothing has one region over each region, of genus at least the old one
less the number of arcs. -/
theorem exists_region_of_stays (hs : M.IsSystem ρ') (h : ρ ⊆ ρ') (hst : M.Stays ρ ρ')
    (hG : M.IsGap ρ G) :
    ∃ R', (∀ Δ, M.IsInRegion ρ (M.region ρ G) Δ → M.IsInRegion ρ' R' (M.liftGaps ρ ρ' Δ)) ∧
      M.genus ρ (M.region ρ G) ≤ M.genus ρ' R' + (ρ' \ ρ).card := by
  obtain ⟨H, hH, rfl⟩ := exists_proj_eq hG h
  refine ⟨M.region ρ' H, fun Δ hΔ => ⟨fun K hK => (mem_liftGaps.1 hK).1, fun K hK => ?_⟩,
    genus_le_add_of_stays hs h hst hH⟩
  rw [mem_liftGaps] at hK
  exact hst hK.1 hH (hΔ.region_eq _ hK.2)

/-- The separating part is separating by itself. -/
theorem stays_separatingPart (hs : M.IsSystem (ρ ∪ τ)) :
    M.Stays (ρ ∪ M.separatingPart ρ τ) (ρ ∪ τ) := by
  refine stays_of_not_separates hs (union_subset_union_right (filter_subset _ _)) fun w hw => ?_
  simp only [separatingPart, mem_sdiff, mem_union, mem_filter, not_or, not_and] at hw
  exact hw.2.2 (hw.1.resolve_left hw.2.1)

/-- An arc separating in the system separates already in the separating part. -/
theorem separatingPart_separatingPart (hs : M.IsSystem (ρ ∪ τ)) :
    M.separatingPart ρ (M.separatingPart ρ τ) = M.separatingPart ρ τ := by
  refine filter_eq_self.2 fun w hw => ?_
  obtain ⟨d, rfl, hne⟩ := (mem_filter.1 hw).2
  have hsub : ρ ∪ M.separatingPart ρ τ ⊆ ρ ∪ τ := union_subset_union_right (filter_subset _ _)
  have hmem : M.arc d ∈ ρ ∪ M.separatingPart ρ τ := mem_union_right _ hw
  refine ⟨d, rfl, fun he => hne (stays_separatingPart hs (isGap_gapOf _ _)
    (isGap_gapAbove (hsub hmem)) ?_)⟩
  rwa [proj_gapOf hsub, proj_gapAbove hsub hmem]

/-- The separating part grows with the system. -/
theorem separatingPart_mono (hs : M.IsSystem (ρ ∪ τ)) (h : σ ⊆ τ) :
    M.separatingPart ρ σ ⊆ M.separatingPart ρ τ := by
  intro w hw
  simp only [separatingPart, mem_filter] at hw ⊢
  exact ⟨h hw.1, hw.2.mono hs (union_subset_union_right h) (mem_union_right _ hw.1)⟩

/-- The nonseparating systems are those with empty separating part. -/
theorem nonseparatingSystems_eq :
    M.nonseparatingSystems ρ Δ₀ Δ₁ =
      {τ | τ ∈ M.allSystems ρ Δ₀ Δ₁ ∧ M.separatingPart ρ τ = ∅} := by
  ext τ
  refine and_congr_right fun hτ => ?_
  rw [stays_iff_not_separates hτ.2.1 subset_union_left, separatingPart,
    filter_eq_empty_iff, union_sdiff_cancel_left hτ.1.symm]

/-- The good link of a separating system is a complex of nonseparating systems. -/
theorem separatingLink_eq (hσ : σ ∈ M.allSystems ρ Δ₀ Δ₁)
    (hbad : M.separatingPart ρ σ = σ) :
    {τ | Disjoint τ σ ∧ τ ∪ σ ∈ M.allSystems ρ Δ₀ Δ₁ ∧ M.separatingPart ρ (τ ∪ σ) = σ} =
      M.nonseparatingSystems (ρ ∪ σ) (M.liftGaps ρ (ρ ∪ σ) Δ₀) (M.liftGaps ρ (ρ ∪ σ) Δ₁) := by
  ext τ
  simp only [Set.mem_ofPred_eq, nonseparatingSystems, allSystems,
    joins_liftGaps (subset_union_left : ρ ⊆ ρ ∪ σ), disjoint_union_left, disjoint_union_right]
  have hperm : ρ ∪ σ ∪ τ = ρ ∪ (τ ∪ σ) := by
    rw [union_assoc, union_comm σ]
  rw [hperm]
  constructor
  · rintro ⟨hd, ⟨⟨hd', -⟩, hs, hj⟩, he⟩
    refine ⟨⟨⟨hd', hd⟩, hs, fun v hv => hj v (mem_union_left _ hv)⟩, ?_⟩
    conv in ρ ∪ σ => rw [← he]
    exact stays_separatingPart hs
  · rintro ⟨⟨⟨hd', hd⟩, hs, hj⟩, hst⟩
    refine ⟨hd, ⟨⟨hd', hσ.1⟩, hs, fun v hv => (mem_union.1 hv).elim (hj v) (hσ.2.2 v)⟩,
      Subset.antisymm (fun w hw => ?_) ?_⟩
    · simp only [separatingPart, mem_filter, mem_union] at hw
      refine hw.1.resolve_left fun hτ => ?_
      refine (stays_iff_not_separates hs (union_subset_union_right subset_union_right)).1 hst w
        (mem_sdiff.2 ⟨mem_union_right _ (mem_union_left _ hτ), ?_⟩) hw.2
      rw [mem_union]
      exact fun h => h.elim (disjoint_left.1 hd' hτ) (disjoint_left.1 hd hτ)
    · conv_lhs => rw [← hbad]
      exact separatingPart_mono hs subset_union_right

/-- Arcs joining gaps of the part in some regions lie in those regions. -/
theorem region_mem_of_joins {F : Finset M.Region} {d : M.Dart} (hd : M.arc d ∉ ρ)
    (hs : M.IsSystem (insert (M.arc d) ρ))
    (h : M.Joins ρ (M.gapsIn ρ F Δ₀) (M.gapsIn ρ F Δ₁) (M.arc d)) :
    M.region ρ (M.gapOf ρ d) ∈ F := by
  obtain ⟨e, he, h₀, h₁⟩ := h
  simp only [gapsIn, mem_filter] at h₀ h₁
  rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
  · exact h₀.2
  · rw [M.rev_rev] at h₁
    exact h₁.2

/-- The nonseparating systems in several regions form the join of those in each. -/
theorem nonseparatingSystems_insert {R' : M.Region}
    {F : Finset M.Region} (hρ : M.IsSystem ρ) :
    M.nonseparatingSystems ρ (M.gapsIn ρ (insert R' F) Δ₀) (M.gapsIn ρ (insert R' F) Δ₁) =
      {τ | τ.filter (fun v => ∃ d, M.arc d = v ∧ M.region ρ (M.gapOf ρ d) = R') ∈
            M.nonseparatingSystems ρ (M.gapsIn ρ {R'} Δ₀) (M.gapsIn ρ {R'} Δ₁) ∧
          τ.filter (fun v => ¬∃ d, M.arc d = v ∧ M.region ρ (M.gapOf ρ d) = R') ∈
            M.nonseparatingSystems ρ (M.gapsIn ρ F Δ₀) (M.gapsIn ρ F Δ₁)} := by
  set A : M.Arc → Prop := fun v => ∃ d, M.arc d = v ∧ M.region ρ (M.gapOf ρ d) = R' with hA
  ext τ
  constructor
  · intro hτ
    have key : ∀ v ∈ τ, ∃ d, M.arc d = v ∧ M.gapOf ρ d ∈ Δ₀ ∧ M.gapOf ρ (M.rev d) ∈ Δ₁ ∧
        (M.region ρ (M.gapOf ρ d) = R' ∨ M.region ρ (M.gapOf ρ d) ∈ F) ∧
        M.region ρ (M.gapOf ρ (M.rev d)) = M.region ρ (M.gapOf ρ d) ∧
        (A v ↔ M.region ρ (M.gapOf ρ d) = R') := by
      intro v hv
      obtain ⟨d, rfl, h₀, h₁⟩ := hτ.1.2.2 v hv
      simp only [gapsIn, mem_filter, mem_insert] at h₀ h₁
      have hrev := M.region_rev (disjoint_left.1 hτ.1.1 hv)
        (hτ.1.2.1.mono (insert_subset (mem_union_right _ hv) subset_union_left))
      refine ⟨d, rfl, h₀.1, h₁.1, h₀.2, hrev, ?_, fun h => ⟨d, rfl, h⟩⟩
      rintro ⟨e, he, hre⟩
      rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
      · exact hre
      · rwa [← hrev]
    constructor
    · have h := (isComplex_nonseparatingSystems hρ).down_closed τ hτ _ (filter_subset A τ)
      refine ⟨⟨h.1.1, h.1.2.1, fun v hv => ?_⟩, h.2⟩
      rw [mem_filter] at hv
      obtain ⟨d, hd, h₀, h₁, -, hrev, hiff⟩ := key v hv.1
      refine ⟨d, hd, ?_, ?_⟩ <;> simp only [gapsIn, mem_filter, mem_singleton]
      exacts [⟨h₀, hiff.1 hv.2⟩, ⟨h₁, hrev.trans (hiff.1 hv.2)⟩]
    · have h := (isComplex_nonseparatingSystems hρ).down_closed τ hτ _
        (filter_subset (fun v => ¬A v) τ)
      refine ⟨⟨h.1.1, h.1.2.1, fun v hv => ?_⟩, h.2⟩
      rw [mem_filter] at hv
      obtain ⟨d, hd, h₀, h₁, hor, hrev, hiff⟩ := key v hv.1
      have hF := hor.resolve_left fun hc => hv.2 (hiff.2 hc)
      refine ⟨d, hd, ?_, ?_⟩ <;> simp only [gapsIn, mem_filter]
      exacts [⟨h₀, hF⟩, ⟨h₁, hrev ▸ hF⟩]
  · rintro ⟨h₁, h₂⟩
    have hmem₁ : ∀ {v}, v ∈ τ → A v → v ∈ τ.filter A := fun hv ha => mem_filter.2 ⟨hv, ha⟩
    have hmem₂ : ∀ {v}, v ∈ τ → ¬A v → v ∈ τ.filter (fun w => ¬A w) :=
      fun hv ha => mem_filter.2 ⟨hv, ha⟩
    have hins : ∀ {v}, v ∈ τ → v ∉ ρ ∧ M.IsSystem (insert v ρ) := by
      intro v hv
      by_cases ha : A v
      · exact ⟨disjoint_left.1 h₁.1.1 (hmem₁ hv ha),
          h₁.1.2.1.mono (insert_subset (mem_union_right _ (hmem₁ hv ha)) subset_union_left)⟩
      · exact ⟨disjoint_left.1 h₂.1.1 (hmem₂ hv ha),
          h₂.1.2.1.mono (insert_subset (mem_union_right _ (hmem₂ hv ha)) subset_union_left)⟩
    have hreg₁ : ∀ {d}, M.arc d ∈ τ.filter A → M.region ρ (M.gapOf ρ d) = R' := by
      intro d hd
      have h := hins (mem_filter.1 hd).1
      simpa using region_mem_of_joins h.1 h.2 (h₁.1.2.2 _ hd)
    have hreg₂ : ∀ {d}, M.arc d ∈ τ.filter (fun w => ¬A w) →
        M.region ρ (M.gapOf ρ d) ≠ R' := by
      intro d hd hc
      exact (mem_filter.1 hd).2 ⟨d, rfl, hc⟩
    refine ⟨⟨disjoint_left.2 fun v hv => (hins hv).1, ?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      rw [mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hρ a ha b hb hab
      · exact (hins hb).2 a (mem_insert_of_mem ha) b (mem_insert_self _ _) hab
      · exact (hins ha).2 a (mem_insert_self _ _) b (mem_insert_of_mem hb) hab
      · obtain ⟨d, rfl⟩ := M.arc_surjective a
        obtain ⟨e, rfl⟩ := M.arc_surjective b
        by_cases hA₁ : A (M.arc d) <;> by_cases hA₂ : A (M.arc e)
        · exact h₁.1.2.1 _ (mem_union_right _ (hmem₁ ha hA₁)) _
            (mem_union_right _ (hmem₁ hb hA₂)) hab
        · refine M.compat_of_region_ne (hins ha).1 (hins hb).1 (hins ha).2 (hins hb).2 ?_
          rw [hreg₁ (hmem₁ ha hA₁)]
          exact (hreg₂ (hmem₂ hb hA₂)).symm
        · refine M.compat_of_region_ne (hins ha).1 (hins hb).1 (hins ha).2 (hins hb).2 ?_
          rw [hreg₁ (hmem₁ hb hA₂)]
          exact hreg₂ (hmem₂ ha hA₁)
        · exact h₂.1.2.1 _ (mem_union_right _ (hmem₂ ha hA₁)) _
            (mem_union_right _ (hmem₂ hb hA₂)) hab
    · intro v hv
      by_cases ha : A v
      · obtain ⟨d, hd, e₀, e₁⟩ := h₁.1.2.2 v (hmem₁ hv ha)
        simp only [gapsIn, mem_filter, mem_singleton] at e₀ e₁
        exact ⟨d, hd, by simp [gapsIn, e₀.1, e₀.2], by simp [gapsIn, e₁.1, e₁.2]⟩
      · obtain ⟨d, hd, e₀, e₁⟩ := h₂.1.2.2 v (hmem₂ hv ha)
        simp only [gapsIn, mem_filter] at e₀ e₁
        exact ⟨d, hd, by simp [gapsIn, e₀.1, e₀.2], by simp [gapsIn, e₁.1, e₁.2]⟩
    · have hs : M.IsSystem (ρ ∪ τ) := by
        intro a ha b hb hab
        rw [mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hρ a ha b hb hab
        · exact (hins hb).2 a (mem_insert_of_mem ha) b (mem_insert_self _ _) hab
        · exact (hins ha).2 a (mem_insert_self _ _) b (mem_insert_of_mem hb) hab
        · obtain ⟨d, rfl⟩ := M.arc_surjective a
          obtain ⟨e, rfl⟩ := M.arc_surjective b
          by_cases hA₁ : A (M.arc d) <;> by_cases hA₂ : A (M.arc e)
          · exact h₁.1.2.1 _ (mem_union_right _ (hmem₁ ha hA₁)) _
              (mem_union_right _ (hmem₁ hb hA₂)) hab
          · refine M.compat_of_region_ne (hins ha).1 (hins hb).1 (hins ha).2 (hins hb).2 ?_
            rw [hreg₁ (hmem₁ ha hA₁)]
            exact (hreg₂ (hmem₂ hb hA₂)).symm
          · refine M.compat_of_region_ne (hins ha).1 (hins hb).1 (hins ha).2 (hins hb).2 ?_
            rw [hreg₁ (hmem₁ hb hA₂)]
            exact hreg₂ (hmem₂ ha hA₁)
          · exact h₂.1.2.1 _ (mem_union_right _ (hmem₂ ha hA₁)) _
              (mem_union_right _ (hmem₂ hb hA₂)) hab
      intro G H hG hH hGH
      -- choose the part that lives in the region of `G` and `H`
      have step : ∀ B, B ⊆ τ → M.Stays ρ (ρ ∪ B) →
          (∀ d, M.arc d ∈ τ → M.arc d ∉ B →
            M.region ρ (M.gapOf ρ d) ≠ M.region ρ (M.proj ρ G)) →
          M.region (ρ ∪ τ) G = M.region (ρ ∪ τ) H := by
        intro B hB hst hout
        have hsub : ρ ∪ B ⊆ ρ ∪ τ := union_subset_union_right hB
        refine ((local_of_ne hs hsub hG fun d hd hdn => ?_).1 H hH ?_).symm
        · simp only [mem_union, not_or] at hd hdn
          intro hc
          refine hout d (hd.resolve_left hdn.1) hdn.2 ?_
          have := M.proj_region (hs.mono hsub) subset_union_left (isGap_gapOf _ d)
            (isGap_proj hG hsub) hc
          rwa [proj_gapOf subset_union_left, proj_proj subset_union_left] at this
        · exact hst (isGap_proj hH hsub) (isGap_proj hG hsub)
            (by rw [proj_proj subset_union_left, proj_proj subset_union_left, hGH])
      by_cases hc : M.region ρ (M.proj ρ G) = R'
      · refine step _ (filter_subset A τ) h₁.2 fun d hd hdn he => ?_
        exact hdn (mem_filter.2 ⟨hd, d, rfl, he.trans hc⟩)
      · refine step _ (filter_subset (fun w => ¬A w) τ) h₂.2 fun d hd hdn he => ?_
        have ha : A (M.arc d) := by
          by_contra ha
          exact hdn (mem_filter.2 ⟨hd, ha⟩)
        exact hc (he.symm.trans (hreg₁ (mem_filter.2 ⟨hd, ha⟩)))

variable {Ac : Set (Finset M.Arc) → ℤ → Prop}

/-- Acyclicity over several regions from that over each. -/
theorem acyclic_gapsIn (hAc : AcyclicityTools Ac) (hρ : M.IsSystem ρ) (f : M.Region → ℤ)
    (F : Finset M.Region)
    (h : ∀ R' ∈ F,
      Ac (M.nonseparatingSystems ρ (M.gapsIn ρ {R'} Δ₀) (M.gapsIn ρ {R'} Δ₁)) (f R')) :
    Ac (M.nonseparatingSystems ρ (M.gapsIn ρ F Δ₀) (M.gapsIn ρ F Δ₁))
      ((∑ R' ∈ F, (f R' + 2)) - 2) := by
  induction F using Finset.induction_on with
  | empty => exact hAc.vac _ (isComplex_nonseparatingSystems hρ) (by simp)
  | insert R' F hR' ih =>
    rw [nonseparatingSystems_insert hρ, sum_insert hR']
    refine hAc.mono _ (le_of_eq ?_) (hAc.join _ _ _ (f R') ((∑ R ∈ F, (f R + 2)) - 2)
      (isComplex_nonseparatingSystems hρ) (isComplex_nonseparatingSystems hρ) ?_ ?_
      (h R' (mem_insert_self _ _)) (ih fun R hR => h R (mem_insert_of_mem hR)))
    · ring
    · intro τ hτ v hv
      obtain ⟨d, hd, h₀, -⟩ := hτ.1.2.2 v hv
      simp only [gapsIn, mem_filter, mem_singleton] at h₀
      exact ⟨d, hd, h₀.2⟩
    · rintro τ hτ v hv ⟨d, rfl, hd⟩
      have := region_mem_of_joins (disjoint_left.1 hτ.1.1 hv)
        (hτ.1.2.1.mono (insert_subset (mem_union_right _ hv) subset_union_left))
        (hτ.1.2.2 _ hv)
      exact hR' (hd ▸ this)

/-- From all systems to nonseparating systems: it suffices to know the complexes of nonseparating
systems in the pieces, for a bound `f` that adds up over the pieces. -/
theorem acyclic_nonseparating_of_all (hAc : AcyclicityTools Ac) (hρ : M.IsSystem ρ)
    (hG : M.IsGap ρ G) (h₀ : M.IsInRegion ρ (M.region ρ G) Δ₀)
    (h₁ : M.IsInRegion ρ (M.region ρ G) Δ₁) (f : ℕ → ℤ)
    (hall : Ac (M.allSystems ρ Δ₀ Δ₁) (f (M.genus ρ (M.region ρ G))))
    (hih : ∀ ρ', M.IsSystem ρ' → ρ ⊂ ρ' → ∀ R', (∃ H, M.IsGap ρ' H ∧ M.region ρ' H = R') →
      (M.gapsIn ρ' {R'} (M.liftGaps ρ ρ' Δ₀)).Nonempty →
      (M.gapsIn ρ' {R'} (M.liftGaps ρ ρ' Δ₁)).Nonempty →
      Ac (M.nonseparatingSystems ρ' (M.gapsIn ρ' {R'} (M.liftGaps ρ ρ' Δ₀))
        (M.gapsIn ρ' {R'} (M.liftGaps ρ ρ' Δ₁))) (f (M.genus ρ' R')))
    (hf : ∀ (F : Finset M.Region) (γ : M.Region → ℕ) (g p : ℕ), 2 ≤ F.card →
      (g : ℤ) - 1 ≤ (∑ R ∈ F, ((γ R : ℤ) - 1)) + (p + 1) →
      f g - p ≤ (∑ R ∈ F, (f (γ R) + 2)) - 2) :
    Ac (M.nonseparatingSystems ρ Δ₀ Δ₁) (f (M.genus ρ (M.region ρ G))) := by
  rw [nonseparatingSystems_eq]
  refine hAc.bad _ _ _ (isComplex_allSystems hρ) (fun τ _ => filter_subset _ _)
    (fun τ hτ => separatingPart_separatingPart hτ.2.1)
    (fun τ hτ τ' h => separatingPart_mono hτ.2.1 h) hall fun σ hσ hne hbad => ?_
  rw [separatingLink_eq hσ hbad]
  set ρ' := ρ ∪ σ with hρ'
  have hs : M.IsSystem ρ' := hσ.2.1
  have hsub : ρ ⊆ ρ' := subset_union_left
  have hss : ρ ⊂ ρ' := hsub.ssubset_of_ne fun he => by
    obtain ⟨v, hv⟩ := hne
    exact disjoint_left.1 hσ.1 hv (he ▸ mem_union_right _ hv)
  set F := M.fiber ρ ρ' (M.region ρ G)
  have hall' : ∀ Δ, M.IsInRegion ρ (M.region ρ G) Δ →
      M.gapsIn ρ' F (M.liftGaps ρ ρ' Δ) = M.liftGaps ρ ρ' Δ := by
    intro Δ hΔ
    refine filter_eq_self.2 fun H hH => mem_fiber.2 ⟨H, (mem_liftGaps.1 hH).1, ?_, rfl⟩
    exact hΔ.region_eq _ (mem_liftGaps.1 hH).2
  rw [← hall' Δ₀ h₀, ← hall' Δ₁ h₁]
  -- the region of each arc of `σ`, and its ends
  have hends : ∀ d, M.arc d ∈ σ →
      M.region ρ (M.gapOf ρ d) = M.region ρ G ∧
      ((M.gapOf ρ d ∈ Δ₀ ∧ M.gapOf ρ (M.rev d) ∈ Δ₁) ∨
        (M.gapOf ρ d ∈ Δ₁ ∧ M.gapOf ρ (M.rev d) ∈ Δ₀)) := by
    intro d hd
    obtain ⟨e, he, e₀, e₁⟩ := hσ.2.2 _ hd
    rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
    · exact ⟨h₀.region_eq _ e₀, Or.inl ⟨e₀, e₁⟩⟩
    · rw [M.rev_rev] at e₁
      exact ⟨h₁.region_eq _ e₁, Or.inr ⟨e₁, e₀⟩⟩
  have hnonempty : ∀ R' ∈ F, (M.gapsIn ρ' {R'} (M.liftGaps ρ ρ' Δ₀)).Nonempty ∧
      (M.gapsIn ρ' {R'} (M.liftGaps ρ ρ' Δ₁)).Nonempty := by
    intro R' hR'
    obtain ⟨H, hH, hHR, rfl⟩ := mem_fiber.1 hR'
    obtain ⟨d, hd, hdn, hreg⟩ := exists_side hs hss hH fun d hd hdn => by
      rw [hHR]
      exact (hends d ((mem_union.1 hd).resolve_left hdn)).1
    have hdσ := (mem_union.1 hd).resolve_left hdn
    have hrd : M.arc (M.rev d) ∈ ρ' := by rwa [M.arc_rev]
    have hside : M.region ρ' (M.gapAbove ρ' (M.rev d)) = M.region ρ' (M.gapOf ρ' d) := by
      rw [M.region_gapAbove hrd hs, M.rev_rev]
    have k₁ : ∀ {Δ : Finset M.Gap}, M.gapOf ρ d ∈ Δ →
        M.gapOf ρ' d ∈ M.gapsIn ρ' {M.region ρ' H} (M.liftGaps ρ ρ' Δ) := fun hm => by
      simp only [gapsIn, mem_filter, mem_liftGaps, mem_singleton]
      exact ⟨⟨isGap_gapOf _ _, by rwa [proj_gapOf hsub]⟩, hreg.symm⟩
    have k₂ : ∀ {Δ : Finset M.Gap}, M.gapOf ρ (M.rev d) ∈ Δ →
        M.gapAbove ρ' (M.rev d) ∈ M.gapsIn ρ' {M.region ρ' H} (M.liftGaps ρ ρ' Δ) :=
      fun hm => by
      simp only [gapsIn, mem_filter, mem_liftGaps, mem_singleton]
      refine ⟨⟨isGap_gapAbove hrd, ?_⟩, hside.trans hreg.symm⟩
      rwa [proj_gapAbove_of_notMem hsub (by rwa [M.arc_rev])]
    rcases (hends d hdσ).2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨⟨_, k₁ a⟩, ⟨_, k₂ b⟩⟩
    · exact ⟨⟨_, k₂ b⟩, ⟨_, k₁ a⟩⟩
  have hcard : 2 ≤ F.card := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨d, rfl⟩ := M.arc_surjective v
    have hsep : M.Separates ρ' (M.arc d) := by
      rw [← hbad] at hv
      exact (mem_filter.1 hv).2
    have hmem : M.arc d ∈ ρ' := mem_union_right _ hv
    rw [separates_iff hs hmem] at hsep
    have hdn : M.arc d ∉ ρ := disjoint_left.1 hσ.1 hv
    refine Finset.one_lt_card.2 ⟨_, mem_fiber.2 ⟨_, isGap_gapOf ρ' d, ?_, rfl⟩,
      _, mem_fiber.2 ⟨_, isGap_gapAbove hmem, ?_, rfl⟩, hsep⟩
    · rw [proj_gapOf hsub]
      exact (hends d hv).1
    · rw [proj_gapAbove_of_notMem hsub hdn]
      exact (hends d hv).1
  refine hAc.mono _ ?_ (acyclic_gapsIn hAc hs (fun R' => f (M.genus ρ' R')) F fun R' hR' => ?_)
  · obtain ⟨p, hp⟩ : ∃ p, σ.card = p + 1 := ⟨σ.card - 1, by have := hne.card_pos; omega⟩
    have hgen := genus_fiber_bound hs hsub hG
    have hdiff : ρ' \ ρ = σ := by rw [hρ', union_sdiff_cancel_left hσ.1.symm]
    rw [hdiff, hp] at hgen
    push_cast at hgen
    have := hf F (M.genus ρ') _ p hcard hgen
    rw [hp]
    push_cast
    linarith
  · obtain ⟨H, hH, -, hHR⟩ := mem_fiber.1 hR'
    exact hih ρ' hs hss R' ⟨H, hH, hHR⟩ (hnonempty R' hR').1 (hnonempty R' hR').2

/-- Adding the gap `x` at the second end: the induction step. -/
theorem acyclic_insert_gap (hAc : AcyclicityTools Ac) (hρ : M.IsSystem ρ) (hG : M.IsGap ρ G)
    (h₀ : M.IsInRegion ρ (M.region ρ G) Δ₀) (h₁ : M.IsInRegion ρ (M.region ρ G) Δ₁)
    {x : M.Gap} {Δ₀' Δ₁' : Finset M.Gap} (d : ℕ → ℤ)
    (havoid : ∀ v, M.Joins ρ Δ₀' Δ₁' v ↔ M.Joins ρ Δ₀ Δ₁ v ∧
      ¬∃ e, M.arc e = v ∧ M.gapOf ρ e = x)
    (h₀' : Δ₀' ⊆ Δ₀) (h₁' : Δ₁' ⊆ Δ₁)
    (hbase : Ac (M.nonseparatingSystems ρ Δ₀' Δ₁') (d (M.genus ρ (M.region ρ G))))
    (hih : ∀ ρ', M.IsSystem ρ' → ρ ⊂ ρ' → ∀ R', (∃ H, M.IsGap ρ' H ∧ M.region ρ' H = R') →
      M.IsInRegion ρ' R' (M.liftGaps ρ ρ' Δ₀') → M.IsInRegion ρ' R' (M.liftGaps ρ ρ' Δ₁') →
      Ac (M.nonseparatingSystems ρ' (M.liftGaps ρ ρ' Δ₀') (M.liftGaps ρ ρ' Δ₁'))
        (d (M.genus ρ' R')))
    (hd : ∀ g g' p : ℕ, g ≤ g' + (p + 1) → d g - (p + 1) ≤ d g') :
    Ac (M.nonseparatingSystems ρ Δ₀ Δ₁) (d (M.genus ρ (M.region ρ G))) := by
  refine hAc.add _ (fun v => ∃ e, M.arc e = v ∧ M.gapOf ρ e = x) _
    (isComplex_nonseparatingSystems hρ) ?_ fun σ hσ hne hU => ?_
  · convert hbase using 2
    simp only [nonseparatingSystems, allSystems, Set.mem_ofPred_eq, havoid]
    ext τ
    grind
  · have hs : M.IsSystem (ρ ∪ σ) := hσ.1.2.1
    have hsub : ρ ⊆ ρ ∪ σ := subset_union_left
    obtain ⟨R', hR', hgen⟩ := exists_region_of_stays hs hsub hσ.2 hG
    obtain ⟨H, hH, hHG⟩ := exists_proj_eq hG hsub
    have hRH : R' = M.region (ρ ∪ σ) H := by
      refine ((hR' {G} ⟨by simpa using hG, by simp⟩).region_eq H ?_).symm
      exact mem_liftGaps.2 ⟨hH, by simp [hHG]⟩
    have hin₀ : M.IsInRegion ρ (M.region ρ G) Δ₀' :=
      ⟨fun K hK => h₀.isGap K (h₀' hK), fun K hK => h₀.region_eq K (h₀' hK)⟩
    have hin₁ : M.IsInRegion ρ (M.region ρ G) Δ₁' :=
      ⟨fun K hK => h₁.isGap K (h₁' hK), fun K hK => h₁.region_eq K (h₁' hK)⟩
    have heq : {τ | (∀ v ∈ τ, ¬∃ e, M.arc e = v ∧ M.gapOf ρ e = x) ∧
          τ ∪ σ ∈ M.nonseparatingSystems ρ Δ₀ Δ₁} =
        M.nonseparatingSystems (ρ ∪ σ) (M.liftGaps ρ (ρ ∪ σ) Δ₀')
          (M.liftGaps ρ (ρ ∪ σ) Δ₁') := by
      ext τ
      simp only [Set.mem_ofPred_eq, nonseparatingSystems, allSystems, joins_liftGaps hsub, havoid,
        disjoint_union_left, disjoint_union_right]
      have hperm : ρ ∪ σ ∪ τ = ρ ∪ (τ ∪ σ) := by rw [union_assoc, union_comm σ]
      rw [hperm]
      have h₂ : ρ ∪ σ ⊆ ρ ∪ (τ ∪ σ) := union_subset_union_right subset_union_right
      constructor
      · rintro ⟨hn, ⟨⟨hd', -⟩, hs', hj⟩, hst⟩
        exact ⟨⟨⟨hd', disjoint_left.2 fun v hv hvσ => hn v hv (hU v hvσ)⟩, hs',
          fun v hv => ⟨hj v (mem_union_left _ hv), hn v hv⟩⟩, hst.right hs' hsub h₂⟩
      · rintro ⟨⟨⟨hd', -⟩, hs', hj⟩, hst⟩
        exact ⟨fun v hv => (hj v hv).2, ⟨⟨hd', hσ.1.1⟩, hs',
          fun v hv => (mem_union.1 hv).elim (fun h => (hj v h).1) (hσ.1.2.2 v)⟩,
          hσ.2.trans hst hsub h₂⟩
    rw [heq]
    have hss : ρ ⊂ ρ ∪ σ := hsub.ssubset_of_ne fun he => by
      obtain ⟨v, hv⟩ := hne
      exact disjoint_left.1 hσ.1.1 hv (he ▸ mem_union_right _ hv)
    refine hAc.mono _ ?_ (hih _ hs hss R' ⟨H, hH, hRH.symm⟩ (hR' _ hin₀) (hR' _ hin₁))
    obtain ⟨p, hp⟩ : ∃ p, σ.card = p + 1 := ⟨σ.card - 1, by have := hne.card_pos; omega⟩
    have hdiff : (ρ ∪ σ) \ ρ = σ := union_sdiff_cancel_left hσ.1.1.symm
    rw [hdiff, hp] at hgen
    rw [hp]
    exact_mod_cast hd _ _ p hgen

/-- The input from the surgery argument: all systems of loops at one gap of a region of positive
genus form an acyclic complex. -/
def LoopsAcyclic (M : ArcModel.{u}) (Ac : Set (Finset M.Arc) → ℤ → Prop) : Prop :=
  ∀ ρ, M.IsSystem ρ → ∀ c, M.IsGap ρ c → 1 ≤ M.genus ρ (M.region ρ c) →
    ∀ n, Ac (M.allSystems ρ {c} {c}) n

/-- Complexes of nonseparating systems with ends in a set of gaps are `(g - 2)`-acyclic. -/
theorem acyclic_nonseparatingSystems (hAc : AcyclicityTools Ac) (hloop : M.LoopsAcyclic Ac)
    (hρ : M.IsSystem ρ) (hΔ : M.IsInRegion ρ R Δ) (hne : Δ.Nonempty) :
    Ac (M.nonseparatingSystems ρ Δ Δ) ((M.genus ρ R : ℤ) - 2) := by
  obtain ⟨B, hB⟩ := M.exists_bound
  induction hm : B - ρ.card using Nat.strong_induction_on generalizing ρ R Δ with
  | _ m ih =>
    subst hm
    have hlt : ∀ ρ', M.IsSystem ρ' → ρ ⊂ ρ' → B - ρ'.card < B - ρ.card := fun ρ' hs h => by
      have := card_lt_card h
      have := hB ρ' hs
      omega
    induction hne using Finset.Nonempty.cons_induction with
    | singleton c =>
      have hc := hΔ.isGap c (mem_singleton_self c)
      have hcR := hΔ.region_eq c (mem_singleton_self c)
      subst hcR
      rcases Nat.eq_zero_or_pos (M.genus ρ (M.region ρ c)) with h0 | hpos
      · exact hAc.vac _ (isComplex_nonseparatingSystems hρ) (by omega)
      refine acyclic_nonseparating_of_all hAc hρ hc hΔ hΔ (fun g => (g : ℤ) - 2)
        (hloop ρ hρ c hc hpos _) (fun ρ' hs hss R' _ hne' _ => ?_) ?_
      · refine ih _ (hlt ρ' hs hss) hs ⟨fun G hG => ?_, fun G hG => ?_⟩ hne' rfl
        · simp only [gapsIn, mem_filter, mem_liftGaps] at hG
          exact hG.1.1
        · simp only [gapsIn, mem_filter, mem_singleton] at hG
          exact hG.2
      · intro F γ g p hF hsum
        have h2 : ∑ R ∈ F, ((γ R : ℤ) - 2 + 2) = (∑ R ∈ F, ((γ R : ℤ) - 1)) + F.card := by
          rw [card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by push_cast; ring
        have : (2 : ℤ) ≤ F.card := by exact_mod_cast hF
        linarith
    | cons x Δ hx hne' ihΔ =>
      rw [cons_eq_insert] at hΔ ⊢
      obtain ⟨G, hGmem⟩ := hne'
      have hG := hΔ.isGap G (mem_insert_of_mem hGmem)
      have hGR := hΔ.region_eq G (mem_insert_of_mem hGmem)
      subst hGR
      refine acyclic_insert_gap hAc hρ hG hΔ hΔ (x := x) (fun g => (g : ℤ) - 2)
        (Δ₀' := Δ) (Δ₁' := Δ) ?_ (subset_insert _ _) (subset_insert _ _)
        (ihΔ ⟨fun K hK => hΔ.isGap K (mem_insert_of_mem hK),
          fun K hK => hΔ.region_eq K (mem_insert_of_mem hK)⟩) ?_ ?_
      · intro v
        constructor
        · rintro ⟨d, rfl, a, b⟩
          refine ⟨⟨d, rfl, mem_insert_of_mem a, mem_insert_of_mem b⟩, ?_⟩
          rintro ⟨e, he, hex⟩
          rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
          exacts [hx (hex ▸ a), hx (hex ▸ b)]
        · rintro ⟨⟨d, rfl, a, b⟩, hno⟩
          exact ⟨d, rfl, (mem_insert.1 a).resolve_left fun h => hno ⟨d, rfl, h⟩,
            (mem_insert.1 b).resolve_left fun h => hno ⟨M.rev d, M.arc_rev d, h⟩⟩
      · intro ρ' hs hss R' _ hin _
        refine ih _ (hlt ρ' hs hss) hs hin ?_ rfl
        exact liftGaps_nonempty
          ⟨fun K hK => hΔ.isGap K (mem_insert_of_mem hK),
            fun K hK => hΔ.region_eq K (mem_insert_of_mem hK)⟩ hss.subset ⟨G, hGmem⟩
      · intro g g' p h
        have : (g : ℤ) ≤ g' + (p + 1) := by exact_mod_cast h
        linarith

end ArcModel

end StableMappingClass.Connectivity
