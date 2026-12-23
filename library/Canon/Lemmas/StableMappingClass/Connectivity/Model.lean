/-
Combinatorial model of arc systems on a surface with the regions that they cut out.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Order.Basic

/-!
# Arc models

An `ArcModel` records what the connectivity arguments for nonseparating arc complexes use of a
surface: arcs, their two ends (darts) with the linear order at each marked point, disjointness,
and, for every system, the regions with their genera, read at the gaps between consecutive ends.
The complexes of a cut surface are complexes relative to a system of the uncut one.

## Main definitions

* `ArcModel`: the data and axioms.
* `ArcModel.Gap`, `ArcModel.gapOf`, `ArcModel.proj`: gaps between ends and their coarsening.
* `ArcModel.Stays`: a larger system cuts no region of a smaller one.
-/

namespace StableMappingClass.Connectivity

universe u

open Finset

/-- The underlying data of an arc model: arcs and their ends. -/
structure ArcData where
  /-- The marked points. -/
  Pt : Type u
  /-- The ends of arcs. -/
  Dart : Type u
  /-- The arcs. -/
  Arc : Type u
  /-- There are finitely many marked points. -/
  [fintypePt : Fintype Pt]
  /-- The order of ends at each point. -/
  [linearOrder : LinearOrder Dart]
  /-- The point at an end. -/
  origin : Dart → Pt
  /-- The other end of the same arc. -/
  rev : Dart → Dart
  /-- The arc of an end. -/
  arc : Dart → Arc
  /-- Disjointness of arcs. -/
  Compat : Arc → Arc → Prop
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  arc_rev : ∀ d, arc (rev d) = arc d
  eq_or_eq_rev : ∀ d e, arc d = arc e → e = d ∨ e = rev d
  arc_surjective : Function.Surjective arc
  compat_symm : ∀ a b, Compat a b → Compat b a

instance (M : ArcData.{u}) : Fintype M.Pt :=
  M.fintypePt

instance (M : ArcData.{u}) : LinearOrder M.Dart :=
  M.linearOrder

namespace ArcData

variable (M : ArcData.{u})

/-- A gap: a point with the ends of a system that lie below the gap. -/
abbrev Gap : Type u := M.Pt × Finset M.Dart

/-- A system: a finite set of pairwise disjoint arcs. -/
def IsSystem (ρ : Finset M.Arc) : Prop :=
  ∀ a ∈ ρ, ∀ b ∈ ρ, a ≠ b → M.Compat a b

open Classical in
/-- The ends of the arcs of a finite set. -/
noncomputable def darts (ρ : Finset M.Arc) : Finset M.Dart :=
  ρ.image (Function.surjInv M.arc_surjective) ∪
    ρ.image (fun a => M.rev (Function.surjInv M.arc_surjective a))

open Classical in
/-- The ends of a finite set of arcs at a point. -/
noncomputable def ends (ρ : Finset M.Arc) (o : M.Pt) : Finset M.Dart :=
  (M.darts ρ).filter (fun e => M.origin e = o)

/-- The gaps of a system: lower sets of its ends at a point. -/
def IsGap (ρ : Finset M.Arc) (G : M.Gap) : Prop :=
  G.2 ⊆ M.ends ρ G.1 ∧ ∀ e ∈ G.2, ∀ f ∈ M.ends ρ G.1, f ≤ e → f ∈ G.2

/-- The gap of `ρ` just below an end. -/
noncomputable def gapOf (ρ : Finset M.Arc) (d : M.Dart) : M.Gap :=
  (M.origin d, (M.ends ρ (M.origin d)).filter (· < d))

open Classical in
/-- The gap of `ρ` just above an end of `ρ`. -/
noncomputable def gapAbove (ρ : Finset M.Arc) (d : M.Dart) : M.Gap :=
  (M.origin d, insert d ((M.ends ρ (M.origin d)).filter (· < d)))

open Classical in
/-- The gap of `ρ` containing a gap of a larger system. -/
noncomputable def proj (ρ : Finset M.Arc) (G : M.Gap) : M.Gap :=
  (G.1, G.2 ∩ M.ends ρ G.1)

open Classical in
/-- All gaps of a system. -/
noncomputable def gaps (ρ : Finset M.Arc) : Finset M.Gap :=
  ((Finset.univ : Finset M.Pt) ×ˢ (M.darts ρ).powerset).filter (M.IsGap ρ)

variable {M} {ρ ρ' : Finset M.Arc} {G : M.Gap} {d e : M.Dart}

/-- The ends of a set of arcs are the ends whose arc is in the set. -/
theorem mem_darts : d ∈ M.darts ρ ↔ M.arc d ∈ ρ := by
  classical
  simp only [darts, mem_union, mem_image]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · rwa [Function.surjInv_eq M.arc_surjective]
    · rwa [M.arc_rev, Function.surjInv_eq M.arc_surjective]
  · intro h
    rcases M.eq_or_eq_rev (Function.surjInv M.arc_surjective (M.arc d)) d
      (Function.surjInv_eq M.arc_surjective _) with he | he
    · exact Or.inl ⟨_, h, he.symm⟩
    · exact Or.inr ⟨_, h, he.symm⟩

/-- The ends at a point, described. -/
theorem mem_ends {o : M.Pt} : d ∈ M.ends ρ o ↔ M.arc d ∈ ρ ∧ M.origin d = o := by
  simp [ends, mem_darts]

/-- A larger system has more ends. -/
theorem ends_mono (h : ρ ⊆ ρ') (o : M.Pt) : M.ends ρ o ⊆ M.ends ρ' o := fun _ he =>
  mem_ends.2 ⟨h (mem_ends.1 he).1, (mem_ends.1 he).2⟩

/-- The gap below an end is a gap. -/
theorem isGap_gapOf (ρ : Finset M.Arc) (d : M.Dart) : M.IsGap ρ (M.gapOf ρ d) := by
  refine ⟨filter_subset _ _, fun e he f hf hfe => ?_⟩
  rw [gapOf, mem_filter] at he ⊢
  exact ⟨hf, lt_of_le_of_lt hfe he.2⟩

/-- The gap above an end of the system is a gap. -/
theorem isGap_gapAbove (hd : M.arc d ∈ ρ) : M.IsGap ρ (M.gapAbove ρ d) := by
  classical
  have hmem : d ∈ M.ends ρ (M.origin d) := mem_ends.2 ⟨hd, rfl⟩
  refine ⟨insert_subset hmem (filter_subset _ _), fun e he f hf hfe => ?_⟩
  simp only [gapAbove, mem_insert, mem_filter] at he ⊢
  rcases eq_or_lt_of_le hfe with rfl | hlt
  · exact he
  · rcases he with rfl | he
    exacts [Or.inr ⟨hf, hlt⟩, Or.inr ⟨hf, hlt.trans he.2⟩]

/-- The coarsening of a gap is a gap. -/
theorem isGap_proj (hG : M.IsGap ρ' G) (h : ρ ⊆ ρ') : M.IsGap ρ (M.proj ρ G) := by
  classical
  refine ⟨inter_subset_right, fun e he f hf hfe => ?_⟩
  simp only [proj, mem_inter] at he ⊢
  exact ⟨hG.2 e he.1 f (ends_mono h _ hf) hfe, hf⟩

/-- Coarsening twice is coarsening once. -/
theorem proj_proj (h : ρ ⊆ ρ') (G : M.Gap) : M.proj ρ (M.proj ρ' G) = M.proj ρ G := by
  classical
  simp only [proj, Prod.mk.injEq, true_and, inter_assoc]
  rw [inter_eq_right.2 (ends_mono h G.1)]

/-- A gap is its own coarsening. -/
theorem proj_self (hG : M.IsGap ρ G) : M.proj ρ G = G := by
  classical
  simp only [proj, inter_eq_left.2 hG.1, Prod.mk.eta]

/-- The gap of an end in a larger system refines its gap in the smaller one. -/
theorem proj_gapOf (h : ρ ⊆ ρ') (d : M.Dart) : M.proj ρ (M.gapOf ρ' d) = M.gapOf ρ d := by
  classical
  simp only [proj, gapOf, filter_inter, Prod.mk.injEq, true_and]
  rw [inter_eq_right.2 (ends_mono h _)]

/-- For an end of the smaller system, the gap above it refines the gap above it. -/
theorem proj_gapAbove (h : ρ ⊆ ρ') (hd : M.arc d ∈ ρ) :
    M.proj ρ (M.gapAbove ρ' d) = M.gapAbove ρ d := by
  classical
  simp only [proj, gapAbove, Prod.mk.injEq, true_and]
  rw [insert_inter_of_mem (mem_ends.2 ⟨hd, rfl⟩), filter_inter,
    inter_eq_right.2 (ends_mono h _)]

/-- For a new end, both gaps next to it refine the gap that contains it. -/
theorem proj_gapAbove_of_notMem (h : ρ ⊆ ρ') (hd : M.arc d ∉ ρ) :
    M.proj ρ (M.gapAbove ρ' d) = M.gapOf ρ d := by
  classical
  simp only [proj, gapAbove, gapOf, Prod.mk.injEq, true_and]
  rw [insert_inter_of_notMem (fun hc => hd (mem_ends.1 hc).1), filter_inter,
    inter_eq_right.2 (ends_mono h _)]

/-- Every gap of a smaller system is refined by a gap of a larger one. -/
theorem exists_proj_eq (hG : M.IsGap ρ G) (h : ρ ⊆ ρ') :
    ∃ H, M.IsGap ρ' H ∧ M.proj ρ H = G := by
  classical
  refine ⟨(G.1, (M.ends ρ' G.1).filter (fun e => ∃ f ∈ G.2, e ≤ f)),
    ⟨filter_subset _ _, fun e he f hf hfe => ?_⟩, ?_⟩
  · simp only [mem_filter] at he ⊢
    exact ⟨hf, he.2.choose, he.2.choose_spec.1, hfe.trans he.2.choose_spec.2⟩
  · refine Prod.ext rfl (Finset.ext fun e => ?_)
    simp only [proj, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨-, f, hf, hef⟩, he⟩
      exact hG.2 f hf e he hef
    · exact fun he => ⟨⟨ends_mono h _ (hG.1 he), e, he, le_rfl⟩, hG.1 he⟩

/-- Membership in the set of all gaps. -/
theorem mem_gaps : G ∈ M.gaps ρ ↔ M.IsGap ρ G := by
  simp only [gaps, mem_filter, mem_product, mem_univ, mem_powerset, true_and,
    and_iff_right_iff_imp]
  exact fun h e he => mem_darts.2 (mem_ends.1 (h.1 he)).1

/-- A part of a system is a system. -/
theorem IsSystem.mono (hρ : M.IsSystem ρ') (h : ρ ⊆ ρ') : M.IsSystem ρ :=
  fun a ha b hb => hρ a (h ha) b (h hb)

end ArcData

open Classical in
/-- An arc model: the regions of each system, read at its gaps, and their genera. -/
structure ArcModel extends ArcData.{u} where
  /-- The names of regions. -/
  Region : Type u
  /-- The region at a gap of a system. -/
  region : Finset Arc → toArcData.Gap → Region
  /-- The genus of a region of a system. -/
  genus : Finset Arc → Region → ℕ
  /-- Systems have bounded size. -/
  exists_bound : ∃ B, ∀ ρ, toArcData.IsSystem ρ → ρ.card ≤ B
  /-- Regions of a larger system lie in regions of a smaller one. -/
  proj_region : ∀ {ρ ρ' : Finset Arc}, toArcData.IsSystem ρ' → ρ ⊆ ρ' → ∀ {G H},
    toArcData.IsGap ρ' G → toArcData.IsGap ρ' H → region ρ' G = region ρ' H →
      region ρ (toArcData.proj ρ G) = region ρ (toArcData.proj ρ H)
  /-- The two ends of a new arc lie in one region. -/
  region_rev : ∀ {ρ : Finset Arc} {d : Dart}, arc d ∉ ρ →
    toArcData.IsSystem (insert (arc d) ρ) →
      region ρ (toArcData.gapOf ρ (rev d)) = region ρ (toArcData.gapOf ρ d)
  /-- Arcs in different regions are disjoint. -/
  compat_of_region_ne : ∀ {ρ : Finset Arc} {d e : Dart}, arc d ∉ ρ → arc e ∉ ρ →
    toArcData.IsSystem (insert (arc d) ρ) → toArcData.IsSystem (insert (arc e) ρ) →
    region ρ (toArcData.gapOf ρ d) ≠ region ρ (toArcData.gapOf ρ e) → Compat (arc d) (arc e)
  /-- Along an arc, the side above it at one end is the side below it at the other. -/
  region_gapAbove : ∀ {ρ : Finset Arc} {d : Dart}, arc d ∈ ρ → toArcData.IsSystem ρ →
    region ρ (toArcData.gapAbove ρ d) = region ρ (toArcData.gapOf ρ (rev d))
  /-- A new arc refines no other region. -/
  region_eq_of_ne : ∀ {ρ : Finset Arc} {d : Dart}, arc d ∉ ρ →
    toArcData.IsSystem (insert (arc d) ρ) → ∀ {G H},
    toArcData.IsGap (insert (arc d) ρ) G → toArcData.IsGap (insert (arc d) ρ) H →
    region ρ (toArcData.proj ρ G) = region ρ (toArcData.proj ρ H) →
    region ρ (toArcData.proj ρ G) ≠ region ρ (toArcData.gapOf ρ d) →
      region (insert (arc d) ρ) G = region (insert (arc d) ρ) H
  /-- A new arc leaves the genus of the other regions. -/
  genus_eq_of_ne : ∀ {ρ : Finset Arc} {d : Dart}, arc d ∉ ρ →
    toArcData.IsSystem (insert (arc d) ρ) → ∀ {G}, toArcData.IsGap (insert (arc d) ρ) G →
    region ρ (toArcData.proj ρ G) ≠ region ρ (toArcData.gapOf ρ d) →
      genus (insert (arc d) ρ) (region (insert (arc d) ρ) G) =
        genus ρ (region ρ (toArcData.proj ρ G))
  /-- The region of a new arc is refined into at most its two sides. -/
  region_eq_or_eq : ∀ {ρ : Finset Arc} {d : Dart}, arc d ∉ ρ →
    toArcData.IsSystem (insert (arc d) ρ) → ∀ {G}, toArcData.IsGap (insert (arc d) ρ) G →
    region ρ (toArcData.proj ρ G) = region ρ (toArcData.gapOf ρ d) →
      region (insert (arc d) ρ) G =
          region (insert (arc d) ρ) (toArcData.gapOf (insert (arc d) ρ) d) ∨
        region (insert (arc d) ρ) G =
          region (insert (arc d) ρ) (toArcData.gapAbove (insert (arc d) ρ) d)
  /-- An arc that does not separate its region lowers the genus by one at most. -/
  genus_nonseparating : ∀ {ρ : Finset Arc} {d : Dart}, arc d ∉ ρ →
    toArcData.IsSystem (insert (arc d) ρ) →
    region (insert (arc d) ρ) (toArcData.gapOf (insert (arc d) ρ) d) =
        region (insert (arc d) ρ) (toArcData.gapAbove (insert (arc d) ρ) d) →
    genus ρ (region ρ (toArcData.gapOf ρ d)) ≤
      genus (insert (arc d) ρ)
        (region (insert (arc d) ρ) (toArcData.gapOf (insert (arc d) ρ) d)) + 1
  /-- The genera of the two sides of a separating arc add up to at least the genus. -/
  genus_separating : ∀ {ρ : Finset Arc} {d : Dart}, arc d ∉ ρ →
    toArcData.IsSystem (insert (arc d) ρ) →
    region (insert (arc d) ρ) (toArcData.gapOf (insert (arc d) ρ) d) ≠
        region (insert (arc d) ρ) (toArcData.gapAbove (insert (arc d) ρ) d) →
    genus ρ (region ρ (toArcData.gapOf ρ d)) ≤
      genus (insert (arc d) ρ)
          (region (insert (arc d) ρ) (toArcData.gapOf (insert (arc d) ρ) d)) +
        genus (insert (arc d) ρ)
          (region (insert (arc d) ρ) (toArcData.gapAbove (insert (arc d) ρ) d))

namespace ArcModel

open ArcData

variable (M : ArcModel.{u})

/-- The system `ρ'` cuts no region of its part `ρ`. -/
def Stays (ρ ρ' : Finset M.Arc) : Prop :=
  ∀ ⦃G H : M.Gap⦄, M.IsGap ρ' G → M.IsGap ρ' H →
    M.region ρ (M.proj ρ G) = M.region ρ (M.proj ρ H) → M.region ρ' G = M.region ρ' H

/-- The arc separates its region in the system: its two sides differ. -/
def Separates (ρ : Finset M.Arc) (w : M.Arc) : Prop :=
  ∃ d, M.arc d = w ∧ M.region ρ (M.gapOf ρ d) ≠ M.region ρ (M.gapAbove ρ d)

open Classical in
/-- The regions of `ρ'` inside the region `R` of `ρ`. -/
noncomputable def fiber (ρ ρ' : Finset M.Arc) (R : M.Region) : Finset M.Region :=
  ((M.gaps ρ').filter (fun G => M.region ρ (M.proj ρ G) = R)).image (M.region ρ')

variable {M} {ρ ρ₁ ρ' : Finset M.Arc} {G H : M.Gap} {d : M.Dart} {v w : M.Arc}

/-- Reflexivity of `Stays`. -/
theorem stays_refl (ρ : Finset M.Arc) : M.Stays ρ ρ := fun G H hG hH h => by
  rwa [proj_self hG, proj_self hH] at h

/-- The first half of a non-cutting extension cuts nothing. -/
theorem Stays.left (h : M.Stays ρ ρ') (hs : M.IsSystem ρ') (h₁ : ρ ⊆ ρ₁) (h₂ : ρ₁ ⊆ ρ') :
    M.Stays ρ ρ₁ := fun G H hG hH he => by
  obtain ⟨G', hG', rfl⟩ := exists_proj_eq hG h₂
  obtain ⟨H', hH', rfl⟩ := exists_proj_eq hH h₂
  rw [proj_proj h₁, proj_proj h₁] at he
  exact M.proj_region hs h₂ hG' hH' (h hG' hH' he)

/-- The second half of a non-cutting extension cuts nothing. -/
theorem Stays.right (h : M.Stays ρ ρ') (hs : M.IsSystem ρ') (h₁ : ρ ⊆ ρ₁) (h₂ : ρ₁ ⊆ ρ') :
    M.Stays ρ₁ ρ' := fun G H hG hH he => h hG hH <| by
  have := M.proj_region (hs.mono h₂) h₁ (isGap_proj hG h₂) (isGap_proj hH h₂) he
  rwa [proj_proj h₁, proj_proj h₁] at this

/-- Transitivity of `Stays`. -/
theorem Stays.trans (h : M.Stays ρ ρ₁) (h' : M.Stays ρ₁ ρ') (h₁ : ρ ⊆ ρ₁) (h₂ : ρ₁ ⊆ ρ') :
    M.Stays ρ ρ' := fun G H hG hH he => h' hG hH <| h (isGap_proj hG h₂) (isGap_proj hH h₂) <| by
  rwa [proj_proj h₁, proj_proj h₁]

open Classical in
/-- A single arc cuts nothing exactly when its two sides agree. -/
theorem stays_insert_iff (hd : M.arc d ∉ ρ) (hs : M.IsSystem (insert (M.arc d) ρ)) :
    M.Stays ρ (insert (M.arc d) ρ) ↔
      M.region (insert (M.arc d) ρ) (M.gapOf (insert (M.arc d) ρ) d) =
        M.region (insert (M.arc d) ρ) (M.gapAbove (insert (M.arc d) ρ) d) := by
  have hsub := subset_insert (M.arc d) ρ
  have hmem : M.arc d ∈ insert (M.arc d) ρ := mem_insert_self _ _
  constructor
  · intro h
    refine h (isGap_gapOf _ _) (isGap_gapAbove hmem) ?_
    rw [proj_gapOf hsub, proj_gapAbove_of_notMem hsub hd]
  · intro he G H hG hH hGH
    by_cases hc : M.region ρ (M.proj ρ G) = M.region ρ (M.gapOf ρ d)
    · rcases M.region_eq_or_eq hd hs hG hc with h | h <;>
        rcases M.region_eq_or_eq hd hs hH (hGH ▸ hc) with h' | h' <;> simp [h, h', he]
    · exact M.region_eq_of_ne hd hs hG hH hGH hc

open Classical in
/-- The two ends of an arc give the same test of separation. -/
theorem separates_iff (hs : M.IsSystem ρ) (hd : M.arc d ∈ ρ) :
    M.Separates ρ (M.arc d) ↔
      M.region ρ (M.gapOf ρ d) ≠ M.region ρ (M.gapAbove ρ d) := by
  refine ⟨?_, fun h => ⟨d, rfl, h⟩⟩
  rintro ⟨e, he, hne⟩
  rcases M.eq_or_eq_rev d e he.symm with rfl | rfl
  · exact hne
  · rw [M.region_gapAbove (by rwa [M.arc_rev]) hs, M.rev_rev] at hne
    rw [M.region_gapAbove hd hs]
    exact hne.symm

open Classical in
/-- An arc separates exactly when the system cuts a region of the system without it. -/
theorem separates_iff_not_stays (hs : M.IsSystem ρ) (hw : w ∈ ρ) :
    M.Separates ρ w ↔ ¬M.Stays (ρ.erase w) ρ := by
  obtain ⟨d, rfl⟩ := M.arc_surjective w
  have hd : M.arc d ∉ ρ.erase (M.arc d) := notMem_erase _ _
  have he : insert (M.arc d) (ρ.erase (M.arc d)) = ρ := insert_erase hw
  have := stays_insert_iff hd (by rwa [he])
  rw [he] at this
  rw [separates_iff hs hw, this]

/-- An arc that separates in a subsystem separates in the system. -/
theorem Separates.mono (h : M.Separates ρ w) (hs : M.IsSystem ρ') (hsub : ρ ⊆ ρ') (hw : w ∈ ρ) :
    M.Separates ρ' w := by
  obtain ⟨d, rfl, hne⟩ := h
  refine ⟨d, rfl, fun he => hne ?_⟩
  have := M.proj_region hs hsub (isGap_gapOf _ _) (isGap_gapAbove (hsub hw)) he
  rwa [proj_gapOf hsub, proj_gapAbove hsub hw] at this

open Classical in
/-- Removing an arc that does not separate does not change which arcs separate. -/
theorem separates_erase_iff (hs : M.IsSystem ρ) (hw : w ∈ ρ) (hn : ¬M.Separates ρ w)
    (hv : v ∈ ρ.erase w) : M.Separates (ρ.erase w) v ↔ M.Separates ρ v := by
  refine ⟨fun h => h.mono hs (erase_subset _ _) hv, fun h => ?_⟩
  obtain ⟨d, rfl, hne⟩ := h
  rw [separates_iff_not_stays hs hw, not_not] at hn
  refine ⟨d, rfl, fun he => hne (hn (isGap_gapOf _ _) (isGap_gapAbove (mem_of_mem_erase hv)) ?_)⟩
  rw [proj_gapOf (erase_subset _ _), proj_gapAbove (erase_subset _ _) hv]
  exact he

open Classical in
/-- A system cuts no region of the part consisting of its separating arcs and any given part. -/
theorem stays_of_not_separates (hs : M.IsSystem ρ') (hsub : ρ ⊆ ρ')
    (hn : ∀ w ∈ ρ' \ ρ, ¬M.Separates ρ' w) : M.Stays ρ ρ' := by
  induction ρ' using Finset.strongInduction with
  | _ ρ' ih =>
    rcases eq_or_ne ρ ρ' with rfl | hne
    · exact stays_refl _
    · obtain ⟨w, hw, hwn⟩ := exists_of_ssubset (hsub.ssubset_of_ne hne)
      have h₁ : ρ ⊆ ρ'.erase w := subset_erase.2 ⟨hsub, hwn⟩
      have hnw := hn w (mem_sdiff.2 ⟨hw, hwn⟩)
      refine (ih _ (erase_ssubset hw) (hs.mono (erase_subset _ _)) h₁ fun u hu => ?_).trans
        ?_ h₁ (erase_subset _ _)
      · rw [mem_sdiff] at hu
        rw [separates_erase_iff hs hw hnw hu.1]
        exact hn u (mem_sdiff.2 ⟨mem_of_mem_erase hu.1, hu.2⟩)
      · rwa [separates_iff_not_stays hs hw, not_not] at hnw

open Classical in
/-- A system cuts no region of a part exactly when no further arc separates. -/
theorem stays_iff_not_separates (hs : M.IsSystem ρ') (hsub : ρ ⊆ ρ') :
    M.Stays ρ ρ' ↔ ∀ w ∈ ρ' \ ρ, ¬M.Separates ρ' w := by
  refine ⟨fun h w hw => ?_, stays_of_not_separates hs hsub⟩
  rw [mem_sdiff] at hw
  rw [separates_iff_not_stays hs hw.1, not_not]
  exact h.right hs (subset_erase.2 ⟨hsub, hw.2⟩) (erase_subset _ _)

open Classical in
/-- Arcs added outside a region neither refine it nor change its genus. -/
theorem local_of_ne (hs : M.IsSystem ρ') (hsub : ρ ⊆ ρ') (hG : M.IsGap ρ' G)
    (hout : ∀ d, M.arc d ∈ ρ' → M.arc d ∉ ρ →
      M.region ρ (M.gapOf ρ d) ≠ M.region ρ (M.proj ρ G)) :
    (∀ H, M.IsGap ρ' H → M.region ρ (M.proj ρ H) = M.region ρ (M.proj ρ G) →
      M.region ρ' H = M.region ρ' G) ∧
    M.genus ρ' (M.region ρ' G) = M.genus ρ (M.region ρ (M.proj ρ G)) := by
  induction ρ' using Finset.strongInduction generalizing G with
  | _ ρ' ih =>
    rcases eq_or_ne ρ ρ' with rfl | hne
    · rw [proj_self hG]
      exact ⟨fun H hH h => by rwa [proj_self hH] at h, rfl⟩
    · obtain ⟨w, hw, hwn⟩ := exists_of_ssubset (hsub.ssubset_of_ne hne)
      obtain ⟨d, rfl⟩ := M.arc_surjective w
      have h₁ : ρ ⊆ ρ'.erase (M.arc d) := subset_erase.2 ⟨hsub, hwn⟩
      have h₂ : ρ'.erase (M.arc d) ⊆ ρ' := erase_subset _ _
      have hd : M.arc d ∉ ρ'.erase (M.arc d) := notMem_erase _ _
      have he : insert (M.arc d) (ρ'.erase (M.arc d)) = ρ' := insert_erase hw
      have ihG := ih _ (erase_ssubset hw) (hs.mono h₂) h₁ (isGap_proj hG h₂) (fun e he' hen => by
        rw [proj_proj h₁]; exact hout e (h₂ he') hen)
      have hne' : M.region (ρ'.erase (M.arc d)) (M.proj (ρ'.erase (M.arc d)) G) ≠
          M.region (ρ'.erase (M.arc d)) (M.gapOf (ρ'.erase (M.arc d)) d) := fun hc => by
        have := M.proj_region (hs.mono h₂) h₁ (isGap_proj hG h₂) (isGap_gapOf _ d) hc
        rw [proj_proj h₁, proj_gapOf h₁] at this
        exact hout d hw hwn this.symm
      constructor
      · intro H hH hHG
        have e₁ := ihG.1 _ (isGap_proj hH h₂) (by rwa [proj_proj h₁, proj_proj h₁])
        have := M.region_eq_of_ne hd (by rwa [he]) (G := G) (H := H) (by rwa [he]) (by rwa [he])
          e₁.symm hne'
        rw [he] at this
        exact this.symm
      · have := M.genus_eq_of_ne hd (by rwa [he]) (G := G) (by rwa [he]) hne'
        rw [he] at this
        rw [this, ihG.2, proj_proj h₁]

open Classical in
/-- Cutting along `k` arcs that separate nothing lowers the genus by at most `k`. -/
theorem genus_le_add_of_stays (hs : M.IsSystem ρ') (hsub : ρ ⊆ ρ') (h : M.Stays ρ ρ')
    (hG : M.IsGap ρ' G) :
    M.genus ρ (M.region ρ (M.proj ρ G)) ≤ M.genus ρ' (M.region ρ' G) + (ρ' \ ρ).card := by
  induction ρ' using Finset.strongInduction generalizing G with
  | _ ρ' ih =>
    rcases eq_or_ne ρ ρ' with rfl | hne
    · rw [proj_self hG]; exact Nat.le_add_right _ _
    · obtain ⟨w, hw, hwn⟩ := exists_of_ssubset (hsub.ssubset_of_ne hne)
      obtain ⟨d, rfl⟩ := M.arc_surjective w
      have h₁ : ρ ⊆ ρ'.erase (M.arc d) := subset_erase.2 ⟨hsub, hwn⟩
      have h₂ : ρ'.erase (M.arc d) ⊆ ρ' := erase_subset _ _
      have hd : M.arc d ∉ ρ'.erase (M.arc d) := notMem_erase _ _
      have he : insert (M.arc d) (ρ'.erase (M.arc d)) = ρ' := insert_erase hw
      have hi : M.IsSystem (insert (M.arc d) (ρ'.erase (M.arc d))) := by rwa [he]
      have ihG := ih _ (erase_ssubset hw) (hs.mono h₂) h₁ (h.left hs h₁ h₂) (isGap_proj hG h₂)
      rw [proj_proj h₁] at ihG
      have hcard : (ρ'.erase (M.arc d) \ ρ).card + 1 = (ρ' \ ρ).card := by
        rw [erase_sdiff_comm, card_erase_add_one (mem_sdiff.2 ⟨hw, hwn⟩)]
      by_cases hc : M.region (ρ'.erase (M.arc d)) (M.proj (ρ'.erase (M.arc d)) G) =
          M.region (ρ'.erase (M.arc d)) (M.gapOf (ρ'.erase (M.arc d)) d)
      · have hst := (stays_insert_iff hd hi).1 (by rw [he]; exact h.right hs h₁ h₂)
        have hg := M.genus_nonseparating hd hi hst
        have hGe := M.region_eq_or_eq hd hi (G := G) (by rwa [he]) hc
        rw [← hst, or_self, he] at hGe
        rw [he] at hg
        rw [hc] at ihG
        rw [hGe]
        omega
      · have hg := M.genus_eq_of_ne hd hi (G := G) (by rwa [he]) hc
        rw [he] at hg
        omega

open Classical in
/-- Membership in the fibre over a region. -/
theorem mem_fiber {R R' : M.Region} : R' ∈ M.fiber ρ ρ' R ↔
    ∃ G, M.IsGap ρ' G ∧ M.region ρ (M.proj ρ G) = R ∧ M.region ρ' G = R' := by
  simp [fiber, mem_gaps, and_assoc]

open Classical in
/-- The genera of the pieces: `∑ (g' - 1)` over a fibre loses at most one for each arc. -/
theorem genus_fiber_bound (hs : M.IsSystem ρ') (hsub : ρ ⊆ ρ') (hG : M.IsGap ρ G) :
    (M.genus ρ (M.region ρ G) : ℤ) - 1 ≤
      ∑ R' ∈ M.fiber ρ ρ' (M.region ρ G), ((M.genus ρ' R' : ℤ) - 1) + (ρ' \ ρ).card := by
  induction ρ' using Finset.strongInduction with
  | _ ρ' ih =>
    rcases eq_or_ne ρ ρ' with rfl | hne
    · have : M.fiber ρ ρ (M.region ρ G) = {M.region ρ G} := by
        refine eq_singleton_iff_unique_mem.2 ⟨mem_fiber.2 ⟨G, hG, by rw [proj_self hG], rfl⟩,
          fun R' hR' => ?_⟩
        obtain ⟨H, hH, he, rfl⟩ := mem_fiber.1 hR'
        rwa [proj_self hH] at he
      simp [this]
    · obtain ⟨w, hw, hwn⟩ := exists_of_ssubset (hsub.ssubset_of_ne hne)
      obtain ⟨d, rfl⟩ := M.arc_surjective w
      set ρ₀ := ρ'.erase (M.arc d) with hρ₀
      have h₁ : ρ ⊆ ρ₀ := subset_erase.2 ⟨hsub, hwn⟩
      have h₂ : ρ₀ ⊆ ρ' := erase_subset _ _
      have hd : M.arc d ∉ ρ₀ := notMem_erase _ _
      have he : insert (M.arc d) ρ₀ = ρ' := insert_erase hw
      have hi : M.IsSystem (insert (M.arc d) ρ₀) := by rwa [he]
      have ihG := ih _ (erase_ssubset hw) (hs.mono h₂) h₁
      have hcard : (ρ₀ \ ρ).card + 1 = (ρ' \ ρ).card := by
        rw [hρ₀, erase_sdiff_comm, card_erase_add_one (mem_sdiff.2 ⟨hw, hwn⟩)]
      set F₀ := M.fiber ρ ρ₀ (M.region ρ G)
      set F := M.fiber ρ ρ' (M.region ρ G)
      set R₀ := M.region ρ₀ (M.gapOf ρ₀ d) with hR₀
      -- the map from new regions to old ones
      let down : M.Region → M.Region := fun R' =>
        if h : ∃ H, M.IsGap ρ' H ∧ M.region ρ' H = R' then M.region ρ₀ (M.proj ρ₀ h.choose) else R'
      have hdown : ∀ H, M.IsGap ρ' H → down (M.region ρ' H) = M.region ρ₀ (M.proj ρ₀ H) := by
        intro H hH
        have h : ∃ K, M.IsGap ρ' K ∧ M.region ρ' K = M.region ρ' H := ⟨H, hH, rfl⟩
        simp only [down, dif_pos h]
        exact M.proj_region hs h₂ h.choose_spec.1 hH h.choose_spec.2
      have hmaps : ∀ R' ∈ F, down R' ∈ F₀ := fun R' hR' => by
        obtain ⟨H, hH, hp, rfl⟩ := mem_fiber.1 hR'
        rw [hdown H hH]
        exact mem_fiber.2 ⟨_, isGap_proj hH h₂, by rwa [proj_proj h₁], rfl⟩
      have key : ∀ R ∈ F₀, ((M.genus ρ₀ R : ℤ) - 1) ≤
          ∑ R' ∈ F.filter (fun R' => down R' = R), ((M.genus ρ' R' : ℤ) - 1) +
            (if R = R₀ then 1 else 0) := by
        intro R hR
        obtain ⟨K, hK, hKp, rfl⟩ := mem_fiber.1 hR
        obtain ⟨H, hH, rfl⟩ := exists_proj_eq hK h₂
        rw [proj_proj h₁] at hKp
        by_cases hc : M.region ρ₀ (M.proj ρ₀ H) = R₀
        · rw [if_pos hc, hc]
          have hmem : M.arc d ∈ ρ' := hw
          set A := M.region ρ' (M.gapOf ρ' d)
          set B := M.region ρ' (M.gapAbove ρ' d)
          have hpA : M.region ρ (M.proj ρ (M.gapOf ρ' d)) = M.region ρ G := by
            have := M.proj_region (hs.mono h₂) h₁ (isGap_gapOf _ d) (isGap_proj hH h₂) hc.symm
            rw [proj_gapOf h₁, proj_proj h₁, hKp] at this
            rw [proj_gapOf hsub, this]
          have hA : A ∈ F.filter (fun R' => down R' = R₀) := by
            refine mem_filter.2 ⟨mem_fiber.2 ⟨_, isGap_gapOf _ _, hpA, rfl⟩, ?_⟩
            rw [hdown _ (isGap_gapOf _ _), proj_gapOf h₂]
          have hB : B ∈ F.filter (fun R' => down R' = R₀) := by
            refine mem_filter.2 ⟨mem_fiber.2 ⟨_, isGap_gapAbove hmem, ?_, rfl⟩, ?_⟩
            · rw [proj_gapAbove_of_notMem hsub hwn, ← proj_gapOf hsub]
              exact hpA
            · rw [hdown _ (isGap_gapAbove hmem), proj_gapAbove_of_notMem h₂ hd]
          have hall : F.filter (fun R' => down R' = R₀) ⊆ {A, B} := fun R' hR' => by
            rw [mem_filter] at hR'
            obtain ⟨K, hK, -, rfl⟩ := mem_fiber.1 hR'.1
            have h' := hR'.2
            rw [hdown K hK] at h'
            have := M.region_eq_or_eq hd hi (G := K) (by rwa [he]) h'
            rw [he] at this
            rcases this with h | h <;> simp [h, A, B]
          by_cases hAB : A = B
          · have hst := M.genus_nonseparating hd hi (by rw [he]; exact hAB)
            rw [he] at hst
            rw [show F.filter (fun R' => down R' = R₀) = {A} from
              Subset.antisymm (by simpa [← hAB] using hall) (by simpa using hA), sum_singleton]
            simp only [A, R₀] at hst ⊢
            omega
          · have hst := M.genus_separating hd hi (by rw [he]; exact hAB)
            rw [he] at hst
            rw [Subset.antisymm hall (insert_subset hA (singleton_subset_iff.2 hB)),
              sum_pair hAB]
            simp only [A, B, R₀] at hst ⊢
            omega
        · rw [if_neg hc, add_zero]
          have hg := M.genus_eq_of_ne hd hi (G := H) (by rwa [he]) hc
          rw [he] at hg
          rw [show F.filter (fun R' => down R' = M.region ρ₀ (M.proj ρ₀ H)) = {M.region ρ' H} from
            eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_fiber.2 ⟨H, hH, hKp, rfl⟩,
              hdown H hH⟩, fun R' hR' => by
                rw [mem_filter] at hR'
                obtain ⟨K, hK, -, rfl⟩ := mem_fiber.1 hR'.1
                have h' := hR'.2
                rw [hdown K hK] at h'
                have := M.region_eq_of_ne hd hi (G := K) (H := H) (by rwa [he]) (by rwa [he]) h'
                  (h'.symm ▸ hc)
                rwa [he] at this⟩, sum_singleton, hg]
      have hsum := sum_le_sum key
      rw [sum_add_distrib, sum_fiberwise_of_maps_to hmaps, Finset.sum_ite_eq' F₀ R₀] at hsum
      have h01 : (if R₀ ∈ F₀ then (1 : ℤ) else 0) ≤ 1 := by split <;> norm_num
      have hcard' : ((ρ₀ \ ρ).card : ℤ) + 1 = (ρ' \ ρ).card := by exact_mod_cast hcard
      linarith

open Classical in
/-- If all new arcs lie in one region, each of its pieces is a side of one of them. -/
theorem exists_side (hs : M.IsSystem ρ') (hsub : ρ ⊂ ρ') (hG : M.IsGap ρ' G)
    (hin : ∀ d, M.arc d ∈ ρ' → M.arc d ∉ ρ →
      M.region ρ (M.gapOf ρ d) = M.region ρ (M.proj ρ G)) :
    ∃ d, M.arc d ∈ ρ' ∧ M.arc d ∉ ρ ∧ M.region ρ' G = M.region ρ' (M.gapOf ρ' d) := by
  induction ρ' using Finset.strongInduction generalizing G with
  | _ ρ' ih =>
    obtain ⟨w, hw, hwn⟩ := exists_of_ssubset hsub
    obtain ⟨d, rfl⟩ := M.arc_surjective w
    have h₁ : ρ ⊆ ρ'.erase (M.arc d) := subset_erase.2 ⟨hsub.subset, hwn⟩
    have h₂ : ρ'.erase (M.arc d) ⊆ ρ' := erase_subset _ _
    have hd : M.arc d ∉ ρ'.erase (M.arc d) := notMem_erase _ _
    have he : insert (M.arc d) (ρ'.erase (M.arc d)) = ρ' := insert_erase hw
    have hi : M.IsSystem (insert (M.arc d) (ρ'.erase (M.arc d))) := by rwa [he]
    by_cases hc : M.region (ρ'.erase (M.arc d)) (M.proj (ρ'.erase (M.arc d)) G) =
        M.region (ρ'.erase (M.arc d)) (M.gapOf (ρ'.erase (M.arc d)) d)
    · have := M.region_eq_or_eq hd hi (G := G) (by rwa [he]) hc
      rw [he] at this
      rcases this with h | h
      · exact ⟨d, hw, hwn, h⟩
      · exact ⟨M.rev d, by rwa [M.arc_rev], by rwa [M.arc_rev],
          by rw [h, M.region_gapAbove hw hs]⟩
    · rcases eq_or_ne ρ (ρ'.erase (M.arc d)) with heq | hne
      · rw [← heq] at hc
        exact absurd (hin d hw hwn).symm hc
      · obtain ⟨e, he', hen, hre⟩ := ih _ (erase_ssubset hw) (hs.mono h₂)
          (h₁.ssubset_of_ne hne) (isGap_proj hG h₂)
          (fun f hf hfn => by rw [proj_proj h₁]; exact hin f (h₂ hf) hfn)
        refine ⟨e, h₂ he', hen, ?_⟩
        have := M.region_eq_of_ne hd hi (G := G) (H := M.gapOf ρ' e) (by rwa [he])
          (by rw [he]; exact isGap_gapOf _ _) (by rw [proj_gapOf h₂]; exact hre) hc
        rwa [he] at this

end ArcModel

end StableMappingClass.Connectivity
