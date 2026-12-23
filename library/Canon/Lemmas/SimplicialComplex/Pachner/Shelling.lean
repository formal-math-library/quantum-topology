/-
Shellings give chains of exchanges.
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Chains
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.PiLex
import Mathlib.SetTheory.Cardinal.Order

/-!
# Shellings give chains of exchanges

A shelling of a region is a linear order of its facets, each facet `F i` split into the part
`R i`, which decides the faces shared with earlier facets, and the rest, which decides those
shared with later facets or with the boundary `Bd` of the region. When the region, joined with a
complex `W`, is the closed star of the interior of the region in `K`, processing the facets in
order turns it into the cone on the boundary by one exchange for each facet.

* `Pachner.IsShelling.chain`: that chain.
* `Pachner.exists_isShelling_join`: a join of boundaries of simplices has such an order.
* `Pachner.chain_exchange_singleton_of_join`: starring a face whose link is a join of boundaries
  of simplices is a chain of bistellar moves.
-/

open Finset

namespace Pachner

universe u

variable {V : Type u} [DecidableEq V] {ι : Type*} [LinearOrder ι]

/-- An order of facets with the split of each facet into the parts governing the faces shared
with earlier facets and those shared with later ones or with the boundary. -/
structure IsShelling (F R : ι → Finset V) (Bd : Set (Finset V)) : Prop where
  /-- The first part is part of the facet. -/
  subset : ∀ i, R i ⊆ F i
  /-- A face of a facet is in an earlier one exactly when it misses part of the first part. -/
  earlier : ∀ i g, g ⊆ F i → ((∃ j < i, g ⊆ F j) ↔ ¬R i ⊆ g)
  /-- A face of a facet is in a later one or in the boundary exactly when it misses part of the
  rest. -/
  later : ∀ i g, g ⊆ F i → ((g ∈ Bd ∨ ∃ j, i < j ∧ g ⊆ F j) ↔ ¬F i \ R i ⊆ g)

/-- The complex after the facets with indices in `S` have been replaced by cones at `v`. -/
def shellStage (F : ι → Finset V) (Bd W : Set (Finset V)) (U : Finset V) (v : V)
    (K : Set (Finset V)) (S : Finset ι) : Set (Finset V) :=
  {t | (v ∉ t ∧ t ∈ K ∧ ((∃ j ∈ S, t ∩ U ⊆ F j) → t ∩ U ∈ Bd ∨ ∃ j ∉ S, t ∩ U ⊆ F j)) ∨
    (v ∈ t ∧ (∃ j ∈ S, t ∩ U ⊆ F j) ∧ (t ∩ U ∈ Bd ∨ ∃ j ∉ S, t ∩ U ⊆ F j) ∧ t.erase v \ U ∈ W)}

omit [LinearOrder ι] in
/-- Membership in a stage. -/
theorem mem_shellStage {F : ι → Finset V} {Bd W : Set (Finset V)} {U : Finset V} {v : V}
    {K : Set (Finset V)} {S : Finset ι} {t : Finset V} :
    t ∈ shellStage F Bd W U v K S ↔
      (v ∉ t ∧ t ∈ K ∧ ((∃ j ∈ S, t ∩ U ⊆ F j) → t ∩ U ∈ Bd ∨ ∃ j ∉ S, t ∩ U ⊆ F j)) ∨
      (v ∈ t ∧ (∃ j ∈ S, t ∩ U ⊆ F j) ∧ (t ∩ U ∈ Bd ∨ ∃ j ∉ S, t ∩ U ⊆ F j) ∧
        t.erase v \ U ∈ W) :=
  Iff.rfl

/-- A region in a complex on which a shelling acts. -/
structure IsShelledRegion (F R : ι → Finset V) (Bd W : Set (Finset V)) (U : Finset V) (v : V)
    (K : Set (Finset V)) : Prop where
  /-- The order is a shelling. -/
  isShelling : IsShelling F R Bd
  /-- The ambient complex is finite. -/
  isFiniteComplex : IsFiniteComplex K
  /-- So is the complex joined to the region. -/
  isFiniteComplex_outer : IsFiniteComplex W
  /-- The facets lie in the vertex set of the region. -/
  subset : ∀ i, F i ⊆ U
  /-- The empty face is on the boundary. -/
  empty_mem : ∅ ∈ Bd
  /-- The boundary is downward closed. -/
  mem_of_subset : ∀ s ∈ Bd, ∀ t ⊆ s, t ∈ Bd
  /-- The outer complex has no vertex of the region. -/
  disjoint : ∀ w ∈ W, Disjoint U w
  /-- The new vertex is no vertex of the complex. -/
  fresh : ∀ t ∈ K, v ∉ t
  /-- The new vertex is none of the region. -/
  fresh_region : v ∉ U
  /-- The faces containing an inner face of the region are those of the join of the region and
  the outer complex. -/
  mem_iff : ∀ t g, g ⊆ t ∩ U → g ∉ Bd → (∃ i, g ⊆ F i) →
    (t ∈ K ↔ (∃ i, t ∩ U ⊆ F i) ∧ t \ U ∈ W)

namespace IsShelledRegion

variable {F R : ι → Finset V} {Bd W : Set (Finset V)} {U : Finset V} {v : V}
  {K : Set (Finset V)}

/-- A facet is no face of the boundary. -/
theorem notMem_boundary (h : IsShelledRegion F R Bd W U v K) (i : ι) : F i \ R i ∉ Bd := fun hb =>
  (h.isShelling.later i _ sdiff_subset).1 (Or.inl hb) subset_rfl

/-- A facet with a face of the outer complex is a face. -/
theorem facet_union_mem (h : IsShelledRegion F R Bd W U v K) (i : ι) {w : Finset V} (hw : w ∈ W) :
    F i ∪ w ∈ K := by
  have e1 : (F i ∪ w) ∩ U = F i := by
    rw [union_inter_distrib_right, inter_eq_left.2 (h.subset i),
      disjoint_iff_inter_eq_empty.1 (h.disjoint w hw).symm, union_empty]
  have e2 : (F i ∪ w) \ U = w := by
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 (h.subset i), empty_union,
      sdiff_eq_self_of_disjoint (h.disjoint w hw).symm]
  refine (h.mem_iff _ (F i \ R i) ?_ (h.notMem_boundary i) ⟨i, sdiff_subset⟩).2 ⟨⟨i, ?_⟩, ?_⟩
  · rw [e1]; exact sdiff_subset
  · rw [e1]
  · rw [e2]; exact hw

/-- The new vertex is in no facet and in no face of the outer complex joined to one. -/
theorem notMem (h : IsShelledRegion F R Bd W U v K) (i : ι) : v ∉ F i :=
  fun hv => h.fresh_region (h.subset i hv)

/-- A stage is a finite complex. -/
theorem isFiniteComplex_shellStage (h : IsShelledRegion F R Bd W U v K) (S : Finset ι) :
    IsFiniteComplex (shellStage F Bd W U v K S) where
  empty_mem := Or.inl ⟨notMem_empty v, h.isFiniteComplex.empty_mem, fun _ => Or.inl
    (by rw [empty_inter]; exact h.empty_mem)⟩
  mem_of_subset := by
    intro t t' ht hts
    have hmono : t' ∩ U ⊆ t ∩ U := inter_subset_inter_right hts
    have hfront : t ∩ U ∈ Bd ∨ (∃ j ∉ S, t ∩ U ⊆ F j) →
        t' ∩ U ∈ Bd ∨ ∃ j ∉ S, t' ∩ U ⊆ F j := fun hf =>
      hf.imp (h.mem_of_subset _ · _ hmono) fun ⟨j, hj, hs⟩ => ⟨j, hj, hmono.trans hs⟩
    rcases ht with ⟨hv, htK, hc⟩ | ⟨hv, ⟨m, hm, hmF⟩, hf, hw⟩
    · refine Or.inl ⟨fun hv' => hv (hts hv'), h.isFiniteComplex.mem_of_subset htK hts, ?_⟩
      rintro ⟨j, hj, hjF⟩
      by_cases hb : t' ∩ U ∈ Bd
      · exact Or.inl hb
      obtain ⟨⟨m, hm⟩, -⟩ := (h.mem_iff t _ hmono hb ⟨j, hjF⟩).1 htK
      by_cases hmS : m ∈ S
      · exact hfront (hc ⟨m, hmS, hm⟩)
      · exact Or.inr ⟨m, hmS, hmono.trans hm⟩
    · by_cases hv' : v ∈ t'
      · exact Or.inr ⟨hv', ⟨m, hm, hmono.trans hmF⟩, hfront hf,
          h.isFiniteComplex_outer.mem_of_subset hw
            (sdiff_subset_sdiff (erase_subset_erase v hts) subset_rfl)⟩
      · refine Or.inl ⟨hv', h.isFiniteComplex.mem_of_subset (h.facet_union_mem m hw) ?_,
          fun _ => hfront hf⟩
        intro x hx
        by_cases hxU : x ∈ U
        · exact mem_union_left _ (hmF (mem_inter.2 ⟨hts hx, hxU⟩))
        · exact mem_union_right _ (mem_sdiff.2
            ⟨mem_erase.2 ⟨fun e => hv' (e ▸ hx), hts hx⟩, hxU⟩)
  bounded := by
    obtain ⟨U₁, h₁⟩ := h.isFiniteComplex.bounded
    obtain ⟨U₂, h₂⟩ := h.isFiniteComplex_outer.bounded
    refine ⟨insert v (U ∪ U₁ ∪ U₂), fun t ht x hx => ?_⟩
    rcases ht with ⟨-, htK, -⟩ | ⟨-, -, -, hw⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (h₁ t htK hx)))
    · by_cases hxv : x = v
      · exact hxv ▸ mem_insert_self _ _
      by_cases hxU : x ∈ U
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ hxU))
      · exact mem_insert_of_mem (mem_union_right _
          (h₂ _ hw (mem_sdiff.2 ⟨mem_erase.2 ⟨hxv, hx⟩, hxU⟩)))

/-- The faces of a stage containing the rest of the next facet. -/
theorem union_sdiff_mem_shellStage_iff (h : IsShelledRegion F R Bd W U v K) {i : ι}
    {S : Finset ι} (hS : ∀ j, j ∈ S ↔ j < i) (t : Finset V) :
    (F i \ R i) ∪ t \ insert v (R i) ∈ shellStage F Bd W U v K S ↔
      t ∩ U ⊆ F i ∧ t.erase v \ U ∈ W := by
  set A := F i \ R i
  set s := A ∪ t \ insert v (R i) with hs
  have hAU : A ⊆ U := sdiff_subset.trans (h.subset i)
  have hRU : R i ⊆ U := (h.isShelling.subset i).trans (h.subset i)
  have hvs : v ∉ s := by
    rw [hs, mem_union, not_or]
    exact ⟨fun hv => h.fresh_region (hAU hv), fun hv => (mem_sdiff.1 hv).2 (mem_insert_self _ _)⟩
  have hA : A ⊆ s ∩ U := subset_inter subset_union_left hAU
  have e : s \ U = t.erase v \ U := by
    ext x
    have h1 : x ∈ A → x ∈ U := fun hx => hAU hx
    have h2 : x ∈ R i → x ∈ U := fun hx => hRU hx
    simp only [hs, mem_sdiff, mem_union, mem_insert, mem_erase]
    tauto
  have hiS : i ∉ S := fun hi => lt_irrefl i ((hS i).1 hi)
  constructor
  · rintro (⟨-, hsK, hc⟩ | ⟨hv, -⟩)
    · obtain ⟨⟨m, hm⟩, hw⟩ :=
        (h.mem_iff s A hA (h.notMem_boundary i) ⟨i, sdiff_subset⟩).1 hsK
      have hsF : s ∩ U ⊆ F i := by
        have key : ∀ j, j ∉ S → s ∩ U ⊆ F j → s ∩ U ⊆ F i := by
          intro j hj hjF
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · exact absurd ((hS j).2 hlt) hj
          · exact hjF
          · exact absurd subset_rfl ((h.isShelling.later i A sdiff_subset).1
              (Or.inr ⟨j, hgt, hA.trans hjF⟩))
        by_cases hmS : m ∈ S
        · rcases hc ⟨m, hmS, hm⟩ with hb | ⟨j, hj, hjF⟩
          · exact absurd (h.mem_of_subset _ hb A hA) (h.notMem_boundary i)
          · exact key j hj hjF
        · exact key m hmS hm
      refine ⟨fun x hx => ?_, e ▸ hw⟩
      obtain ⟨hxt, hxU⟩ := mem_inter.1 hx
      by_cases hxR : x ∈ R i
      · exact h.isShelling.subset i hxR
      refine hsF (mem_inter.2 ⟨mem_union_right _ (mem_sdiff.2 ⟨hxt, ?_⟩), hxU⟩)
      rw [mem_insert, not_or]
      exact ⟨fun e => h.fresh_region (e ▸ hxU), hxR⟩
    · exact absurd hv hvs
  · rintro ⟨hx, hw⟩
    have hsU : s ∩ U ⊆ F i := by
      rw [hs, union_inter_distrib_right, union_subset_iff]
      exact ⟨inter_subset_left.trans sdiff_subset,
        (inter_subset_inter_right sdiff_subset).trans hx⟩
    refine Or.inl ⟨hvs, h.isFiniteComplex.mem_of_subset (h.facet_union_mem i hw) ?_,
      fun _ => Or.inr ⟨i, hiS, hsU⟩⟩
    intro x hx
    by_cases hxU : x ∈ U
    · exact mem_union_left _ (hsU (mem_inter.2 ⟨hx, hxU⟩))
    · exact mem_union_right _ (e ▸ mem_sdiff.2 ⟨hx, hxU⟩)

/-- One facet is processed by one exchange. -/
theorem isExchange_shellStage (h : IsShelledRegion F R Bd W U v K) {i : ι} {S : Finset ι}
    (hS : ∀ j, j ∈ S ↔ j < i) :
    IsExchange (shellStage F Bd W U v K S) (F i \ R i) (insert v (R i)) where
  nonempty_left := nonempty_iff_ne_empty.2 fun e => h.notMem_boundary i (e ▸ h.empty_mem)
  nonempty_right := insert_nonempty _ _
  disjoint := disjoint_insert_right.2
    ⟨fun hv => h.notMem i (mem_sdiff.1 hv).1, sdiff_disjoint⟩
  mem := by
    have := (h.union_sdiff_mem_shellStage_iff hS ∅).2
      ⟨by rw [empty_inter]; exact empty_subset _, by simp [h.isFiniteComplex_outer.empty_mem]⟩
    simpa using this
  not_mem := by
    rintro (⟨hv, -⟩ | ⟨-, ⟨j, hj, hjF⟩, -⟩)
    · exact hv (mem_insert_self _ _)
    · refine (h.isShelling.earlier i (R i) (h.isShelling.subset i)).1 ⟨j, (hS j).1 hj, ?_⟩
        subset_rfl
      exact fun x hx => hjF (mem_inter.2
        ⟨mem_insert_of_mem hx, h.subset i (h.isShelling.subset i hx)⟩)
  union_mem t ht hQ hm := by
    obtain ⟨hx, hw⟩ := (h.union_sdiff_mem_shellStage_iff hS t).1 hm
    have hAU : F i \ R i ⊆ U := sdiff_subset.trans (h.subset i)
    have hxA : (F i \ R i ∪ t) ∩ U ⊆ F i := by
      rw [union_inter_distrib_right, union_subset_iff]
      exact ⟨inter_subset_left.trans sdiff_subset, hx⟩
    have hiS : i ∉ S := fun hi => lt_irrefl i ((hS i).1 hi)
    have hvA : v ∉ F i \ R i := fun hv => h.fresh_region (hAU hv)
    have e : (F i \ R i ∪ t).erase v \ U = t.erase v \ U := by
      ext x
      have h1 : x ∈ F i → x ∈ U := fun hx => h.subset i hx
      simp only [mem_sdiff, mem_union, mem_erase]
      tauto
    by_cases hvt : v ∈ t
    · refine Or.inr ⟨mem_union_right _ hvt, ?_, Or.inr ⟨i, hiS, hxA⟩, e ▸ hw⟩
      have hR : ¬R i ⊆ (F i \ R i ∪ t) ∩ U := fun hs => hQ (insert_subset hvt fun x hx =>
        (mem_union.1 (mem_inter.1 (hs hx)).1).resolve_left fun hA => (mem_sdiff.1 hA).2 hx)
      obtain ⟨j, hj, hjF⟩ := (h.isShelling.earlier i _ hxA).2 hR
      exact ⟨j, (hS j).2 hj, hjF⟩
    · refine Or.inl ⟨fun hv => (mem_union.1 hv).elim hvA hvt, ?_, fun _ => Or.inr ⟨i, hiS, hxA⟩⟩
      refine h.isFiniteComplex.mem_of_subset (h.facet_union_mem i hw) fun x hx' => ?_
      by_cases hxU : x ∈ U
      · exact mem_union_left _ (hxA (mem_inter.2 ⟨hx', hxU⟩))
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_erase.2 ⟨fun e => hvt
          ((mem_union.1 (e ▸ hx' : v ∈ _)).resolve_left hvA),
          (mem_union.1 hx').resolve_left fun hA => hxU (hAU hA)⟩, hxU⟩)

/-- The exchange leads to the next stage. -/
theorem exchange_shellStage (h : IsShelledRegion F R Bd W U v K) {i : ι} {S : Finset ι}
    (hS : ∀ j, j ∈ S ↔ j < i) :
    exchange (shellStage F Bd W U v K S) (F i \ R i) (insert v (R i)) =
      shellStage F Bd W U v K (insert i S) := by
  ext t
  rw [mem_exchange, h.union_sdiff_mem_shellStage_iff hS, mem_shellStage, mem_shellStage]
  have hiS : i ∉ S := fun hi => lt_irrefl i ((hS i).1 hi)
  have hAU : F i \ R i ⊆ U := sdiff_subset.trans (h.subset i)
  have eA : F i \ R i ⊆ t ↔ F i \ R i ⊆ t ∩ U :=
    ⟨fun hA => subset_inter hA hAU, fun hA => hA.trans inter_subset_left⟩
  by_cases hx : t ∩ U ⊆ F i
  · have hfront : (t ∩ U ∈ Bd ∨ ∃ j ∉ insert i S, t ∩ U ⊆ F j) ↔ ¬F i \ R i ⊆ t := by
      rw [eA, ← h.isShelling.later i _ hx]
      refine or_congr_right (exists_congr fun j => and_congr_left' ?_)
      rw [mem_insert, not_or, hS, not_lt]
      exact ⟨fun hj => lt_of_le_of_ne hj.2 (Ne.symm hj.1), fun hj => ⟨hj.ne', hj.le⟩⟩
    have hdone : ∃ j ∈ insert i S, t ∩ U ⊆ F j := ⟨i, mem_insert_self i S, hx⟩
    simp only [hx, true_and, hfront, hdone, forall_const]
    constructor
    · rintro ⟨hA, (⟨hv, htK, -⟩ | ⟨hv, -, -, hw⟩) | hw⟩
      · exact Or.inl ⟨hv, htK, hA⟩
      · exact Or.inr ⟨hv, hA, hw⟩
      · by_cases hv : v ∈ t
        · exact Or.inr ⟨hv, hA, hw⟩
        · refine Or.inl ⟨hv, h.isFiniteComplex.mem_of_subset (h.facet_union_mem i hw) ?_, hA⟩
          intro x hxt
          by_cases hxU : x ∈ U
          · exact mem_union_left _ (hx (mem_inter.2 ⟨hxt, hxU⟩))
          · exact mem_union_right _ (mem_sdiff.2
              ⟨mem_erase.2 ⟨fun e => hv (e ▸ hxt), hxt⟩, hxU⟩)
    · rintro (⟨hv, htK, hA⟩ | ⟨-, hA, hw⟩)
      · exact ⟨hA, Or.inl (Or.inl ⟨hv, htK, fun _ => Or.inr ⟨i, hiS, hx⟩⟩)⟩
      · exact ⟨hA, Or.inr hw⟩
  · have hdone : (∃ j ∈ insert i S, t ∩ U ⊆ F j) ↔ ∃ j ∈ S, t ∩ U ⊆ F j :=
      ⟨fun ⟨j, hj, hjF⟩ => ⟨j, (mem_insert.1 hj).resolve_left fun e => hx (e ▸ hjF), hjF⟩,
        fun ⟨j, hj, hjF⟩ => ⟨j, mem_insert_of_mem hj, hjF⟩⟩
    have hfront : (∃ j ∉ insert i S, t ∩ U ⊆ F j) ↔ ∃ j ∉ S, t ∩ U ⊆ F j :=
      ⟨fun ⟨j, hj, hjF⟩ => ⟨j, fun h' => hj (mem_insert_of_mem h'), hjF⟩,
        fun ⟨j, hj, hjF⟩ => ⟨j, fun h' => hj ((mem_insert.1 h').resolve_left
          fun e => hx (e ▸ hjF)), hjF⟩⟩
    simp only [hdone, hfront, hx, false_and, or_false]
    refine ⟨fun hh => hh.2, fun ht => ⟨fun hA => ?_, ht⟩⟩
    refine hx ((h.union_sdiff_mem_shellStage_iff hS t).1 ?_).1
    refine (h.isFiniteComplex_shellStage S).mem_of_subset (mem_shellStage.2 ht) ?_
    exact union_subset hA sdiff_subset

end IsShelledRegion

/-- Processing a shelled region facet by facet turns it into the cone on its boundary. -/
theorem IsShelledRegion.chain [Fintype ι] {F R : ι → Finset V} {Bd W : Set (Finset V)}
    {U : Finset V} {v : V} {K : Set (Finset V)} (h : IsShelledRegion F R Bd W U v K)
    {D : Option ℕ} (hD : ∀ d ∈ D, W = {∅} ∧ ∀ i, (F i).card = d) :
    Chain D K {t | (v ∉ t ∧ t ∈ K ∧ ((∃ i, t ∩ U ⊆ F i) → t ∩ U ∈ Bd)) ∨
      (v ∈ t ∧ (∃ i, t ∩ U ⊆ F i) ∧ t ∩ U ∈ Bd ∧ t.erase v \ U ∈ W)} := by
  have key : ∀ S : Finset ι, (∀ i ∈ S, ∀ j < i, j ∈ S) →
      Chain D K (shellStage F Bd W U v K S) := by
    intro S
    induction S using Finset.induction_on_max with
    | empty =>
      intro _
      have e : shellStage F Bd W U v K ∅ = K := by
        ext t
        simp only [mem_shellStage, notMem_empty, false_and, exists_false, IsEmpty.forall_iff,
          and_true, and_false, or_false, and_iff_right_iff_imp]
        exact h.fresh t
      rw [e]
      exact .refl
    | insert a s ha ih =>
      intro hlow
      have hS : ∀ j, j ∈ s ↔ j < a := fun j => ⟨ha j, fun hj =>
        (mem_insert.1 (hlow a (mem_insert_self a s) j hj)).resolve_left hj.ne⟩
      refine (ih fun i hi j hj => (hS j).2 (hj.trans (ha i hi))).trans ?_
      rw [← h.exchange_shellStage hS]
      refine Chain.of_exchange (h.isFiniteComplex_shellStage s) (h.isExchange_shellStage hS) ?_
      intro d hd
      obtain ⟨rfl, hcard⟩ := hD d hd
      refine ⟨?_, fun w hAw hQw hm => ?_⟩
      · rw [card_insert_of_notMem fun hv => h.notMem a (h.isShelling.subset a hv),
          ← Nat.add_assoc, card_sdiff_add_card_eq_card (h.isShelling.subset a), hcard]
      · rw [← sdiff_eq_self_of_disjoint hQw.symm, h.union_sdiff_mem_shellStage_iff hS] at hm
        rw [disjoint_insert_left] at hQw
        rw [erase_eq_of_notMem hQw.1, Set.mem_singleton_iff, sdiff_eq_empty_iff_subset] at hm
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have hxF := hm.1 (mem_inter.2 ⟨hx, hm.2 hx⟩)
        exact disjoint_left.1 hAw (mem_sdiff.2 ⟨hxF, fun hR => disjoint_left.1 hQw.2 hR hx⟩) hx
  have := key univ fun _ _ j _ => mem_univ j
  convert this using 1
  ext t
  simp [mem_shellStage]

/-- The join of the boundaries of disjoint simplices has a shelling without boundary. -/
theorem exists_isShelling_join (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) :
    ∃ (κ : Type u) (_ : LinearOrder κ) (_ : Fintype κ) (F R : κ → Finset V),
      IsShelling F R ∅ ∧ (∀ g, (∃ i, g ⊆ F i) ↔ g ⊆ P.biUnion id ∧ ∀ p ∈ P, ¬p ⊆ g) ∧
      ∀ i, (F i).card + P.card = (P.biUnion id).card := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let e := P.equivFin.symm
  let U := P.biUnion id
  have hp : ∀ k, ∀ x ∈ (e k).1, x ∈ U := fun k x hx => mem_biUnion.2 ⟨_, (e k).2, hx⟩
  have huniq : ∀ {k m : Fin P.card} {x : V}, x ∈ (e k).1 → x ∈ (e m).1 → k = m := by
    intro k m x hk hm
    by_contra hkm
    exact disjoint_left.1 (hdisj (e k).2 (e m).2 fun h => hkm (e.injective (Subtype.ext h))) hk hm
  have hU : ∀ x ∈ U, ∃ k, x ∈ (e k).1 := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
    exact ⟨e.symm ⟨p, hp⟩, by rwa [Equiv.apply_symm_apply]⟩
  let κ := Lex ((k : Fin P.card) → {x // x ∈ (e k).1})
  have : Fintype κ := Fintype.ofEquiv _ (toLex (α := (k : Fin P.card) → {x // x ∈ (e k).1}))
  let F : κ → Finset V := fun c => U \ univ.image fun k => ((ofLex c) k).1
  let R : κ → Finset V := fun c => univ.biUnion fun k => (e k).1.filter (· < ((ofLex c) k).1)
  have hF : ∀ (c : κ) {k : Fin P.card} {x : V}, x ∈ (e k).1 →
      (x ∈ F c ↔ x ≠ ((ofLex c) k).1) := by
    intro c k x hx
    simp only [F, mem_sdiff, mem_image, mem_univ, true_and, not_exists]
    refine ⟨fun h hc => h.2 k hc.symm, fun h => ⟨hp k x hx, fun m hm => h ?_⟩⟩
    obtain rfl := huniq hx (hm ▸ ((ofLex c) m).2)
    exact hm.symm
  have hR : ∀ (c : κ) {k : Fin P.card} {x : V}, x ∈ (e k).1 →
      (x ∈ R c ↔ x < ((ofLex c) k).1) := by
    intro c k x hx
    simp only [R, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨m, hm, h⟩ => huniq hm hx ▸ h, fun h => ⟨k, hx, h⟩⟩
  have hupd : ∀ (c : κ) (g : Finset V), g ⊆ F c → ∀ {k : Fin P.card} (x : V) (hx : x ∈ (e k).1),
      x ∉ g → g ⊆ F (toLex (Function.update (ofLex c) k ⟨x, hx⟩)) := by
    intro c g hg k x hx hxg y hy
    obtain ⟨m, hm⟩ := hU y (mem_sdiff.1 (hg hy)).1
    rw [hF _ hm, ofLex_toLex]
    obtain rfl | hmk := eq_or_ne m k
    · rw [Function.update_self]
      intro h
      rw [show y = x from h] at hy
      exact hxg hy
    · rw [Function.update_of_ne hmk]
      exact (hF c hm).1 (hg hy)
  refine ⟨κ, inferInstance, inferInstance, F, R, ⟨fun c x hx => ?_, fun c g hg => ?_,
    fun c g hg => ?_⟩, fun g => ?_, fun c => ?_⟩
  · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hx
    obtain ⟨hk, hlt⟩ := mem_filter.1 hk
    exact (hF c hk).2 hlt.ne
  · constructor
    · rintro ⟨j, ⟨k, -, hlt⟩, hj⟩ hs
      have hjk : ((ofLex j) k).1 ∈ R c := (hR c ((ofLex j) k).2).2 hlt
      exact (hF j ((ofLex j) k).2).1 (hj (hs hjk)) rfl
    · intro hs
      obtain ⟨x, hxR, hxg⟩ := not_subset.1 hs
      obtain ⟨k, -, hk⟩ := mem_biUnion.1 hxR
      obtain ⟨hk, hlt⟩ := mem_filter.1 hk
      exact ⟨toLex (Function.update (ofLex c) k ⟨x, hk⟩),
        Pi.toLex_update_lt_self_iff.2 hlt, hupd c g hg x hk hxg⟩
  · simp only [Set.mem_empty_iff_false, false_or]
    constructor
    · rintro ⟨j, ⟨k, -, hlt⟩, hj⟩ hs
      refine (hF j ((ofLex j) k).2).1 (hj (hs (mem_sdiff.2 ⟨(hF c ((ofLex j) k).2).2 ?_, ?_⟩))) rfl
      · exact (Subtype.coe_lt_coe.2 hlt).ne'
      · rw [hR c ((ofLex j) k).2]
        exact not_lt.2 hlt.le
    · intro hs
      obtain ⟨x, hx, hxg⟩ := not_subset.1 hs
      obtain ⟨hxF, hxR⟩ := mem_sdiff.1 hx
      obtain ⟨k, hk⟩ := hU x (mem_sdiff.1 hxF).1
      have hlt : ((ofLex c) k).1 < x :=
        lt_of_le_of_ne (not_lt.1 ((hR c hk).not.1 hxR)) ((hF c hk).1 hxF).symm
      exact ⟨toLex (Function.update (ofLex c) k ⟨x, hk⟩),
        Pi.lt_toLex_update_self_iff.2 hlt, hupd c g hg x hk hxg⟩
  · constructor
    · rintro ⟨c, hc⟩
      refine ⟨hc.trans sdiff_subset, fun p hp hs => ?_⟩
      obtain ⟨k, hk⟩ := e.surjective ⟨p, hp⟩
      have hck : ((ofLex c) k).1 ∈ p := by
        exact (congrArg Subtype.val hk).subset ((ofLex c) k).2
      exact (hF c ((ofLex c) k).2).1 (hc (hs hck)) rfl
    · rintro ⟨hgU, hg⟩
      choose c hc hcg using fun k => not_subset.1 (hg _ (e k).2)
      refine ⟨toLex fun k => ⟨c k, hc k⟩, fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := hU x (hgU hx)
      rw [hF _ hk, ofLex_toLex]
      intro h
      rw [show x = c k from h] at hx
      exact hcg k hx
  · have himg : (univ.image fun k => ((ofLex c) k).1).card = P.card := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro k m h
      have hm := ((ofLex c) m).2
      rw [← show ((ofLex c) k).1 = ((ofLex c) m).1 from h] at hm
      exact huniq ((ofLex c) k).2 hm
    rw [← himg]
    exact card_sdiff_add_card_eq_card (image_subset_iff.2 fun k _ => hp k _ ((ofLex c) k).2)

/-- Starring a face whose link is a join of boundaries of simplices is a chain of bistellar
moves. -/
theorem chain_exchange_singleton_of_join {K : Set (Finset V)} (hK : IsFiniteComplex K)
    {B : Finset V} (hB : B.Nonempty) {P : Finset (Finset V)}
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) (hBP : Disjoint B (P.biUnion id))
    {D : ℕ} (hcard : B.card + (P.biUnion id).card = D + P.card)
    (hlink : ∀ t, Disjoint B t → (B ∪ t ∈ K ↔ t ⊆ P.biUnion id ∧ ∀ p ∈ P, ¬p ⊆ t))
    {a : V} (ha : ∀ t ∈ K, a ∉ t) (haB : a ∉ B ∪ P.biUnion id) :
    Chain (some D) K (exchange K B {a}) := by
  obtain ⟨κ, _, _, F, R, hsh, hcov, hFcard⟩ := exists_isShelling_join P hdisj
  set U := P.biUnion id
  have hFU : ∀ i, F i ⊆ U := fun i => ((hcov (F i)).1 ⟨i, subset_rfl⟩).1
  have hRB : ∀ i, Disjoint (R i) B := fun i =>
    (hBP.mono_right ((hsh.subset i).trans (hFU i))).symm
  have hFB : ∀ i, Disjoint (F i) B := fun i => (hBP.mono_right (hFU i)).symm
  have esd : ∀ g s : Finset V, g \ B ⊆ s ↔ g ⊆ B ∪ s := fun _ _ => sdiff_le_iff
  -- a set with `B` is covered exactly when it is a face
  have hcov' : ∀ t, t ⊆ B ∪ U → ((∃ i, t ⊆ B ∪ F i) ↔ B ∪ t \ B ∈ K) := by
    intro t ht
    rw [hlink _ disjoint_sdiff, ← hcov]
    exact exists_congr fun i => (esd t (F i)).symm
  have hmem : ∀ t, B ⊆ t → (t ∈ K ↔ t ⊆ B ∪ U ∧ ∃ i, t ⊆ B ∪ F i) := by
    intro t hBt
    have e : B ∪ t \ B = t := by rw [union_sdiff_self_eq_union, union_eq_right.2 hBt]
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := (hcov _).2 ((hlink _ disjoint_sdiff).1 (e.symm ▸ ht))
      exact ⟨((esd _ _).1 hi).trans (union_subset_union_right (hFU i)), i, (esd _ _).1 hi⟩
    · rintro ⟨ht, hc⟩
      exact e ▸ (hcov' t ht).1 hc
  have hreg : IsShelledRegion (fun i => B ∪ F i) R {g | ¬B ⊆ g} {∅} (B ∪ U) a K :=
    { isShelling :=
        { subset := fun i => (hsh.subset i).trans subset_union_right
          earlier := fun i g hg => by
            rw [← esd] at hg
            have h1 := hsh.earlier i _ hg
            simp only [← esd] at *
            rw [h1]
            exact not_congr ⟨fun h => h.trans sdiff_subset,
              fun h => subset_sdiff.2 ⟨h, hRB i⟩⟩
          later := fun i g hg => by
            rw [← esd] at hg
            have h1 := hsh.later i _ hg
            simp only [Set.mem_empty_iff_false, false_or] at h1
            simp only [Set.mem_ofPred_eq, ← esd] at *
            rw [h1, union_sdiff_distrib, sdiff_eq_self_of_disjoint (hRB i).symm,
              union_subset_iff, not_and_or]
            refine or_congr_right' fun hBg => not_congr ⟨fun h => h.trans sdiff_subset,
              fun h => subset_sdiff.2 ⟨h, (hFB i).mono_left sdiff_subset⟩⟩ }
      isFiniteComplex := hK
      isFiniteComplex_outer :=
        { empty_mem := rfl
          mem_of_subset := fun hs hts => subset_empty.1 (Set.mem_singleton_iff.1 hs ▸ hts)
          bounded := ⟨∅, fun _ ht => (Set.mem_singleton_iff.1 ht).subset⟩ }
      subset := fun i => union_subset_union_right (hFU i)
      empty_mem := fun h => hB.ne_empty (subset_empty.1 h)
      mem_of_subset := fun _ hs _ hts h => hs (h.trans hts)
      disjoint := fun w hw => by rw [Set.mem_singleton_iff.1 hw]; exact disjoint_empty_right _
      fresh := ha
      fresh_region := haB
      mem_iff := fun t g hg hgB _ => by
        have hBt : B ⊆ t := (not_not.1 hgB).trans (hg.trans inter_subset_left)
        rw [hmem t hBt, Set.mem_singleton_iff, sdiff_eq_empty_iff_subset, and_comm]
        exact ⟨fun ⟨⟨i, hi⟩, ht⟩ => ⟨⟨i, by rwa [inter_eq_left.2 ht]⟩, ht⟩,
          fun ⟨⟨i, hi⟩, ht⟩ => ⟨⟨i, by rwa [inter_eq_left.2 ht] at hi⟩, ht⟩⟩ }
  refine (hreg.chain (D := some D) fun d hd => ⟨rfl, fun i => ?_⟩).trans (Eq.subst ?_ .refl)
  · obtain rfl := Option.mem_some.1 hd
    rw [card_union_of_disjoint (hFB i).symm]
    have := hFcard i
    omega
  symm
  ext t
  have eB : B ⊆ t ↔ B ⊆ t ∩ (B ∪ U) :=
    ⟨fun h => subset_inter h subset_union_left, fun h => h.trans inter_subset_left⟩
  simp only [Set.mem_ofPred_eq, mem_exchange, ← eB, Set.mem_singleton_iff,
    sdiff_eq_empty_iff_subset]
  by_cases hat : a ∈ t
  · have hat' : t ∉ K := fun h => ha t h hat
    simp only [hat, hat', not_true_eq_false, false_and, false_or, true_and,
      sdiff_singleton_eq_erase]
    have e1 : t ∩ (B ∪ U) ⊆ t.erase a := fun x hx =>
      mem_erase.2 ⟨fun e => haB (e ▸ (mem_inter.1 hx).2), (mem_inter.1 hx).1⟩
    constructor
    · rintro ⟨hBt, hm⟩
      obtain ⟨hsub, i, hi⟩ := (hmem _ subset_union_left).1 hm
      exact ⟨⟨i, e1.trans (subset_union_right.trans hi)⟩, hBt, subset_union_right.trans hsub⟩
    · rintro ⟨⟨i, hi⟩, hBt, hw⟩
      refine ⟨hBt, (hmem _ subset_union_left).2 ⟨union_subset subset_union_left hw, i,
        union_subset subset_union_left fun x hx => hi (mem_inter.2
          ⟨mem_of_mem_erase hx, hw hx⟩)⟩⟩
  · simp only [hat, not_false_eq_true, true_and, false_and, or_false,
      sdiff_singleton_eq_erase, erase_eq_of_notMem hat]
    constructor
    · rintro ⟨hBt, hm⟩
      exact ⟨hm.elim id fun h => hK.mem_of_subset h subset_union_right, fun _ => hBt⟩
    · rintro ⟨htK, hc⟩
      refine ⟨fun hBt => hc ?_ hBt, Or.inl htK⟩
      obtain ⟨-, i, hi⟩ := (hmem t hBt).1 htK
      exact ⟨i, inter_subset_left.trans hi⟩

end Pachner
