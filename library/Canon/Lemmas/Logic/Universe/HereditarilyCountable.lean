import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Set.Countable

/-!
# Two sets that are almost universes

* The stage `V_ (ω + ω)` of the von Neumann hierarchy is transitive and closed under pairs and
  power sets, but the union of its members `V_ (ω + n)`, indexed by its member `ω`, is not a
  member.
* The hereditarily countable sets (the members of `V_ ω₁` contained in a countable transitive
  set) are transitive and closed under pairs and under unions of families indexed by a member,
  but the power set of the member `ω` is not a member.
-/

universe u

open Ordinal Cardinal

namespace ZFSet

open scoped ZFSet

/-- The pair of two members of `V_ (ω + ω)` is a member. -/
theorem pair_mem_vonNeumann_omega0_add_omega0 {x y : ZFSet.{u}} (hx : x ∈ V_ (ω + ω))
    (hy : y ∈ V_ (ω + ω)) : ({x, y} : ZFSet.{u}) ∈ V_ (ω + ω) := by
  rw [mem_vonNeumann] at *
  rw [rank_pair]
  have hl : Order.IsSuccLimit (ω + ω : Ordinal.{u}) := isSuccLimit_add _ isSuccLimit_omega0
  exact max_lt (hl.succ_lt hx) (hl.succ_lt hy)

/-- The power set of a member of `V_ (ω + ω)` is a member. -/
theorem powerset_mem_vonNeumann_omega0_add_omega0 {x : ZFSet.{u}} (hx : x ∈ V_ (ω + ω)) :
    x.powerset ∈ V_ (ω + ω) := by
  rw [mem_vonNeumann] at *
  rw [rank_powerset]
  exact (isSuccLimit_add _ isSuccLimit_omega0).succ_lt hx

/-- The ordinal `ω` is a member of `V_ (ω + ω)`, the stages `V_ (ω + n)` indexed by its members
`n` are members, and their union is not. -/
theorem exists_iUnion_notMem_vonNeumann_omega0_add_omega0 :
    ∃ I : ZFSet.{u}, I ∈ V_ (ω + ω) ∧ ∃ f : I → ZFSet.{u},
      (∀ i, f i ∈ V_ (ω + ω)) ∧ (⋃ i, f i) ∉ V_ (ω + ω) := by
  refine ⟨(ω : Ordinal.{u}).toZFSet, ?_, fun i => V_ (ω + rank i.1), fun i => ?_, ?_⟩
  · rw [mem_vonNeumann, rank_toZFSet]
    exact lt_add_of_pos_right _ omega0_pos
  · rw [mem_vonNeumann, rank_vonNeumann]
    have hi : rank i.1 < ω := by simpa using rank_lt_of_mem i.2
    gcongr
  · rw [mem_vonNeumann, rank_iUnion, not_lt, add_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro d hd
    have hmem : d.toZFSet ∈ (ω : Ordinal.{u}).toZFSet := toZFSet_mem_toZFSet_iff.2 hd
    have h := Ordinal.le_iSup
      (fun i : (ω : Ordinal.{u}).toZFSet => rank (V_ (ω + rank i.1))) ⟨d.toZFSet, hmem⟩
    simpa using h

/-- The set of hereditarily countable sets: the members of `V_ ω₁` that are contained in a
transitive set with countably many members. -/
noncomputable def hereditarilyCountable : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ t : ZFSet.{u}, t.IsTransitive ∧ x ⊆ t ∧ (t : Set ZFSet.{u}).Countable)
    (V_ ω₁)

/-- Membership in the set of hereditarily countable sets. -/
theorem mem_hereditarilyCountable {x : ZFSet.{u}} : x ∈ hereditarilyCountable.{u} ↔
    rank x < ω₁ ∧ ∃ t : ZFSet.{u}, t.IsTransitive ∧ x ⊆ t ∧ (t : Set ZFSet.{u}).Countable := by
  rw [hereditarilyCountable, mem_sep, mem_vonNeumann]

/-- The set of hereditarily countable sets is transitive. -/
theorem isTransitive_hereditarilyCountable : hereditarilyCountable.{u}.IsTransitive := by
  intro x hx y hy
  rw [mem_hereditarilyCountable] at *
  obtain ⟨hr, t, ht, hxt, hc⟩ := hx
  exact ⟨(rank_lt_of_mem hy).trans hr, t, ht, ht _ (hxt hy), hc⟩

/-- The pair of two hereditarily countable sets is hereditarily countable. -/
theorem pair_mem_hereditarilyCountable {x y : ZFSet.{u}} (hx : x ∈ hereditarilyCountable.{u})
    (hy : y ∈ hereditarilyCountable.{u}) : ({x, y} : ZFSet.{u}) ∈ hereditarilyCountable.{u} := by
  rw [mem_hereditarilyCountable] at *
  obtain ⟨hrx, s, hs, hxs, hcs⟩ := hx
  obtain ⟨hry, t, ht, hyt, hct⟩ := hy
  have hl : Order.IsSuccLimit (ω₁ : Ordinal.{u}) := isSuccLimit_omega 1
  refine ⟨?_, s ∪ t ∪ {x, y}, ?_, fun z hz => mem_union.2 (Or.inr hz), ?_⟩
  · rw [rank_pair]
    exact max_lt (hl.succ_lt hrx) (hl.succ_lt hry)
  · intro z hz w hw
    simp only [mem_union, mem_pair] at hz ⊢
    rcases hz with (hz | hz) | rfl | rfl
    · exact Or.inl (Or.inl (hs _ hz hw))
    · exact Or.inl (Or.inr (ht _ hz hw))
    · exact Or.inl (Or.inl (hxs hw))
    · exact Or.inl (Or.inr (hyt hw))
  · have h : ((s ∪ t ∪ {x, y} : ZFSet.{u}) : Set ZFSet.{u}) =
        (s : Set ZFSet.{u}) ∪ (t : Set ZFSet.{u}) ∪ {x, y} := by
      ext z
      simp
    rw [h]
    exact (hcs.union hct).union ((Set.finite_singleton y).insert x).countable

/-- The union of a family of hereditarily countable sets indexed by a hereditarily countable set
is hereditarily countable. -/
theorem iUnion_mem_hereditarilyCountable {I : ZFSet.{u}} (hI : I ∈ hereditarilyCountable.{u})
    (f : I → ZFSet.{u}) (hf : ∀ i, f i ∈ hereditarilyCountable.{u}) :
    (⋃ i, f i) ∈ hereditarilyCountable.{u} := by
  simp only [mem_hereditarilyCountable] at *
  obtain ⟨-, s, -, hIs, hcs⟩ := hI
  have : Countable I := (hcs.mono (coe_subset_coe.2 hIs)).to_subtype
  choose hr t ht hft hct using hf
  refine ⟨?_, ⋃ i, t i, ?_, ?_, ?_⟩
  · rw [rank_iUnion]
    exact Ordinal.iSup_lt_omega_one hr
  · intro z hz w hw
    rw [mem_iUnion] at hz ⊢
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, ht i _ hi hw⟩
  · intro z hz
    rw [mem_iUnion] at hz ⊢
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, hft i hi⟩
  · rw [coe_iUnion]
    exact Set.countable_iUnion hct

/-- The ordinal `ω` is hereditarily countable. -/
theorem omega0_mem_hereditarilyCountable :
    (ω : Ordinal.{u}).toZFSet ∈ hereditarilyCountable.{u} := by
  rw [mem_hereditarilyCountable, rank_toZFSet]
  refine ⟨omega0_lt_omega_one, _, (isOrdinal_toZFSet ω).isTransitive, subset_rfl, ?_⟩
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  refine (cardinalMk_coe_sort (x := (ω : Ordinal.{u}).toZFSet)).trans_le ?_
  rw [card_toZFSet]
  simp

/-- The power set of `ω` is not hereditarily countable, by Cantor's theorem. -/
theorem powerset_omega0_notMem_hereditarilyCountable :
    (ω : Ordinal.{u}).toZFSet.powerset ∉ hereditarilyCountable.{u} := by
  rw [mem_hereditarilyCountable]
  rintro ⟨-, t, -, hsub, hc⟩
  have h1 : card (ω : Ordinal.{u}).toZFSet.powerset ≤ ℵ₀ := by
    have h2 : card t ≤ ℵ₀ := by
      rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff] at hc
      have h3 := (cardinalMk_coe_sort (x := t)).symm.trans_le hc
      simpa using h3
    exact (card_mono hsub).trans h2
  rw [card_powerset, card_toZFSet, card_omega0] at h1
  exact absurd h1 (not_le.2 (cantor ℵ₀))

end ZFSet
