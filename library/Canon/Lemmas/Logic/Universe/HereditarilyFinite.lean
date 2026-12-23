import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.Data.Fintype.Order

/-!
# Closure properties of the hereditarily finite sets

The stage `V_ ω` of the von Neumann hierarchy is closed under pairs, power sets and unions of
families indexed by one of its members. The same holds for `V_ ω` with the empty set removed,
which is not transitive. A transitive set closed under power sets and indexed unions is closed
under pairs.
-/

universe u

open Ordinal Cardinal

namespace ZFSet

open scoped ZFSet

/-- The pair of two hereditarily finite sets is hereditarily finite. -/
theorem pair_mem_vonNeumann_omega0 {x y : ZFSet.{u}} (hx : x ∈ V_ ω) (hy : y ∈ V_ ω) :
    ({x, y} : ZFSet.{u}) ∈ V_ ω := by
  rw [mem_vonNeumann] at *
  rw [rank_pair]
  have hl : Order.IsSuccLimit (ω : Ordinal.{u}) := isSuccLimit_omega0
  exact max_lt (hl.succ_lt hx) (hl.succ_lt hy)

/-- The power set of a hereditarily finite set is hereditarily finite. -/
theorem powerset_mem_vonNeumann_omega0 {x : ZFSet.{u}} (hx : x ∈ V_ ω) :
    x.powerset ∈ V_ ω := by
  rw [mem_vonNeumann] at *
  rw [rank_powerset]
  exact (isSuccLimit_omega0).succ_lt hx

/-- A member of `V_ ω` has finite cardinality. -/
theorem card_lt_aleph0_of_mem_vonNeumann_omega0 {x : ZFSet.{u}} (hx : x ∈ V_ ω) :
    card x < ℵ₀ := by
  rw [mem_vonNeumann] at hx
  obtain ⟨n, hn⟩ := lt_omega0.1 hx
  have h1 : x ⊆ V_ (n : Ordinal.{u}) := subset_vonNeumann.2 hn.le
  refine (card_mono h1).trans_lt ?_
  rw [card_vonNeumann, ← preBeth_omega, preBeth_lt_preBeth]
  exact natCast_lt_omega0 n

/-- A member of `V_ ω` has finitely many elements. -/
theorem finite_of_mem_vonNeumann_omega0 {x : ZFSet.{u}} (hx : x ∈ V_ ω) : Finite x := by
  have h := card_lt_aleph0_of_mem_vonNeumann_omega0 hx
  rw [← Cardinal.lt_aleph0_iff_finite, cardinalMk_coe_sort]
  simpa using h

/-- The union of a family of hereditarily finite sets indexed by a hereditarily finite set is
hereditarily finite. -/
theorem iUnion_mem_vonNeumann_omega0 {I : ZFSet.{u}} (hI : I ∈ V_ ω) (f : I → ZFSet.{u})
    (hf : ∀ i, f i ∈ V_ ω) : (⋃ i, f i) ∈ V_ ω := by
  have := finite_of_mem_vonNeumann_omega0 hI
  simp only [mem_vonNeumann] at hf ⊢
  rw [rank_iUnion]
  choose n hn using fun i => lt_omega0.1 (hf i)
  obtain ⟨N, hN⟩ := Finite.bddAbove_range n
  refine lt_of_le_of_lt (Ordinal.iSup_le fun i => ?_) (natCast_lt_omega0 N)
  rw [hn i]
  exact_mod_cast hN ⟨i, rfl⟩

/-- A set with a member is not the empty set. -/
theorem ne_empty_of_mem {x z : ZFSet.{u}} (h : z ∈ x) : x ≠ ∅ := fun h0 =>
  notMem_empty z (h0 ▸ h)

/-- A set other than the empty set has a member. -/
theorem exists_mem_of_ne_empty {x : ZFSet.{u}} (h : x ≠ ∅) : ∃ z, z ∈ x :=
  (eq_empty_or_nonempty x).resolve_left h

/-- The empty set is hereditarily finite. -/
theorem empty_mem_vonNeumann_omega0 : (∅ : ZFSet.{u}) ∈ V_ ω := by
  rw [mem_vonNeumann, rank_empty]
  exact omega0_pos

/-- The set `{∅}` belongs to `V_ ω \ {∅}` although its member `∅` does not: this set is not
transitive. -/
theorem not_isTransitive_vonNeumann_omega0_sdiff :
    ¬ (V_ ω \ {∅} : ZFSet.{u}).IsTransitive := by
  intro h
  have h1 : ({∅} : ZFSet.{u}) ∈ (V_ ω \ {∅} : ZFSet.{u}) := by
    rw [mem_sdiff, mem_singleton]
    refine ⟨?_, fun h0 => ?_⟩
    · simpa using pair_mem_vonNeumann_omega0 empty_mem_vonNeumann_omega0.{u}
        empty_mem_vonNeumann_omega0
    · exact ne_empty_of_mem (mem_singleton.2 rfl) h0
  have h2 := h _ h1 (mem_singleton.2 rfl)
  rw [mem_sdiff, mem_singleton] at h2
  exact h2.2 rfl

/-- The non-empty hereditarily finite sets are closed under pairs. -/
theorem pair_mem_vonNeumann_omega0_sdiff {x y : ZFSet.{u}} (hx : x ∈ (V_ ω \ {∅} : ZFSet.{u}))
    (hy : y ∈ (V_ ω \ {∅} : ZFSet.{u})) : ({x, y} : ZFSet.{u}) ∈ (V_ ω \ {∅} : ZFSet.{u}) := by
  rw [mem_sdiff, mem_singleton] at *
  exact ⟨pair_mem_vonNeumann_omega0 hx.1 hy.1, ne_empty_of_mem (mem_pair.2 (Or.inl rfl))⟩

/-- The non-empty hereditarily finite sets are closed under power sets. -/
theorem powerset_mem_vonNeumann_omega0_sdiff {x : ZFSet.{u}}
    (hx : x ∈ (V_ ω \ {∅} : ZFSet.{u})) : x.powerset ∈ (V_ ω \ {∅} : ZFSet.{u}) := by
  rw [mem_sdiff, mem_singleton] at *
  exact ⟨powerset_mem_vonNeumann_omega0 hx.1,
    ne_empty_of_mem (mem_powerset.2 (empty_subset x))⟩

/-- The non-empty hereditarily finite sets are closed under unions of families indexed by one of
them. -/
theorem iUnion_mem_vonNeumann_omega0_sdiff {I : ZFSet.{u}}
    (hI : I ∈ (V_ ω \ {∅} : ZFSet.{u})) (f : I → ZFSet.{u})
    (hf : ∀ i, f i ∈ (V_ ω \ {∅} : ZFSet.{u})) : (⋃ i, f i) ∈ (V_ ω \ {∅} : ZFSet.{u}) := by
  simp only [mem_sdiff, mem_singleton] at *
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI.2
  obtain ⟨z, hz⟩ := exists_mem_of_ne_empty (hf ⟨i, hi⟩).2
  exact ⟨iUnion_mem_vonNeumann_omega0 hI.1 f fun i => (hf i).1,
    ne_empty_of_mem (mem_iUnion.2 ⟨⟨i, hi⟩, hz⟩)⟩

/-- In a transitive set closed under power sets and under unions of families indexed by one of
its members, the pair of two members is a member: the pairing axiom of a universe follows from
the other three. -/
theorem pair_mem_of_isTransitive_of_powerset_of_iUnion {U : ZFSet.{u}} (ht : U.IsTransitive)
    (hp : ∀ ⦃x : ZFSet.{u}⦄, x ∈ U → x.powerset ∈ U)
    (hu : ∀ ⦃I : ZFSet.{u}⦄, I ∈ U → ∀ f : I → ZFSet.{u}, (∀ i, f i ∈ U) → (⋃ i, f i) ∈ U)
    ⦃x y : ZFSet.{u}⦄ (hx : x ∈ U) (hy : y ∈ U) : ({x, y} : ZFSet.{u}) ∈ U := by
  classical
  have hsub : ∀ ⦃z w : ZFSet.{u}⦄, w ∈ U → z ⊆ w → z ∈ U := fun z w hw hzw =>
    ht _ (hp hw) (mem_powerset.2 hzw)
  have hsing : ∀ ⦃z : ZFSet.{u}⦄, z ∈ U → ({z} : ZFSet.{u}) ∈ U := fun z hz =>
    hsub (hp hz) fun w hw => by
      rw [mem_singleton.1 hw]
      exact mem_powerset.2 (subset_refl z)
  have h0 : (∅ : ZFSet.{u}) ∈ U := hsub hx (empty_subset x)
  have h2 : (∅ : ZFSet.{u}).powerset.powerset ∈ U := hp (hp h0)
  have ha : (∅ : ZFSet.{u}) ∈ (∅ : ZFSet.{u}).powerset.powerset :=
    mem_powerset.2 (empty_subset _)
  have hb : ({∅} : ZFSet.{u}) ∈ (∅ : ZFSet.{u}).powerset.powerset :=
    mem_powerset.2 fun w hw => by
      rw [mem_singleton.1 hw]
      exact mem_powerset.2 (subset_refl ∅)
  have hne : ({∅} : ZFSet.{u}) ≠ ∅ := ne_empty_of_mem (mem_singleton.2 rfl)
  have key : ({x, y} : ZFSet.{u}) = iUnion fun i : (∅ : ZFSet.{u}).powerset.powerset =>
      if i.1 = ∅ then ({x} : ZFSet.{u}) else {y} := by
    ext z
    rw [mem_pair, mem_iUnion]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨∅, ha⟩, by simp⟩
      · exact ⟨⟨{∅}, hb⟩, by simp [hne]⟩
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact Or.inl (mem_singleton.1 hi)
      · exact Or.inr (mem_singleton.1 hi)
  rw [key]
  refine hu h2 _ fun i => ?_
  split_ifs
  · exact hsing hx
  · exact hsing hy

end ZFSet
