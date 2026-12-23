import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Sides
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Follows

/-!
# The exits of the switch classes of a failing type

Where a type fails, the endpoints leaving the set of its up switches and those leaving the set of
its down switches together number at most twice the number of vertices less four, so one of the
two sets has few exits. A constant type which fails somewhere fails on fewer labels too, and the
labels of one parity among those whose exits end at the other parity have few exits.

## Main definitions

* `Canon.LabelledGraph.exits`: the endpoints at some labels whose edges leave these labels.

## Main results

* `Canon.LabelledGraph.Fails.exits_add_exits_le`
* `Canon.LabelledGraph.Fails.exists_exits_lt`
* `Canon.LabelledGraph.Fails.mono_of_forall_not_switches`
* `Canon.LabelledGraph.Fails.exits_parity_add_two_le`
-/

open Finset

namespace Canon

namespace LabelledGraph

variable {V : Type*} {m : ℕ} [Fintype V] [NeZero m] (Γ : LabelledGraph V m)

/-- The endpoints at the labels in a set whose edges end outside it. -/
def exits (U : Finset (ZMod m)) : Finset (GraphDart V m) :=
  {d | d.2 ∈ U ∧ (Γ.edge d).2 ∉ U}

@[simp] theorem mem_exits {U : Finset (ZMod m)} {d : GraphDart V m} :
    d ∈ Γ.exits U ↔ d.2 ∈ U ∧ (Γ.edge d).2 ∉ U := by
  simp [exits]

variable {Γ} {G : Type*} [Fintype G] {τ : ZMod m → Bool} {S S' : Finset (ZMod m)}

open scoped Classical in
/-- **The count of exits.** Where a type fails, the exits of its up switches and of its down
switches, with its flat endpoints, are at most twice the number of vertices less four. -/
theorem Fails.exits_add_exits_le (h : Γ.Fails G τ S) :
    4 + (Γ.exits (upSet τ)).card + (Γ.exits (downSet τ)).card +
      ({d ∈ Γ.touching S | Γ.Flat τ d} : Finset _).card ≤ 2 * Fintype.card V := by
  obtain ⟨hsw, R, hR⟩ := h
  have hoff : ∀ d ∉ Γ.touching S, ¬ Switches τ d.2 := fun d hd hs =>
    hd (Γ.mem_touching.2 (.inl (hsw _ hs)))
  have hcount := R.index_count hoff hR
  set K := Γ.touching S
  have hsplit : (Γ.exits (upSet τ)).card + (Γ.exits (downSet τ)).card +
      ({d ∈ K | Γ.Bad τ d} : Finset _).card ≤ ({d ∈ K | Switches τ d.2} : Finset _).card := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · refine card_le_card fun d hd => ?_
      have hs : Switches τ d.2 := by
        simp only [mem_union, mem_exits, mem_upSet, mem_downSet, mem_filter] at hd
        rcases hd with (h | h) | h
        exacts [h.1.1, h.1.1, h.2.1]
      exact mem_filter.2 ⟨Γ.mem_touching.2 (.inl (hsw _ hs)), hs⟩
    · simp only [disjoint_left, mem_union, mem_exits, mem_upSet, mem_downSet, mem_filter]
      rintro d (⟨⟨-, h⟩, hn⟩ | ⟨⟨-, h⟩, hn⟩) ⟨-, -, hs, he⟩
      exacts [hn ⟨hs, he.symm.trans h⟩, hn ⟨hs, he.symm.trans h⟩]
    · simp only [disjoint_left, mem_exits, mem_upSet, mem_downSet]
      rintro d ⟨⟨-, h⟩, -⟩ ⟨⟨-, h'⟩, -⟩
      simp [h] at h'
  omega

/-- Where a type fails, the up switches or the down switches have fewer exits than there are
vertices. -/
theorem Fails.exists_exits_lt (h : Γ.Fails G τ S) :
    (Γ.exits (upSet τ)).card < Fintype.card V ∨ (Γ.exits (downSet τ)).card < Fintype.card V := by
  have := h.exits_add_exits_le
  omega

/-- A type without switches which fails somewhere fails on fewer labels. -/
theorem Fails.mono_of_forall_not_switches (h : Γ.Fails G τ S) (hτ : ∀ i, ¬ Switches τ i)
    (hS : S' ⊆ S) : Γ.Fails G τ S' := by
  refine h.lift hS (fun i hi => (hτ i hi).elim) fun R' x hx => ?_
  have hfall : R'.fallSides τ x = ∅ := eq_empty_of_forall_notMem fun d hd => by
    simp only [Regions.fallSides, mem_filter] at hd
    obtain ⟨-, hdx, ha, hb⟩ := hd
    have := hx.2 _ _ hdx ((R'.region_side d).symm.trans hdx)
    simp [ha, hb] at this
  have hbad : R'.badEnds τ x = ∅ := eq_empty_of_forall_notMem fun d hd => by
    simp only [Regions.badEnds, mem_filter] at hd
    exact hτ _ hd.2.2.2.1
  simp [hfall, hbad]

/-- If a type without switches fails at some labels and the edges leaving these labels all end at
one parity, then the labels of the other parity among them have few exits. -/
theorem Fails.exits_parity_add_two_le (h : Γ.Fails G τ S) (hτ : ∀ i, ¬ Switches τ i) {s : Bool}
    (hs : ∀ d : GraphDart V m, d.2 ∈ S → (Γ.edge d).2 ∉ S → Γ.parity (Γ.edge d).2 = s) :
    (Γ.exits (S.filter fun i => Γ.parity i ≠ s)).card + 2 ≤ Fintype.card V := by
  classical
  set L := S.filter fun i => Γ.parity i ≠ s
  have hconst := eq_of_forall_not_switches hτ
  have hflat : ∀ d, Γ.parity d.2 ≠ Γ.parity (Γ.edge d).2 → Γ.Flat τ d := fun d hd => by
    refine ⟨hτ _, hτ _, ?_⟩
    have hr := Γ.parity_rule d
    simp only [value, hconst (Γ.after d).2 0, hconst (Γ.after (Γ.edge d)).2 0]
    simp only [after, Equiv.coe_fn_mk]
    revert hd hr
    cases Γ.sign d.1 <;> cases Γ.sign (Γ.edge d).1 <;> cases Γ.parity d.2 <;>
      cases Γ.parity (Γ.edge d).2 <;> simp
  have hopp : ∀ d ∈ Γ.exits L, d ∈ Γ.touching S ∧ Γ.parity d.2 ≠ Γ.parity (Γ.edge d).2 := by
    intro d hd
    simp only [mem_exits, L, mem_filter, not_and, not_not] at hd
    obtain ⟨⟨hdS, hds⟩, hd'⟩ := hd
    refine ⟨Γ.mem_touching.2 (.inl hdS), ?_⟩
    by_cases he : (Γ.edge d).2 ∈ S
    · rwa [hd' he]
    · rwa [hs d hdS he]
  have hcard : 2 * (Γ.exits L).card ≤ ({d ∈ Γ.touching S | Γ.Flat τ d} : Finset _).card := by
    rw [two_mul]
    nth_rewrite 2 [← card_image_of_injective (Γ.exits L)
      (Function.LeftInverse.injective Γ.edge_edge)]
    rw [← card_union_of_disjoint]
    · refine card_le_card fun d hd => ?_
      rw [mem_union, mem_image] at hd
      rcases hd with hd | ⟨e, he, rfl⟩
      · exact mem_filter.2 ⟨(hopp d hd).1, hflat d (hopp d hd).2⟩
      · refine mem_filter.2 ⟨(Γ.edge_mem_touching e).2 (hopp e he).1, hflat _ ?_⟩
        rw [Γ.edge_edge]
        exact (hopp e he).2.symm
    · rw [disjoint_left]
      intro d hd hd'
      obtain ⟨e, he, rfl⟩ := mem_image.1 hd'
      exact ((Γ.mem_exits).1 he).2 ((Γ.mem_exits).1 hd).1
  have := h.exits_add_exits_le
  omega

end LabelledGraph

end Canon
