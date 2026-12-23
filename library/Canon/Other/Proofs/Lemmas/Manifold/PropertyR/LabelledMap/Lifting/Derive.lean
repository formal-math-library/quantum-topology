import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Follows
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Sides

/-!
# Deriving a type while keeping some labels

The derived type keeps some labels, among them all up switches. Each stretch between kept labels
holds at most one down switch, and gets the parity of that switch, or keeps its value if it has
none. If every edge at a kept label ends at a kept label or starts at an up switch, the derived
type fails on the kept labels when the type fails.

## Main definitions

* `Canon.LabelledGraph.derive`: the derived type.

## Main results

* `Canon.LabelledGraph.Fails.derive`: failure passes to the derived type.
-/

open Finset

namespace Canon

namespace LabelledGraph

variable {V : Type*} {m : ℕ} [NeZero m] (Γ : LabelledGraph V m)

/-- The derived type on the kept labels `S`: looking from a corner upwards where the type is true
and downwards where it is false, if a down switch off `S` comes first, the parity of that switch
compared with `a`; otherwise the type itself. -/
noncomputable def derive (τ : ZMod m → Bool) (S : Finset (ZMod m)) (a : Bool) (c : ZMod m) :
    Bool :=
  let j := if τ c then neighbour (S ∪ switchSet τ) 1 c
    else neighbour (S ∪ switchSet τ) (-1) (c + 1)
  if j ∈ S then τ c else a == Γ.parity j

variable {Γ} {τ : ZMod m → Bool} {S : Finset (ZMod m)} {a : Bool} {i : ZMod m}

/-- Looking away from a label at which the type rises. -/
theorem derive_side {s : ℤˣ} (h : τ (side s i) = decide (s = 1)) :
    Γ.derive τ S a (side s i) = if neighbour (S ∪ switchSet τ) s i ∈ S then τ (side s i)
      else a == Γ.parity (neighbour (S ∪ switchSet τ) s i) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [side_one, decide_true] at h
    simp [derive, h]
  · simp only [side_neg_one, show decide ((-1 : ℤˣ) = 1) = false by decide] at h
    simp [derive, h]

/-- A type with value false above a kept label keeps it there. -/
theorem derive_eq_above (hi : i ∈ S) (h : τ i = false) : Γ.derive τ S a i = τ i := by
  have : neighbour (S ∪ switchSet τ) (-1) (i + 1) = i := by
    simp [neighbour, firstPoint_of_mem, mem_union_left _ hi]
  simp [derive, h, this, hi]

/-- A type with value true below a kept label keeps it there. -/
theorem derive_eq_below (hi : i ∈ S) (h : τ (i - 1) = true) :
    Γ.derive τ S a (i - 1) = τ (i - 1) := by
  have : neighbour (S ∪ switchSet τ) 1 (i - 1) = i := by
    simp [neighbour, firstPoint_of_mem, mem_union_left _ hi]
  simp [derive, h, this, hi]

/-- Next to a down switch off the kept labels the derived type has the parity of the switch. -/
theorem derive_of_mem_downSet (hi : i ∈ downSet τ) (hS : i ∉ S) :
    Γ.derive τ S a i = (a == Γ.parity i) ∧ Γ.derive τ S a (i - 1) = (a == Γ.parity i) := by
  obtain ⟨hsw, hf⟩ := mem_downSet.1 hi
  have hP : i ∈ S ∪ switchSet τ := mem_union_right _ (mem_switchSet.2 hsw)
  have h1 : neighbour (S ∪ switchSet τ) (-1) (i + 1) = i := by
    simp [neighbour, firstPoint_of_mem, hP]
  have h2 : neighbour (S ∪ switchSet τ) 1 (i - 1) = i := by
    simp [neighbour, firstPoint_of_mem, hP]
  simp [derive, hf, eq_not_of_switches hsw, h1, h2, hS]

/-- The derived type switches only at kept labels. -/
theorem mem_of_switches_derive (hSne : S.Nonempty) (hup : upSet τ ⊆ S)
    (h : Switches (Γ.derive τ S a) i) : i ∈ S := by
  by_contra hS
  refine h ?_
  by_cases hsw : Switches τ i
  · cases hv : τ i
    · have := derive_of_mem_downSet (Γ := Γ) (a := a) (mem_downSet.2 ⟨hsw, hv⟩) hS
      rw [this.1, this.2]
    · exact absurd (hup (mem_upSet.2 ⟨hsw, hv⟩)) hS
  have hP : i ∉ S ∪ switchSet τ := by simp [hS, hsw]
  have heq : τ (i - 1) = τ i := not_not.1 hsw
  have hne : (S ∪ switchSet τ).Nonempty := hSne.mono subset_union_left
  cases hv : τ i
  · have hstep : neighbour (S ∪ switchSet τ) (-1) (i + 1) =
        neighbour (S ∪ switchSet τ) (-1) i := by
      simp only [neighbour]
      convert firstPoint_of_notMem hne hP (s := -1) using 2
      simp
    simp [derive, heq, hv, hstep]
  · have hstep : neighbour (S ∪ switchSet τ) 1 (i - 1) = neighbour (S ∪ switchSet τ) 1 i := by
      simp only [neighbour]
      convert firstPoint_of_notMem hne hP (s := 1) using 2
      simp
    simp [derive, heq, hv, hstep]

/-- Negating the choice negates a derived type keeping only the up switches. -/
theorem derive_not (hne : (switchSet τ).Nonempty) (c : ZMod m) :
    Γ.derive τ (upSet τ) (!a) c = !Γ.derive τ (upSet τ) a c := by
  have hP : upSet τ ∪ switchSet τ = switchSet τ :=
    union_eq_right.2 fun i hi => mem_switchSet.2 (mem_upSet.1 hi).1
  have hpar : ∀ j : ZMod m, ((!a) == Γ.parity j) = !(a == Γ.parity j) := fun j => by
    cases a <;> cases Γ.parity j <;> rfl
  have h1 : ∀ (s : ℤˣ) (i : ZMod m), τ (side s i) = decide (s = 1) →
      neighbour (switchSet τ) s i ∉ upSet τ := fun s i hs hmem => by
    have hv := side_eq_side_neighbour (τ := τ) (subset_refl _) hne s i
    obtain ⟨hsw, ht⟩ := mem_upSet.1 hmem
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [eq_not_of_switches hsw, ht] at hv hs
      simp [hv] at hs
    · simp [ht] at hv hs
      simp [hv] at hs
  cases hc : τ c
  · have := h1 (-1) (c + 1) (by simp [hc])
    simp [derive, hc, hP, this, hpar]
  · have := h1 1 c (by simp [hc])
    simp [derive, hc, hP, this, hpar]

variable [Fintype V] {G : Type*} [Fintype G] {L : Finset (ZMod m)}

/-- **Failure passes to a derived type.** -/
theorem Fails.derive (h : Γ.Fails G τ L) (hS : S ⊆ L) (hSne : S.Nonempty)
    (hup : upSet τ ⊆ S)
    (hex : ∀ d : GraphDart V m, d.2 ∈ S → (Γ.edge d).2 ∈ S ∨ d.2 ∈ upSet τ) :
    Γ.Fails G (Γ.derive τ S a) S := by
  classical
  refine h.not.lift hS (fun i => mem_of_switches_derive hSne hup) fun R' x hx => ?_
  have hfall : R'.fallSides (fun j => !τ j) x = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
    rw [Regions.fallSides, mem_filter] at hd
    obtain ⟨hdK, hdx, hf, ht⟩ := hd
    simp only [value_not, Bool.not_eq_true', Bool.not_eq_false'] at hf ht
    have hd' : d.2 ∉ upSet τ := fun hm => by
      obtain ⟨hsw, hv⟩ := mem_upSet.1 hm
      simp [Γ.value_after_of_switches hsw, hv] at hf
    have he' : (Γ.edge d).2 ∉ upSet τ := fun hm => by
      obtain ⟨hsw, hv⟩ := mem_upSet.1 hm
      simp [value_before_of_switches hsw, hv] at ht
    obtain ⟨hdS, heS⟩ : d.2 ∈ S ∧ (Γ.edge d).2 ∈ S := by
      rcases Γ.mem_touching.1 hdK with h | h
      · exact ⟨h, (hex d h).resolve_right hd'⟩
      · have := (hex (Γ.edge d) h).resolve_right he'
        rw [Γ.edge_edge] at this
        exact ⟨this, h⟩
    have ha : Γ.derive τ S a (Γ.after d).2 = τ (Γ.after d).2 := by
      simp only [value] at hf
      cases hs : Γ.sign d.1
      · simp [after, hs] at hf ⊢
        exact derive_eq_below hdS (by simpa using hf)
      · simp [after, hs] at hf ⊢
        exact derive_eq_above hdS (by simpa using hf)
    have hb : Γ.derive τ S a (Γ.before (Γ.edge d)).2 = τ (Γ.before (Γ.edge d)).2 := by
      simp only [value] at ht
      cases hs : Γ.sign (Γ.edge d).1
      · simp [before, hs] at ht ⊢
        exact derive_eq_above heS (by simpa using ht)
      · simp [before, hs] at ht ⊢
        exact derive_eq_below heS (by simpa using ht)
    have huni := hx.2 (Γ.after d) (Γ.before (Γ.edge d)) hdx (by rwa [← R'.region_side])
    simp only [value, ha, hb] at huni hf ht
    simp [huni, ht] at hf
  have hbad : R'.badEnds (fun j => !τ j) x = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
    rw [Regions.badEnds, mem_filter] at hd
    obtain ⟨-, hdK, hdx, hd1, hd2, -⟩ := hd
    rw [switches_not_iff] at hd1 hd2
    simp only [mem_touching, not_or] at hdK
    have hdn : ∀ e : GraphDart V m, Switches τ e.2 → e.2 ∉ S →
        Γ.value (Γ.derive τ S a) (Γ.after e) = (Γ.sign e.1 == (a == Γ.parity e.2)) := by
      intro e he heS
      have := derive_of_mem_downSet (Γ := Γ) (a := a) (mem_downSet.2 ⟨he,
        Bool.eq_false_iff.2 fun hv => heS (hup (mem_upSet.2 ⟨he, hv⟩))⟩) heS
      cases hs : Γ.sign e.1 <;> simp [value, after, hs, this.1, this.2]
    have huni := hx.2 (Γ.after d) (Γ.after (Γ.edge d)) hdx
      ((R'.region_after_edge (by simp [hdK.1, hdK.2])).trans hdx)
    rw [hdn d hd1 hdK.1, hdn (Γ.edge d) hd2 hdK.2] at huni
    have hpar := Γ.parity_rule d
    revert huni hpar
    cases a <;> cases Γ.sign d.1 <;> cases Γ.sign (Γ.edge d).1 <;> cases Γ.parity d.2 <;>
      cases Γ.parity (Γ.edge d).2 <;> simp
  simp [hfall, hbad]

end LabelledGraph

end Canon
