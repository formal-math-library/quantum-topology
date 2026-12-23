import Mathlib.Order.Basic
import Mathlib.Order.Notation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite

/-!
# Pocsets and their cubes

The combinatorial half of Sageev's construction of a cube complex from walls. A pocset is a
partially ordered set of halfspaces with an order-reversing involution such that no halfspace
lies below its complement. Relative to a base orientation in which only finitely many halfspaces
lie below a given one, a cube is recorded by the set of halfspaces that contain all of its
points; the walls outside that set are the directions of the cube.

## Main results

* `SurfaceSubgroups.Pocset.IsCube.isCube_resolve`: faces of cubes are cubes.
* `SurfaceSubgroups.Pocset.IsCube.exists_extension`: a cube whose directions are all crossed by
  a further halfspace is a proper face of a larger cube.
-/

universe u

namespace SurfaceSubgroups.Pocset

/-- A partially ordered set with an order-reversing involution such that no element lies below
its complement. -/
class IsPocset (P : Type u) [PartialOrder P] [Compl P] : Prop where
  compl_compl : ∀ a : P, aᶜᶜ = a
  compl_le_compl : ∀ {a b : P}, a ≤ b → bᶜ ≤ aᶜ
  not_le_compl : ∀ a : P, ¬a ≤ aᶜ

variable {P : Type u} [PartialOrder P] [Compl P] [IsPocset P]

/-- Complementation of halfspaces is an involution. -/
theorem compl_compl' (a : P) : aᶜᶜ = a :=
  IsPocset.compl_compl a

/-- Complementation of halfspaces is injective. -/
theorem compl_injective' : Function.Injective (compl : P → P) :=
  fun a b h => by rw [← compl_compl' a, h, compl_compl']

/-- A halfspace differs from its complement. -/
theorem compl_ne (a : P) : aᶜ ≠ a :=
  fun h => IsPocset.not_le_compl a h.ge

/-- The complement of a halfspace does not lie below it. -/
theorem not_compl_le (a : P) : ¬aᶜ ≤ a := by
  intro h
  exact IsPocset.not_le_compl aᶜ (by rwa [compl_compl'])

/-- Complementation reverses the order. -/
theorem compl_le_compl_iff' {a b : P} : aᶜ ≤ bᶜ ↔ b ≤ a :=
  ⟨fun h => by simpa only [compl_compl'] using IsPocset.compl_le_compl h,
    IsPocset.compl_le_compl⟩

/-- Moving a complement from the left to the right of an inequality. -/
theorem compl_le_iff {a b : P} : aᶜ ≤ b ↔ bᶜ ≤ a := by
  rw [← compl_le_compl_iff', compl_compl']

/-- Moving a complement from the right to the left of an inequality. -/
theorem le_compl_iff {a b : P} : a ≤ bᶜ ↔ b ≤ aᶜ := by
  rw [← compl_le_compl_iff', compl_compl']

/-- Two halfspaces cross when none of the two sides of the first lies below a side of the
second. -/
def Crosses (a b : P) : Prop :=
  ¬a ≤ b ∧ ¬a ≤ bᶜ ∧ ¬aᶜ ≤ b ∧ ¬aᶜ ≤ bᶜ

/-- Crossing is symmetric. -/
theorem Crosses.symm {a b : P} (h : Crosses a b) : Crosses b a := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨fun h' => h₄ (compl_le_compl_iff'.2 h'), fun h' => h₂ (le_compl_iff.2 h'),
    fun h' => h₃ (compl_le_iff.2 h'), fun h' => h₁ (compl_le_compl_iff'.1 h')⟩

/-- Crossing does not depend on the side chosen for the first halfspace. -/
theorem Crosses.compl_left {a b : P} (h : Crosses a b) : Crosses aᶜ b := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨h₃, h₄, by rwa [compl_compl'], by rwa [compl_compl']⟩

/-- Crossing does not depend on the side chosen for the second halfspace. -/
theorem Crosses.compl_right {a b : P} (h : Crosses a b) : Crosses a bᶜ :=
  h.symm.compl_left.symm

omit [IsPocset P] in
omit [IsPocset P] in
/-- Crossing halfspaces are different. -/
theorem Crosses.ne {a b : P} (h : Crosses a b) : a ≠ b :=
  fun e => h.1 e.le

/-- An orientation chooses one side of each wall, consistently. -/
structure IsOrientation (ω : Set P) : Prop where
  mem_iff : ∀ a, a ∈ ω ↔ aᶜ ∉ ω
  up : ∀ ⦃a b⦄, a ∈ ω → a ≤ b → b ∈ ω

omit [IsPocset P] in
/-- The complement of a halfspace is in an orientation exactly when the halfspace is not. -/
theorem IsOrientation.compl_mem_iff {ω : Set P} (h : IsOrientation ω) (a : P) :
    aᶜ ∈ ω ↔ a ∉ ω := by
  rw [h.mem_iff a, not_not]

variable (P) in
/-- A base orientation with only finitely many of its halfspaces below each halfspace. -/
structure Base where
  carrier : Set P
  isOrientation : IsOrientation carrier
  finite_below : ∀ a : P, {b | b ∈ carrier ∧ b ≤ a}.Finite

variable (o : Base P)

/-- Every wall has a side in the base orientation. -/
theorem Base.mem_or_compl_mem (a : P) : a ∈ o.carrier ∨ aᶜ ∈ o.carrier := by
  by_cases h : a ∈ o.carrier
  · exact Or.inl h
  · exact Or.inr ((o.isOrientation.compl_mem_iff a).2 h)

omit [IsPocset P] in
/-- Two halfspaces of the base orientation never have one below the complement of the other. -/
theorem Base.not_le_compl {a b : P} (ha : a ∈ o.carrier) (hb : b ∈ o.carrier) : ¬a ≤ bᶜ :=
  fun h => (o.isOrientation.mem_iff b).1 hb (o.isOrientation.up ha h)

/-- The base sides of the walls left free by a partial orientation. -/
def free (σ : Set P) : Set P :=
  {a | a ∈ o.carrier ∧ a ∉ σ ∧ aᶜ ∉ σ}

/-- A cube: a consistent partial orientation that differs finitely from the base orientation and
whose free walls are finitely many and cross pairwise. -/
structure IsCube (σ : Set P) : Prop where
  compl_notMem : ∀ ⦃a⦄, a ∈ σ → aᶜ ∉ σ
  up : ∀ ⦃a b⦄, a ∈ σ → a ≤ b → b ∈ σ
  finite_free : (free o σ).Finite
  finite_diff : (σ \ o.carrier).Finite
  crosses : ∀ ⦃a⦄, a ∈ free o σ → ∀ ⦃b⦄, b ∈ free o σ → a ≠ b → Crosses a b

variable {o}

/-- A wall is free exactly when one of its two sides is free on the base side. -/
theorem mem_free_or_compl_mem_free {σ : Set P} {a : P} (h₁ : a ∉ σ) (h₂ : aᶜ ∉ σ) :
    a ∈ free o σ ∨ aᶜ ∈ free o σ := by
  rcases o.mem_or_compl_mem a with h | h
  · exact Or.inl ⟨h, h₁, h₂⟩
  · exact Or.inr ⟨h, h₂, by rwa [compl_compl']⟩

/-- A partial orientation without free walls is an orientation. -/
theorem IsCube.isOrientation {σ : Set P} (h : IsCube o σ) (hfree : free o σ = ∅) :
    IsOrientation σ := by
  refine ⟨fun a => ⟨fun ha => h.compl_notMem ha, fun ha => ?_⟩, h.up⟩
  by_contra ha'
  rcases mem_free_or_compl_mem_free (o := o) ha' ha with hf | hf <;> simp [hfree] at hf

omit [IsPocset P] in
/-- The base orientation is a cube of dimension zero. -/
theorem Base.isCube : IsCube o o.carrier := by
  refine ⟨fun a => (o.isOrientation.mem_iff a).1, o.isOrientation.up, ?_, by simp, ?_⟩
  · exact Set.finite_empty.subset fun a ha => (ha.2.1 ha.1).elim
  · exact fun a ha => (ha.2.1 ha.1).elim

/-- Two distinct free walls cross, whichever of their sides are named. -/
theorem IsCube.crosses_of_not_mem {σ : Set P} (h : IsCube o σ) {a b : P} (ha : a ∉ σ)
    (ha' : aᶜ ∉ σ) (hb : b ∉ σ) (hb' : bᶜ ∉ σ) (hab : a ≠ b) (hab' : a ≠ bᶜ) : Crosses a b := by
  have hne : aᶜ ≠ b := fun e => hab' (by rw [← e, compl_compl'])
  rcases mem_free_or_compl_mem_free (o := o) ha ha' with hfa | hfa <;>
    rcases mem_free_or_compl_mem_free (o := o) hb hb' with hfb | hfb
  · exact h.crosses hfa hfb hab
  · simpa only [compl_compl'] using (h.crosses hfa hfb hab').compl_right
  · simpa only [compl_compl'] using (h.crosses hfa hfb hne).compl_left
  · simpa only [compl_compl'] using
      (h.crosses hfa hfb fun e => hab (compl_injective' e)).compl_left.compl_right

/-- A halfspace below which a cube decides, and which is not decided, lies below nothing else
that is undecided. -/
theorem IsCube.mem_of_le_of_ne {σ : Set P} (h : IsCube o σ) {a b : P} (ha : a ∉ σ)
    (ha' : aᶜ ∉ σ) (hab : a ≤ b) (hne : a ≠ b) : b ∈ σ := by
  by_contra hb
  by_cases hb' : bᶜ ∈ σ
  · exact ha' (h.up hb' (compl_le_compl_iff'.2 hab))
  · refine (h.crosses_of_not_mem ha ha' hb hb' hne fun e => ?_).1 hab
    subst e
    exact not_compl_le b hab

/-- Deciding some of the free walls of a cube gives a face of the cube. -/
theorem IsCube.isCube_resolve {σ : Set P} (h : IsCube o σ) {T : Set P} (hT : T.Finite)
    (hTfree : ∀ a ∈ T, a ∉ σ ∧ aᶜ ∉ σ) (hTcompl : ∀ a ∈ T, aᶜ ∉ T) : IsCube o (σ ∪ T) := by
  refine ⟨?_, ?_, h.finite_free.subset ?_, ?_, ?_⟩
  · rintro a (ha | ha) (ha' | ha')
    · exact h.compl_notMem ha ha'
    · exact (hTfree _ ha').2 (by rwa [compl_compl'])
    · exact (hTfree _ ha).2 ha'
    · exact hTcompl a ha ha'
  · rintro a b (ha | ha) hab
    · exact Or.inl (h.up ha hab)
    · rcases eq_or_ne a b with rfl | hne
      · exact Or.inr ha
      · exact Or.inl (h.mem_of_le_of_ne (hTfree a ha).1 (hTfree a ha).2 hab hne)
  · exact fun a ha => ⟨ha.1, fun h' => ha.2.1 (Or.inl h'), fun h' => ha.2.2 (Or.inl h')⟩
  · exact (h.finite_diff.union hT).subset fun a ha => ha.1.elim (fun h' => Or.inl ⟨h', ha.2⟩) Or.inr
  · exact fun a ha b hb => h.crosses
      ⟨ha.1, fun h' => ha.2.1 (Or.inl h'), fun h' => ha.2.2 (Or.inl h')⟩
      ⟨hb.1, fun h' => hb.2.1 (Or.inl h'), fun h' => hb.2.2 (Or.inl h')⟩

omit [IsPocset P] in
/-- Only finitely many halfspaces of a cube lie below a given one. -/
theorem IsCube.finite_below {σ : Set P} (h : IsCube o σ) (a : P) :
    {b | b ∈ σ ∧ b ≤ a}.Finite :=
  (h.finite_diff.union (o.finite_below a)).subset fun b hb => by
    by_cases hb' : b ∈ o.carrier
    · exact Or.inr ⟨hb', hb.2⟩
    · exact Or.inl ⟨hb.1, hb'⟩

/-- If a halfspace of a cube crosses every free wall, then a halfspace of the cube below it can
be freed, giving a cube of one dimension more. -/
theorem IsCube.exists_extension {σ : Set P} (h : IsCube o σ) {a : P} (ha : a ∈ σ)
    (hcross : ∀ b, b ∉ σ → bᶜ ∉ σ → Crosses a b) :
    ∃ k ∈ σ, IsCube o (σ \ {k}) := by
  obtain ⟨k, hk⟩ := (h.finite_below a).exists_minimal ⟨a, ha, le_rfl⟩
  obtain ⟨⟨hkσ, hka⟩, hmin⟩ := hk
  have hkcross : ∀ b, b ∉ σ → bᶜ ∉ σ → Crosses k b := by
    intro b hb hb'
    refine ⟨fun h' => hb (h.up hkσ h'), fun h' => hb' (h.up hkσ h'), fun h' => ?_, fun h' => ?_⟩
    · exact (hcross b hb hb').symm.2.2.1 ((compl_le_iff.1 h').trans hka)
    · exact (hcross b hb hb').symm.1 ((compl_le_compl_iff'.1 h').trans hka)
  refine ⟨k, hkσ, ⟨fun b hb hb' => h.compl_notMem hb.1 hb'.1, fun b c hb hbc => ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨h.up hb.1 hbc, ?_⟩
    rintro rfl
    exact hb.2 (le_antisymm hbc (hmin ⟨hb.1, hbc.trans hka⟩ hbc))
  · refine (h.finite_free.union ((Set.finite_singleton k).union
      (Set.finite_singleton kᶜ))).subset fun b hb => ?_
    by_cases hbk : b = k
    · exact Or.inr (Or.inl hbk)
    by_cases hbk' : b = kᶜ
    · exact Or.inr (Or.inr hbk')
    exact Or.inl ⟨hb.1, fun h' => hb.2.1 ⟨h', hbk⟩,
      fun h' => hb.2.2 ⟨h', fun e => hbk' (by rw [← e, compl_compl'])⟩⟩
  · exact h.finite_diff.subset fun b hb => ⟨hb.1.1, hb.2⟩
  · intro b hb c hc hbc
    have key : ∀ d ∈ free o (σ \ {k}), d ∈ free o σ ∨ d = k ∨ d = kᶜ := by
      intro d hd
      by_cases hdk : d = k
      · exact Or.inr (Or.inl hdk)
      by_cases hdk' : d = kᶜ
      · exact Or.inr (Or.inr hdk')
      exact Or.inl ⟨hd.1, fun h' => hd.2.1 ⟨h', hdk⟩,
        fun h' => hd.2.2 ⟨h', fun e => hdk' (by rw [← e, compl_compl'])⟩⟩
    have hexcl : ¬(b = k ∧ c = kᶜ) := fun e => o.isOrientation.mem_iff k |>.1 (e.1 ▸ hb.1)
      (e.2 ▸ hc.1)
    have hexcl' : ¬(b = kᶜ ∧ c = k) := fun e => o.isOrientation.mem_iff k |>.1 (e.2 ▸ hc.1)
      (e.1 ▸ hb.1)
    rcases key b hb with hb' | rfl | rfl <;> rcases key c hc with hc' | rfl | rfl
    · exact h.crosses hb' hc' hbc
    · exact (hkcross b hb'.2.1 hb'.2.2).symm
    · exact (hkcross b hb'.2.1 hb'.2.2).symm.compl_right
    · exact hkcross c hc'.2.1 hc'.2.2
    · exact absurd rfl hbc
    · exact absurd ⟨rfl, rfl⟩ hexcl
    · exact (hkcross c hc'.2.1 hc'.2.2).compl_left
    · exact absurd ⟨rfl, rfl⟩ hexcl'
    · exact absurd rfl hbc

end SurfaceSubgroups.Pocset
