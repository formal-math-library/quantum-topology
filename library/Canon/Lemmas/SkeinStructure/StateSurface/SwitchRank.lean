/-
Switching a set of edges in a circle count given by edges and components.
-/
import Canon.Lemmas.StateCircles.Basic
import Mathlib.Data.Finset.SymmDiff

/-!
# Switching edges in a count `|T| + 2 k(T)`

A graph has an edge from `u c` to `w c` for every `c`. For a set `T` of edges let `k(T)` be the
number of components of the spanning subgraph and put `f(T) = |T| + 2 k(T)`; for the Tait graph of
a planar diagram `f` counts the circles of the states, up to a constant.

* `SkeinStructure.SwitchRank.switchValue_symmDiff_add_two`: if switching any one edge lowers
  `f(T)` and switching any two edges of a non-empty set `S` restores it, then switching all of
  `S` gives `f(T) + |S| - 2`.
-/

noncomputable section

open scoped symmDiff

namespace SkeinStructure.SwitchRank

variable {C N : Type*} (u w : C → N)

/-- The components of the spanning subgraph with edge set `T`. -/
def components (T : Finset C) : Setoid N :=
  Relation.EqvGen.setoid fun p q => ∃ c ∈ T, p = u c ∧ q = w c

/-- The number of edges of `T` plus twice the number of components of its spanning subgraph. -/
def switchValue (T : Finset C) : ℕ :=
  T.card + 2 * Nat.card (Quotient (components u w T))

/-- More edges join more. -/
theorem components_mono {T T' : Finset C} (h : T ⊆ T') :
    components u w T ≤ components u w T' :=
  Setoid.eqvGen_mono fun _ _ ⟨c, hc, hp, hq⟩ => ⟨c, h hc, hp, hq⟩

/-- Every edge of `T` joins its two ends. -/
theorem components_apply {T : Finset C} {c : C} (h : c ∈ T) : components u w T (u c) (w c) :=
  Relation.EqvGen.rel _ _ ⟨c, h, rfl, rfl⟩

variable [DecidableEq C]

/-- One more edge identifies its two ends. -/
theorem components_insert (T : Finset C) (c : C) :
    components u w (insert c T) = components u w T ⊔ Setoid.ofPair (u c) (w c) := by
  rw [components, components, ← Setoid.eqvGen_or_pair]
  congr 1
  ext p q
  simp only [Finset.exists_mem_insert, or_comm]

variable [Finite N]

omit [Finite N] in
/-- An edge between points already joined keeps the number of components. -/
theorem card_components_insert_of_rel {T : Finset C} {c : C}
    (h : components u w T (u c) (w c)) :
    Nat.card (Quotient (components u w (insert c T))) =
      Nat.card (Quotient (components u w T)) := by
  rw [components_insert, Setoid.card_quotient_sup_ofPair_of_rel _ h]

/-- An edge between points not joined lowers the number of components by one. -/
theorem card_components_insert_of_not_rel {T : Finset C} {c : C}
    (h : ¬ components u w T (u c) (w c)) :
    Nat.card (Quotient (components u w (insert c T))) + 1 =
      Nat.card (Quotient (components u w T)) := by
  rw [components_insert, Setoid.card_quotient_sup_ofPair_of_not_rel _ h]

variable {u w} {T₀ : Finset C}
  (hA : ∀ c, switchValue u w (T₀ ∆ {c}) < switchValue u w T₀)

include hA in
/-- If switching lowers the value, an edge of `T₀` lies on a cycle. -/
theorem rel_erase {c : C} (hc : c ∈ T₀) : components u w (T₀.erase c) (u c) (w c) := by
  by_contra h
  have e : T₀ ∆ {c} = T₀.erase c := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
    grind
  have h1 := card_components_insert_of_not_rel u w h
  rw [Finset.insert_erase hc] at h1
  have h2 := hA c
  have h3 := Finset.card_erase_add_one hc
  rw [e, switchValue, switchValue] at h2
  omega

omit [Finite N] in
include hA in
/-- If switching lowers the value, an edge outside `T₀` joins two components. -/
theorem not_rel_of_notMem {c : C} (hc : c ∉ T₀) : ¬ components u w T₀ (u c) (w c) := by
  intro h
  have e : T₀ ∆ {c} = insert c T₀ := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    grind
  have h2 := hA c
  rw [e, switchValue, switchValue, card_components_insert_of_rel u w h,
    Finset.card_insert_of_notMem hc] at h2
  omega

include hA in
/-- Switching an edge inside and an edge outside lowers the value by two. -/
theorem switchValue_mixed {a b : C} (ha : a ∈ T₀) (hb : b ∉ T₀) :
    switchValue u w (T₀ ∆ {a, b}) + 2 = switchValue u w T₀ := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have e : T₀ ∆ {a, b} = insert b (T₀.erase a) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    grind
  have hn : ¬ components u w (T₀.erase a) (u b) (w b) := fun h =>
    not_rel_of_notMem hA hb (components_mono u w (Finset.erase_subset a T₀) h)
  have h1 := card_components_insert_of_not_rel u w hn
  have h2 := card_components_insert_of_rel u w (rel_erase hA ha)
  rw [Finset.insert_erase ha] at h2
  have h3 := Finset.card_erase_add_one ha
  have hb' : b ∉ T₀.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [e, switchValue, switchValue, Finset.card_insert_of_notMem hb']
  omega

include hA in
/-- Switching the edges of a class all outside `T₀`. -/
theorem switchValue_union {S : Finset C} (hne : S.Nonempty) (hS : Disjoint T₀ S)
    (hP : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → switchValue u w (T₀ ∆ {a, b}) = switchValue u w T₀) :
    switchValue u w (T₀ ∪ S) + 2 = switchValue u w T₀ + S.card := by
  obtain ⟨a, ha⟩ := hne
  have hout : ∀ x ∈ S, x ∉ T₀ := fun x hx => Finset.disjoint_right.mp hS hx
  have h1 := card_components_insert_of_not_rel u w (not_rel_of_notMem hA (hout a ha))
  have hrel : ∀ b ∈ S, components u w (insert a T₀) (u b) (w b) := by
    intro b hb
    by_cases hab : a = b
    · exact components_apply u w (by simp [hab])
    by_contra h
    have e : T₀ ∆ {a, b} = insert b (insert a T₀) := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      have := hout a ha
      have := hout b hb
      grind
    have h2 := card_components_insert_of_not_rel u w h
    have h3 := hP a ha b hb hab
    have hb' : b ∉ insert a T₀ := by simp [Ne.symm hab, hout b hb]
    rw [e, switchValue, switchValue, Finset.card_insert_of_notMem hb',
      Finset.card_insert_of_notMem (hout a ha)] at h3
    omega
  have heq : components u w (T₀ ∪ S) = components u w (insert a T₀) := by
    refine le_antisymm (Setoid.eqvGen_le ?_) (components_mono u w ?_)
    · rintro p q ⟨c, hc, rfl, rfl⟩
      rcases Finset.mem_union.mp hc with hc | hc
      · exact components_apply u w (Finset.mem_insert_of_mem hc)
      · exact hrel c hc
    · exact Finset.insert_subset (Finset.mem_union_right _ ha) Finset.subset_union_left
  rw [switchValue, switchValue, heq, Finset.card_union_of_disjoint hS]
  omega

include hA in
/-- Switching the edges of a class all inside `T₀`. -/
theorem switchValue_sdiff {S : Finset C} (hne : S.Nonempty) (hS : S ⊆ T₀)
    (hP : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → switchValue u w (T₀ ∆ {a, b}) = switchValue u w T₀) :
    switchValue u w (T₀ \ S) + 2 = switchValue u w T₀ + S.card := by
  obtain ⟨a, ha⟩ := hne
  have hK : Nat.card (Quotient (components u w (T₀.erase a))) =
      Nat.card (Quotient (components u w T₀)) := by
    have h := card_components_insert_of_rel u w (rel_erase hA (hS ha))
    rwa [Finset.insert_erase (hS ha), eq_comm] at h
  have hcut : ∀ b ∈ S, b ≠ a →
      ¬ components u w ((T₀.erase a).erase b) (u b) (w b) := by
    intro b hb hba h
    have hb' : b ∈ T₀.erase a := Finset.mem_erase.mpr ⟨hba, hS hb⟩
    have e : T₀ ∆ {a, b} = (T₀.erase a).erase b := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      have := hS ha
      have := hS hb
      grind
    have h2 := card_components_insert_of_rel u w h
    rw [Finset.insert_erase hb'] at h2
    have h3 := hP a ha b hb (Ne.symm hba)
    have h4 := Finset.card_erase_add_one hb'
    have h5 := Finset.card_erase_add_one (hS ha)
    rw [e, switchValue, switchValue] at h3
    omega
  have key : ∀ R ⊆ S.erase a,
      Nat.card (Quotient (components u w (T₀.erase a \ R))) =
        Nat.card (Quotient (components u w T₀)) + R.card := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _; simpa using hK
    | insert c R hc ih =>
      intro hR
      have hcS := hR (Finset.mem_insert_self c R)
      obtain ⟨hca, hcS⟩ := Finset.mem_erase.mp hcS
      have ih' := ih ((Finset.subset_insert c R).trans hR)
      have hsub : T₀.erase a \ insert c R ⊆ (T₀.erase a).erase c := fun x hx => by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx ⊢
        grind
      have hn : ¬ components u w (T₀.erase a \ insert c R) (u c) (w c) := fun h =>
        hcut c hcS hca (components_mono u w hsub h)
      have h1 := card_components_insert_of_not_rel u w hn
      have e : insert c (T₀.erase a \ insert c R) = T₀.erase a \ R := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        have := hS hcS
        grind
      rw [e, ih'] at h1
      rw [Finset.card_insert_of_notMem hc]
      omega
  have e : T₀.erase a \ S.erase a = T₀ \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    grind
  have h1 := key (S.erase a) subset_rfl
  rw [e] at h1
  have h2 := Finset.card_erase_add_one ha
  have h3 := Finset.card_sdiff_add_card_eq_card hS
  rw [switchValue, switchValue, h1]
  omega

include hA in
/-- **Switching a class of parallel edges.** If switching each edge lowers the value and
switching any two edges of the non-empty set `S` restores it, switching `S` adds `|S| - 2`. -/
theorem switchValue_symmDiff_add_two {S : Finset C} (hne : S.Nonempty)
    (hP : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → switchValue u w (T₀ ∆ {a, b}) = switchValue u w T₀) :
    switchValue u w (T₀ ∆ S) + 2 = switchValue u w T₀ + S.card := by
  have hside : ∀ a ∈ S, ∀ b ∈ S, a ∈ T₀ → b ∈ T₀ := by
    intro a ha b hb hat
    by_contra hbt
    have h1 := switchValue_mixed hA hat hbt
    have h2 := hP a ha b hb fun h => hbt (h ▸ hat)
    omega
  by_cases h : ∃ a ∈ S, a ∈ T₀
  · obtain ⟨a, ha, hat⟩ := h
    have hS : S ⊆ T₀ := fun b hb => hside a ha b hb hat
    have e : T₀ ∆ S = T₀ \ S := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      have := @hS x
      grind
    rw [e]
    exact switchValue_sdiff hA hne hS hP
  · have hS : Disjoint T₀ S := Finset.disjoint_right.mpr fun x hx hxt => h ⟨x, hx, hxt⟩
    have e : T₀ ∆ S = T₀ ∪ S := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_union]
      have h' : x ∈ T₀ → x ∉ S := fun hx => Finset.disjoint_left.mp hS hx
      grind
    rw [e]
    exact switchValue_union hA hne hS hP

end SkeinStructure.SwitchRank
