import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Bases

/-!
# Induction on open sets from a family closed under intersections

A property of open sets of a second countable space that passes to binary unions when it holds on
the intersection, and to increasing unions, holds on every union of members of a family that is
closed under binary intersections and on which it holds.

## Main statements

* `TopologicalSpace.Opens.induction_of_inf`.
-/

open TopologicalSpace Set

namespace TopologicalSpace.Opens

variable {X : Type*} [TopologicalSpace X] {Q : Opens X → Prop} {B : Set (Opens X)}

/-- The property holds on finite unions of members of the family. -/
theorem foldr_sup_of_inf (hbot : Q ⊥) (hB : ∀ U ∈ B, Q U) (hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B)
    (hsup : ∀ U V, Q U → Q V → Q (U ⊓ V) → Q (U ⊔ V)) (l : List (Opens X)) (hl : ∀ U ∈ l, U ∈ B) :
    Q (l.foldr (· ⊔ ·) ⊥) := by
  induction hn : l.length generalizing l with
  | zero => simpa [List.length_eq_zero_iff.1 hn] using hbot
  | succ n ih =>
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have hl' : ∀ U ∈ l, U ∈ B := fun U hU ↦ hl U (List.mem_cons_of_mem _ hU)
    have hlen : l.length = n := by simpa using hn
    refine hsup _ _ (hB b (hl b List.mem_cons_self)) (ih l hl' hlen) ?_
    have e : b ⊓ l.foldr (· ⊔ ·) ⊥ = (l.map (b ⊓ ·)).foldr (· ⊔ ·) ⊥ := by
      clear hn ih hl' hlen hl
      induction l with
      | nil => simp
      | cons c l ihl => simp only [List.foldr_cons, List.map_cons, inf_sup_left, ihl]
    rw [e]
    refine ih _ (fun U hU ↦ ?_) (by simpa using hlen)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hU
    exact hinf b (hl b List.mem_cons_self) c (hl' c hc)

/-- The property holds on every open set covered by the members of the family it contains. -/
theorem induction_of_inf [SecondCountableTopology X] (hbot : Q ⊥) (hB : ∀ U ∈ B, Q U)
    (hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) (hsup : ∀ U V, Q U → Q V → Q (U ⊓ V) → Q (U ⊔ V))
    (hiSup : ∀ U : ℕ → Opens X, Monotone U → (∀ n, Q (U n)) → Q (⨆ n, U n))
    {U : Opens X} (hU : ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ≤ U) : Q U := by
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable
    (fun V : {V : Opens X // V ∈ B ∧ V ≤ U} ↦ (V.1 : Set X)) fun V ↦ V.1.2
  have hcov : ∀ x ∈ U, ∃ V ∈ T, x ∈ V.1 := fun x hx ↦ by
    obtain ⟨V, hV, hxV, hVU⟩ := hU x hx
    have h : x ∈ ⋃ i ∈ T, (i.1 : Set X) := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨V, hV, hVU⟩, hxV⟩
    simpa using h
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [show U = ⊥ from le_bot_iff.1 fun x hx ↦ by simpa using hcov x hx]
    exact hbot
  · obtain ⟨f, rfl⟩ := hT.exists_eq_range hne
    let W : ℕ → Opens X := fun n ↦ ((List.range n).map fun i ↦ (f i).1).foldr (· ⊔ ·) ⊥
    have hmem : ∀ {n x}, x ∈ W n ↔ ∃ i < n, x ∈ (f i).1 := by
      intro n x
      have h : ∀ l : List ℕ, x ∈ (l.map fun i ↦ (f i).1).foldr (· ⊔ ·) ⊥ ↔
          ∃ i ∈ l, x ∈ (f i).1 := by
        intro l
        induction l with
        | nil => simp
        | cons c l ihl => simp [ihl]
      simpa using h (List.range n)
    have e : U = ⨆ n, W n := by
      refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun n x hx ↦ ?_)
      · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hcov x hx
        exact Opens.mem_iSup.2 ⟨i + 1, hmem.2 ⟨i, Nat.lt_succ_self i, hi⟩⟩
      · obtain ⟨i, -, hi⟩ := hmem.1 hx
        exact (f i).2.2 hi
    rw [e]
    refine hiSup W (fun m n hmn x hx ↦ ?_) fun n ↦
      foldr_sup_of_inf hbot hB hinf hsup _ fun V hV ↦ ?_
    · obtain ⟨i, hi, hxi⟩ := hmem.1 hx
      exact hmem.2 ⟨i, hi.trans_le hmn, hxi⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hV
      exact (f i).2.1

end TopologicalSpace.Opens
