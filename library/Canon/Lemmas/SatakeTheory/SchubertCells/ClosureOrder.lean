/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stratification
import Mathlib.Topology.JacobsonSpace

/-!
# Strata ordered by their closures

Finitely many disjoint non-empty locally closed sets of which each, as soon as it meets the
closure of another, lies in it, and which cover their closures, are strata for the order of
inclusion in closures.  In a Jacobson space the condition holds when homeomorphisms preserving the
one move any closed point of the other to any other, as for the orbits of a group.

## Main results

* `SatakeTheory.exists_strata_of_closure`: the strata and their order.
* `SatakeTheory.subset_closure_of_transitive`: the condition for orbits.
-/

universe s u

open TopologicalSpace LanglandsStatement

namespace SatakeTheory

/-- In a Jacobson space a locally closed set meeting the closure of `A` lies in it, if
homeomorphisms preserving `A` move any closed point of the set to any other. -/
theorem subset_closure_of_transitive {X : Type u} [TopologicalSpace X] [JacobsonSpace X]
    {A B : Set X} (hB : IsLocallyClosed B)
    (h : ∀ x ∈ B ∩ closedPoints X, ∀ y ∈ B ∩ closedPoints X, ∃ e : X ≃ₜ X, e '' A ⊆ A ∧ e x = y)
    (hne : (closure A ∩ B).Nonempty) : B ⊆ closure A := by
  obtain ⟨x, ⟨hxA, hxB⟩, hx⟩ :=
    nonempty_inter_closedPoints hne (isClosed_closure.isLocallyClosed.inter hB)
  by_contra hBA
  obtain ⟨z, hz, hzA⟩ := Set.not_subset.1 hBA
  obtain ⟨y, ⟨hyB, hyA⟩, hy⟩ := nonempty_inter_closedPoints (Z := B ∩ (closure A)ᶜ) ⟨z, hz, hzA⟩
    (hB.inter isClosed_closure.isOpen_compl.isLocallyClosed)
  obtain ⟨e, he, rfl⟩ := h x ⟨hxB, hx⟩ y ⟨hyB, hy⟩
  exact hyA (closure_mono he (e.image_closure A ▸ Set.mem_image_of_mem e hxA))

/-- **Disjoint locally closed sets, each lying in a closure that it meets, are strata for the
order of inclusion in closures.** -/
theorem exists_strata_of_closure {X : TopCat.{u}} {Λ : Type s} [Finite Λ] (C : Λ → Set X)
    (hloc : ∀ a, IsLocallyClosed (C a)) (hne : ∀ a, (C a).Nonempty)
    (hdisj : Pairwise (Function.onFun Disjoint C))
    (hcover : ∀ a, closure (C a) ⊆ ⋃ b, C b)
    (hmeet : ∀ a b, (closure (C a) ∩ C b).Nonempty → C b ⊆ closure (C a)) :
    ∃ (_ : PartialOrder Λ) (S : Strata X Λ), S.stratum = C ∧
      (∀ a b, a ≤ b ↔ C a ⊆ closure (C b)) ∧
      ∀ a, closure (C a) = S.closedUnion (LowerSet.Iic a) := by
  have hanti : ∀ a b, C a ⊆ closure (C b) → C b ⊆ closure (C a) → a = b := fun a b h h' => by
    by_contra hab
    obtain ⟨U, Z, hU, hZ, hUZ⟩ := hloc a
    -- `C a` is open in the closure of both, and `C b` is dense there
    obtain ⟨x, hx⟩ := hne a
    have hx' : x ∈ U ∩ Z := hUZ ▸ hx
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 (h hx) U hU hx'.1
    have hyZ : y ∈ Z := (closure_minimal (hUZ ▸ Set.inter_subset_right) hZ) (h' hy)
    exact Set.disjoint_left.1 (hdisj hab) (hUZ ▸ ⟨hyU, hyZ⟩) hy
  let o : PartialOrder Λ :=
    { le := fun a b => C a ⊆ closure (C b)
      le_refl := fun a => subset_closure
      le_trans := fun a b c h h' => h.trans (closure_minimal h' isClosed_closure)
      le_antisymm := hanti }
  have hmem : ∀ a x, x ∈ closure (C a) ↔ ∃ b, C b ⊆ closure (C a) ∧ x ∈ C b := fun a x => by
    refine ⟨fun hx => ?_, fun ⟨b, hb, hxb⟩ => hb hxb⟩
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (hcover a hx)
    exact ⟨b, hmeet a b ⟨x, hx, hb⟩, hb⟩
  have hclosed : ∀ L : LowerSet Λ, IsClosed (⋃ a ∈ L, C a) := fun L => by
    have heq : ⋃ a ∈ L, C a = ⋃ a ∈ (L : Set Λ), closure (C a) := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]
      refine ⟨fun ⟨a, ha, hx⟩ => ⟨a, ha, subset_closure hx⟩, fun ⟨a, ha, hx⟩ => ?_⟩
      obtain ⟨b, hb, hxb⟩ := (hmem a x).1 hx
      exact ⟨b, L.lower (show b ≤ a from hb) ha, hxb⟩
    rw [heq]
    exact (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_closure
  let S : Strata X Λ := ⟨C, hloc, hdisj, hclosed⟩
  refine ⟨o, S, rfl, fun _ _ => Iff.rfl, fun a => ?_⟩
  ext x
  exact (hmem a x).trans (Strata.mem_closedUnion S (C := LowerSet.Iic a)).symm

end SatakeTheory
