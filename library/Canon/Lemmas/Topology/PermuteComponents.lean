/-
A homeomorphism preserving a finite disjoint union of compact connected sets permutes them.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Homeomorphisms permuting the pieces of a disjoint union

Let `c i` be finitely many pairwise disjoint, non-empty, compact, connected subsets of a Hausdorff
space, for instance the curves of a multicurve on a surface.  A homeomorphism `g` that maps their
union onto itself maps each `c i` onto some `c j`, and `i ↦ j` is a permutation.  In particular a
positive power of `g` maps each `c i` onto itself.

## Main results

* `IsPreconnected.subset_of_subset_iUnion_of_isClosed`: a preconnected set inside a finite union
  of pairwise disjoint closed sets lies in any one of them that it meets.
* `Homeomorph.exists_perm_image_eq`: the permutation of the pieces.
* `Homeomorph.exists_pow_image_eq`: a positive power preserves a given piece.
-/

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]

/-- A preconnected set contained in a finite union of pairwise disjoint closed sets is contained
in any one of them that it meets. -/
theorem IsPreconnected.subset_of_subset_iUnion_of_isClosed {c : ι → Set X}
    (hc : ∀ i, IsClosed (c i)) (hd : Pairwise (Function.onFun Disjoint c)) {s : Set X}
    (hs : IsPreconnected s) (hsub : s ⊆ ⋃ i, c i) {j : ι} (hj : (s ∩ c j).Nonempty) :
    s ⊆ c j := by
  classical
  set t' : Set X := ⋃ i ∈ {i | i ≠ j}, c i with ht'
  have hcl : IsClosed t' := (Set.toFinite {i | i ≠ j}).isClosed_biUnion fun i _ => hc i
  have hcov : s ⊆ c j ∪ t' := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_biUnion (show i ∈ {i | i ≠ j} from hij) hi)
  have hdis : c j ∩ t' = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxj hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    exact (hd hi).le_bot ⟨hxi, hxj⟩
  have hempty : ¬ (s ∩ t').Nonempty := by
    intro hne
    have := isPreconnected_closed_iff.1 hs (c j) t' (hc j) hcl hcov hj hne
    rw [hdis] at this
    simp at this
  intro x hx
  rcases hcov hx with h | h
  · exact h
  · exact absurd ⟨x, hx, h⟩ hempty

namespace Homeomorph

/-- If a homeomorphism `g` maps the union of finitely many pairwise disjoint, compact, connected,
non-empty sets `c i` of a Hausdorff space onto itself, then it permutes them: there is a
permutation `e` of the indices with `g '' c i = c (e i)`. -/
theorem exists_perm_image_eq [T2Space X] {c : ι → Set X} (hcomp : ∀ i, IsCompact (c i))
    (hconn : ∀ i, IsConnected (c i)) (hd : Pairwise (Function.onFun Disjoint c)) (g : X ≃ₜ X)
    (hg : g '' (⋃ i, c i) = ⋃ i, c i) : ∃ e : Equiv.Perm ι, ∀ i, g '' c i = c (e i) := by
  have hcl : ∀ i, IsClosed (c i) := fun i => (hcomp i).isClosed
  -- every homeomorphism mapping the union into itself maps each piece into a piece
  have key : ∀ h : X ≃ₜ X, h '' (⋃ i, c i) ⊆ ⋃ i, c i → ∀ i, ∃ j, h '' c i ⊆ c j := by
    intro h hh i
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    have hsub : h '' c i ⊆ ⋃ i, c i := (image_mono (subset_iUnion c i)).trans hh
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (mem_image_of_mem h hx))
    exact ⟨j, ((hconn i).isPreconnected.image h h.continuous.continuousOn)
      |>.subset_of_subset_iUnion_of_isClosed hcl hd hsub ⟨h x, mem_image_of_mem h hx, hj⟩⟩
  have hg' : g.symm '' (⋃ i, c i) = ⋃ i, c i := by
    conv_lhs => rw [← hg]
    rw [← image_comp, g.symm_comp_self, image_id]
  choose p hp using key g hg.subset
  choose q hq using key g.symm hg'.subset
  have hqp : ∀ i, q (p i) = i := by
    intro i
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    have h1 : x ∈ c (q (p i)) := by
      have := hq (p i) (mem_image_of_mem g.symm (hp i (mem_image_of_mem g hx)))
      simpa using this
    by_contra hne
    exact (hd hne).le_bot ⟨h1, hx⟩
  have hpq : ∀ j, p (q j) = j := by
    intro j
    obtain ⟨y, hy⟩ := (hconn j).nonempty
    have h1 : y ∈ c (p (q j)) := by
      have := hp (q j) (mem_image_of_mem g (hq j (mem_image_of_mem g.symm hy)))
      simpa using this
    by_contra hne
    exact (hd hne).le_bot ⟨h1, hy⟩
  refine ⟨⟨p, q, hqp, hpq⟩, fun i => Subset.antisymm (hp i) ?_⟩
  intro y hy
  have h1 : g.symm y ∈ c i := by
    have := hq (p i) (mem_image_of_mem g.symm hy)
    rwa [hqp] at this
  exact ⟨g.symm y, h1, g.apply_symm_apply y⟩

/-- If a homeomorphism `g` maps the union of finitely many pairwise disjoint, compact, connected,
non-empty sets `c i` of a Hausdorff space onto itself, then for each `i` some positive power of
`g` maps `c i` onto itself. -/
theorem exists_pow_image_eq [T2Space X] {c : ι → Set X} (hcomp : ∀ i, IsCompact (c i))
    (hconn : ∀ i, IsConnected (c i)) (hd : Pairwise (Function.onFun Disjoint c)) (g : X ≃ₜ X)
    (hg : g '' (⋃ i, c i) = ⋃ i, c i) (i : ι) :
    ∃ m : ℕ, 0 < m ∧ (g ^ m : X ≃ₜ X) '' c i = c i := by
  obtain ⟨e, he⟩ := exists_perm_image_eq hcomp hconn hd g hg
  have hpow : ∀ m : ℕ, ∀ i, (g ^ m : X ≃ₜ X) '' c i = c ((e ^ m) i) := by
    intro m
    induction m with
    | zero =>
      intro i
      rw [pow_zero, pow_zero]
      exact image_id (c i)
    | succ m ih =>
      intro i
      have h1 : ((g ^ (m + 1) : X ≃ₜ X) : X → X) = (g ^ m : X ≃ₜ X) ∘ g := by
        rw [pow_succ]
        rfl
      rw [h1, image_comp, he, ih, pow_succ]
      rfl
  refine ⟨orderOf e, orderOf_pos e, ?_⟩
  rw [hpow, pow_orderOf_eq_one]
  rfl

end Homeomorph
