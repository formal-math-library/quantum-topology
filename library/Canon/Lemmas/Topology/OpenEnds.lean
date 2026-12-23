/-
Spaces with ends deform into the complements of their ends.
-/
import Canon.Lemmas.Topology.DeformsInto
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Removing open ends

A space with finitely many ends, each of which deforms into its boundary, deforms into the
complement of the ends.  A part of a cylinder deforms into each of its slices.

## Main results

* `Set.deformsInto_compl_iUnion`: the complement of finitely many open ends.
* `Set.deformsInto_image_slice`: parts of cylinders.
-/

open Function Topology

namespace Set

/-- A convex set deforms into each of its points. -/
theorem deformsInto_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q) {x : E}
    (hx : x ∈ Q) : DeformsInto Q {x} := by
  refine ⟨⟨fun p => (1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • x, by fun_prop⟩, fun y => ?_, fun p => ?_,
    fun t y hy => ?_, fun y => ?_⟩
  · simp
  · exact hQ p.2.2 hx (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  · rw [mem_singleton_iff] at hy
    simp [hy, ← add_smul]
  · simp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Deformations are carried along partial homeomorphisms. -/
theorem DeformsInto.image_openPartialHomeomorph {Q T : Set X} (h : DeformsInto Q T) (hTQ : T ⊆ Q)
    {e : OpenPartialHomeomorph X Y} (he : Q ⊆ e.source) : DeformsInto (e '' Q) (e '' T) := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  have hs (y : ↥(e '' Q)) : e.symm y ∈ Q := by
    obtain ⟨_, x, hx, rfl⟩ := y
    rwa [e.left_inv (he hx)]
  have ht : e '' Q ⊆ e.target := (image_mono he).trans e.image_source_eq_target.le
  have hc : Continuous fun y : ↥(e '' Q) => (⟨e.symm y, hs y⟩ : Q) :=
    (continuousOn_iff_continuous_domRestrict.1 (e.continuousOn_symm.mono ht)).subtype_mk _
  refine ⟨⟨fun p => e (H (p.1, ⟨e.symm p.2, hs p.2⟩)), ?_⟩, fun y => ?_,
    fun p => mem_image_of_mem e (hQ _), fun t y hy => ?_, fun y => mem_image_of_mem e (h1 _)⟩
  · exact e.continuousOn.comp_continuous
      (H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))) fun p => he (hQ _)
  · exact (congrArg e (h0 _)).trans (e.right_inv (ht y.2))
  · obtain ⟨x, hx, hxy⟩ := hy
    have hy : e.symm y ∈ T := by rwa [← hxy, e.left_inv (he (hTQ hx))]
    exact (congrArg e (hT t _ hy)).trans (e.right_inv (ht y.2))

/-- Part of a cylinder deforms into a slice. -/
theorem deformsInto_image_slice {e : OpenPartialHomeomorph (ℝ × Y) X} {C : Set ℝ}
    (hC : Convex ℝ C) {c : ℝ} (hc : c ∈ C) (he : Prod.fst ⁻¹' C ⊆ e.source) :
    DeformsInto (e '' (Prod.fst ⁻¹' C))
      (e '' (Prod.fst ⁻¹' C) \ e '' (Prod.fst ⁻¹' (C \ {c}))) := by
  rw [← (e.injOn.mono he).image_sdiff_subset (preimage_mono sdiff_subset), ← preimage_sdiff,
    sdiff_sdiff_cancel_left (singleton_subset_iff.2 hc), ← prod_univ, ← prod_univ]
  have h := (deformsInto_of_convex hC hc).prod (deformsInto_of_subset (le_refl (univ : Set Y)))
  exact h.image_openPartialHomeomorph (prod_mono_left (singleton_subset_iff.2 hc))
    (prod_univ.le.trans he)

/-- A space deforms into the complement of finitely many open sets `U k`, when they lie in disjoint
closed sets `E k` which deform into the differences. -/
theorem deformsInto_compl_iUnion {κ : Type*} [Finite κ] {E U : κ → Set X}
    (hE : ∀ k, IsClosed (E k)) (hU : ∀ k, IsOpen (U k)) (hUE : ∀ k, U k ⊆ E k)
    (hd : Pairwise (onFun Disjoint E)) (h : ∀ k, DeformsInto (E k) (E k \ U k)) :
    DeformsInto univ (⋃ k, U k)ᶜ := by
  classical
  cases nonempty_fintype κ
  have hW : IsClosed (⋃ k, U k)ᶜ := (isOpen_iUnion hU).isClosed_compl
  have hs (s : Finset κ) : DeformsInto ((⋃ k, U k)ᶜ ∪ ⋃ k ∈ s, E k) (⋃ k, U k)ᶜ := by
    induction s using Finset.induction_on with
    | empty => exact deformsInto_of_subset (by simp)
    | insert a s ha hs =>
      have hT : E a \ U a ⊆ (⋃ k, U k)ᶜ := fun x hx h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        by_cases hka : k = a
        · exact hx.2 (hka ▸ hk)
        · exact disjoint_left.1 (hd hka) (hUE k hk) hx.1
      have := hs.union (hW.union (isClosed_biUnion_finset fun k _ => hE k)) (hE a) le_rfl
        le_rfl subset_union_left sdiff_subset ?_ (h a)
      · rw [union_eq_left.2 hT, union_assoc, union_comm _ (E a)] at this
        rwa [Finset.set_biUnion_insert]
      · rintro x ⟨⟨hx | hx, hxa⟩, -⟩
        · exact ⟨hx, hxa, fun h => hx (mem_iUnion_of_mem a h)⟩
        · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
          exact absurd hxa (disjoint_left.1 (hd (ne_of_mem_of_not_mem hk ha)) hx)
  have hu : (⋃ k, U k)ᶜ ∪ ⋃ k ∈ Finset.univ, E k = univ := eq_univ_of_univ_subset <| by
    rw [← compl_union_self (⋃ k, U k)]
    simpa using subset_union_of_subset_right (iUnion_mono hUE) _
  exact hu ▸ hs Finset.univ

end Set
