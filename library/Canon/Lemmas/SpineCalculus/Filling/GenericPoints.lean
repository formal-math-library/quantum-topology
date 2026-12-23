/-
Points off finitely many subspaces in convex sets, and what is related through them.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Segment

/-!
# Connectedness through generic points

Finitely many subspaces of codimension at least two leave an open convex set connected. So if
finitely many closed sets cover it and any two of them that share a generic point are related by
an equivalence, then all of them with interior there are related.

## Main results

* `SpineCalculus.Filling.isPreconnected_diff_subspaces`: the complement is connected.
* `SpineCalculus.Filling.rel_of_generic`: the principle.
-/

open Set Module
open scoped Topology

namespace SpineCalculus.Filling

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A non-empty open set is not covered by finitely many proper subspaces. -/
theorem exists_mem_forall_notMem {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    {κ : Type*} (I : Finset κ) (W : κ → Submodule ℝ V) (hW : ∀ i ∈ I, W i ≠ ⊤) :
    ∃ y ∈ U, ∀ i ∈ I, y ∉ W i := by
  classical
  suffices h : ∀ I : Finset κ, (∀ i ∈ I, W i ≠ ⊤) → interior (⋃ i ∈ I, (W i : Set V)) = ∅ by
    by_contra! hc
    refine hne.ne_empty (subset_empty_iff.1 ?_)
    rw [← h I hW]
    exact interior_maximal (fun y hy => by
      obtain ⟨i, hi, hyi⟩ := hc y hy
      exact mem_biUnion hi hyi) hU
  intro I hI
  induction I using Finset.induction with
  | empty => simp
  | insert i I _ ih =>
    rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
      (W i).closed_of_finiteDimensional (ih fun j hj => hI j (Finset.mem_insert_of_mem hj))]
    by_contra hne'
    exact hI i (Finset.mem_insert_self i I)
      ((W i).eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.2 hne'))

/-- An open convex set less finitely many subspaces of codimension at least two is connected. -/
theorem isPreconnected_diff_subspaces {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) {κ : Type*}
    (I : Finset κ) (W : κ → Submodule ℝ V) (hW : ∀ i ∈ I, finrank ℝ (W i) + 2 ≤ finrank ℝ V) :
    IsPreconnected {y ∈ U | ∀ i ∈ I, y ∉ W i} := by
  classical
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  let W' : κ × Bool → Submodule ℝ V := fun z => W z.1 ⊔ ℝ ∙ (if z.2 then x else y)
  have hW' : ∀ z ∈ I ×ˢ (Finset.univ : Finset Bool), W' z ≠ ⊤ := fun z hz htop => by
    obtain ⟨hz, -⟩ := Finset.mem_product.1 hz
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (W z.1)
      (ℝ ∙ (if z.2 then x else y))
    have h2 : finrank ℝ ↥(ℝ ∙ (if z.2 then x else y)) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({if z.2 then x else y} : Set V)
    have h3 : finrank ℝ ↥(W' z) = finrank ℝ V := by rw [htop, finrank_top]
    have := hW _ hz
    simp only [W'] at h3
    omega
  obtain ⟨m, hmU, hm⟩ := exists_mem_forall_notMem hU ⟨x, hx.1⟩ _ W' hW'
  have hseg : ∀ {b : Bool} {z : V}, z = (if b then x else y) → z ∈ U → (∀ i ∈ I, z ∉ W i) →
      segment ℝ z m ⊆ {y ∈ U | ∀ i ∈ I, y ∉ W i} := by
    intro b z hb hzU hz w hw
    refine ⟨hc.segment_subset hzU hmU hw, fun i hi hwW => ?_⟩
    obtain ⟨r, s, -, -, hrs, rfl⟩ := hw
    rcases eq_or_ne s 0 with rfl | hs
    · rw [add_zero] at hrs
      exact hz i hi (by simpa [hrs] using hwW)
    · refine hm (i, b) (Finset.mem_product.2 ⟨hi, Finset.mem_univ b⟩) ?_
      have h : s • m ∈ W' (i, b) := by
        rw [← add_sub_cancel_left (r • z) (s • m)]
        exact sub_mem (Submodule.mem_sup_left hwW)
          (Submodule.mem_sup_right
            (Submodule.smul_mem _ r (hb ▸ Submodule.mem_span_singleton_self z)))
      exact ((W' (i, b)).smul_mem_iff hs).1 h
  refine ⟨segment ℝ x m ∪ segment ℝ y m, union_subset (hseg (b := true) rfl hx.1 hx.2)
    (hseg (b := false) rfl hy.1 hy.2), .inl (left_mem_segment ℝ x m),
    .inr (left_mem_segment ℝ y m), ?_⟩
  exact (convex_segment x m).isPreconnected.union m (right_mem_segment ℝ x m)
    (right_mem_segment ℝ y m) (convex_segment y m).isPreconnected

/-- **Relation through generic points.** If finitely many closed sets cover an open convex set and
any two that share a point off the given subspaces of codimension at least two are related, then
any two with interior in the open set are related. -/
theorem rel_of_generic {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U) {κ : Type*} (I : Finset κ)
    (C : κ → Set V) (hC : ∀ i ∈ I, IsClosed (C i)) (hcov : U ⊆ ⋃ i ∈ I, C i) {μ : Type*}
    (J : Finset μ) (W : μ → Submodule ℝ V) (hW : ∀ j ∈ J, finrank ℝ (W j) + 2 ≤ finrank ℝ V)
    {R : κ → κ → Prop} (hR : Equivalence R)
    (h : ∀ y ∈ U, (∀ j ∈ J, y ∉ W j) → ∀ i ∈ I, ∀ j ∈ I, y ∈ C i → y ∈ C j → R i j)
    {i j : κ} (hi : i ∈ I) (hj : j ∈ I) (hiU : (interior (C i) ∩ U).Nonempty)
    (hjU : (interior (C j) ∩ U).Nonempty) : R i j := by
  by_contra hij
  set G := {y ∈ U | ∀ j ∈ J, y ∉ W j}
  have hproper : ∀ k ∈ J, W k ≠ ⊤ := fun k hk htop => by
    have := hW k hk
    rw [htop, finrank_top] at this
    omega
  have hne : ∀ k ∈ I, (interior (C k) ∩ U).Nonempty → ∀ P : κ → Prop, P k →
      (G ∩ ⋃ l ∈ {l | l ∈ I ∧ P l}, C l).Nonempty := fun k hk hkU P hP => by
    obtain ⟨y, hy, hy'⟩ := exists_mem_forall_notMem (isOpen_interior.inter hU) hkU J W hproper
    exact ⟨y, ⟨hy.2, hy'⟩,
      mem_biUnion (show k ∈ {l | l ∈ I ∧ P l} from ⟨hk, hP⟩) (interior_subset hy.1)⟩
  set A := ⋃ l ∈ {l | l ∈ I ∧ R i l}, C l with hA
  set B := ⋃ l ∈ {l | l ∈ I ∧ ¬ R i l}, C l with hB
  have hcl : ∀ P : κ → Prop, IsClosed (⋃ l ∈ {l | l ∈ I ∧ P l}, C l) := fun P =>
    (I.finite_toSet.subset fun l hl => hl.1).isClosed_biUnion fun l hl => hC l hl.1
  have hsub : G ⊆ A ∪ B := fun y hy => by
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (hcov hy.1)
    by_cases hil : R i l
    · exact .inl (mem_biUnion (show l ∈ {l | l ∈ I ∧ R i l} from ⟨hl, hil⟩) hyl)
    · exact .inr (mem_biUnion (show l ∈ {l | l ∈ I ∧ ¬ R i l} from ⟨hl, hil⟩) hyl)
  have hGA : (G ∩ A).Nonempty := hne i hi hiU (R i) (hR.refl i)
  have hGB : (G ∩ B).Nonempty := hne j hj hjU (fun l => ¬ R i l) hij
  have hpre : IsPreconnected G := isPreconnected_diff_subspaces hU hc J W hW
  obtain ⟨y, ⟨hyU, hyW⟩, hy1, hy2⟩ :=
    isPreconnected_closed_iff.1 hpre A B (hcl _) (hcl _) hsub hGA hGB
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy1
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy2
  obtain ⟨hkI, hik⟩ := hk
  obtain ⟨hlI, hil⟩ := hl
  exact hil (hR.trans hik (h y hyU hyW k hkI l hlI hyk hyl))

end SpineCalculus.Filling
