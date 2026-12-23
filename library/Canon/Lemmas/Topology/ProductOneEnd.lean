/-
The product of a non-compact connected space with the line has one end.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The end of a product with the line

Let `P` be a connected, non-compact space.  Outside a box `C × [a, b]` with `C`
compact, the space `P × ℝ` is connected: over every point off `C` the whole line is there, and it
joins the half above the box to the half below.  So a compact set cuts `P × ℝ` into two open
parts, one of which lies in a compact set.

## Main results

* `exists_isCompact_isPreconnected_compl`: every compact set lies in a compact set with
  preconnected complement.
* `subset_isCompact_or`: one of two complementary open parts lies in a compact set.
-/

open Set

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] [ConnectedSpace P]
  [NoncompactSpace P]

/-- In a space homeomorphic to the product of a connected non-compact space with the
line, every compact set lies in a compact set with preconnected complement. -/
theorem exists_isCompact_isPreconnected_compl (e : X ≃ₜ P × ℝ) {K : Set X} (hK : IsCompact K) :
    ∃ B, IsCompact B ∧ K ⊆ B ∧ IsPreconnected Bᶜ := by
  set C : Set P := (fun x => (e x).1) '' K with hC
  have hCc : IsCompact C := hK.image (continuous_fst.comp e.continuous)
  obtain ⟨a, ha⟩ := (hK.image (continuous_snd.comp e.continuous)).bddBelow
  obtain ⟨b, hb⟩ := (hK.image (continuous_snd.comp e.continuous)).bddAbove
  refine ⟨e ⁻¹' (C ×ˢ Icc a b), e.isCompact_preimage.2 (hCc.prod isCompact_Icc), fun x hx =>
    ⟨mem_image_of_mem _ hx, ha (mem_image_of_mem (fun x => (e x).2) hx),
      hb (mem_image_of_mem (fun x => (e x).2) hx)⟩, ?_⟩
  rw [← preimage_compl]
  refine (?_ : IsPreconnected (C ×ˢ Icc a b)ᶜ).preimage_of_isOpenMap e.injective e.isOpenMap
    (by simp)
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem C).1 fun h =>
    noncompact_univ P (h ▸ hCc)
  -- everything is joined to the point `(q, b + 1)`
  refine isPreconnected_of_forall (q, b + 1) fun z hz => ?_
  have hline : ∀ p ∉ C, ({p} : Set P) ×ˢ (univ : Set ℝ) ⊆ (C ×ˢ Icc a b)ᶜ := fun p hp x hx h =>
    hp (mem_singleton_iff.1 hx.1 ▸ h.1)
  have htop : (univ : Set P) ×ˢ Ioi b ⊆ (C ×ˢ Icc a b)ᶜ := fun x hx h => (h.2.2.trans_lt hx.2).false
  have hbot : (univ : Set P) ×ˢ Iio a ⊆ (C ×ˢ Icc a b)ᶜ := fun x hx h => (hx.2.trans_le h.2.1).false
  have hpc : ∀ p, IsPreconnected (({p} : Set P) ×ˢ (univ : Set ℝ)) := fun p =>
    isPreconnected_singleton.prod isPreconnected_univ
  have hT : IsPreconnected ((univ : Set P) ×ˢ Ioi b) := isPreconnected_univ.prod isPreconnected_Ioi
  have hb1 : b < b + 1 := by linarith
  by_cases hz2 : z.1 ∈ C
  · rcases not_and_or.1 (show ¬ (a ≤ z.2 ∧ z.2 ≤ b) from fun h => hz ⟨hz2, h⟩) with h | h
    · refine ⟨((univ : Set P) ×ˢ Iio a ∪ ({q} : Set P) ×ˢ univ) ∪ (univ : Set P) ×ˢ Ioi b,
        union_subset (union_subset hbot (hline q hq)) htop, Or.inr ⟨trivial, hb1⟩,
        Or.inl (Or.inl ⟨trivial, not_le.1 h⟩), ?_⟩
      have hne₁ : ((univ : Set P) ×ˢ Iio a ∩ ({q} : Set P) ×ˢ univ).Nonempty :=
        ⟨(q, a - 1), ⟨trivial, by simp⟩, rfl, trivial⟩
      have hne₂ : (((univ : Set P) ×ˢ Iio a ∪ ({q} : Set P) ×ˢ univ) ∩
          (univ : Set P) ×ˢ Ioi b).Nonempty := ⟨(q, b + 1), Or.inr ⟨rfl, trivial⟩, trivial, hb1⟩
      exact IsPreconnected.union' hne₂
        (IsPreconnected.union' hne₁ (isPreconnected_univ.prod isPreconnected_Iio) (hpc q)) hT
    · exact ⟨_, htop, ⟨trivial, hb1⟩, ⟨trivial, not_le.1 h⟩, hT⟩
  · exact ⟨({z.1} : Set P) ×ˢ univ ∪ (univ : Set P) ×ˢ Ioi b, union_subset (hline _ hz2) htop,
      Or.inr ⟨trivial, hb1⟩, Or.inl ⟨rfl, trivial⟩,
      IsPreconnected.union' ⟨(z.1, b + 1), ⟨rfl, trivial⟩, trivial, hb1⟩ (hpc _) hT⟩

/-- A compact set cuts such a space into open parts of which one lies in a compact set. -/
theorem subset_isCompact_or (e : X ≃ₜ P × ℝ) {K U V : Set X} (hK : IsCompact K) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hcov : Kᶜ ⊆ U ∪ V) :
    ∃ B, IsCompact B ∧ K ⊆ B ∧ (U ⊆ B ∨ V ⊆ B) := by
  obtain ⟨B, hB, hKB, hconn⟩ := exists_isCompact_isPreconnected_compl e hK
  refine ⟨B, hB, hKB, ?_⟩
  rcases hconn.subset_or_subset hU hV hUV ((compl_subset_compl.2 hKB).trans hcov) with h | h
  · refine Or.inr fun x hx => by_contra fun hxB => ?_
    exact hUV.le_bot ⟨h hxB, hx⟩
  · refine Or.inl fun x hx => by_contra fun hxB => ?_
    exact hUV.le_bot ⟨hx, h hxB⟩
