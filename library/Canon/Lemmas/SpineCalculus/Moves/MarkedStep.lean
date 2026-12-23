/-
Moves of a marked vertex are absorbed.
-/
import Canon.Lemmas.SpineCalculus.Moves.BubbleAbsorbs
import Canon.Lemmas.SpineCalculus.Moves.FlipAbsorbs
import Canon.Lemmas.SpineCalculus.Moves.FlipHexagon

/-!
# Moves of a marked vertex are absorbed

An isotopy carries absorption and growing along, and an adjusted step is absorbed when the step
is. The 2–3 moves and the bubbles are absorbed, so every move of marks is.

## Main results

* `SpineCalculus.LinkedTriangulation.Marked.absorbs_of_markedMove`.
-/

open Finset Relation TuraevViro SpineCalculus.Flip
open scoped unitInterval

noncomputable section

namespace SpineCalculus.LinkedTriangulation.Marked

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] {P P' : Marked M}

/-- An isotopy of marks is absorbed. -/
theorem Absorbs.of_carrying {R : LinkedTriangulation M → LinkedTriangulation M → Prop}
    {g : I → M ≃ₜ M} (hc : Continuous fun p : I × M => g p.1 p.2) (h0 : g 0 = Homeomorph.refl M)
    (C : Carrying (g 1) P.base P'.base) (hm : g 1 P.mark = P'.mark) : Absorbs R P P' := by
  by_cases hP : ∃ x, P.Red x
  · obtain ⟨x, hx⟩ := hP
    obtain ⟨y, hy, hxy⟩ := hx.exists_isIsotopicTo hc h0 C hm
    exact Or.inl ⟨x, y, ⟨P, .refl, hx⟩, ⟨P', .refl, hy⟩, .rel _ _ (Or.inl hxy)⟩
  · obtain ⟨Q, hQ⟩ := exists_grow (not_exists.1 hP)
    obtain ⟨Q', hQ', hm', ⟨D⟩⟩ := hQ.of_carrying C hm
    exact Or.inr ⟨Q, Q', .single hQ, .single hQ', Or.inl ⟨g, hc, h0, ⟨D⟩, hm'⟩, hQ.outside_lt⟩

/-- Moves of marks are absorbed. -/
theorem absorbs_of_markedMove
    (h : MarkedMove (IsAdjusted IsStep) P P') : Absorbs (IsAdjusted IsStep) P P' := by
  rcases h with ⟨g, hc, h0, ⟨C⟩, hm⟩ | ⟨⟨Z, hZ, hiso⟩, hm⟩
  · exact .of_carrying hc h0 C hm
  have hfree : Z.IsFree P.mark := (isStepRelation_isStep.isFree_iff hZ _).2 P.isFree
  refine Absorbs.of_isotopy (Q := ⟨Z, P.mark, hfree⟩) ?_ hiso hm
  rcases hZ with ⟨Q, s, ord, hQ, ⟨C⟩⟩ | ⟨s, ⟨C⟩⟩
  · have hY : (s.flip ord).IsFree P.mark :=
      (s.isFree_flip_iff ord (by omega) (by rw [card_compl, hQ]; simp) _).2 P.isFree
    refine Absorbs.of_isotopy (Q := ⟨s.flip ord, P.mark, hY⟩) ?_ (.of_carrying C) rfl
    by_cases hv : ∃ n, s.nameVertex n = P.mark
    · obtain ⟨n, hn⟩ := hv
      by_cases hnQ : n ∈ Q
      · exact .of_grow (grow_of_apex s ord hQ rfl rfl (d := ⟨n, hnQ⟩) hn)
      · exact absorbs_of_equator s ord hQ rfl rfl (a := ⟨n, mem_compl.2 hnQ⟩) hn
    · simp only [not_exists] at hv
      obtain h | ⟨x, hx, p, hp⟩ :=
        absorbs_or_exists_frontier (P' := ⟨s.flip ord, P.mark, hY⟩) s ord hQ rfl rfl hv
      exacts [h, absorbs_of_frontier_flip s hQ ord rfl rfl hv hx hp]
  · exact Absorbs.of_isotopy (Q := ⟨s.result, P.mark, s.isFree_result_iff.2 P.isFree⟩)
      (absorbs_of_bubble s rfl rfl) (.of_carrying C) rfl

end SpineCalculus.LinkedTriangulation.Marked

end
