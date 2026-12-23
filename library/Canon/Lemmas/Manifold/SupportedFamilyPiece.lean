/-
Restriction of a supported family to one of two disjoint open sets.
-/
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Pieces of supported families

A family supported in the union of two disjoint open sets keeps each of them, as its stages are
joined to the identity, and so gives a family supported in each of them.

## Main results

* `Manifold.IsSupportedFamily.exists_piece`.
-/

open Set Function Filter
open scoped ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One piece of a supported family.** -/
theorem IsSupportedFamily.exists_piece {U U' : Set E} {Θ : ℝ → E → E}
    (h : IsSupportedFamily (U ∪ U') Θ) (hU : IsOpen U) (hU' : IsOpen U') (hd : Disjoint U U') :
    ∃ Ξ, IsSupportedFamily U Ξ ∧ ∀ t, EqOn (Ξ t) (Θ t) U := by
  classical
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  obtain ⟨-, -, -, C, hC, hCU, hid⟩ := id h
  have hid' : ∀ t, ∀ x ∉ C, Θ' t x = x := fun t x hx => by
    simpa [hid t x hx] using (hinv t x).1
  let cut : (ℝ → E → E) → ℝ → E → E := fun F t x => if x ∈ U then F t x else x
  have hkeep : ∀ F, IsSupportedFamily (U ∪ U') F → ∀ t, MapsTo (F t) U U := fun F hF t x hx => by
    have hsub : range (fun s => F s x) ⊆ U ∪ U' := by
      rintro _ ⟨s, rfl⟩
      exact hF.mapsTo s (Or.inl hx)
    have hc : IsPreconnected (range fun s => F s x) :=
      isPreconnected_range (hF.1.continuous.comp (continuous_id.prodMk continuous_const))
    exact hc.subset_left_of_subset_union hU hU' hd hsub ⟨x, ⟨0, hF.2.1 x⟩, hx⟩ ⟨t, rfl⟩
  have hCc : IsCompact (C \ U') := hC.diff hU'
  have hsmooth : ∀ F, IsSupportedFamily (U ∪ U') F → (∀ t, ∀ x ∉ C, F t x = x) →
      ContDiff ℝ ∞ (uncurry (cut F)) := fun F hF hFC => by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, x⟩
    by_cases hx : x ∈ U
    · refine hF.1.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage continuous_snd).mem_nhds (x := (t, x)) hx] with q hq
      exact if_pos (show q.2 ∈ U from hq)
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      have hxC : x ∉ C \ U' := fun hm => (hCU hm.1).elim hx hm.2
      filter_upwards [(hCc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (x := (t, x)) hxC] with q hq
      show cut F q.1 q.2 = q.2
      by_cases hqU : q.2 ∈ U
      · rw [show cut F q.1 q.2 = F q.1 q.2 from if_pos hqU]
        exact hFC _ _ fun hm => hq ⟨hm, disjoint_left.1 hd hqU⟩
      · exact if_neg hqU
  have hcancel : ∀ F G, IsSupportedFamily (U ∪ U') F → (∀ t x, G t (F t x) = x) →
      ∀ t x, cut G t (cut F t x) = x := fun F G hF hFG t x => by
    by_cases hx : x ∈ U
    · simp only [cut, if_pos hx, if_pos (hkeep F hF t hx), hFG]
    · simp only [cut, if_neg hx]
  refine ⟨cut Θ, ⟨hsmooth Θ h hid, fun x => by simp [cut, h.2.1],
    ⟨cut Θ', hsmooth Θ' hΘ' hid', fun t x =>
      ⟨hcancel Θ Θ' h (fun t y => (hinv t y).1) t x,
        hcancel Θ' Θ hΘ' (fun t y => (hinv t y).2) t x⟩⟩,
    C \ U', hCc, fun x hx => (hCU hx.1).resolve_right hx.2, fun t x hx => ?_⟩,
    fun t x hx => if_pos hx⟩
  by_cases hxU : x ∈ U
  · rw [show cut Θ t x = Θ t x from if_pos hxU]
    exact hid t x fun hm => hx ⟨hm, disjoint_left.1 hd hxU⟩
  · exact if_neg hxU

end Manifold
