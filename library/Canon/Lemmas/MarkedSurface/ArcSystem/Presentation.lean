/-
Comparing the ways to write a tagged triangulation as a triangulation with changed tags.
-/
import Canon.Lemmas.MarkedSurface.ArcSystem.Flip

/-!
# Presentations of a tagged triangulation

A tagged triangulation is a triangulation with the tags changed at a set of punctures, in several
ways that differ by exchanges of loops with the arcs they enclose. Two of them agree at a label
that neither encloses, and change the tags alike at every puncture at which no exchanged loop is
centred; and in one of them a given label is that of no loop.

* `ArcSystem.perm_apply_eq_self`: a label not enclosed in both ways is fixed.
* `ArcSystem.mem_iff_mem_of_presentations`: the changes agree away from exchanged loops.
* `ArcSystem.exists_presentation_not_isEnclosing`: a given label can be made no loop.
-/

open Set Function

namespace MarkedSurface.ArcSystem

variable {A V ι : Type*} {S : ArcSystem A V} {T₁ T₂ : ι → A} {e : Equiv.Perm ι}

/-- A label that is enclosed by no loop in either of two presentations is not moved. -/
theorem perm_apply_eq_self (he : ∀ i, T₂ i = T₁ (e i))
    (hcase : ∀ i, e i = i ∨ ∃ b, S.IsLoop (T₁ i) (T₁ (e i)) b ∨ S.IsLoop (T₁ (e i)) (T₁ i) b)
    {i : ι} (h₁ : ∀ j b, ¬ S.IsLoop (T₁ j) (T₁ i) b)
    (h₂ : ∀ j b, ¬ S.IsLoop (T₂ j) (T₂ i) b) : e i = i := by
  rcases hcase i with h | ⟨b, h | h⟩
  · exact h
  · exact absurd (by rwa [he, he, e.apply_symm_apply]) (h₂ (e.symm i) b)
  · exact absurd h (h₁ (e i) b)

/-- A puncture at an end of the arc labelled `j`, around which no loop is exchanged with that arc,
has its tags changed in both presentations or in neither. -/
theorem mem_iff_mem_of_presentations {σ τ : Set V} (he : ∀ i, T₂ i = T₁ (e i))
    (hcase : ∀ i, e i = i ∨ ∃ b, S.IsLoop (T₁ i) (T₁ (e i)) b ∨ S.IsLoop (T₁ (e i)) (T₁ i) b)
    (htag : ∀ i, (S.tag (T₁ i)).toggle σ = (S.tag (T₂ i)).toggle τ)
    {q : V} {j : ι} (hq : S.puncture q) (hj : q ∈ S.ends (T₁ j))
    (hne : ¬ S.IsLoop (T₁ (e j)) (T₁ j) q) : q ∈ σ ↔ q ∈ τ := by
  have h := congrArg Tagged.notched (htag j)
  have harc : (S.tag (T₁ j)).arc = (S.tag (T₂ j)).arc := by
    simpa using congrArg Tagged.arc (htag j)
  have hqa : q ∈ S.ends (S.tag (T₁ j)).arc := ends_subset_ends_tag _ hj
  have h' := Set.ext_iff.1 h q
  rw [Tagged.mem_notched_toggle, Tagged.mem_notched_toggle, ← harc,
    iff_false_left (not_mem_notched_tag hj)] at h'
  by_cases hn : q ∈ (S.tag (T₂ j)).notched
  · exfalso
    have hl := isLoop_of_mem_notched_tag hn
    rcases hcase j with hej | ⟨b, hb | hb⟩
    · rw [he j, hej] at hn
      exact not_mem_notched_tag hj hn
    · rw [he j] at hl
      exact S.not_isLoop_of_isLoop hb _ _ hl
    · rw [he j] at hl
      exact hne ((S.eq_of_isLoop hb hl).2 ▸ hb)
  · simpa [hn, hqa, hq] using h'

/-- A presentation can be changed so that a given label is that of no enclosing loop. -/
theorem exists_presentation_not_isEnclosing [DecidableEq ι] {T : ι → S.Tagged} {σ : Set V}
    {T₀ : ι → A} (hinj : Injective T₀) (hX : S.IsTriangulation (range T₀))
    (htag : ∀ i, T i = (S.tag (T₀ i)).toggle σ) (k : ι) :
    ∃ (σ' : Set V) (T₀' : ι → A), Injective T₀' ∧ S.IsTriangulation (range T₀') ∧
      (∀ i, T i = (S.tag (T₀' i)).toggle σ') ∧ range T₀' = range T₀ ∧
      ¬ S.IsEnclosing (T₀' k) ∧ T₀' k = (T k).arc := by
  by_cases hk : S.IsEnclosing (T₀ k)
  · obtain ⟨a, b, hl⟩ := hk
    obtain ⟨j, rfl⟩ := (hX.enclosed hl (mem_range_self k)).1
    refine ⟨symmDiff {b} σ, T₀ ∘ Equiv.swap j k, hinj.comp (Equiv.injective _),
      by rwa [EquivLike.range_comp], fun i => (htag i).trans (hX.toggle_tag_swap hinj hl σ i).symm,
      EquivLike.range_comp _ _, ?_, ?_⟩
    · rw [comp_apply, Equiv.swap_apply_right]
      exact not_isEnclosing_of_isLoop hl
    · rw [comp_apply, Equiv.swap_apply_right, htag k, Tagged.arc_toggle, (tag_of_isLoop hl).1]
  · exact ⟨σ, T₀, hinj, hX, htag, rfl, hk, by
      rw [htag k, Tagged.arc_toggle, (tag_of_not_isEnclosing hk).1]⟩

end MarkedSurface.ArcSystem
