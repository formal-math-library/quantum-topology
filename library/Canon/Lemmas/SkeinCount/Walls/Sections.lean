/-
The curves of a family at a wall as sections over the parameters.
-/
import Canon.Lemmas.SkeinCount.Cylinder.DiscFamily
import Canon.Lemmas.SkeinCount.Walls.Family

/-!
# Sections at a wall

In a space of curves with an open part `ℝ ⊔ [0, ∞)` the curves of a parameter at a wall are the
values of a section, and from the parameter zero on also those of a second one.

## Main result

* `SkeinsOnBranes.Wall.isCoveringMap`: over paths which avoid zero they form a covering.
-/

open Set Filter Topology

namespace SkeinsOnBranes.Wall

theorem eq_or_eq {q : ℝ ⊕ Ici (0 : ℝ)} {l : ℝ} (h : q ∈ moduli 1 l) :
    q = Sum.inl l ∨ q = half l ∧ 0 ≤ l := by
  rcases q with t | g
  · exact .inl (congrArg Sum.inl h)
  · have h1 := (inr_inter_moduli (one_mul 1) l).subset ⟨mem_range_self g, h⟩
    rw [one_mul] at h1
    exact .inr h1

theorem moduli_eq (l : ℝ) : moduli 1 l = {Sum.inl l} ∪ {c | c = half l ∧ 0 ≤ l} := by
  ext q
  refine ⟨eq_or_eq, ?_⟩
  rintro (rfl | ⟨rfl, h⟩)
  · rfl
  · show 1 * max l 0 = l
    rw [max_eq_left h, one_mul]

theorem finite_moduli (l : ℝ) : (moduli 1 l).Finite := by
  refine ((finite_singleton (half l)).insert (Sum.inl l)).subset fun q hq => ?_
  rcases eq_or_eq hq with h | ⟨h, -⟩
  exacts [.inl h, .inr h]

variable {Ω : Type*} {i : ℝ ⊕ Ici (0 : ℝ) → Ω}

theorem section_inl (hi : Function.Injective i) (l : ℝ) :
    i '' range Sum.inl ∩ i '' moduli 1 l = {i (Sum.inl l)} := by
  rw [← image_inter hi, inl_inter_moduli, image_singleton]

theorem section_inr (hi : Function.Injective i) {l : ℝ} (hl : 0 ≤ l) :
    i '' range Sum.inr ∩ i '' moduli 1 l = {i (half l)} := by
  rw [← image_inter hi, inr_inter_moduli (one_mul 1), one_mul]
  have h : {c | c = half l ∧ 0 ≤ l} = {half l} := by
    ext c
    simp [hl]
  rw [h, image_singleton]

/-- **Over a path which avoids the wall the curves form a covering.** -/
theorem isCoveringMap [TopologicalSpace Ω] [T2Space Ω] (hi : IsOpenEmbedding i)
    {g : unitInterval → ℝ} (hg : Continuous g) (h : ∀ t, g t ≠ 0) :
    IsCoveringMap fun q : {q : unitInterval × Ω | q.2 ∈ i '' moduli 1 (g q.1)} => q.1.1 := by
  rcases Cylinder.pos_or_neg hg h with hpos | hneg
  · refine isCoveringMap_of_sections (m := fun t => i '' moduli 1 (g t)) (ι := Bool)
      (a := fun b t => i (if b then Sum.inl (g t) else half (g t))) (fun b => ?_) ?_ ?_
    · cases b
      · exact hi.continuous.comp (continuous_half.comp hg)
      · exact hi.continuous.comp (continuous_inl.comp hg)
    · intro b c t hbc
      have h' := hi.injective hbc
      cases b <;> cases c <;> simp [half] at h' ⊢
    · intro t
      rw [moduli_eq]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, rfl | ⟨rfl, -⟩, rfl⟩
        exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
      · rintro _ ⟨b, rfl⟩
        refine mem_image_of_mem _ ?_
        cases b
        exacts [.inr ⟨rfl, (hpos t).le⟩, .inl rfl]
  · refine isCoveringMap_of_sections (m := fun t => i '' moduli 1 (g t)) (ι := Unit)
      (a := fun _ t => i (Sum.inl (g t)))
      (fun _ => hi.continuous.comp (continuous_inl.comp hg)) (fun _ _ _ _ => rfl) fun t => ?_
    rw [moduli_eq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl | ⟨rfl, h0⟩, rfl⟩
      exacts [⟨(), rfl⟩, absurd (hneg t) (not_lt.2 h0)]
    · rintro _ ⟨-, rfl⟩
      exact mem_image_of_mem _ (.inl rfl)

end SkeinsOnBranes.Wall
