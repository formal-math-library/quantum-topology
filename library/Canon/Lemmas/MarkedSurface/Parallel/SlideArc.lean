import Canon.Lemmas.MarkedSurface.Parallel.SlideCircle

/-!
# Sliding the core of a pinched collar of an arc

A collar of an arc between two points is a continuous map `c` of the rectangle
`[0, 1] × [-1, 1]` that collapses the two sides `{0} × [-1, 1]` and `{1} × [-1, 1]` to the end
points of the arc and is injective on the rest, with `c ((0, 1) × (-1, 1))` open. Such a collar
carries an isotopy, the identity off the collar and at the two end points, that moves the core
`c (t, 0)` to the level `s / 2`.

* `MarkedSurface.exists_isotopy_of_collar_arc`: the isotopy of a pinched collar of an arc.
-/

namespace MarkedSurface

/-- A collar of an arc, pinched at the two ends, carries an isotopy, the identity
off the collar and at the two ends, that moves the core to the level `s / 2`. -/
theorem exists_isotopy_of_collar_arc {X : Type*} [TopologicalSpace X] [T2Space X]
    {c : ℝ × ℝ → X} (hc : ContinuousOn c (Set.Icc 0 1 ×ˢ Set.Icc (-1) 1))
    (hend : ∀ y ∈ Set.Icc (-1 : ℝ) 1, c (0, y) = c (0, 0) ∧ c (1, y) = c (1, 0))
    (hinj : Set.InjOn c (Set.Ioo 0 1 ×ˢ Set.Icc (-1) 1))
    (hne : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, c q ≠ c (0, 0) ∧ c q ≠ c (1, 0))
    (hopen : IsOpen (c '' (Set.Ioo 0 1 ×ˢ Set.Ioo (-1) 1))) :
    ∃ Φ : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => Φ x.1 x.2) ∧
      Φ 0 = Homeomorph.refl X ∧
      (∀ s, ∀ x ∉ c '' (Set.Ioo 0 1 ×ˢ Set.Icc (-1) 1), Φ s x = x) ∧
      ∀ (s : unitInterval), ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ s (c (t, 0)) = c (t, (s : ℝ) / 2) := by
  -- the collar as a map of the product of the compact interval `[0, 1]` and the line
  have hc' : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × ℝ => c ((p.1 : ℝ), p.2))
      (Set.univ ×ˢ Set.Icc (-1) 1) :=
    hc.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨p.1.2, hp.2⟩
  -- the fibres over the two end points are collapsed to the end points
  have hends : ∀ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ∉ Set.Ioo (0 : ℝ) 1 → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (c ((t : ℝ), y) = c (0, 0) ∨ c ((t : ℝ), y) = c (1, 0)) ∧
        ∀ w ∈ Set.Icc (-1 : ℝ) 1, c ((t : ℝ), w) = c ((t : ℝ), y) := by
    intro t ht y hy
    have h01 : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
      rcases eq_or_lt_of_le t.2.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le t.2.2 with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ ht
    rcases h01 with h | h
    · rw [h]
      exact ⟨Or.inl (hend y hy).1, fun w hw => by rw [(hend w hw).1, (hend y hy).1]⟩
    · rw [h]
      exact ⟨Or.inr (hend y hy).2, fun w hw => by rw [(hend w hw).2, (hend y hy).2]⟩
  obtain ⟨Φ, hΦ, h0, hoff, hon⟩ := exists_isotopy_of_collar hc'
    (fun t y t' y' hy hy' h => by
      by_cases ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · by_cases ht' : (t' : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        · have h2 := Prod.mk.inj
            (hinj (x₁ := ((t : ℝ), y)) (x₂ := ((t' : ℝ), y')) ⟨ht, hy⟩ ⟨ht', hy'⟩ h)
          exact Or.inl ⟨Subtype.ext h2.1, h2.2⟩
        · have h2 := hne ((t : ℝ), y) ⟨ht, hy⟩
          rcases (hends t' ht' y' hy').1 with h3 | h3
          · exact absurd (h.trans h3) h2.1
          · exact absurd (h.trans h3) h2.2
      · by_cases ht' : (t' : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        · have h2 := hne ((t' : ℝ), y') ⟨ht', hy'⟩
          rcases (hends t ht y hy).1 with h3 | h3
          · exact absurd (h.symm.trans h3) h2.1
          · exact absurd (h.symm.trans h3) h2.2
        · exact Or.inr ⟨(hends t ht y hy).2, (hends t' ht' y' hy').2⟩)
    hopen
    (by
      rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      exact ⟨(⟨t, Set.Ioo_subset_Icc_self ht⟩, y),
        ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hy⟩, rfl⟩)
    (fun t y hy hnot => by
      by_cases ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · rcases eq_or_lt_of_le hy.1 with h | h
        · exact Or.inl h.symm
        · rcases eq_or_lt_of_le hy.2 with h' | h'
          · exact Or.inr (Or.inl h')
          · exact absurd ⟨((t : ℝ), y), ⟨ht, h, h'⟩, rfl⟩ hnot
      · exact Or.inr (Or.inr (hends t ht y hy).2))
  refine ⟨Φ, hΦ, h0, fun s x hx => ?_, fun s t ht => ?_⟩
  · by_cases hx' : x ∈ (fun p : Set.Icc (0 : ℝ) 1 × ℝ => c ((p.1 : ℝ), p.2)) ''
        (Set.univ ×ˢ Set.Icc (-1) 1)
    · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hx'
      have ht : (t : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := fun ht => hx ⟨((t : ℝ), y), ⟨ht, hy⟩, rfl⟩
      rw [hon s t y hy]
      exact (hends t ht y hy).2 _ (add_half_mul_one_sub_abs_mem_Icc s.2 hy)
    · exact hoff s x hx'
  · have h := hon s ⟨t, ht⟩ 0 ⟨by norm_num, by norm_num⟩
    simpa using h

end MarkedSurface
