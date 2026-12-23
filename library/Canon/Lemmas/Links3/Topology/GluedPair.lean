import Mathlib.Analysis.Complex.Basic

/-!
# Gluing pairs of boxes in `ℂ × ℂ`

* `Published3.exists_disjoint_discs`: finitely many disjoint round discs in the open unit disc.
* `Published3.exists_glue_boxes`: the boxes over pairs of disjoint discs can be glued to each other,
  and nothing else is identified.
-/

open Set Metric

namespace Published3

/-- The open unit disc contains any finite number of disjoint closed round discs. -/
theorem exists_disjoint_discs (ι : Type*) [Finite ι] : ∃ (c : ι → ℂ) (r : ℝ), 0 < r ∧
    (∀ x, closedBall (c x) r ⊆ ball 0 1) ∧
      Pairwise fun x y => Disjoint (closedBall (c x) r) (closedBall (c y) r) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun x => ((e x : ℝ) / (n + 1) : ℝ), 1 / (3 * (n + 1)), by positivity, fun x => ?_,
    fun x y hxy => closedBall_disjoint_closedBall ?_⟩
  · refine closedBall_subset_ball' ?_
    have h : ((e x : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e x).2
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← div_div,
      ← add_div, div_lt_one hn]
    linarith
  · have h : (1 : ℝ) ≤ |((e x : ℕ) : ℝ) - (e y : ℕ)| := by
      have h : ((e x : ℕ) : ℤ) - (e y : ℕ) ≠ 0 := fun h => hxy (e.injective (Fin.ext (by omega)))
      exact_mod_cast Int.one_le_abs h
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← sub_div, norm_div,
      Real.norm_eq_abs, Real.norm_of_nonneg hn.le, ← div_div, ← add_div,
      div_lt_div_iff_of_pos_right hn]
    linarith

/-- The boxes over pairs of disjoint discs can be glued to each other by involutions `σ i` of the
product of two unit discs: some continuous map of `ℂ × ℂ` identifies the corresponding points of
the two boxes of each pair, and no others. -/
theorem exists_glue_boxes {k : ℕ} {c : Fin k × Bool → ℂ} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i)
    (hd : Pairwise fun x y => Disjoint (closedBall (c x) (r x.1)) (closedBall (c y) (r y.1)))
    {σ : Fin k → ℂ × ℂ → ℂ × ℂ} (hσ : ∀ i, Function.Involutive (σ i))
    (hm : ∀ i, MapsTo (σ i) (closedBall 0 1) (closedBall 0 1)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (F : ℂ × ℂ → X), Continuous F ∧ ∀ p q, F p = F q ↔
      p = q ∨ ∃ i b, ∃ z ∈ closedBall (0 : ℂ × ℂ) 1, p = (c (i, b) + r i * z.1, z.2) ∧
        q = (c (i, !b) + r i * (σ i z).1, (σ i z).2) := by
  have hb : ∀ x, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1,
      c x + r x.1 * z.1 ∈ closedBall (c x) (r x.1) := fun x z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hr _).le]
    exact mul_le_of_le_one_right (hr _).le ((norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz))
  let s : Setoid (ℂ × ℂ) :=
    { r := fun p q => p = q ∨ ∃ i b, ∃ z ∈ closedBall (0 : ℂ × ℂ) 1,
        p = (c (i, b) + r i * z.1, z.2) ∧ q = (c (i, !b) + r i * (σ i z).1, (σ i z).2)
      iseqv := by
        refine ⟨fun p => .inl rfl, ?_, ?_⟩
        · rintro p q (h | ⟨i, b, z, hz, rfl, rfl⟩)
          exacts [.inl h.symm, .inr ⟨i, !b, σ i z, hm i hz, rfl, by rw [hσ i z, Bool.not_not]⟩]
        · rintro p q t (rfl | ⟨i, b, z, hz, rfl, rfl⟩) (rfl | ⟨j, b', w, hw, h, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨j, b', w, hw, h, rfl⟩
          · exact .inr ⟨i, b, z, hz, rfl, rfl⟩
          · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            simp only at h1 h2
            obtain h3 | h3 := eq_or_ne (i, !b) (j, b')
            · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
              have h4 : σ i z = w := Prod.ext
                (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr i).ne') (add_left_cancel h1)) h2
              exact .inl (by rw [← h4, hσ i z, Bool.not_not])
            · exact absurd (h1 ▸ hb (j, b') w hw)
                (disjoint_left.1 (hd h3) (hb (i, !b) _ (hm i hz))) }
  exact ⟨Quotient s, inferInstance, Quotient.mk s, continuous_quot_mk, fun p q => Quotient.eq⟩

end Published3
