/-
The points of a skein in standard position that lie on the cores of its bands.
-/
import Canon.Lemmas.Skein.Pictures

/-!
# The strands of a crossing

Inside the ball of a crossing the cores of a family of bands are the two strands of the crossing.

## Main result

* `Skein.Fibred.exists_strand_of_core_eq`
-/

open scoped Manifold ContDiff

open Set

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A point of a core of a family of bands which lies in the image of the standard ball, where
the bands are the standard crossing, is a point of one of the two strands of the crossing. -/
theorem exists_strand_of_core_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hinj : InjOn φ standardBall) {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {i : Fin n} {s : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardBall)
    (h : b i (s, 0) = φ x) :
    (∃ t ∈ Icc (-3 : ℝ) 3, x = overStrip (t, 0) ∧ i = i₁ ∧ ∃ k : ℤ, t₁ + c₁ * t = s + k) ∨
      ∃ t ∈ Icc (-3 : ℝ) 3, x = underStrip (t, 0) ∧ i = i₂ ∧ ∃ k : ℤ, t₂ + c₂ * t = s + k := by
  have hmem : φ x ∈ bandSet b ∩ φ '' standardBall :=
    ⟨⟨i, s, 0, by simp, h⟩, ⟨x, hx, rfl⟩⟩
  rw [hinter] at hmem
  obtain ⟨x', hx', hφ⟩ := hmem
  have hxx : x' = x := hinj hx'.2 hx hφ
  subst hxx
  rw [crossingTangle_inter_standardBall] at hx'
  have he₁0 : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have he₂0 : e₂ ≠ 0 := by
    rintro rfl
    simp at he₂
  rcases hx' with ⟨q, ⟨hq1, hq2⟩, rfl⟩ | ⟨q, ⟨hq1, hq2⟩, rfl⟩
  · left
    have h1 := hover q.1 hq1 q.2 hq2
    have habs : |e₁ * q.2| ≤ 1 := by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hq2
    obtain ⟨hi, ht, hk⟩ := hb.2.2.2.1 i i₁ s 0 (t₁ + c₁ * q.1) (e₁ * q.2) (by simp) habs
      (h.trans h1.symm)
    have hq0 : q.2 = 0 := by
      rcases mul_eq_zero.1 ht.symm with h0 | h0
      · exact absurd h0 he₁0
      · exact h0
    refine ⟨q.1, hq1, ?_, hi, hk⟩
    rw [← hq0]
  · right
    have h1 := hunder q.1 hq1 q.2 hq2
    have habs : |e₂ * q.2| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hq2
    obtain ⟨hi, ht, hk⟩ := hb.2.2.2.1 i i₂ s 0 (t₂ + c₂ * q.1) (e₂ * q.2) (by simp) habs
      (h.trans h1.symm)
    have hq0 : q.2 = 0 := by
      rcases mul_eq_zero.1 ht.symm with h0 | h0
      · exact absurd h0 he₂0
      · exact h0
    refine ⟨q.1, hq1, ?_, hi, hk⟩
    rw [← hq0]

end Skein.Fibred
