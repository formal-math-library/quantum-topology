/-
The centre lines of a pair of strips of a family of bands are the cores of the bands.
-/
import Canon.Lemmas.Skein.PairPicture
import Canon.Lemmas.Skein.TwoStrand.Cores

/-!
# The cores of the bands in a pair picture

If a family of bands crosses a chart in a pair of strips
(`Skein.StripTube.IsPairPicture`), the cores of the bands meet the image of the cylinder of the
chart in the image of the two centre lines of the strips
(`Skein.StripTube.IsPairPicture.cores_inter`).
-/

open Set

noncomputable section

namespace Skein.StripTube.IsPairPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {δ ρ : ℝ} {b : Fin n → ℝ × ℝ → M}
  {ι : Fin 2 → Fin n} {τ κ e : Fin 2 → ℝ} {q d : Fin 2 → ℝ → ℂ}

/-- The cores of the bands of a family which crosses a chart in a pair of strips meet the image
of the cylinder in the image of the centre lines of the two strips. -/
theorem cores_inter (h : IsPairPicture c δ ρ b ι τ κ e q d) (hb : IsBandFamily IM b) :
    {x | ∃ i s, b i (s, 0) = x} ∩ c '' cyl (Icc (-δ) δ) ρ =
      c '' {p | p 0 ∈ Icc (-δ) δ ∧ ∃ k, cx p = q k (p 0)} := by
  apply Subset.antisymm
  · rintro x ⟨⟨i, s, rfl⟩, hx⟩
    have hx' : b i (s, 0) ∈ bandSet b ∩ c '' cyl (Icc (-δ) δ) ρ :=
      ⟨⟨i, s, 0, by simp, rfl⟩, hx⟩
    rw [h.inter] at hx'
    obtain ⟨p, ⟨hp, hJ⟩, hpx⟩ := hx'
    obtain ⟨k, t, ht, hpt⟩ := mem_iUnion.1 hp
    refine ⟨p, ⟨hJ, k, ?_⟩, hpx⟩
    have hw := h.window k (p 0) hJ t (abs_le.1 ht)
    rw [← hpt, pt_cx, hpx] at hw
    have h1 : |e k * t| ≤ 1 := by rw [abs_mul, h.side k, one_mul]; exact ht
    have h2 := (hb.2.2.2.1 _ _ _ _ _ _ h1 (by simp) hw).2.1
    have h3 : t = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · have := h.side k
        rw [h4, abs_zero] at this
        exact absurd this (by norm_num)
      · exact h4
    rw [hpt, h3]
    simp
  · rintro x ⟨p, ⟨hJ, k, hk⟩, rfl⟩
    have hp : p = pt (p 0) (q k (p 0)) := by rw [← hk, pt_cx]
    refine ⟨⟨ι k, τ k + κ k * p 0, ?_⟩, p, ?_, rfl⟩
    · rw [h.window_core k hJ, ← hp]
    · rw [hp]
      exact h.centre_mem_cyl k hJ

end Skein.StripTube.IsPairPicture
