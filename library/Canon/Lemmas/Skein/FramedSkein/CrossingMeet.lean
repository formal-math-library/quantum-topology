/-
Where the curves of a changing crossing meet.
-/
import Canon.Lemmas.Skein.FramedSkein.CrossingWindows

/-!
# The double points of a changing crossing

Along the change of a crossing of a family of bands of `ℝ³` (`Skein.CrossingJump.push`), the
edge `τ = 1` of a band and the edge `τ = -1` of a band meet only at the middle stage `v = 1/2`,
when the two strands lie in the plane of the crossing, and only where an edge of the upper band
crosses an edge of the lower band.

## Main result

* `Skein.CrossingJump.IsCrossing.eq_of_push_eq`: the stage and the window coordinates of a common
  point.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace CrossingJump

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

open StripSurgery (coord)

open KauffmanSphere (E3)

variable {φ : E3 → E3} {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

namespace IsCrossing

/-- Every point of a curve of the changing crossing is a point of the pushed upper strand, a
point of the pushed lower strand, or a point of the family outside the ball. -/
theorem push_cases (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (v : ℝ) (k : Fin n) (u : ℝ)
    {τ : ℝ} (hτ : |τ| ≤ 1) :
    (k = i₁ ∧ |coord t₁ c₁ u| ≤ 3 ∧ push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ k τ v u =
        cubeMap φ (ovPt (e₁ * τ) (1 - 2 * v) (coord t₁ c₁ u))) ∨
      (k = i₂ ∧ |coord t₂ c₂ u| ≤ 3 ∧ push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ k τ v u =
        cubeMap φ (unPt (e₂ * τ) (1 - 2 * v) (coord t₂ c₂ u))) ∨
      (push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ k τ v u = coords3 (b k (u, τ)) ∧
        b k (u, τ) ∉ φ '' standardBall) := by
  by_cases hA : k = i₁ ∧ |coord t₁ c₁ u| ≤ 3
  · obtain ⟨hk, hs⟩ := hA
    subst hk
    exact Or.inl ⟨rfl, hs, h.push_over v hs hτ⟩
  by_cases hB : k = i₂ ∧ |coord t₂ c₂ u| ≤ 3
  · obtain ⟨hk, hs⟩ := hB
    subst hk
    exact Or.inr (Or.inl ⟨rfl, hs, h.push_under v hs hτ⟩)
  · have h₁ : k = i₁ → 3 < |coord t₁ c₁ u| := fun hk => not_le.1 fun hle => hA ⟨hk, hle⟩
    have h₂ : k = i₂ → 3 < |coord t₂ c₂ u| := fun hk => not_le.1 fun hle => hB ⟨hk, hle⟩
    exact Or.inr (Or.inr ⟨push_outside v τ h₁ h₂, h.notMem_of_outside hτ h₁ h₂⟩)

/-- **The double points of the changing crossing.**  If the edge `τ = 1` of the band `i` and the
edge `τ = -1` of the band `j` meet at a stage `v` in `[0, 1]`, then `v = 1/2` and either the
first point lies on the upper band and the second on the lower band, at the window coordinates
`-e₂ / 4` and `e₁ / 4`, or the first lies on the lower band and the second on the upper band,
at the window coordinates `-e₁ / 4` and `e₂ / 4`. -/
theorem eq_of_push_eq (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {i j : Fin n} {s s' v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1)
    (heq : push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i 1 v s =
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ j (-1) v s') :
    v = 1 / 2 ∧ ((i = i₁ ∧ j = i₂ ∧ coord t₁ c₁ s = -e₂ / 4 ∧ coord t₂ c₂ s' = e₁ / 4) ∨
      (i = i₂ ∧ j = i₁ ∧ coord t₂ c₂ s = -e₁ / 4 ∧ coord t₁ c₁ s' = e₂ / 4)) := by
  have hl : |1 - 2 * v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2]
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hσ₁ : ∀ τ : ℝ, |τ| ≤ 1 → |e₁ * τ| ≤ 1 := fun τ hτ => by
    rw [abs_mul, h.abs_e₁, one_mul]
    exact hτ
  have hσ₂ : ∀ τ : ℝ, |τ| ≤ 1 → |e₂ * τ| ≤ 1 := fun τ hτ => by
    rw [abs_mul, h.abs_e₂, one_mul]
    exact hτ
  have he₁ : e₁ ≠ 0 := by
    intro he
    have := h.abs_e₁
    rw [he, abs_zero] at this
    exact zero_ne_one this
  have he₂ : e₂ ≠ 0 := by
    intro he
    have := h.abs_e₂
    rw [he, abs_zero] at this
    exact zero_ne_one this
  have hinj := injOn_cubeMap h.ball.2.2
  -- a point in the image of the cube is not a point of the family outside the ball
  have hout : ∀ {q : ℝ × ℝ × ℝ} {k : Fin n} {u τ : ℝ}, q ∈ cube →
      cubeMap φ q = coords3 (b k (u, τ)) → b k (u, τ) ∉ φ '' standardBall → False := by
    intro q k u τ hq he hn
    exact hn (mem_image_cubeMap_cube.1 ⟨q, hq, he⟩)
  -- the factor vanishes when the two strands meet
  have hlam : ∀ {x x' : ℝ}, |x| < 1 → (1 - 2 * v) * hill x = -((1 - 2 * v) * hill x') →
      v = 1 / 2 := by
    intro x x' hx he
    have hp : 0 < hill x := hill_pos_iff.2 hx
    have hn := hill_nonneg x'
    have h0 : (1 - 2 * v) * (hill x + hill x') = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  have hq : ∀ {e : ℝ}, |e| = 1 → |e * (-1) / 4| < 1 := by
    intro e he
    rw [abs_div, abs_mul, he, abs_neg, abs_one, one_mul,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    norm_num
  rcases h.push_cases v i s h1 with ⟨hi, hs, e⟩ | ⟨hi, hs, e⟩ | ⟨e, hn⟩ <;>
    rcases h.push_cases v j s' hm1 with ⟨hj, hs', e'⟩ | ⟨hj, hs', e'⟩ | ⟨e', hn'⟩
  · -- upper, upper
    exfalso
    have h3 := hinj (ovPt_mem_cube (hσ₁ 1 h1) hl hs) (ovPt_mem_cube (hσ₁ (-1) hm1) hl hs')
      (e.symm.trans (heq.trans e'))
    simp only [ovPt, Prod.mk.injEq] at h3
    exact he₁ (by linarith [h3.2.1])
  · -- upper, lower
    have h3 := hinj (ovPt_mem_cube (hσ₁ 1 h1) hl hs) (unPt_mem_cube (hσ₂ (-1) hm1) hl hs')
      (e.symm.trans (heq.trans e'))
    simp only [ovPt, unPt, Prod.mk.injEq] at h3
    obtain ⟨h31, h32, h33⟩ := h3
    refine ⟨hlam (by rw [h31]; exact hq h.abs_e₂) h33, Or.inl ⟨hi, hj, ?_, ?_⟩⟩
    · rw [h31]
      ring
    · rw [← h32]
      ring
  · exfalso
    exact hout (ovPt_mem_cube (hσ₁ 1 h1) hl hs) (e.symm.trans (heq.trans e')) hn'
  · -- lower, upper
    have h3 := hinj (unPt_mem_cube (hσ₂ 1 h1) hl hs) (ovPt_mem_cube (hσ₁ (-1) hm1) hl hs')
      (e.symm.trans (heq.trans e'))
    simp only [ovPt, unPt, Prod.mk.injEq] at h3
    obtain ⟨h31, h32, h33⟩ := h3
    refine ⟨hlam (x := coord t₁ c₁ s') (x' := coord t₂ c₂ s)
      (by rw [← h31]; rw [show e₂ * 1 / 4 = -(e₂ * (-1) / 4) by ring, abs_neg]; exact hq h.abs_e₂)
      (by linarith), Or.inr ⟨hi, hj, ?_, ?_⟩⟩
    · rw [h32]
      ring
    · rw [← h31]
      ring
  · -- lower, lower
    exfalso
    have h3 := hinj (unPt_mem_cube (hσ₂ 1 h1) hl hs) (unPt_mem_cube (hσ₂ (-1) hm1) hl hs')
      (e.symm.trans (heq.trans e'))
    simp only [unPt, Prod.mk.injEq] at h3
    exact he₂ (by linarith [h3.1])
  · exfalso
    exact hout (unPt_mem_cube (hσ₂ 1 h1) hl hs) (e.symm.trans (heq.trans e')) hn'
  · exfalso
    exact hout (ovPt_mem_cube (hσ₁ (-1) hm1) hl hs') (e'.symm.trans (heq.symm.trans e)) hn
  · exfalso
    exact hout (unPt_mem_cube (hσ₂ (-1) hm1) hl hs') (e'.symm.trans (heq.symm.trans e)) hn
  · exfalso
    have h3 := coords3_injective (e.symm.trans (heq.trans e'))
    have h4 := (h.bands.2.2.2.1 i j s 1 s' (-1) h1 hm1 h3).2.1
    norm_num at h4

end IsCrossing

end CrossingJump

end Skein
