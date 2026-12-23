/-
The static set of a coupon near the bottom face.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.FootSlide
import Canon.Lemmas.RibbonGraph.TailIndep.Ruled

/-!
# The static set at low heights

The set that the lower parts of the continuations of a coupon `c` have to avoid consists of the
ribbons of the diagram, of the continuations of the other coupons and of the upper parts of the
continuations of `c` (`RibbonGraphB.Diagram.TailSystem.staticSet`). Near the bottom face it
consists of vertical lines over the centre line of the bottom face, over the points of the
bottom of the diagram and over the feet of the other coupons; so, if these lie at a distance
greater than `r` from the middle foot of `c`, its points at low heights lie in the plane
`x = 1 / 2` at a distance greater than `r` from the vertical line over that foot
(`RibbonGraphB.Diagram.TailSystem.exists_forall_staticSet_low`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- **The static set is vertical and far from the cable at low heights.** Let the tails of a
system descend, let the bottom of the diagram be centred, and let the points of the bottom and
the feet of the coupons before `c` lie to the left of `shift + column - r`, and the feet of the
coupons after `c` to the right of `shift + column + r`, where `shift + column` is the middle
foot of `c`. Then, below some height, every point of the set that the lower parts of the
continuations of `c` have to avoid lies in the plane `x = 1 / 2`, at a distance greater than `r`
from the vertical line over the middle foot of `c`. -/
theorem exists_forall_staticSet_low (τ : D.TailSystem) (hmono : ∀ c, (τ c).IsMonotone)
    {c : Fin D.graph.coupons} {σ₁ σ₂ : List (Fin D.graph.coupons)}
    (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂)) (hA : A.IsCentred) {r : ℝ}
    (hAl : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' < (τ c).shift + (τ c).column - r)
    (hr : ∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r < τ.footLeft c') {z₁ : ℝ} (hz₁ : 0 < z₁) :
    ∃ m₀ > 0, ∀ P ∈ τ.staticSet c z₁, P.2.2 ≤ m₀ →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)| := by
  obtain ⟨δ, hδ, -, h1, -, -, -, h2⟩ := D.exists_collar
  -- a height below the margins of the tails
  obtain ⟨m₁, hm₁, hmarg⟩ : ∃ m₁ > 0, ∀ c, m₁ < (τ c).margin := by
    rcases isEmpty_or_nonempty (Fin D.graph.coupons) with hE | hN
    · exact ⟨1, one_pos, fun c => isEmptyElim c⟩
    · obtain ⟨c₀, hc₀⟩ := Finite.exists_min fun c => (τ c).margin
      exact ⟨(τ c₀).margin / 2, half_pos (τ c₀).margin_pos, fun c =>
        lt_of_lt_of_le (half_lt_self (τ c₀).margin_pos) (hc₀ c)⟩
  -- a height below the collar of the diagram, the margins and `z₁`
  obtain ⟨m₂, hm₂, hm₂δ, hm₂m⟩ : ∃ m₂ > 0, m₂ ≤ δ ∧ m₂ ≤ m₁ :=
    ⟨min δ m₁, lt_min hδ hm₁, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m₀, hm₀, hm₀m, hm₀z⟩ : ∃ m₀ > 0, m₀ < m₂ ∧ m₀ < z₁ :=
    ⟨min m₂ z₁ / 2, half_pos (lt_min hm₂ hz₁),
      (half_lt_self (lt_min hm₂ hz₁)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hm₂ hz₁)).trans_le (min_le_right _ _)⟩
  have hpl : ∀ c', ∀ q ∈ unitSquare, m₂ ≤ (D.plaque c' q).2.2 := fun c' q hq =>
    hm₂δ.trans (h2 _ ⟨c', rfl⟩ ⟨q, hq⟩).1.le
  -- a low point of a tail lies in its foot zone
  have hlow : ∀ c' (q : ℝ × ℝ), q ∈ (τ c').region → ((τ c').chart q).2.2 ≤ m₀ →
      q.2 + (τ c').depth ≤ m₀ ∧
        (τ c').chart q = (1 / 2, (τ c').shift + q.1, q.2 + (τ c').depth) ∧
        q.1 ∈ Icc ((τ c').column - (τ c').halfWidth) ((τ c').column + (τ c').halfWidth) := by
    intro c' q hq hle
    have hlt : q.2 + (τ c').depth < m₂ := by
      by_contra hge
      have := (τ c').le_chart_height_of_mem_region (hmono c') hm₂.le
        (hm₂m.trans_lt (hmarg c')) (hpl c') hq (not_lt.1 hge)
      linarith
    have hlt' : q.2 + (τ c').depth < (τ c').margin := hlt.trans (hm₂m.trans_lt (hmarg c'))
    have hch := (τ c').chart_foot q (by linarith)
    refine ⟨?_, hch, (τ c').fst_mem_of_mem_region hq hlt'⟩
    rw [hch] at hle
    exact hle
  refine ⟨m₀, hm₀, ?_⟩
  rintro P ((hP | hP) | hP) hle
  · -- a point of a ribbon
    obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hP
    have hz : (D.strand ρ s, (1 * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s,
        (1 : ℝ) • D.framing ρ s + (0 : ℝ) • deriv (D.strand ρ) s, D.colouring.ribbon ρ) ∈
        D.figure.1 := ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨a, ha, t, -, x, -, y, -, w, e⟩ := h1 _ hz (hle.trans (hm₀m.le.trans hm₂δ))
    have e1 : (D.strand ρ s).1 = a.1.1 := congrArg (fun z => z.1.1) e
    have e2 : (D.strand ρ s).2.1 = a.1.2 := congrArg (fun z => z.1.2.1) e
    refine ⟨e1.trans (hA a ha).1, ?_⟩
    rw [e2, abs_sub_comm]
    exact lt_of_lt_of_le (by linarith [hAl a ha]) (le_abs_self _)
  · -- a point of the continuations of another coupon
    simp only [mem_iUnion] at hP
    obtain ⟨c', hne, q, hq, rfl⟩ := hP
    obtain ⟨-, hch, hq1⟩ := hlow c' q (τ.core_subset_region c' hq) hle
    rw [hch]
    refine ⟨rfl, ?_⟩
    show r < |(τ c').shift + q.1 - ((τ c).shift + (τ c).column)|
    rcases List.mem_append.1 (hord.1 c') with h | h
    · have h3 := hl c' h
      rw [footRight] at h3
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith [hq1.2]) (le_abs_self _)
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hne
      · have h3 := hr c' h
        rw [footLeft] at h3
        exact lt_of_lt_of_le (by linarith [hq1.1]) (le_abs_self _)
  · -- a point of the upper parts of the continuations of `c`
    obtain ⟨q, ⟨hq, hz⟩, rfl⟩ := hP
    obtain ⟨hqm, -, -⟩ := hlow c q (τ.core_subset_region c hq) hle
    linarith

end TailSystem

end Diagram

end RibbonGraphB
