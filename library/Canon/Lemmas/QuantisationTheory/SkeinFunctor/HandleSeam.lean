/-
The seam of a handle and the opening of the punctures of a glued surface.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor

/-!
# The top of a handle

At the top of a handle a point of the first unit disc meets the conjugate point of the second and
no other point of it, and opening a puncture is a bijection of the punctured disc of radius `2`
onto the annulus between the radii `1` and `2` which keeps the directions.

## Main results

* `QuantisationTheory.SkeinFunctor.seam_eq_iff`: the points which meet.
* `QuantisationTheory.SkeinFunctor.bijOn_openDisc`: the opened puncture.
-/

open BordismB BordismB.MarkedSurface DGGPR Set Metric
open FarTopology.ConformalBlocks
open scoped Manifold ComplexConjugate

noncomputable section

namespace QuantisationTheory.SkeinFunctor

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W : BordismB S.surface S'.surface}
  {P Q : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}

/-- **The seam of a handle**: at the top the point `z` of the first unit disc meets exactly the
point `conj z` of the second, so the two branches of the arc fit with conjugation only. -/
theorem seam_eq_iff (h : IsHandleMap G W P Q j) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (w : ℂ) :
    j 1 (P z) = j 1 (Q w) ↔ w = conj z := by
  have hd := Set.disjoint_left.1 h.1.2.2.1
  refine ⟨fun e => ?_, fun e => (h.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ _ _).2
    (Or.inr ⟨rfl, rfl, z, hz, Or.inl ⟨rfl, congrArg Q e⟩⟩)⟩
  rcases (h.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ _ _).1 e with
    e' | ⟨-, -, u, -, ⟨hP, hQ⟩ | ⟨hP, -⟩⟩
  · exact absurd ⟨w, e'.2.symm⟩ (hd ⟨z, rfl⟩)
  · obtain rfl := h.1.1.2.2.1 hP
    exact h.1.2.1.2.2.1 hQ
  · exact absurd ⟨w, hP⟩ (hd ⟨u, rfl⟩)

/-- The length of an opened point. -/
theorem norm_openDisc_eq {z : ℂ} (hz : z ≠ 0) : ‖openDisc z‖ = 1 + ‖z‖ / 2 := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [openDisc, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **The opened puncture**: the punctured disc of radius `2` goes bijectively onto the annulus
between the radii `1` and `2`, each point along its own direction. -/
theorem bijOn_openDisc :
    BijOn openDisc (ball (0 : ℂ) 2 \ {0}) (ball (0 : ℂ) 2 \ closedBall 0 1) ∧
      ∀ z : ℂ, SameRay ℝ z (openDisc z) := by
  refine ⟨⟨fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ?_⟩,
    fun z => SameRay.sameRay_nonneg_smul_right z (by positivity)⟩
  · have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have h2 : ‖z‖ < 2 := by simpa using hz.1
    simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_openDisc_eq hz.2]
    exact ⟨by linarith, by linarith⟩
  · have hn : ‖z‖ = ‖w‖ := by
      have := congrArg norm e
      rw [norm_openDisc_eq hz.2, norm_openDisc_eq hw.2] at this
      linarith
    have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
    have hc : ((1 + ‖w‖ / 2) / ‖w‖ : ℝ) ≠ 0 := (div_pos (by positivity) h0).ne'
    rw [openDisc, openDisc, hn] at e
    exact smul_right_injective ℂ hc e
  · simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hw
    have h0 : 0 < ‖w‖ := by linarith [hw.2]
    set r : ℝ := 2 * (‖w‖ - 1) / ‖w‖
    have hr : 0 < r := div_pos (by linarith [hw.2]) h0
    have hn : ‖r • w‖ = 2 * (‖w‖ - 1) := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact div_mul_cancel₀ _ h0.ne'
    refine ⟨r • w, ⟨mem_ball_zero_iff.2 (by rw [hn]; linarith [hw.1]),
      smul_ne_zero hr.ne' (norm_pos_iff.1 h0)⟩, ?_⟩
    rw [openDisc, hn, smul_smul]
    have : (1 + 2 * (‖w‖ - 1) / 2) / (2 * (‖w‖ - 1)) * r = 1 := by
      have : ‖w‖ - 1 ≠ 0 := by linarith [hw.2]
      simp only [r]
      field_simp
      ring
    rw [this, one_smul]

end QuantisationTheory.SkeinFunctor

end
