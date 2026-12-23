/-
The points of the static set in the tube of an event of a sweep.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCurves
import Canon.Lemmas.RibbonGraph.TailIndep.SweepChart
import Canon.Lemmas.RibbonGraph.TailIndep.SweepCut
import Canon.Lemmas.RibbonGraph.TailIndep.SweepTube

/-!
# The static set in the tube of an event of a sweep

At an event of a sweep of the core of a ruled tail, one static curve of the system of tails
crosses the thin cable of the tail. In the charts of the sweep the cable lies in a tube, and
the cut ribbon that runs along the static curve crosses the tube during a window of its
parameter.

This file proves the set statement of the event at one time of the sweep: if the only points
of the static curves in the image of the tube are points of the crossing curve near the event,
then every point of the static set in the image of the tube is a point of the window of the
cut ribbon (`RibbonGraphB.Diagram.TailSystem.Sweep.exists_mem_window_of_mem_staticSet`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- **The set statement of an event at one time.** Let the cut ribbon `ρ₀` of the system of a
sweep at the time `s` run, for the parameters `u` within `η` of `u₀`, along the static curve
`i₀` at the parameters `α * u + β`, with parameters that are not loose. Suppose that in the
charts of the sweep every point of a static curve in the image of the tube `|x - x₀| ≤ r`,
`|y| ≤ ϱ`, `0 < z ≤ z₀` is a point of the curve `i₀` at a parameter within `Λ ≤ |α| * η` of
the parameter `α * u₀ + β` of the event, and that the first coordinate of the cut ribbon in
the charts is monotone for the parameters within `η` of `u₀` and leaves the interval of radius
`r` around `x₀` at the parameters `t₁` and `t₂`. Then every point of the static set in the
image of the tube is a point of the cut ribbon `ρ₀` at a parameter between `t₁` and `t₂` at
which the ribbon lies in the tube. -/
theorem exists_mem_window_of_mem_staticSet {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) (s : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {lam x₀ r ϱ : ℝ} {i₀ : Fin D.graph.ribbons ⊕ D.graph.Leg}
    {p₀ : ℝ × ℝ} {ρ₀ : Fin D.graph.ribbons} {α β u₀ η Λ e t₁ t₂ : ℝ} (hα : α ≠ 0)
    (hu₀ : α * u₀ + β = p₀.2) (hΛ : Λ ≤ |α| * η)
    (hcut : ∀ u : ℝ, |u - u₀| ≤ η → ¬τ.IsLooseAt c S.a S.z₁ ρ₀ (τ.cutParam ρ₀ u) ∧
      (S.system μ₀ s).cutStrand δ ρ₀ u = τ.staticCurve i₀ (α * u + β))
    (htube : ∀ q : ℝ × ℝ × ℝ, |q.1 - x₀| ≤ r → |q.2.1| ≤ ϱ → 0 < q.2.2 → q.2.2 ≤ S.z₀ →
      ∀ i, ∀ t ∈ Icc 0 (τ.staticEnd c S.z₁ i),
        τ.staticCurve i t = affineChart S.A (S.rows μ₀) (S.normal lam) x₀ (s, q) →
        q.2.2 ∈ Icc S.b S.z₀ ∧ i = i₀ ∧ |t - p₀.2| ≤ Λ)
    (he : e = 1 ∨ e = -1)
    (hpos : ∀ t ∈ Icc (u₀ - η) (u₀ + η), 0 < e * deriv (fun t =>
      (chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
        (s, (S.system μ₀ s).cutStrand δ ρ₀ t)).1) t)
    (ht₁ : t₁ ∈ Icc (u₀ - η) (u₀ + η)) (ht₂ : t₂ ∈ Icc (u₀ - η) (u₀ + η))
    (hl : r ≤ e * (x₀ - (chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
      (s, (S.system μ₀ s).cutStrand δ ρ₀ t₁)).1))
    (hr : r ≤ e * ((chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
      (s, (S.system μ₀ s).cutStrand δ ρ₀ t₂)).1 - x₀)) :
    ∀ P ∈ τ.staticSet c S.z₁, ∀ p ∈ eventTube x₀ r ϱ S.z₀,
      P = affineChart S.A (S.rows μ₀) (S.normal lam) x₀ (s, p) →
      ∃ t ∈ {t : ℝ | t ∈ Icc t₁ t₂ ∧ |(chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
          (s, (S.system μ₀ s).cutStrand δ ρ₀ t)).1 - x₀| ≤ r},
        τ.cutStrand δ ρ₀ t = P := by
  intro P hP p hp hPp
  have hz0 : 0 ≤ S.z₁ := by linarith [S.a_pos, S.a_lt, S.b_lt, S.z₀_lt]
  have hzd : S.z₁ ≤ (τ c).depth := by linarith [S.z₁_lt, S.isRuled.lt_zero]
  -- the point is a point of a static curve, which is the curve of the event
  obtain ⟨i, t, ht, rfl⟩ := (τ.mem_staticSet_iff hz0 hzd).1 hP
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨-, rfl, htΛ⟩ := htube p hp1 hp2 hp3 hp4 i t ht hPp
  -- the parameter of the cut ribbon
  have hαu : α * ((t - β) / α) + β = t := by
    field_simp
    ring
  have huη : |(t - β) / α - u₀| ≤ η := by
    have e1 : (t - β) / α - u₀ = (t - p₀.2) / α := by
      rw [← hu₀]
      field_simp
      ring
    rw [e1, abs_div, div_le_iff₀ (abs_pos.2 hα)]
    calc |t - p₀.2| ≤ Λ := htΛ
      _ ≤ |α| * η := hΛ
      _ = η * |α| := mul_comm _ _
  obtain ⟨hn, hc⟩ := hcut _ huη
  rw [hαu] at hc
  -- in the charts the point of the cut ribbon is the point of the tube
  have hcoord : chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
      (s, (S.system μ₀ s).cutStrand δ ρ₀ ((t - β) / α)) = p := by
    rw [hc, hPp]
    exact chartCoord_affineChart (S.det₂_rows_normal_ne_zero h0 (h1.trans S.bound_le) lam
      ⟨hp3.le, hp4.trans S.z₀_lt.le⟩)
  have hin : |(chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
      (s, (S.system μ₀ s).cutStrand δ ρ₀ ((t - β) / α))).1 - x₀| ≤ r := by
    rw [hcoord]
    exact hp1
  refine ⟨(t - β) / α, ⟨?_, hin⟩, ?_⟩
  · obtain ⟨hu1, hu2⟩ := abs_le.1 huη
    exact mem_Icc_of_abs_sub_le_of_deriv_pos he hpos ht₁ ht₂ hl hr
      ⟨by linarith, by linarith⟩ hin
  · rw [← S.cutStrand_system μ₀ s hδ hn, hc]

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
