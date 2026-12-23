/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.SkeinTriple

/-!
# The smoothings of a crossing of vertical bands are vertical

Let the bands of a tangle be vertical of half-width `r`: every transversal is the vertical
segment of half-length `r` about its core point.  If the chart of a ball in which the tangle
crosses is vertical in the same sense along the plane of the picture, then the bands which sweep
out a smoothing of the crossing (`Skein.RibbonSurgery.IsSmoothingParam`) are vertical of
half-width `r` as well: inside the ball their transversals are standing segments of the chart,
outside the ball they are transversals of the old bands, and the ends of the rectangles are
limits of such transversals.

## Main statement

* `Skein.RibbonSurgery.IsSmoothingParam.eq_vertical`: the transversals of the bands of a
  smoothing of vertical bands in a vertical ball.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

namespace RibbonSurgery

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **The smoothings of vertical bands in a vertical ball are vertical.**  Let every transversal
of the bands `c`, `a` be the vertical segment of half-length `r` about its core point, and let
the chart `φ` send the standing segments of half-length `1 / 4` about the points of the plane of
the picture in the standard ball to vertical segments of half-length `r`.  Then every
transversal of the bands of a tangle which sweeps out a smoothing of `c`, `a` in the ball of
`φ`, with the transverse sign `1`, is the vertical segment of half-length `r` about its core
point: in the ball the transversals are standing segments, outside they are transversals of
`c`, `a`, and the ends of the rectangles are limits of such transversals. -/
theorem IsSmoothingParam.eq_vertical {Q : Set (EuclideanSpace ℝ (Fin 3))} {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ} {r : ℝ}
    (hp' : IsTangleParam I X c' a') (hs : IsSmoothingParam I c a φ 1 Q c' a')
    (hv : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a k (s, t) = ((core c a k s).1, (core c a k s).2 + r * t))
    (hφv : ∀ q ∈ standardBall, q 2 = 0 → ∀ t ∈ Icc (-1 : ℝ) 1,
      φ !₂[q 0, q 1, 1 * t / 4] = ((φ q).1, (φ q).2 + r * t)) :
    ∀ k, ∀ s ∈ coreDom (n := n') (m := m') k, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' k (s, t) = ((core c' a' k s).1, (core c' a' k s).2 + r * t) := by
  intro k s hk t ht
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the transversals whose core point is not over the boundary
  have key : ∀ s₁ ∈ coreDom (n := n') (m := m') k, (core c' a' k s₁).1 ∉ I.boundary S →
      Sum.elim c' a' k (s₁, t) = ((core c' a' k s₁).1, (core c' a' k s₁).2 + r * t) := by
    intro s₁ hs₁ hb
    by_cases hball : core c' a' k s₁ ∈ φ '' standardBall
    · obtain ⟨q, hq, hq2, hst⟩ := hs.standing k s₁ hs₁ hball
      have hq' : !₂[q 0, q 1, 1 * 0 / 4] = q := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · simpa using hq2.symm
      have hcore : core c' a' k s₁ = φ q := by
        rw [core_eq_elim, hst 0 h0, hq']
      rw [hst t ht, hcore]
      exact hφv q hq hq2 t ht
    · obtain ⟨k', s', hs', w, -, hev⟩ := hs.runsAlong k s₁ hs₁ hball hb
      have h1 := hev.self_of_nhds
      simp only [sub_self, mul_zero, add_zero] at h1
      have hcore : core c' a' k s₁ = core c a k' s' := by
        rw [core_eq_elim, core_eq_elim, h1 0 h0]
      rw [← h1 t ht, hv k' s' (interior_subset hs') t ht, hcore]
  by_cases hb : (core c' a' k s).1 ∈ I.boundary S
  · -- an end of a rectangle: a vertical segment, whose heights are limits of heights nearby
    rcases k with i | j
    · exact absurd (TangleStack.mem_boundary_prod_real_iff.2 hb)
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hp'.1.1.2.2.2.2 i s 0 (by simp)))
    · have hs01 : s = 0 ∨ s = 1 :=
        (hp'.1.2.2.2.2.1 j (s, 0) ⟨hk, h0⟩).1 (TangleStack.mem_boundary_prod_real_iff.2 hb)
      have hcont : ∀ t' ∈ Icc (-1 : ℝ) 1,
          ContinuousOn (fun s₁ : ℝ => (a' j (s₁, t')).2) (Icc 0 1) := fun t' ht' =>
        ((hp'.1.2.1 j).continuousOn.comp (by fun_prop) fun s₁ hs₁ => ⟨hs₁, ht'⟩).snd
      have hEq : EqOn (fun s₁ : ℝ => (a' j (s₁, t)).2)
          (fun s₁ : ℝ => (a' j (s₁, 0)).2 + r * t) (Icc 0 1) := by
        refine EqOn.of_subset_closure (fun s₁ hs₁ => ?_) (hcont t ht)
          ((hcont 0 h0).add continuousOn_const) Ioo_subset_Icc_self
          (by rw [closure_Ioo zero_ne_one])
        refine congrArg Prod.snd (key s₁ (Ioo_subset_Icc_self hs₁) fun hb₁ => ?_)
        rcases (hp'.1.2.2.2.2.1 j (s₁, 0) ⟨Ioo_subset_Icc_self hs₁, h0⟩).1
          (TangleStack.mem_boundary_prod_real_iff.2 hb₁) with h01 | h01
        · exact hs₁.1.ne' h01
        · exact hs₁.2.ne h01
      exact Prod.ext ((hp'.2.1 j s (by simpa using hs01) t ht).2) (hEq hk)
  · exact key s hk hb

end RibbonSurgery

end Skein
