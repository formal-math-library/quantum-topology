/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartHalfDisc
import Canon.Lemmas.QuantumTrace.Lead.SwapExchange
import Canon.Lemmas.Skein.Closure.SideExchange

/-!
# The height exchange of two consecutive ends of vertical bands

Let a family of vertical bands over pairwise disjoint regular arcs of an oriented surface be a
stated tangle, and let `a`, `b` be two of its ends, consecutive in height on their boundary
component, `a` below `b`, with `a` after `b` in the direction of the boundary: the two ends are
in negative order.  If the two arcs are transversal to the boundary at these ends, the class of
the stated tangle in the stated skein module is a combination of the classes of the stated
tangles over the same arcs with any heights which order the ends as the given ones do after the
exchange of `a` and `b`: the height exchange relations, for all states of the two ends.

The position of the two ends is given by a chart at the boundary with `a` at the boundary point
`(0, -1)` and `b` at `(0, 1)`.  The surface need not be triangulated: the two ends have a swap
chart (`Skein.exists_isSwapChart_of_isOrientedHalfDisc`), in which the exchange is
`Skein.StatedSkein.mk_verticalBand_heightExchange_of_isSwapChart`.  On a boundary side of a
smooth ideal triangulation such a chart exists through any two points of the side.

## Main statements

* `Skein.StatedSkein.mk_verticalBand_heightExchange`: the height exchange of two consecutive
  ends in a chart at the boundary.
* `Skein.exists_isOrientedHalfDisc_of_isSidePoint`: two points of a boundary side lie in one
  chart at the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The height exchange of two consecutive ends of vertical bands.**  Let the vertical bands
over the pairwise disjoint regular arcs `γ` with the heights `η` and the half-width `ρ`, and
with the heights `η'` and the half-width `ρ'`, be stated tangles.  Let the ends `a` and `b` be
the boundary points `(0, -1)` and `(0, 1)` of an orientation-preserving chart at the boundary,
so that `a` comes after `b` in the direction of the boundary, let the two arcs be transversal to
the boundary there, and let `a` be below `b` for `η`, with no end of their boundary component
between them: the two ends are in negative order.  Let `η'` order the ends of every boundary
component as `η` does after the exchange of `a` and `b`.  Then, for `q = r²`, the class of the
first stated tangle is

* `q⁻¹` times the class of the second, if `a` and `b` have the same state;
* `q` times the class of the second, if `a` has the state `+` and `b` the state `-`;
* `q⁻¹ - q³` times the class of the second with the states of `a` and `b` exchanged plus `q`
  times the class of the second, if `a` has the state `-` and `b` the state `+`. -/
theorem StatedSkein.mk_verticalBand_heightExchange [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ) {m : ℕ}
    {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin m → Bool → ℤˣ) {a b : Fin m × Bool} (hab : a ≠ b)
    {ψ₀ : EuclideanHalfSpace 2 → S} (hψ₀ : IsOrientedHalfDisc o ψ₀)
    (ha : γ a.1 (endParam a.2) = ψ₀ (halfPlanePt 0 (-1)))
    (hb : γ b.1 (endParam b.2) = ψ₀ (halfPlanePt 0 1))
    (hta : IsTransverseEnd (γ a.1) (endParam a.2))
    (htb : IsTransverseEnd (γ b.1) (endParam b.2))
    (hlt : η a.1 (endParam a.2) < η b.1 (endParam b.2))
    (hcons : ∀ c : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) →
      ¬(η a.1 (endParam a.2) < η c.1 (endParam c.2) ∧
        η c.1 (endParam c.2) < η b.1 (endParam b.2)))
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2) <
          η' (Equiv.swap a b q).1 (endParam (Equiv.swap a b q).2))) :
    (σ a.1 a.2 = σ b.1 b.2 →
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ)) ∧
    (σ a.1 a.2 = 1 → σ b.1 b.2 = -1 →
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ)) ∧
    (σ a.1 a.2 = -1 → σ b.1 b.2 = 1 →
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        ((((r ^ 2)⁻¹ : Rˣ) : R) - ((r ^ 6 : Rˣ) : R)) •
            StatedSkein.mk o R r (StatedTangle.ofParam h' fun j e =>
              σ (Equiv.swap a b (j, e)).1 (Equiv.swap a b (j, e)).2) +
          ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ)) := by
  obtain ⟨ψ, ca, cb, hψ⟩ := exists_isSwapChart_of_isOrientedHalfDisc hψ₀ hγ
    (fun j t ht hm => (h.verticalBand_mem_boundary_iff j ht).1 hm) ha hb hta htb
  exact StatedSkein.mk_verticalBand_heightExchange_of_isSwapChart o R r hρ hρ' hγ hγ' hη hη' hinj
    h h' σ hab hψ hlt hcons hord

variable {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E}

/-- **Two points of a boundary side lie in one chart at the boundary.**  Let the side `k` of the
face `f` of a smooth ideal triangulation lie on a boundary edge, and let `qa` and `qb` be the
points of the side at the parameters `tb < ta`.  There is an orientation-preserving half-disc
chart of the surface with `qa` at `(0, -1)` and `qb` at `(0, 1)`: in the direction of the
boundary, the point at the greater parameter comes after the other one. -/
theorem exists_isOrientedHalfDisc_of_isSidePoint (hlam : lam.IsSmooth (𝓡∂ 2) o) {f : F}
    {k : Fin 3} (hbe : lam.IsBoundaryEdge (lam.side f k)) {qa qb : S} {ta tb : ℝ}
    (hqa : lam.IsSidePoint f k ta qa) (hqb : lam.IsSidePoint f k tb qb) (htab : tb < ta) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧ qa = ψ (halfPlanePt 0 (-1)) ∧
      qb = ψ (halfPlanePt 0 1) := by
  -- a point of the side with the parameter `t` is the point of the collar line over `t`
  have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have hcp : ∀ (x : idealTriangle) (t : ℝ), (x : Fin 3 → ℝ) (k + 2) = 0 →
      (x : Fin 3 → ℝ) (k + 1) = t → (x : Fin 3 → ℝ) = collarPoint k t 0 := by
    intro x t hx2 hx1
    have hsum : (x : Fin 3 → ℝ) k + (x : Fin 3 → ℝ) (k + 1) + (x : Fin 3 → ℝ) (k + 2) = 1 := by
      have h1 : ∑ i, (x : Fin 3 → ℝ) i = 1 := x.2.1.2
      rw [Fin.sum_univ_three] at h1
      rw [← h1]
      fin_cases k <;> simp <;> ring
    funext i
    rcases key k i with rfl | rfl | rfl
    · rw [collarPoint_self]
      linarith
    · rw [collarPoint_add_one, sub_zero, hx1]
    · rw [collarPoint_add_two]
      exact hx2
  obtain ⟨xa, hxa2, hxa1, hxa⟩ := hqa
  obtain ⟨xb, hxb2, hxb1, hxb⟩ := hqb
  have hta := (collarPoint_zero_mem_idealTriangle_iff k).1 (hcp xa ta hxa2 hxa1 ▸ xa.2)
  have htb := (collarPoint_zero_mem_idealTriangle_iff k).1 (hcp xb tb hxb2 hxb1 ▸ xb.2)
  obtain ⟨ψ, hψ, ⟨hxa', ea⟩, hxb', eb⟩ :=
    exists_isOrientedHalfDisc_collar_two (o := o) hlam f k hbe htb.1 htab hta.2
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [ea, ← hxa]
    exact congrArg (lam.faceMap f) (Subtype.ext (hcp xa ta hxa2 hxa1))
  · rw [eb, ← hxb]
    exact congrArg (lam.faceMap f) (Subtype.ext (hcp xb tb hxb2 hxb1))

end Skein
