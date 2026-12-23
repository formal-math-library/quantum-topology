/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Existence
import Canon.Lemmas.Surface.NormalRealisation.Defs
import Canon.Lemmas.Surface.NormalRealisation.Whisker

/-!
# Drawings of strands without crossings in the fans of a closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S`, and let smooth closed curves `c` and arcs `γ` of `S` be pairwise
disjoint, the arcs ending on the boundary sides, with the ends numbered by the ears of `P` along
the sides.  Then the arcs can be continued in the fans without crossings: in the triangle
`(b, j)` the strands `(b, i)`, `j ≤ i`, are nested around the vertex of the fan, except the
strand `(b, j)`, the outermost one, which turns to the final side.  This file has the two notions
of this construction.

## Main definitions

* `Surface.ClosurePattern.IsFanInput`: curves and arcs of `S` which can be closed up in the fans.
* `Surface.ClosurePattern.IsFanDrawing`: strands drawn without crossings in the triangles of the
  fans.
* `Surface.ClosurePattern.fanArcSet`: the part of the closure covered by the strands.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- The closed curves `c` and the arcs `γ` of the glued space can be closed up in the fans of `P`,
the end `q` of an arc being the strand `e q`: they are smooth, regular, simple and pairwise
disjoint, the arcs meet the boundary exactly at their ends, the end `q` lies on the boundary
side of `e q`, along every boundary side the parameters of the ends decrease as the numbers of
the strands increase, and every arc, read from one of its ends, is the beginning of a crossing
arc of the closure (`Surface.IdealTriangulation.IsCrossingArc`). -/
structure IsFanInput (hsurj : ∀ e, ∃ f k, side₀ f k = e) {n m : ℕ}
    (c : Fin n → ℝ → IdealRealization side₀) (γ : Fin m → ℝ → IdealRealization side₀)
    (e : Fin m × Bool ≃ P.End) : Prop where
  /-- The closed curves form a curve system. -/
  isCurveSystem : IsCurveSystem c
  /-- The arcs are smooth. -/
  contMDiffOn : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) (Icc 0 1)
  /-- The arcs are regular. -/
  mfderivWithin_ne_zero : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) x ≠ 0
  /-- The arcs meet the boundary exactly at their ends. -/
  mem_boundary_iff : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
    (γ k x ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔ x = 0 ∨ x = 1)
  /-- The arcs are simple and pairwise disjoint. -/
  eq_imp : ∀ k k', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
    γ k x = γ k' x' → k = k' ∧ x = x'
  /-- The arcs miss the closed curves. -/
  ne_curve : ∀ k i t, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ≠ c i t
  /-- The ends lie on their boundary sides. -/
  mem_sideSet : ∀ q, IdealTriangulation.arcEnd γ q 0 ∈ sideSet (e q).1
  /-- The ends are numbered against the direction of the sides. -/
  param_lt : ∀ q q' (X X' : idealTriangle), (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
    (X : Fin 3 → ℝ) ((e q).1.1.2 + 2) = 0 → (X' : Fin 3 → ℝ) ((e q).1.1.2 + 2) = 0 →
    IdealRealization.mk side₀ (e q).1.1.1 X = IdealTriangulation.arcEnd γ q 0 →
    IdealRealization.mk side₀ (e q).1.1.1 X' = IdealTriangulation.arcEnd γ q' 0 →
    (X' : Fin 3 → ℝ) ((e q).1.1.2 + 1) < (X : Fin 3 → ℝ) ((e q).1.1.2 + 1)
  /-- An arc, read from one of its ends, is the beginning of a crossing arc of the closure. -/
  exists_crossingArc : ∀ q, ∃ (w : ℝ → IdealRealization P.side) (δ : ℝ), 0 < δ ∧
    (P.triangulation hsurj).IsCrossingArc w ∧
      ∀ x ∈ Icc (0 : ℝ) δ, w x = P.incl (IdealTriangulation.arcEnd γ q x)

/-- The paths `Y s` of the triangle of barycentric coordinates, one for every strand `s` in a
triangle of a fan, form a *drawing without crossings* of the strands: they are smooth, regular
and simple, run in the open triangle between their ends, start on the side `2`, end on the
final side `1` for the strand of the ear and on the spine `0` for the later strands, and two
strands of one triangle do not meet. -/
structure IsFanDrawing (Y : P.StrandArc → ℝ → Fin 3 → ℝ) : Prop where
  /-- The strands are smooth up to their ends. -/
  contDiffOn : ∀ s, ContDiffOn ℝ ∞ (Y s) (Icc 0 1)
  /-- The strands are regular. -/
  derivWithin_ne_zero : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (Y s) (Icc 0 1) x ≠ 0
  /-- The strands run in the ideal triangle. -/
  mem : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, Y s x ∈ idealTriangle
  /-- Between their ends the strands run in the open triangle. -/
  pos : ∀ s, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < Y s x i
  /-- A strand starts on the side `2`. -/
  start : ∀ s, Y s 0 1 = 0
  /-- The strand of an ear ends on the final side, a later one on the spine. -/
  finish : ∀ s : P.StrandArc, Y s 1 (if (s.1.2 : ℕ) < s.2.1 then 2 else 0) = 0
  /-- The strands are simple. -/
  injOn : ∀ s, InjOn (Y s) (Icc 0 1)
  /-- Two strands of one triangle do not meet. -/
  disjoint : ∀ s s' : P.StrandArc, s.1 = s'.1 → s ≠ s' →
    Disjoint (Y s '' Icc 0 1) (Y s' '' Icc 0 1)

variable {P} in
omit [Finite F] hs₀ in
/-- A strand is at no time at the sides of its triangle, except at its ends. -/
theorem IsFanDrawing.eq_zero_or_one {Y : P.StrandArc → ℝ → Fin 3 → ℝ} (hY : P.IsFanDrawing Y)
    (s : P.StrandArc) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i : Fin 3} (h : Y s x i = 0) :
    x = 0 ∨ x = 1 := by
  by_contra hne
  push Not at hne
  exact (hY.pos s x ⟨hx.1.lt_of_ne' hne.1, hx.2.lt_of_ne hne.2⟩ i).ne' h

/-- The subset of the closure covered by the strands `Y`. -/
def fanArcSet (Y : P.StrandArc → ℝ → Fin 3 → ℝ) : Set (IdealRealization P.side) :=
  {z | ∃ (s : P.StrandArc) (x : ℝ), x ∈ Icc (0 : ℝ) 1 ∧ ∃ h : Y s x ∈ idealTriangle,
    IdealRealization.mk P.side (Sum.inr s.1) ⟨Y s x, h⟩ = z}

end Surface.ClosurePattern
