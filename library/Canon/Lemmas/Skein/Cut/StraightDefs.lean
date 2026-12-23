/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# Straight crossings of a wall, and matched systems of cut bands

A stated tangle of a glued surface whose preimage in the cut surface is a stated tangle may be
tangent to the wall: an end of a tangle may be tangent to the boundary, and two such ends glue
to a smooth band.  This file names the notions used to bring such a tangle into a position
transverse to the wall without changing its pieces.

## Main definitions

* `Skein.IsCrossingAtB c γ t`: the curve `γ` passes from one side of `c` to the other at the
  parameter `t`; no derivative is involved.
* `Skein.IsStraightCrossing c b p`: the band `b` meets `c × ℝ` at the parameter `p` in the
  vertical segment across the band, run through upwards, and the curve along the band crosses
  `c` there.  This is `Skein.IsVerticalCrossing` without the derivative.
* `Skein.IsEndStrand a k e F`: the rectangle `F` is a strand of the rectangle `a k` leaving its
  end `e`, as in the normal form `Skein.KRel.exists_arc_normalForm_end`.
* `Skein.IsMatchedCutBandSystem W c A`: a system of bands cut along the wall `W` whose
  rectangles fit smoothly at their ends over the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

section Crossing

variable {S : Type*} [TopologicalSpace S]

/-- The curve `γ` *crosses* the set `c` at the parameter `t`: near the point `γ t` the set `c` is
the zero set of a continuous function which is negative on the curve just before `t` and
positive just after it, or the other way round.  No derivative is involved: the curve may be
tangent to `c` at the point, as the curve `x = y³` is to the line `x = 0`. -/
def IsCrossingAtB (c : Set S) (γ : ℝ → S) (t : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (γ t), ∃ φ : S → ℝ, ContinuousOn φ U ∧ c ∩ U = {z ∈ U | φ z = 0} ∧
    ((∀ᶠ τ in 𝓝[<] t, φ (γ τ) < 0) ∧ (∀ᶠ τ in 𝓝[>] t, 0 < φ (γ τ)) ∨
      (∀ᶠ τ in 𝓝[<] t, 0 < φ (γ τ)) ∧ ∀ᶠ τ in 𝓝[>] t, φ (γ τ) < 0)

/-- The band parametrised by `b` *crosses* `c × ℝ` *straight* at the parameter `p`: the segment
across the band through the point `b p` is a vertical segment over one point of the surface, run
through upwards, and the curve along the band through `b p`, projected to the surface, crosses
`c` at that point (`Skein.IsCrossingAtB`). -/
def IsStraightCrossing (c : Set S) (b : ℝ × ℝ → S × ℝ) (p : ℝ × ℝ) : Prop :=
  (∀ s ∈ Icc (-1 : ℝ) 1, (b (p.1, s)).1 = (b p).1) ∧
  StrictMonoOn (fun s => (b (p.1, s)).2) (Icc (-1) 1) ∧
  IsCrossingAtB c (fun t => (b (t, p.2)).1) p.1

end Crossing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The rectangle `F` is a *strand* of the rectangle `a k` which leaves its end `e`: it is smooth
on the closed rectangle `[0, 1] × [-1, 1]`, injective with injective differential, lies in the
rectangle `a k` and is a neighbourhood in it of its points with `0 < t < 1`, meets the boundary
exactly in its end `t = 0`, which is run through upwards, and the middle of this end is a point
of the end `e` of `a k`. -/
structure IsEndStrand {m : ℕ} (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin m) (e : Bool)
    (F : ℝ × ℝ → S × ℝ) : Prop where
  /-- The strand is smooth on the closed rectangle. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ F bandRect
  /-- The strand is injective. -/
  injOn : InjOn F bandRect
  /-- The differential of the strand along the rectangle is injective. -/
  injective_mfderivWithin : ∀ p ∈ bandRect,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F bandRect p)
  /-- The strand lies in the rectangle `a k`. -/
  image_subset : F '' bandRect ⊆ a k '' bandRect
  /-- The strand meets the boundary exactly in its end `t = 0`. -/
  mem_boundary_iff : ∀ p ∈ bandRect,
    (F p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0)
  /-- The end `t = 0` is run through upwards. -/
  strictMonoOn : StrictMonoOn (fun s => (F (0, s)).2) (Icc (-1) 1)
  /-- The strand is a neighbourhood in the rectangle `a k` of its points off its two ends. -/
  exists_nhds : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
    ∃ V ∈ 𝓝 (F p), V ∩ a k '' bandRect ⊆ F '' bandRect
  /-- The strand leaves the end `e` of the rectangle `a k`. -/
  end_eq : ∃ s ∈ Icc (-1 : ℝ) 1, F (0, 0) = a k (KRel.fromEnd e 0, s)

/-- The maps `c i` and `A k` are a *matched* system of bands cut along the wall `W`: a system of
bands cut along the wall (`Skein.IsCutBandSystem`) in which at most two ends of rectangles lie on
one segment over the wall, and the two rectangles at such a segment fit to a smooth band: near
these ends they are the two halves of one smooth collar `Q` of the segment, both run through at
speed one, and the curves `y ↦ Q (y, s)` across the segment cross the wall. -/
structure IsMatchedCutBandSystem (W : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (A : Fin m → ℝ × ℝ → S × ℝ) : Prop where
  /-- The maps are a system of bands cut along the wall. -/
  isCutBandSystem : IsCutBandSystem W c A
  /-- At most two ends lie on one segment over the wall. -/
  eq_or_eq : ∀ (k k' k'' : Fin m) (e e' e'' : Bool), (A k (KRel.fromEnd e 0, 0)).1 ∈ W →
    A k (KRel.fromEnd e 0, 0) = A k' (KRel.fromEnd e' 0, 0) →
    A k' (KRel.fromEnd e' 0, 0) = A k'' (KRel.fromEnd e'' 0, 0) →
    (k, e) = (k', e') ∨ (k', e') = (k'', e'') ∨ (k, e) = (k'', e'')
  /-- The two rectangles at a segment over the wall are the two halves of a smooth collar. -/
  exists_collar : ∀ (k : Fin m) (e : Bool), (A k (KRel.fromEnd e 0, 0)).1 ∈ W →
    ∃ (k' : Fin m) (e' : Bool) (Q : ℝ × ℝ → S × ℝ), (k', e') ≠ (k, e) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
        (Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
        A k (KRel.fromEnd e t, s) = Q (-t, s) ∧ A k' (KRel.fromEnd e' t, s) = Q (t, s)) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0

end Skein
