/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.SLn.Web
import Canon.Skein.TangleLift

/-!
# Drawings of webs transverse to a subset of the surface

A drawing of a web is transverse to `A` when no end is over `A`, circles and edges cross `A`
transversally, with framing that is upward vertical up to a multiple of the velocity, and the
crossings over one component of `A` have different heights.  This is the position in which a web
can be cut along `A`.

## Main definitions

* `Skein.IsTransverseDrawing A c e`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {nC nE : ℕ}

/-- The circles `c` and edges `e` are transverse to `A`: no end is over `A`; where a circle or an
edge is over `A` it crosses it transversally and its framing is an upward vertical vector plus a
multiple of the velocity; two points over one component of `A` at one height are equal. -/
structure IsTransverseDrawing (A : Set S)
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  end_notMem : ∀ x, (endFrame e x).proj.1 ∉ A
  circle : ∀ i t, (c i t).proj.1 ∈ A → IsTransverseAtB I A (fun t => (c i t).proj.1) t ∧
    ∃ a r : ℝ, 0 < r ∧
      @Eq (E × ℝ) (c i t).2 (a • (show E × ℝ from curveVelocity (c i) univ t) + ((0 : E), r))
  edge : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj.1 ∈ A →
    IsTransverseAtB I A (fun t => (e j t).proj.1) t ∧
    ∃ a r : ℝ, 0 < r ∧
      @Eq (E × ℝ) (e j t).2 (a • (show E × ℝ from curveVelocity (e j) (Icc 0 1) t) + ((0 : E), r))
  heights : ∀ p ∈ Sigma.fst '' webFrames c e, ∀ q ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → q.1 ∈ A →
    connectedComponentIn A p.1 = connectedComponentIn A q.1 → p.2 = q.2 → p = q

end Skein
