/-
Stein surfaces by Morse functions with contact levels.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Manifold.Morse
import Canon.Manifold3.SteinFillable

/-!
# Stein surfaces by Morse functions

A compact Stein surface, in the sense of the papers on Heegaard Floer homology, is a complex
surface with boundary that has a Morse function with values in `[0, 1]` and value `1` on the
boundary, such that the complex tangencies of its levels are positive contact structures away from
the critical points.  Here the surface is a compact domain `{f ≤ 1}` in an open complex surface.

## Main definitions

* `RefinedNotions.IsRegularLevel f t o j`: the oriented manifold `(N, o)` is, by `j`, the level
  `f = t` without the critical points.
* `RefinedNotions.IsSteinMorse f`: the domain `{f ≤ 1}` is a Stein surface by the function `f`.
* `RefinedNotions.IsContactBoundary f t o α j`: the contact manifold is the boundary of `{f ≤ t}`.
* `RefinedNotions.IsPseudoconvexAt f x`: the Levi form of `f` is positive on the complex tangencies
  of the level through `x`.
-/

open scoped Manifold ContDiff
open Set Module Manifold3

noncomputable section

namespace RefinedNotions

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The oriented three-manifold `(N, o)` is, by the embedding `j` in a complex surface, the level
`f = t` without the critical points of `f`, oriented as the boundary of `{f ≤ t}`, outward normal
first. -/
structure IsRegularLevel (f : V → ℝ) (t : ℝ) (o : Manifold.Orientation (𝓡 3) N) (j : N → V) :
    Prop where
  /-- The map is an embedding. -/
  isEmbedding : Topology.IsEmbedding j
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ j
  /-- The map is an immersion. -/
  injective_mfderiv : ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y)
  /-- The image is the level without the critical points. -/
  range_eq : range j = {x | f x = t ∧ mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x ≠ 0}
  /-- The orientation is that of the boundary. -/
  isBoundaryFrame : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
    (TangentSpace (𝓡 3) y)), b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
      (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y) n))
      fun i => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y
        (b (finCongr finrank_euclideanSpace_fin.symm i)))

/-- The oriented three-manifold `(N, o)` with the structure of `α` is, by the embedding `j`, the
regular level `f = t` with its complex tangencies, cooriented by `-df ∘ i`. -/
structure IsContactBoundary (f : V → ℝ) (t : ℝ) (o : Manifold.Orientation (𝓡 3) N)
    (α : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (j : N → V) : Prop
    extends IsRegularLevel f t o j where
  /-- The planes of the structure are the complex tangencies. -/
  isComplexTangency : ∀ y, IsSteinFillable.IsComplexTangency
    (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y) n))
    (fun v => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y v)) fun v => α y (fun _ => v)

/-- The domain `{f ≤ 1}` of a complex surface is a **compact Stein surface by the Morse function**
`f`: it is compact, `f` has values in `[0, 1]` there and no critical points on the boundary
`f = 1`, all critical points are non-degenerate, and on every level, away from the critical points,
the field of complex tangencies is a positive contact structure for the orientation as the boundary
of a sublevel set. -/
structure IsSteinMorse [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] (f : V → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f
  /-- The domain is compact. -/
  isCompact : IsCompact {x | f x ≤ 1}
  /-- The function is not negative. -/
  nonneg : ∀ x, 0 ≤ f x
  /-- The boundary consists of regular points. -/
  regular : ∀ x, f x = 1 → mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x ≠ 0
  /-- The critical points are non-degenerate. -/
  nondegenerate : ∀ x, f x ≤ 1 → Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x
  /-- The complex tangencies of the levels are positive contact structures. -/
  isContact : ∀ t ≤ 1, ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) (j : N → V), IsRegularLevel f t o j →
      ∃ β : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, IsContactForm o β ∧
        ∀ y (v : TangentSpace (𝓡 3) y), β y (fun _ => v) = 0 ↔
          (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y)
            (Complex.I • (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y v))) = 0

/-- The function `f` on a complex surface has a **strictly pseudoconvex level** at `x`: the Levi form
is positive on the non-zero vectors `v` for which `v` and `i v` are tangent to the level.  At a
critical point this says that the function is strictly plurisubharmonic. -/
def IsPseudoconvexAt (f : V → ℝ) (x : V) : Prop :=
  ∀ v : ℂ × ℂ, v ≠ 0 → (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x v) = 0 →
    (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x (Complex.I • v : ℂ × ℂ)) = 0 →
    0 < fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v v +
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x)
        (Complex.I • v) (Complex.I • v)

end RefinedNotions
