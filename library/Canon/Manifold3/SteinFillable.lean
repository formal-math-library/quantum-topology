/-
Stein fillable contact structures on three-manifolds.
-/
import Canon.Manifold3.Contact
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Stein fillable contact structures

A compact Stein domain is a sublevel set of a strictly plurisubharmonic function on a complex
surface at a regular value.  Its boundary carries the plane field of complex tangent lines, and a
contact structure is Stein fillable when it is this field for some such domain.

## Main definition

* `Manifold3.IsSteinFillable o α`: the structure of `α` on `(M, o)` is Stein fillable.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold3

/-- The real function `ρ` on a complex surface is *strictly plurisubharmonic* at `x`: in the
chart at `x` its second derivative has a positive sum on `v` and `i v` for every non-zero `v`,
that is, its Levi form is positive definite. -/
def IsSteinFillable.IsStrictlyPlurisubharmonicAt {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ℂ × ℂ) V] (ρ : V → ℝ) (x : V) : Prop :=
  ∀ v : ℂ × ℂ, v ≠ 0 →
    0 < fderiv ℝ (fderiv ℝ (ρ ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v v +
      fderiv ℝ (fderiv ℝ (ρ ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x)
        (Complex.I • v) (Complex.I • v)

/-- Four vectors of `ℂ²` form a positive frame for the complex orientation: their determinant in
the real coordinates `(re z, im z, re w, im w)` is positive. -/
def IsSteinFillable.IsPositiveFrame (u : Fin 4 → ℂ × ℂ) : Prop :=
  0 < (Matrix.of fun i => ![(u i).1.re, (u i).1.im, (u i).2.re, (u i).2.im]).det

/-- The sublevel set `{ρ ≤ c}` of the smooth function `ρ` on a complex surface is a *compact Stein
domain*: it is compact, `ρ` is strictly plurisubharmonic on it and `c` is a regular value. -/
def IsSteinFillable.IsSteinDomain {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    (ρ : V → ℝ) (c : ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ ∧ IsCompact {x | ρ x ≤ c} ∧
    (∀ x, ρ x ≤ c → IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x) ∧
    ∀ x, ρ x = c → mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x ≠ 0

/-- Three vectors tangent to the boundary are positive for the boundary orientation of a domain
whose defining function has the differential `φ` there: after any vector on which `φ` is positive,
an outward one, they make a positive frame. -/
def IsSteinFillable.IsBoundaryFrame (φ : ℂ × ℂ → ℝ) (e : Fin 3 → ℂ × ℂ) : Prop :=
  ∀ n : ℂ × ℂ, 0 < φ n → IsSteinFillable.IsPositiveFrame (Fin.cons n e)

/-- The covector `a` on a space mapped by `L` into `ℂ²` cuts out the complex tangencies to the
level set of a function with differential `φ`, cooriented by `-φ ∘ i`: it is positive exactly on
the vectors on which that covector is. -/
def IsSteinFillable.IsComplexTangency {E : Type*} (φ : ℂ × ℂ → ℝ) (L : E → ℂ × ℂ) (a : E → ℝ) :
    Prop :=
  ∀ v, 0 < a v ↔ φ (Complex.I • L v) < 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The positive contact structure of `α` on `(M, o)` is *Stein fillable*: it is that of the
boundary of a compact Stein domain.  In detail there are a complex surface `V`, a smooth function
`ρ` on it and a number `c` such that the domain `{ρ ≤ c}` is compact and `ρ` is strictly
plurisubharmonic on it, `c` is a regular value, and `M` is embedded onto the level set `{ρ = c}`
so that `o` is its orientation as the boundary of the domain, outward normal first, and `ker α`
is the field of complex tangent lines, cooriented by `-dρ ∘ i`.

It is the same to ask for a Morse function with values in `[0, 1]` and value `1` on the boundary
whose levels are contact away from the critical points:
`RefinedNotions.isSteinFillable_iff_isSteinMorse`.  On a connected manifold only the planes of the
structure matter, not their coorientation: `RefinedNotions.isSteinFillable_of_ker_eq`.

See more: ozsvath-szabo-heegaard-floer-homologies p.9 ; standard
Convention: a Stein domain by a strictly plurisubharmonic function on an open complex surface about it, in place of the page's Morse function with contact levels; coorientation `-dρ ∘ i`, the one making the field positive; the structure is the field itself, not one isotopic to it; connectedness not asked. -/
def IsSteinFillable (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  IsContactForm o α ∧
  ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : ChartedSpace (ℂ × ℂ) V)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ω V) (ρ : V → ℝ) (c : ℝ) (ι : M → V),
    IsSteinFillable.IsSteinDomain ρ c ∧ Topology.IsEmbedding ι ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ ι ∧
    (∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y)) ∧
    range ι = {x | ρ x = c} ∧
    (∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y)),
      b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
        (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y) n))
        fun j => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y
          (b (finCongr finrank_euclideanSpace_fin.symm j)))) ∧
    ∀ y, IsSteinFillable.IsComplexTangency
      (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y) n))
      (fun v => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y v))
      fun v => α y (fun _ => v)

end Manifold3
