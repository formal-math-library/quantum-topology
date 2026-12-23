/-
Morse functions on a bordism between closed manifolds.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Morse functions on a bordism

Let `Y₀` and `Y₁` be closed smooth manifolds of dimension `m`.  A bordism from `Y₀` to `Y₁` is a
compact smooth manifold `X` with boundary, of dimension `n = m + 1`, whose boundary is split into
two parts, the first identified with `Y₀` and the second with `Y₁`.  Here the manifolds are types
with their manifold structures, and the two identifications are maps `θ₀ : Y₀ → X` and
`θ₁ : Y₁ → X`.

A smooth function `f : X → ℝ` is compatible with the bordism when it takes all its values
between two regular values `t₀ < t₁` whose level sets are the two parts of the boundary.  A Morse
function on the bordism is a compatible function with finitely many critical points, all of them
non-degenerate.

## Main definitions

* `Manifold.IsBordism m n θ₀ θ₁`: the maps `θ₀` and `θ₁` identify `Y₀` and `Y₁` with two
  disjoint parts of the boundary of `X` that make up the whole boundary.
* `Manifold.IsBordismCompatible n θ₀ θ₁ f`: the function `f` is compatible with the bordism.
* `Manifold.IsBordismMorseFunction m n θ₀ θ₁ f`: the function `f` is a Morse function on the
  bordism.
-/

open scoped Manifold ContDiff

namespace Manifold

variable (m n : ℕ) [NeZero n]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₀]
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]

/-- The maps `θ₀ : Y₀ → X` and `θ₁ : Y₁ → X` make `X` a *bordism* from `Y₀` to `Y₁`.  The space
`X` is a compact Hausdorff smooth manifold with boundary of dimension `n`, and `Y₀` and `Y₁` are
compact Hausdorff smooth manifolds of dimension `m`, without boundary, where `n = m + 1`.  Each
of the two maps is smooth, injective, and has an injective differential at every point; their
ranges are disjoint; and the boundary of `X` is the union of the two ranges.  As `Y₀` and `Y₁`
are compact, each map is a diffeomorphism onto its range, and the two ranges are the two parts
into which the boundary of `X` is split. -/
def IsBordism (θ₀ : Y₀ → X) (θ₁ : Y₁ → X) : Prop :=
  n = m + 1 ∧
    (CompactSpace X ∧ T2Space X ∧ IsManifold (𝓡∂ n) ∞ X) ∧
    (CompactSpace Y₀ ∧ T2Space Y₀ ∧ IsManifold (𝓡 m) ∞ Y₀) ∧
    (CompactSpace Y₁ ∧ T2Space Y₁ ∧ IsManifold (𝓡 m) ∞ Y₁) ∧
    (ContMDiff (𝓡 m) (𝓡∂ n) ∞ θ₀ ∧ Function.Injective θ₀ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡∂ n) θ₀ y)) ∧
    (ContMDiff (𝓡 m) (𝓡∂ n) ∞ θ₁ ∧ Function.Injective θ₁ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 m) (𝓡∂ n) θ₁ y)) ∧
    Disjoint (Set.range θ₀) (Set.range θ₁) ∧
    (𝓡∂ n).boundary X = Set.range θ₀ ∪ Set.range θ₁

/-- The function `f : X → ℝ` is *compatible* with the bordism `X` from `Y₀` to `Y₁` whose
boundary identifications are `θ₀` and `θ₁`: there are real numbers `t₀ < t₁`, both regular values
of `f`, such that `f` takes all its values in the closed interval from `t₀` to `t₁`, the level
set of `t₀` is the range of `θ₀`, and the level set of `t₁` is the range of `θ₁`. -/
def IsBordismCompatible (θ₀ : Y₀ → X) (θ₁ : Y₁ → X) (f : X → ℝ) : Prop :=
  ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧
    IsRegularValue (𝓡∂ n) 𝓘(ℝ, ℝ) f t₀ ∧ IsRegularValue (𝓡∂ n) 𝓘(ℝ, ℝ) f t₁ ∧
    (∀ x, f x ∈ Set.Icc t₀ t₁) ∧ f ⁻¹' {t₀} = Set.range θ₀ ∧ f ⁻¹' {t₁} = Set.range θ₁

/-- The function `f : X → ℝ` is a **Morse function on the bordism** `X` from `Y₀` to `Y₁` whose
boundary identifications are `θ₀` and `θ₁`: the maps `θ₀` and `θ₁` make `X` a bordism, `f` is
smooth and compatible with the bordism, `f` has only finitely many critical points, and every
critical point of `f` is non-degenerate.  A critical point is a point at which the differential
of `f` vanishes.  Finitely many points of a Hausdorff space are isolated from one another, so
every critical point is isolated.

See more: freed-cobordism-hypothesis p.7
See more: juhasz-tqft-via-surgery p.11
Convention: `θᵢ` is an injective immersion onto its part of the boundary, standing for the diffeomorphism; `n = m + 1`, compactness, Hausdorffness and smoothness are in `Manifold.IsBordism`; non-degeneracy is `Manifold.IsNondegenerateCriticalPointB`, the Hessian read in the preferred chart. -/
def IsBordismMorseFunction [IsManifold (𝓡∂ n) ∞ X] (θ₀ : Y₀ → X) (θ₁ : Y₁ → X) (f : X → ℝ) : Prop :=
  IsBordism m n θ₀ θ₁ ∧ ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧ IsBordismCompatible n θ₀ θ₁ f ∧
    {x | IsCriticalPoint (𝓡∂ n) f x}.Finite ∧
    ∀ x, IsCriticalPoint (𝓡∂ n) f x → IsNondegenerateCriticalPointB (𝓡∂ n) f x

end Manifold
