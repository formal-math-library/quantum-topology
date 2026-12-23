/-
Collared bordisms between closed manifolds.
-/
import Canon.Manifold.BordismMorse
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Collared bordisms

A collared bordism from a closed manifold `Y₀` to a closed manifold `Y₁` is a bordism `X` from
`Y₀` to `Y₁` together with a collar of each end: an open embedding of `Y₀ × [0, 1)` into `X`
that restricts on `Y₀ × {0}` to the identification of `Y₀` with the incoming part of the
boundary, and an open embedding of `Y₁ × (-1, 0]` into `X` that restricts on `Y₁ × {0}` to the
identification of `Y₁` with the outgoing part.

Here the bordism is given by the two maps `θ₀ : Y₀ → X` and `θ₁ : Y₁ → X` of
`Manifold.IsBordism`, and the collars are maps `c₀ : Y₀ × ℝ → X` and `c₁ : Y₁ × ℝ → X`, of which
only the restrictions to `Y₀ × [0, 1)` and `Y₁ × (-1, 0]` matter.

## Main definitions

* `Manifold.IsCollarEmbedding m n c J`: the restriction of `c : Y × ℝ → X` to `Y × J` is a
  smooth open embedding.
* `Manifold.IsCollaredBordism m n θ₀ θ₁ c₀ c₁`: the maps `θ₀`, `θ₁` make `X` a bordism and
  `c₀`, `c₁` are collars of its two ends.
-/

open scoped Manifold ContDiff

namespace Manifold

variable (m n : ℕ) [NeZero n]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₀]
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]

/-- The restriction of `c : Y × ℝ → X` to `Y × J`, for a set `J` of real numbers, is a *smooth
open embedding*: the image of `Y × J` is open in `X`, the map `c` is smooth on `Y × J`, and, if
`Y` is not empty, there is a map `g : X → Y × ℝ`, smooth on the image of `Y × J`, with
`g (c p) = p` for every `p` in `Y × J`.  Smoothness on a set is that of `ContMDiffOn`, for
`Y × ℝ` as a manifold without boundary and `X` as a manifold with boundary.  The values of `c`
outside `Y × J` are not constrained.  For empty `Y` the conditions hold: the empty map is a
smooth open embedding. -/
def IsCollarEmbedding (c : Y × ℝ → X) (J : Set ℝ) : Prop :=
  IsOpen (c '' (Set.univ ×ˢ J)) ∧
    ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ c (Set.univ ×ˢ J) ∧
    (Nonempty Y → ∃ g : X → Y × ℝ,
      ContMDiffOn (𝓡∂ n) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞ g (c '' (Set.univ ×ˢ J)) ∧
        ∀ p ∈ Set.univ ×ˢ J, g (c p) = p)

/-- The maps `θ₀ : Y₀ → X`, `θ₁ : Y₁ → X`, `c₀ : Y₀ × ℝ → X` and `c₁ : Y₁ × ℝ → X` make `X` a
**collared bordism** from `Y₀` to `Y₁`.  The maps `θ₀` and `θ₁` make `X` a bordism from `Y₀` to
`Y₁`: a compact smooth manifold with boundary of dimension `n = m + 1` whose boundary is the
disjoint union of the images of the closed manifolds `Y₀` and `Y₁` of dimension `m`.  The
restriction of `c₀` to `Y₀ × [0, 1)` is a smooth open embedding with `c₀ (x, 0) = θ₀ x` for
every `x`; this is the collar of the incoming end.  The restriction of `c₁` to `Y₁ × (-1, 0]`
is a smooth open embedding with `c₁ (y, 0) = θ₁ y` for every `y`; this is the collar of the
outgoing end.  So the image of each collar is an open set of `X` that contains the
corresponding end.

The manifolds are types with manifold structures, `X` modelled on the closed half-space of
dimension `n` and `Y₀`, `Y₁` on the Euclidean space of dimension `m`.  A smooth open embedding
of `Y₀ × [0, 1)` or of `Y₁ × (-1, 0]` is a smooth map with open image and a smooth inverse on
the image; the values of `c₀` and `c₁` outside these sets are not constrained.

See more: lurie-classification-tft-cobordism-hypothesis p.21
See more: lurie-classification-tft-cobordism-hypothesis p.10
Convention: the diffeomorphism of the boundary with the disjoint union is given as two injective immersions `θ₀`, `θ₁` with disjoint ranges whose union is the boundary; the collars are maps on `Y₀ × ℝ` and `Y₁ × ℝ`, constrained only where `0 ≤ t < 1` and where `-1 < t ≤ 0`; the closed manifolds may be empty. -/
def IsCollaredBordism (θ₀ : Y₀ → X) (θ₁ : Y₁ → X) (c₀ : Y₀ × ℝ → X) (c₁ : Y₁ × ℝ → X) : Prop :=
  IsBordism m n θ₀ θ₁ ∧
    IsCollarEmbedding m n c₀ (Set.Ico 0 1) ∧ (∀ x, c₀ (x, 0) = θ₀ x) ∧
    IsCollarEmbedding m n c₁ (Set.Ioc (-1) 0) ∧ ∀ y, c₁ (y, 0) = θ₁ y

end Manifold
