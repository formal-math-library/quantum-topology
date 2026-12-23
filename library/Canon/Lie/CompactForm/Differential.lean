/-
The differential of a representation of a linear Lie group, on its real or complexified Lie algebra.
-/
import Canon.Gauge.Connection
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The differential of a representation of a linear Lie group

A continuous representation `π` of a closed group `G` of invertible matrices differentiates to a
real linear representation of the Lie algebra of `G`, characterised by `π (exp X) = exp (ρ X)`.  It
extends complex linearly to the complexified Lie algebra; a weight or a highest weight of `π` is by
definition one of this extension.  One definition covers both, the scalars being `ℝ` or `ℂ`.

## Main definition

* `FurtherTheory.IsDifferentialRepresentation G φ π ρ`: `ρ` is the differential of `π`.
-/

open scoped Matrix.Norms.L2Operator

namespace FurtherTheory

/-- The linear map `ρ` on the Lie algebra `g` is the differential of the representation `π` of the
linear Lie group `G`.  The scalars `𝕜` are `ℝ`, when `g` is the Lie algebra of `G`, or `ℂ`, when `g`
is its complexification.

* `G` is a linear Lie group: a group of invertible complex matrices, closed among these.  Its Lie
  algebra `Lie G` is the real Lie algebra of the matrices `X` with all `exp (t X)` in `G`.
* `φ` identifies `g` with `Lie G`, or for `𝕜 = ℂ` with its complexification: it is injective, takes
  brackets to commutators, and has the `𝕜`-span of `Lie G` as image.  For `𝕜 = ℂ` this span is the
  complexification because `Lie G` meets `i Lie G` in zero, as it does for every compact `G`.
* `π` is a continuous representation of `G` by matrices.
* `ρ` is `𝕜`-linear, and `π (exp (t X)) = exp (t ρ x)` for every real `t` whenever `X = φ x` lies in
  `Lie G`.

See more: kirillov-jr-lie-groups-lie-algebras p.40
See more: kirillov-jr-lie-groups-lie-algebras p.22
Convention: a Lie group is a closed group of invertible complex matrices, and representations are continuous ones by matrices; over `ℂ`, `g` is the complex span of the real Lie algebra of `G` inside the matrices, its complexification as that Lie algebra meets `i` times itself in zero, and `ρ` is the complex linear extension of the derivative at the identity. -/
structure IsDifferentialRepresentation {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {L : Type*} [LieRing L]
    [LieAlgebra 𝕜 L] (G : Submonoid (Matrix n n ℂ)) (φ : L →ₗ[𝕜] Matrix n n ℂ)
    (π : G →* Matrix m m ℂ) (ρ : L →ₗ[𝕜] Matrix m m ℂ) : Prop where
  /-- Every element of `G` has its inverse matrix in `G`. -/
  exists_inv : ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1
  /-- The group `G` is closed among the invertible matrices. -/
  mem_of_closure : ∀ g ∈ closure (G : Set (Matrix n n ℂ)), IsUnit g → g ∈ G
  /-- The identification `φ` takes brackets to commutators. -/
  map_lie : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x
  /-- The identification `φ` is injective. -/
  injective : Function.Injective φ
  /-- The image of `φ` is the span of the Lie algebra of `G`. -/
  range_eq : LinearMap.range φ = Submodule.span 𝕜 (Gauge.lieAlgebra G)
  /-- If `𝕜 = ℂ`, the Lie algebra of `G` meets `i` times itself in zero. -/
  I_smul_eq_zero : ∀ X ∈ Gauge.lieAlgebra G, (RCLike.I : 𝕜) • X ∈ Gauge.lieAlgebra G →
    (RCLike.I : 𝕜) • X = 0
  /-- The representation is continuous. -/
  continuous : Continuous π
  /-- The representation takes the one-parameter group of `φ x` to that of `ρ x`. -/
  map_exp : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
    π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ x)

end FurtherTheory
