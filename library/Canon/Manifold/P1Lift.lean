/-
Lifts of the tangent classifier of an oriented manifold to the homotopy fibre of p₁.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.UnitInterval

/-!
# Lifts to the homotopy fibre of p₁

Let `M` be an oriented manifold of dimension `d ≤ 3` and let `V = ℝᵏ ⊕ TM`, `k + d = 3`, be its
tangent bundle stabilized to rank three.  The first Pontryagin class is `p₁ = -c₂(V ⊗ ℂ)`, and
`c₂ : BSU(3) → K(ℤ, 4)` is an isomorphism on homotopy groups up to degree five.  A lift of the
tangent classifier to the homotopy fibre of `p₁` is therefore the same, up to homotopy and in
these dimensions, as a trivialization of `V ⊗ ℂ` with its natural determinant: a real-linear map
on the fibres of `V` to `ℂ³` that sends positive bases to complex bases of positive real
determinant.  The matrices of positive real determinant form the group `GL₃(ℂ)₊`, which deforms
to `SU(3)`.

## Main definitions

* `Manifold.P1Lift o k`: a lift for the oriented manifold `(M, o)`.
* `Manifold.P1Lift.Homotopic`: homotopy of lifts relative to the boundary.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The three vectors of `ℝᵏ ⊕ T_x M` made of the standard basis of `ℝᵏ` followed by `v`. -/
def stabilizedFrame {k : ℕ} (h : k + finrank ℝ E = 3) {x : M}
    (v : Fin (finrank ℝ E) → TangentSpace I x) (j : Fin 3) :
    (Fin k → ℝ) × TangentSpace I x :=
  Fin.append (fun i => (Pi.single i 1, 0)) (fun i => (0, v i)) (Fin.cast h.symm j)

/-- A **p₁-lift** on a manifold `M` with orientation `o`, of dimension `d` with `k + d = 3`: a lift
of the classifying map of `V = ℝᵏ ⊕ TM` to the homotopy fibre `BSO(3)⟨p₁⟩` of the first Pontryagin
class, given as a trivialization of the complexification of `V` with its determinant.  The homotopy
classes of these trivializations relative to the boundary are in natural bijection with those of the
lifts to the homotopy fibre of `p₁ : BSO(3) → K(ℤ, 4)`
(`Manifold.P1Fibre.exists_natural_bijection`): every lift comes from a trivialization, up to
homotopy (`Manifold.P1Fibre.exists_p1Lift`), and two trivializations are homotopic exactly when
their lifts are (`Manifold.P1Fibre.homotopic_iff`).

The trivialization is, for every point `x`, an `ℝ`-linear map `ℝᵏ × T_x M → ℂ³`, continuous on
`ℝᵏ × TM`, such that the standard basis of `ℝᵏ` followed by a basis of `T_x M` goes to three vectors
of `ℂ³` whose determinant is a non-zero real number, positive exactly when the basis is positive.

See more: schommer-pries-invertible-tft p.61
Convention: lifts to BSO(3)⟨p₁⟩ are taken in the model of the homotopy fibre of the complexification BSO(3) → BSU(3): p₁(V) = -c₂(V ⊗ ℂ), and c₂ : BSU(3) → K(ℤ, 4) is 6-connected, so in dimension ≤ 3 the homotopy classes of lifts agree, also relative to the boundary; surfaces are stabilised by ℝ in front. -/
structure P1Lift [FiniteDimensional ℝ E] (o : Orientation I M) (k : ℕ) where
  /-- The map on each stabilized tangent space. -/
  toFun : ∀ x : M, (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)
  continuous_toFun :
    Continuous fun q : (Fin k → ℝ) × TangentBundle I M => toFun q.2.proj (q.1, q.2.2)
  add_finrank : k + finrank ℝ E = 3
  det_sign : ∀ (x : M) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
    ∃ r : ℝ, r ≠ 0 ∧ (0 < r ↔ b.orientation = o.toFun x) ∧
      (Matrix.of fun i j => toFun x (stabilizedFrame add_finrank b j) i).det = (r : ℂ)

/-- Two p₁-lifts are homotopic relative to the boundary when they are the ends of a family of
p₁-lifts, continuous jointly in the parameter and on `ℝᵏ × TM`, that is constant at the points of
the boundary of `M`.  In particular homotopic lifts agree on the boundary. -/
def P1Lift.Homotopic [FiniteDimensional ℝ E] {o : Orientation I M} {k : ℕ} (φ ψ : P1Lift o k) :
    Prop :=
  ∃ F : unitInterval → P1Lift o k, F 0 = φ ∧ F 1 = ψ ∧
    (Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I M =>
      (F q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) ∧
    ∀ t, ∀ x ∈ I.boundary M, (F t).toFun x = φ.toFun x

end Manifold
