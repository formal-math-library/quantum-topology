/-
The axes of the hyperbolic matrices of a surface group in the modular group and their graph.
-/
import Canon.Lemmas.Surface.CurveGraph.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Covering.Basic

/-!
# The graph of simple axes

A hyperbolic matrix `γ` of `SL(2, ℤ)` has an axis; its two ends are the zeros of the binary
quadratic form `v ↦ det v (γ v)`, whose sign says on which side of the axis a cusp lies. Two axes
cross when the resultant of the two forms is negative, and they are equal when the matrices
commute. The closed geodesics without double points of the quotient of the upper half-plane by
`Γ` are the simple axes up to `Γ`, and this file takes the latter as the vertices of a graph.

* `Surface.axisForm`, `SameSide`, `AxesCross`, `IsSimpleHyperbolic`.
* `Surface.AxisClass Γ`, `axisGraph Γ`, `ArcAvoids`.
* `Surface.IsModularUniformization Γ p`: `p` presents a surface as `Γ \ ℍ`.
-/

open scoped MatrixGroups UpperHalfPlane
open FareySet FareySet.Modular

namespace Surface

/-- The quadratic form whose zeros are the fixed points of a matrix. -/
def axisForm (γ : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ := Modular.det v (act γ v)

/-- The two cusps lie on the same side of the axis. -/
def SameSide (γ : SL(2, ℤ)) (x y : Cusp) : Prop :=
  0 < axisForm γ (vec x) * axisForm γ (vec y)

/-- The resultant of the forms of two matrices. -/
def axisResultant (γ δ : SL(2, ℤ)) : ℤ :=
  (γ 1 0 * -δ 0 1 - δ 1 0 * -γ 0 1) ^ 2 -
    (γ 1 0 * (δ 1 1 - δ 0 0) - δ 1 0 * (γ 1 1 - γ 0 0)) *
      ((γ 1 1 - γ 0 0) * -δ 0 1 - (δ 1 1 - δ 0 0) * -γ 0 1)

/-- Two axes cross: their ends separate each other. -/
def AxesCross (γ δ : SL(2, ℤ)) : Prop := axisResultant γ δ < 0

/-- A matrix of `Γ` with an axis none of whose translates crosses it. -/
def IsSimpleHyperbolic (Γ : Subgroup SL(2, ℤ)) (γ : SL(2, ℤ)) : Prop :=
  γ ∈ Γ ∧ 2 < |γ 0 0 + γ 1 1| ∧ ∀ k ∈ Γ, ¬ AxesCross γ (k * γ * k⁻¹)

/-- The simple axes up to `Γ`: two matrices give one class when a conjugate of one commutes with
the other, so that it has the same axis. -/
def AxisClass (Γ : Subgroup SL(2, ℤ)) : Type :=
  Quot fun γ δ : {γ // IsSimpleHyperbolic Γ γ} => ∃ k ∈ Γ, Commute (k * γ.1 * k⁻¹) δ.1

/-- The matrix has an axis of the class. -/
def IsAxisOf {Γ : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ)) (c : AxisClass Γ) : Prop :=
  ∃ h : IsSimpleHyperbolic Γ γ, Quot.mk _ ⟨γ, h⟩ = c

/-- Every class of axes contains a matrix. -/
theorem exists_isAxisOf {Γ : Subgroup SL(2, ℤ)} (c : AxisClass Γ) : ∃ γ, IsAxisOf γ c := by
  obtain ⟨⟨γ, h⟩, rfl⟩ := Quot.exists_rep c
  exact ⟨γ, h, rfl⟩

/-- Different classes are adjacent when their axes do not cross. -/
def axisGraph (Γ : Subgroup SL(2, ℤ)) : SimpleGraph (AxisClass Γ) :=
  SimpleGraph.fromRel fun c d => ∀ γ δ, IsAxisOf γ c → IsAxisOf δ d → ¬ AxesCross γ δ

/-- No lift of the arc has its ends on different sides of an axis of the class. -/
def ArcAvoids {Γ : Subgroup SL(2, ℤ)} (q : ArcOrbit Cusp (deckGroup Γ)) (c : AxisClass Γ) : Prop :=
  ∀ s : Cusp × Cusp, IsLift s q → ∀ γ, IsAxisOf γ c → SameSide γ s.1 s.2

/-- The map `p` presents `S` as the quotient of the upper half-plane by `Γ`. -/
structure IsModularUniformization {S : Type*} [TopologicalSpace S] (Γ : Subgroup SL(2, ℤ))
    (p : ℍ → S) : Prop where
  isSurfaceGroup : IsModularSurfaceGroup Γ
  isCoveringMap : IsCoveringMap p
  surjective : Function.Surjective p
  eq_iff : ∀ z w : ℍ, p z = p w ↔ ∃ γ ∈ Γ, γ • z = w

end Surface
