/-
Flat bundles developed over the unit quaternions.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionFrame

/-!
# Developed flat bundles

A flat bundle over a quotient of the three-sphere by a finite group of left translations has a
parallel lift `σ` of the sphere, which is turned by the holonomy.

## Main definition

* `StatementNotions.Berger.IsDevelopment`.

This file contains auxiliary definitions only.
-/

open Metric Module Set MulOpposite
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'}

/-- The flat bundle `Θ` is **developed** by `σ`, a parallel lift of the local diffeomorphism `π` of
the sphere onto the base whose fibres are the orbits of left multiplication by `Γ`; left
multiplication by `γ` turns the lift by the holonomy `ρ γ`. -/
structure IsDevelopment (Θ : P.flatConnections (𝓡 3) I' hP) (Γ : Subgroup S3) (ρ : S3 → S3)
    (π : S3 → M) (σ : S3 → P.E) : Prop where
  /-- The sphere lies over the base. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π
  /-- It covers the base. -/
  surjective : Function.Surjective π
  /-- The fibres are orbits. -/
  eq_iff : ∀ x y, π x = π y ↔ ∃ γ ∈ Γ, y = γ * x
  /-- The lift is smooth. -/
  contMDiff : ContMDiff (𝓡 3) I' ∞ σ
  /-- It is a lift. -/
  proj : ∀ x, P.proj (σ x) = π x
  /-- It is parallel. -/
  parallel : ∀ (x : S3) (v : TangentSpace (𝓡 3) x),
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra (𝓡 3) S3) (σ x)
      (mfderiv (𝓡 3) I' σ x v) = 0
  /-- The holonomy. -/
  smul : ∀ γ ∈ Γ, ∀ x, σ (γ * x) = op (ρ γ)⁻¹ • σ x

end StatementNotions.Berger

end
