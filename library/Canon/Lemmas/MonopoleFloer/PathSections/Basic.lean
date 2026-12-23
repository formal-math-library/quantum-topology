/-
Sections over the spaces of paths of the blow-up.
-/
import Canon.MonopoleFloer.Count

/-!
# Sections over the spaces of paths

A section of the line bundle of a basepoint on the blow-up is evaluated at time zero of a
trajectory.  More generally, a function of paths on the blow-up can have the same behaviour under
gauge transformations.  The sections over the configurations on a ball in the cylinder are examples.

## Main definitions

* `MonopoleFloer.IsSmoothPathFamily`: smooth families of paths.
* `MonopoleFloer.IsPathFunction U F`: smooth functions of the paths in `U`.
* `MonopoleFloer.IsPathSection he u U p S`: sections over the paths in `U`.
* `MonopoleFloer.IsTransverseFunction he u q S γ`: a function `S` of paths is transverse to zero on
  the moduli spaces through the trajectory `γ`.
* `MonopoleFloer.IsLowWithin he u q T γ`: trajectories in moduli spaces of dimension at most two.

## Main result

* `MonopoleFloer.isTransverseFunction_slice_iff`: a section of the line bundle on the blow-up,
  evaluated at time zero, is transverse as a function of paths if and only if it is transverse.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The family of paths is smooth in the parameters, the time and the point together. -/
def IsSmoothPathFamily {k : ℕ} (Γ : (Fin k → ℝ) → ℝ → BlownUp Y) : Prop :=
  IsSmoothFamily (fun p : (Fin k → ℝ) × ℝ => ((Γ p.1 p.2).form, (Γ p.1 p.2).spinor)) ∧
    ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => (Γ p.1 p.2).radius

/-- The function `F` is smooth on the set `U` of paths, which is open: both are tested on smooth
families with finitely many parameters. -/
structure IsPathFunction (U : Set (ℝ → BlownUp Y)) (F : (ℝ → BlownUp Y) → ℂ) : Prop where
  isOpen {k : ℕ} {Γ : (Fin k → ℝ) → ℝ → BlownUp Y} : IsSmoothPathFamily Γ → IsOpen {x | Γ x ∈ U}
  contDiff {k : ℕ} {Γ : (Fin k → ℝ) → ℝ → BlownUp Y} : IsSmoothPathFamily Γ → (∀ x, Γ x ∈ U) →
    ContDiff ℝ ∞ fun x => F (Γ x)

/-- The derivative of a function of paths along the variation `v` of the path `γ`. -/
def pathDeriv (F : (ℝ → BlownUp Y) → ℂ) (γ : ℝ → BlownUp Y) (v : ℝ → Tangent Y) : ℂ :=
  deriv (fun s : ℝ => F fun t => (γ t).move s (v t)) 0

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The function `S` is a section of the line bundle of the basepoint `p` over the paths in `U`. -/
structure IsPathSection (U : Set (ℝ → BlownUp Y)) (p : Y) (S : (ℝ → BlownUp Y) → ℂ) : Prop
    extends IsPathFunction U S where
  apply_gauge {γ : ℝ → BlownUp Y} {g : Y → ℂ} : IsSmoothTangentPath (coordinates γ) →
    g ∈ gaugeGroup Y → S (fun t => (γ t).gauge (e := e) he u g) = g p * S γ

variable [MeasurableSpace Y] [BorelSpace Y] (q : Field Y → Field Y)

/-- At the path `γ` the function `S` of paths is transverse to zero on the decaying solutions in
`T`. -/
def IsTransverseFunctionAt (S : (ℝ → BlownUp Y) → ℂ) (T : Set (ℝ → Tangent Y))
    (γ : ℝ → BlownUp Y) : Prop :=
  ∀ z : ℂ, ∃ v ∈ T, IsDecaying he u γ v ∧ linearisedFlow he u q γ v = 0 ∧ pathDeriv S γ v = z

/-- The function `S` of paths is transverse to zero on the moduli spaces through the trajectory `γ`:
where it vanishes, its derivative is onto on the decaying solutions, and for a reducible trajectory
on those tangent to the boundary too. -/
def IsTransverseFunction (S : (ℝ → BlownUp Y) → ℂ) (γ : ℝ → BlownUp Y) : Prop :=
  S γ = 0 → IsTransverseFunctionAt he u q S univ γ ∧
    ((∀ t, (γ t).radius = 0) → IsTransverseFunctionAt he u q S boundaryVariations γ)

/-- The variations in `T` along the trajectory `γ` are those of a moduli space whose dimension at
`γ` is at most two: the space of all trajectories or, for a reducible one, of the reducible ones. -/
def IsLowWithin (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y) : Prop :=
  (∃ a b : CriticalClass he u q, IsTrajectory he u q a b γ) ∧
    (T = univ ∨ T = boundaryVariations ∧ ∀ t, (γ t).radius = 0) ∧
      ∃ n ≤ 2, HasDimensionWithin he u q T γ n

variable {he u q}

/-- The sections over the slice at time zero. -/
theorem isTransverseFunction_slice_iff {σ : BlownUp Y → ℂ} {γ : ℝ → BlownUp Y} :
    IsTransverseFunction he u q (fun γ => σ (γ 0)) γ ↔ IsTransverseAlong he u q σ γ :=
  Iff.rfl

end MonopoleFloer
