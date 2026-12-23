/-
Blown-up configurations of monopole Floer theory on a three-manifold, the gauge action, and the
gradient of the perturbed Chern-Simons-Dirac functional on the blow-up.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Quaternion
import Canon.Manifold.FrameVolume
import Canon.SeibergWitten.Dirac

/-!
# Configurations of monopole Floer theory

Let `Y` be a three-manifold with an oriented frame `e`, standing for the metric in which it is
orthonormal, and a field `u` without zeros, standing for its spin-c structure, as in
`Canon/SeibergWitten/Dirac.lean`.  A configuration is a pair of a one-form `a`, read as the
connection `A₀ + i a` on the determinant line, and a spinor, both smooth.

Monopole Floer theory uses the Clifford multiplication `ρ` with `ρ(e₁) ρ(e₂) ρ(e₃) = 1`.  It is
minus the multiplication `SeibergWitten.clifford`, so its Dirac operator is minus
`SeibergWitten.dirac`.  For the metric `|Φ|² + |δA|² / 4`, `δA` the variation of the connection
on the determinant line, the gradient of the Chern-Simons-Dirac functional is the pair of
`∗F / i - 2 q(Φ) / i` and `D_A Φ`.  A perturbation is given by its gradient, a map of fields.

On the blow-up a configuration is a triple `(a, r, φ)` with `r ≥ 0` and `φ` of unit `L²` norm,
lying over `(a, r φ)`, and the gradient lifts to a vector field tangent to the boundary `r = 0`.

## Main definitions

* `MonopoleFloer.Field`: pairs of a one-form and a spinor.
* `MonopoleFloer.gradient he u q`: the gradient of the perturbed functional.
* `MonopoleFloer.gaugeGroup`, `MonopoleFloer.BlownUp.gauge he u g c`: the gauge group and action.
* `MonopoleFloer.BlownUp`, `MonopoleFloer.IsConfiguration`: triples, and those on the blow-up.
* `MonopoleFloer.blownGradient he u q`: the vector field on the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

/-- A pair of a one-form, given by its three components in a frame, and a spinor: the connection
`A₀ + i a` on the determinant line with a spinor, or a variation of such a pair. -/
abbrev Field (Y : Type*) : Type _ := (Y → Fin 3 → ℝ) × (Y → ℍ[ℝ])

/-- A variation `(b, t, η)` of a point `(a, r, φ)` of the blow-up. -/
abbrev Tangent (Y : Type*) : Type _ := (Y → Fin 3 → ℝ) × ℝ × (Y → ℍ[ℝ])

/-- A triple `(a, r, φ)` of a one-form, a number and a spinor, with no laws: it is a point of the
blown-up configuration space when `MonopoleFloer.IsConfiguration` holds. -/
abbrev BlownUp (Y : Type*) : Type _ :=
  PProd (Y → Fin 3 → ℝ) (PProd ℝ (Y → ℍ[ℝ]))

/-- The one-form `a` of the triple `(a, r, φ)`. -/
abbrev BlownUp.form {Y : Type*} (c : BlownUp Y) : Y → Fin 3 → ℝ := c.1

/-- The number `r` of the triple `(a, r, φ)`: the distance from the reducible locus. -/
abbrev BlownUp.radius {Y : Type*} (c : BlownUp Y) : ℝ := c.2.1

/-- The spinor `φ` of the triple `(a, r, φ)`. -/
abbrev BlownUp.spinor {Y : Type*} (c : BlownUp Y) : Y → ℍ[ℝ] := c.2.2

@[simp]
theorem BlownUp.form_mk {Y : Type*} (a : Y → Fin 3 → ℝ) (r : ℝ) (φ : Y → ℍ[ℝ]) :
    BlownUp.form ⟨a, r, φ⟩ = a :=
  rfl

@[simp]
theorem BlownUp.radius_mk {Y : Type*} (a : Y → Fin 3 → ℝ) (r : ℝ) (φ : Y → ℍ[ℝ]) :
    BlownUp.radius ⟨a, r, φ⟩ = r :=
  rfl

@[simp]
theorem BlownUp.spinor_mk {Y : Type*} (a : Y → Fin 3 → ℝ) (r : ℝ) (φ : Y → ℍ[ℝ]) :
    BlownUp.spinor ⟨a, r, φ⟩ = φ :=
  rfl

/-- Triples with the same components are equal. -/
theorem BlownUp.ext {Y : Type*} {c c' : BlownUp Y} (h₁ : c.form = c'.form)
    (h₂ : c.radius = c'.radius) (h₃ : c.spinor = c'.spinor) : c = c' :=
  PProd.ext h₁ (PProd.ext h₂ h₃)

/-- The configuration `(a, r φ)` below the triple `(a, r, φ)`. -/
def BlownUp.blowDown {Y : Type*} (c : BlownUp Y) : Field Y :=
  (c.form, c.radius • c.spinor)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The pair is smooth. -/
def IsSmoothField (x : Field Y) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x.2

variable (Y) in
/-- The gauge group: the smooth maps to the unit circle.

See more: kmos-monopoles-lens-space-surgeries p.15
Convention: smooth maps stand for the Sobolev completion; every class of a critical point or trajectory has a smooth member; recorded by its set of elements, closed under the pointwise product and inverse. -/
def gaugeGroup : Set (Y → ℂ) :=
  {g | ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1}

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The Hodge dual of the curvature of `A₀ + i a`, divided by `i`: its component along `e k` is
the curvature on `e (k+1), e (k+2)`. -/
def starCurvature (a : Y → Fin 3 → ℝ) : Y → Fin 3 → ℝ := fun x k =>
  SeibergWitten.curvature he u x (a x) (fun i j => frameDeriv e i (fun y => a y j) x) (k + 1)
    (k + 2)

/-- The connection `A₀ + i a` on the determinant line has zero curvature for some smooth `a`:
the first Chern class of the spin-c structure is torsion. -/
def HasFlatConnection : Prop :=
  ∃ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a ∧ starCurvature he u a = 0

/-- The Dirac operator `D_A` of `A = A₀ + i a` for the multiplication `ρ`: minus
`SeibergWitten.dirac`. -/
def diracOperator (a : Y → Fin 3 → ℝ) (ψ : Y → ℍ[ℝ]) : Y → ℍ[ℝ] := fun x =>
  -SeibergWitten.dirac he u x (a x) (ψ x) fun i => frameDeriv e i ψ x

/-- The gradient of the Chern-Simons-Dirac functional perturbed by a functional with gradient
`q`, at the configuration `(a, Φ)`: the one-form `∗F / i - 2 q(Φ) / i` and the spinor `D_A Φ`,
each with the term of `q` added.  Here `q(Φ)` is `SeibergWitten.quadratic`.

See more: kmos-monopoles-lens-space-surgeries p.16 ; kmos-monopoles-lens-space-surgeries p.19
Convention: frame model; `ρ = -c`, `ρ(e₁)ρ(e₂)ρ(e₃) = 1`, so `ρ⁻¹((ΦΦ^*)₀)` is `-q(Φ)`; the connection is the real form `a` of `A₀ + i a` on the determinant line, metric `|Φ|² + |δa|² / 4`; kept for all maps and fields `u`: missing derivatives, and the direction at zeros of `u`, are zero. -/
def gradient (q : Field Y → Field Y) (x : Field Y) : Field Y :=
  (fun y k => starCurvature he u x.1 y k -
      2 * (SeibergWitten.quadratic (SeibergWitten.direction he u y) (x.2 y) (Pi.single k 1)).im +
      (q x).1 y k,
    fun y => diracOperator he u x.1 x.2 y + (q x).2 y)

/-- The gauge transform `g · (a, Φ)`: the connection on the determinant line loses `2 g⁻¹ dg` and
the spinor is multiplied by `g`, for the complex structure of the direction of `u`. -/
def gaugeField (g : Y → ℂ) (x : Field Y) : Field Y :=
  (fun y k => x.1 y k - 2 * ((g y)⁻¹ * frameDeriv e k g y).im,
    fun y => SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) (x.2 y))

/-- The gauge transform `g · (a, r, φ)` of a point of the blow-up: `a` and `φ` move as a
configuration does and `r` stays.  The metric is the one for which the frame `e` is orthonormal, and
the spin-c structure is that of the field `u`, which has no zeros: its spinors are functions with
values in the quaternions, and `x + y i` multiplies them on the right by `x - y n`, with `n` the
direction of `u`.

See more: kmos-monopoles-lens-space-surgeries p.15
Convention: frame model: `e` orthonormal; spin-c structure of the nowhere zero field `u`, `i` acts on spinors by right multiplication by `-u/|u|`; `Φ ↦ g Φ`, `A ↦ A - g⁻¹ dg`, so `-2 g⁻¹ dg` on the determinant line; formula kept for every `g`; at a zero of `u`, outside the domain, only `Re g` acts. -/
def BlownUp.gauge (g : Y → ℂ) (c : BlownUp Y) : BlownUp Y :=
  ⟨(gaugeField he u g (c.form, c.spinor)).1, c.radius, (gaugeField he u g (c.form, c.spinor)).2⟩

/-- The infinitesimal action at `c` of the function `i f`: `(-2 df, 0, i f φ)`. -/
def gaugeDirection (c : BlownUp Y) (f : Y → ℝ) : Tangent Y :=
  (fun y k => -2 * frameDeriv e k f y, 0, fun y =>
    f y • SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I (c.spinor y))

variable [MeasurableSpace Y] [BorelSpace Y]

variable (e) in
/-- The triple is a point of the *blown-up configuration space*: `a` and `φ` are smooth, `r` is
not negative and `φ` has unit `L²` norm for the volume of the frame.  It is reducible when
`r = 0`.

See more: kmos-monopoles-lens-space-surgeries p.15
Convention: smooth fields stand for the Sobolev completion; the spin-c structure is fixed by `u` and the quotient by gauge is taken where classes are formed; meant for closed `Y`. -/
def IsConfiguration (c : BlownUp Y) : Prop :=
  IsSmoothField (c.form, c.spinor) ∧ 0 ≤ c.radius ∧ ∫ x, ‖c.spinor x‖ ^ 2 ∂frameVolume e = 1

variable (q : Field Y → Field Y)

/-- The spinor part of the perturbation on the blow-up at `(a, r, φ)`: the spinor part of
`q (a, r φ)` divided by `r`, and for `r = 0` its derivative at `0` along `φ`. -/
def blownPerturbation (c : BlownUp Y) : Y → ℍ[ℝ] := fun y =>
  if c.radius ≠ 0 then c.radius⁻¹ • (q c.blowDown).2 y
  else deriv (fun s : ℝ => (q (c.form, s • c.spinor)).2 y) 0

/-- The perturbed Dirac operator applied to `φ`. -/
def spinorGradient (c : BlownUp Y) : Y → ℍ[ℝ] := fun y =>
  diracOperator he u c.form c.spinor y + blownPerturbation q c y

/-- The number `Λ_q(c) = Re ⟨φ, D_{A,q} φ⟩`. -/
def rate (c : BlownUp Y) : ℝ :=
  ∫ y, ⟪c.spinor y, spinorGradient he u q c y⟫ ∂frameVolume e

/-- The gradient `V^σ + q^σ` of the perturbed functional lifted to the blow-up: at `(a, r, φ)` it
is the triple of the connection part of the gradient at `(a, r φ)`, the number `Λ r` and the
spinor `D_{A,q} φ - Λ φ`, with `Λ = Re ⟨φ, D_{A,q} φ⟩`.

See more: kmos-monopoles-lens-space-surgeries p.16 ; kmos-monopoles-lens-space-surgeries p.19
Convention: at `r = 0` the spinor part of `q` is its derivative at zero along `φ`, the continuous extension for a smooth invariant functional; outside the domain the formula is kept, also for `r < 0`, with zero for missing derivatives, non-integrable pairings and the direction at zeros of `u`. -/
def blownGradient (c : BlownUp Y) : Tangent Y :=
  ((gradient he u q c.blowDown).1, rate he u q c * c.radius,
    fun y => spinorGradient he u q c y - rate he u q c • c.spinor y)

end MonopoleFloer
