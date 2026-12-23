/-
Critical points of monopole Floer theory on the blow-up, their non-degeneracy and their three
kinds.
-/
import Canon.MonopoleFloer.Configuration

/-!
# Critical points on the blow-up

A critical point is a point of the blow-up where the vector field `V^σ + q^σ` vanishes.  Critical
points are taken modulo gauge.  A critical class is irreducible, boundary stable or boundary
unstable.

## Main definitions

* `MonopoleFloer.IsCriticalPoint he u q c`: the vector field vanishes at `c`.
* `MonopoleFloer.hessian he u q c`: the derivative of the vector field at `c`.
* `MonopoleFloer.IsNondegenerate he u q c`: a non-degenerate critical point.
* `MonopoleFloer.CriticalClass he u q`: the gauge classes of critical points.
* `MonopoleFloer.irreducibleClasses`, `MonopoleFloer.stableClasses`,
  `MonopoleFloer.unstableClasses`: the three kinds.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

/-- The point `c` moved by `s` times the variation `v`. -/
def BlownUp.move {Y : Type*} (c : BlownUp Y) (s : ℝ) (v : Tangent Y) : BlownUp Y :=
  ⟨c.form + s • v.1, c.radius + s * v.2.1, c.spinor + s • v.2.2⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

variable (e) in
/-- The variation `v = (b, t, η)` is tangent to the blow-up at `c`: it is smooth and `η` is
orthogonal to `φ` for the real `L²` product. -/
def IsTangent (c : BlownUp Y) (v : Tangent Y) : Prop :=
  IsSmoothField (v.1, v.2.2) ∧ ∫ y, ⟪c.spinor y, v.2.2 y⟫ ∂frameVolume e = 0

/-- The variation `v` is tangent at `c` to the gauge orbit of `c`. -/
def IsOrbitTangent (c : BlownUp Y) (v : Tangent Y) : Prop :=
  ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ v = gaugeDirection (e := e) he u c f

variable (q : Field Y → Field Y)

/-- The triple `c` is a *critical point* on the blow-up for the perturbation `q`: a configuration
where `V^σ + q^σ` vanishes. Equivalently the field is tangent to the gauge orbit there:
`MonopoleFloer.isCriticalPoint_iff_tangentToOrbit`. At radius zero the triple is critical exactly if
the connection is a zero of the restricted field and the spinor an eigenvector of the perturbed
Dirac operator, at positive radius exactly if the configuration below is a zero of the field
(`MonopoleFloer.isCriticalPoint_iff_exists_eigenvalue`). On a closed manifold every critical point
in the completion of the configurations in `L²_k`, for `k ≥ 2`, is gauge equivalent to one of these
(`MonopoleFloer.exists_isCriticalPoint_of_cauchySeq`).

See more: kmos-monopoles-lens-space-surgeries p.18 ; kmos-monopoles-lens-space-surgeries p.19
Convention: zero as a vector field upstairs, which is the same as a zero on the quotient, as the gradient is orthogonal to gauge orbits. -/
def IsCriticalPoint (c : BlownUp Y) : Prop :=
  IsConfiguration e c ∧ blownGradient he u q c = 0

/-- The derivative of the vector field `V^σ + q^σ` at `c` in the direction `v`, taken at each
point of the manifold. -/
def hessian (c : BlownUp Y) (v : Tangent Y) : Tangent Y :=
  (fun y k => deriv (fun s : ℝ => (blownGradient he u q (c.move s v)).1 y k) 0,
    deriv (fun s : ℝ => (blownGradient he u q (c.move s v)).2.1) 0,
    fun y => deriv (fun s : ℝ => (blownGradient he u q (c.move s v)).2.2 y) 0)

/-- The critical point `c` is *non-degenerate*: the derivative of the vector field is injective on
the tangent space of the quotient by gauge, that is, a variation whose image is tangent to the orbit
is itself tangent to it.  Equivalently zero is not in the spectrum of the derivative: it is a
bijection of that tangent space (`MonopoleFloer.isNondegenerate_iff_bijective`), with an inverse
bounded in the Sobolev norms (`MonopoleFloer.IsNondegenerate.exists_sobolevInverse`).

See more: kmos-monopoles-lens-space-surgeries p.18
Convention: zero is not in the spectrum of the derivative, an operator of index zero with discrete spectrum; smooth variations suffice by ellipticity. -/
def IsNondegenerate (c : BlownUp Y) : Prop :=
  IsCriticalPoint he u q c ∧
    ∀ v, IsTangent e c v → IsOrbitTangent he u c (hessian he u q c v) → IsOrbitTangent he u c v

/-- Two points of the blow-up differ by a gauge transformation. -/
def AreGaugeEquivalent (c c' : BlownUp Y) : Prop :=
  ∃ g ∈ gaugeGroup Y, c' = c.gauge (e := e) he u g

/-- The *classes of critical points*: critical points on the blow-up modulo gauge.  For a tame `q` and
a field `u` without zeros they are the zeros of the vector field on the space of gauge orbits:
`MonopoleFloer.exists_equiv_quotientZeros`.

See more: kmos-monopoles-lens-space-surgeries p.22
Convention: those of one spin-c structure, the one of `u`; formed for every map `q` and field `u`.  In the source `q` is the gradient of a gauge invariant function of the class `P(Y)` (`IsTame`), and then these are the zeros of `V^σ + q^σ` on the quotient `B^σ(Y, s)`. -/
def CriticalClass : Type _ :=
  Quot fun c c' : {c : BlownUp Y // IsCriticalPoint he u q c} =>
    AreGaugeEquivalent he u c.1 c'.1

/-- The triple `c` represents the class `a`. -/
def CriticalClass.IsRepresentedBy (a : CriticalClass he u q) (c : BlownUp Y) : Prop :=
  ∃ h : IsCriticalPoint he u q c, Quot.mk _ ⟨c, h⟩ = a

/-- The irreducible classes, those with `r > 0`: the set `C^o`. They are the solutions of the
perturbed equations with a spinor that is not zero, up to gauge
(`MonopoleFloer.gradient_eq_zero_iff_existsUnique_class`).

See more: kmos-monopoles-lens-space-surgeries p.22 ; kmos-monopoles-lens-space-surgeries p.15 -/
def irreducibleClasses : Set (CriticalClass he u q) :=
  {a | ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ 0 < c.radius}

/-- The boundary stable classes, reducible with `Λ > 0`: the set `C^s`.  The normal vector to the
boundary is then an eigenvector of the derivative with a positive eigenvalue:
`MonopoleFloer.mem_stableClasses_iff_normal`.  So the normal vector lies in the stable space `K⁺`,
the closure of the sum of the generalised eigenvectors with positive eigenvalues, exactly for these
classes: `MonopoleFloer.mem_stableClasses_iff_mem_closure`.

See more: kmos-monopoles-lens-space-surgeries p.19 ; kmos-monopoles-lens-space-surgeries p.22
Convention: `Λ` is the eigenvalue of the derivative on the normal to the boundary, so positive means that the normal lies in the stable space `K⁺`; the Dirac operator is that of the Clifford multiplication `ρ = -clifford`, with `ρ(e₁)ρ(e₂)ρ(e₃) = 1`. -/
def stableClasses : Set (CriticalClass he u q) :=
  {a | ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧ 0 < rate he u q c}

/-- The boundary unstable classes, reducible with `Λ < 0`: the set `C^u`.  The normal vector to the
boundary is then an eigenvector of the derivative with a negative eigenvalue:
`MonopoleFloer.mem_unstableClasses_iff_normal`.  These are the reducible classes at which the normal
vector lies in `K⁻`, the closure of the sum of the generalised eigenvectors with negative
eigenvalues: `MonopoleFloer.mem_unstableClasses_iff_mem_closure`.

See more: kmos-monopoles-lens-space-surgeries p.19 ; kmos-monopoles-lens-space-surgeries p.22
Convention: `Λ` is the eigenvalue of the derivative on the normal to the boundary; the Dirac operator is that of the Clifford multiplication `ρ = -clifford`, with `ρ(e₁)ρ(e₂)ρ(e₃) = 1`. -/
def unstableClasses : Set (CriticalClass he u q) :=
  {a | ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧ rate he u q c < 0}

end MonopoleFloer
