/-
The Reeb dynamics of a contact form on a three-manifold: trajectories, closed orbits, their
linearised return maps, and orbit sets.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Manifold3.Contact
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Reeb orbits and orbit sets

A contact form `α` on a three-manifold has at every point exactly one vector `R` with `α(R) = 1`
and `dα(R, ·) = 0`, the Reeb vector.  Its trajectories are the Reeb trajectories; the periodic ones
give the closed Reeb orbits, which are counted here as subsets of the manifold, the embedded orbit
being traversed once.  The differential of the time `T` flow at a point of period `T` preserves
the plane `ker α`, and its restriction is the linearised return map.  An orbit set assigns
multiplicities to finitely many embedded orbits; it is admissible when hyperbolic orbits have
multiplicity one.

## Main definitions

* `Manifold3.IsReebVector α x v`: `v` is the Reeb vector at `x`.
* `Manifold3.IsReebOrbit α γ T`: `γ` runs once, in time `T`, round an embedded closed orbit.
* `Manifold3.IsReebFlow α φ`: `φ` is the flow of the Reeb vector field.
* `Manifold3.IsNondegenerateReeb α`: no linearised return map has the eigenvalue one.
* `Manifold3.IsHyperbolicOrbit α C`: the linearised return map of `C` has real eigenvalues.
* `Manifold3.IsAdmissibleOrbitSet α m`: hyperbolic orbits have multiplicity at most one.
* `Manifold3.HasOrbitSetClass α m Γ`: the total homology class of the orbit set `m` is `Γ`; also for
  the closed integral curves of a stable Hamiltonian structure.
-/

universe u

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)

/-- The tangent vector `v` at `x` is the *Reeb vector* of the form `α`: `α(v) = 1` and
`dα(v, w) = 0` for every tangent vector `w`. A contact form has exactly one at every point:
`Manifold3.Reeb.existsUnique_isReebVector`.

See more: standard textbooks
Convention: a relation for any one-form; for a contact form exactly one vector satisfies it at each point. -/
def IsReebVector (x : M) (v : TangentSpace (𝓡 3) x) : Prop :=
  α x (fun _ => v) = 1 ∧
    ∀ w : TangentSpace (𝓡 3) x, Manifold.extDeriv (𝓡 3) α x ![v, w] = 0

/-- The curve `γ` is a trajectory of the Reeb vector field: its velocity is everywhere the Reeb
vector. -/
def IsReebTrajectory (γ : ℝ → M) : Prop :=
  MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) γ ∧
    ∀ t, IsReebVector α (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))

/-- The curve `γ` runs round an *embedded closed Reeb orbit* once in time `T`: it is a Reeb
trajectory, `T` is positive and a period, and `γ` is injective on one period. For a contact form
with Reeb vector field `R` these are the embeddings of the circle `ℝ / Tℤ` that solve `γ' = R(γ)`:
`Manifold3.Reeb.isReebOrbit_iff_isEmbedding`.

See more: standard textbooks
Convention: the period is the least one, so multiple covers are no orbits in this sense; they are recorded by multiplicities. -/
def IsReebOrbit (γ : ℝ → M) (T : ℝ) : Prop :=
  0 < T ∧ IsReebTrajectory α γ ∧ Function.Periodic γ T ∧ InjOn γ (Ico 0 T)

/-- The embedded closed Reeb orbits, as subsets of the manifold. -/
def reebOrbits : Set (Set M) :=
  {C | ∃ γ T, IsReebOrbit α γ T ∧ range γ = C}

/-- The map `φ` is the *flow of the Reeb vector field* of `α`: it is smooth in time and point
together, starts at the identity, and moves every point along a Reeb trajectory. A contact form on a
closed manifold has exactly one (`Manifold3.Reeb.exists_isReebFlow`, `Manifold3.Reeb.flow_unique`).

See more: standard textbooks
Convention: a relation; for a contact form on a Hausdorff manifold there is at most one such flow, and on a closed one there is one. -/
def IsReebFlow (φ : ℝ → M → M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => φ p.1 p.2) ∧
    (∀ x, φ 0 x = x) ∧ ∀ x, IsReebTrajectory α fun t => φ t x

/-- The differential at `x` of the time `t` map of `φ`, between the model spaces.  Where
`φ t x = x` its restriction to `ker α` is the linearised return map. -/
def flowDifferential (φ : ℝ → M → M) (t : ℝ) (x : M) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) (φ t) x

/-- The form `α` has *nondegenerate Reeb dynamics*: there is a Reeb flow, and whenever it brings
a point `x` back after a non-zero time `T`, its differential fixes no non-zero vector of `ker α`
at `x`.  On a closed manifold this says that no linearised return map of a closed orbit, simple or
multiple, has the eigenvalue one: `Manifold3.Reeb.isNondegenerateReeb_iff_not_hasEigenvalue`.  As
`T` is any period, all multiples of every closed orbit are included.

See more: standard textbooks
Convention: meant for contact forms on closed manifolds, where the flow exists and is unique. -/
def IsNondegenerateReeb : Prop :=
  ∃ φ, IsReebFlow α φ ∧ ∀ (x : M) (T : ℝ), T ≠ 0 → φ T x = x →
    ∀ v : EuclideanSpace ℝ (Fin 3), α x (fun _ => v) = 0 → flowDifferential φ T x v = v → v = 0

/-- The map `φ` is a *local flow of the Reeb vector field along `γ`* up to the time `T`: on some
neighbourhood of `γ 0`, for the times of an open interval containing `[0, T]`, it is smooth in time
and point together, starts at the identity and moves every point along the Reeb vector field; the
point `γ 0` it moves along `γ`. -/
def IsReebFlowAlong (γ : ℝ → M) (T : ℝ) (φ : ℝ → M → M) : Prop :=
  (∀ t ∈ Icc 0 T, φ t (γ 0) = γ t) ∧ ∃ (ε : ℝ) (U : Set M), 0 < ε ∧ IsOpen U ∧ γ 0 ∈ U ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => φ p.1 p.2)
      (Ioo (-ε) (T + ε) ×ˢ U) ∧
    ∀ x ∈ U, φ 0 x = x ∧ ∀ t ∈ Ioo (-ε) (T + ε),
      IsReebVector α (φ t x) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => φ s x) t (1 : ℝ))

/-- The embedded closed orbit `C` is *hyperbolic*: its linearised return map, the differential of
the Reeb flow once round the orbit on the plane `ker α`, has a real eigenvalue other than `1` and
`-1`.  The two eigenvalues, of product one, are then real.

See more: standard textbooks
Convention: an eigenvalue `±1` is not counted as hyperbolic; for nondegenerate forms none occurs.  The flow is needed near the orbit only, so the manifold need not be compact; meant for contact forms, whose Reeb vector field has exactly one flow there. -/
def IsHyperbolicOrbit (C : Set M) : Prop :=
  ∃ (γ : ℝ → M) (T : ℝ) (φ : ℝ → M → M), IsReebOrbit α γ T ∧ range γ = C ∧
    IsReebFlowAlong α γ T φ ∧ ∃ (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧
      α (γ 0) (fun _ => v) = 0 ∧ flowDifferential φ T (γ 0) v = r • v

/-- The finitely supported function `m` is an *orbit set*: it gives multiplicities to finitely
many distinct embedded closed Reeb orbits. These functions are the finite sets of pairs of an
embedded orbit and a positive multiplicity, with different orbits in different pairs
(`Manifold3.exists_equiv_isOrbitSet`); closed orbits have the same image when they differ by a
translation of the time (`Manifold3.Reeb.range_eq_range_iff`).

See more: Hutchings, Lecture notes on embedded contact homology, §1.4
Convention: an orbit set is its multiplicity function, zero off its orbits, so the empty set is one; multiplicities are natural numbers. -/
def IsOrbitSet (m : Set M →₀ ℕ) : Prop :=
  ∀ C ∈ m.support, C ∈ reebOrbits α

/-- The orbit set `m` is *admissible*: every hyperbolic orbit in it has multiplicity one. The
multiplicity functions stand for the finite sets of pairs of an orbit and a positive multiplicity,
by `Manifold3.exists_equiv_isOrbitSet`.

See more: Hutchings, Lecture notes on embedded contact homology, §1.4
Convention: an orbit set is its multiplicity function, zero off its orbits; meant for nondegenerate contact forms. -/
def IsAdmissibleOrbitSet (m : Set M →₀ ℕ) : Prop :=
  IsOrbitSet α m ∧ ∀ C, IsHyperbolicOrbit α C → m C ≤ 1

/-- The curve `γ` runs once, in time `T`, round an embedded *closed orbit of the pair* `(α, η)` of
a one-form and a two-form: a closed integral curve of the vector field `v` with `α(v) = 1` that lies
in the kernel of `η`.  For `η = dα` these are the closed Reeb orbits of `α`. -/
def IsKernelOrbit (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (γ : ℝ → M)
    (T : ℝ) : Prop :=
  0 < T ∧ (MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) γ ∧
    ∀ t, α (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = 1 ∧
      ∀ w, η (γ t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ), w] = 0) ∧
    Function.Periodic γ T ∧ InjOn γ (Ico 0 T)

/-- The class `h` in first homology is that of the embedded closed orbit `C` of the pair `(α, η)`,
traversed once along the vector field: the class of the singular simplex `s ↦ γ (T s)` for a
parametrisation.  Without `η` the orbit is a Reeb orbit of `α`. -/
def HasOrbitClass (C : Set M)
    (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α) : Prop :=
  ∃ (γ : ℝ → M) (T : ℝ) (σ : C(stdSimplex ℝ (Fin 2), M)),
    IsKernelOrbit α η γ T ∧ range γ = C ∧ (∀ s, σ s = γ (T * (s : Fin 2 → ℝ) 1)) ∧
    AlgebraicTopology.cycleClass ℤ (AlgebraicTopology.singularChainComplexB ℤ M) 1
      (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1 σ) = h

/-- The *total homology class* of finitely many embedded closed orbits with the multiplicities `m`
is `Γ`: the sum of the classes of the orbits, each traversed once along the vector field `v`, with
their multiplicities.  The orbits are the closed integral curves of the vector field `v` with
`α(v) = 1` in the kernel of the two-form `η`; for a stable Hamiltonian structure `(a, w)` take
`α = a` and `η = w`.  If `η` is left out, it is `dα`, and the orbits are the Reeb orbits of the
contact form `α`.  On a Hausdorff manifold there is at most one class (`HasOrbitSetClass.unique`).

See more: klt-hf-hm-i p.7 ; standard
Convention: each orbit is run through once, in its least period; the multiplicities are integers or, for an orbit set, natural numbers: they lie in any semiring that acts on the homology group; a set that is no closed orbit has no class, so its multiplicity must be zero; a relation for any one-form and any two-form, meant for stable Hamiltonian structures `(α, η)`, where exactly one such vector field exists. -/
def HasOrbitSetClass {R : Type*} [Semiring R]
    [Module R (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))]
    (m : Set M →₀ R) (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α) : Prop :=
  ∃ f : Set M → ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M),
    (∀ C ∈ m.support, HasOrbitClass α C (f C) η) ∧ m.sum (fun C k => k • f C) = Γ

end Manifold3
