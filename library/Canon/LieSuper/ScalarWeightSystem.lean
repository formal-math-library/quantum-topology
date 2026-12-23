import Canon.LieSuper.ClosedWeightSystem

/-!
# Weight systems coming from Lie superalgebras

The universal weight system of a metrized Lie superalgebra `g` sends a closed Jacobi diagram to
a central element of the universal enveloping superalgebra `U(g)`. In an irreducible
representation of `g` of finite dimension these elements act by scalars, which gives a linear
form on the space of closed diagrams. The linear forms that are linear combinations of such
forms, for varying Lie superalgebras and representations, are the weight systems coming from Lie
superalgebras.

## Main definitions

* `LieSuperalgebraB.IsIrreducible`: a family of matrices on a super vector space with a
  homogeneous basis is irreducible.
* `LieSuperalgebraB.IsScalarWeightSystem`: a linear form on the closed diagrams gives the scalars
  by which the universal weight system acts in an irreducible representation.
* `Jacobi.ClosedSpace.fromLieSuperalgebras`: the space of the weight systems coming from Lie
  superalgebras.
-/

universe u

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A linear map `ρ` to the square matrices indexed by `κ`, which act on the super vector space
with a basis indexed by `κ`, of degrees `ε`, is **irreducible** if this space is not zero and
the only graded subspaces that all the matrices `ρ x` map into themselves are zero and the whole
space. A subspace is graded if with every vector it contains the even part and the odd part of
the vector, which keep the coordinates of one degree and replace the others by zero.

See more: standard textbooks
Convention: the matrices act on column vectors; as for modules over Lie superalgebras, only graded subspaces are tested, so a stable subspace that is not graded does not count; the zero space is not irreducible. -/
def IsIrreducible (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) : Prop :=
  Nonempty κ ∧ ∀ W : Submodule K (κ → K),
    (∀ (i : ZMod 2), ∀ v ∈ W, (fun a => if ε a = i then v a else 0) ∈ W) →
      (∀ (x : L), ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

variable [CharZero K] [FiniteDimensional K L]

/-- A linear form `w` on the space of closed Jacobi diagrams is the **scalar weight system**
`W_{g,ρ,B}` of a Lie superalgebra `g` metrized by a form `B` with an irreducible representation
`ρ` by matrices on a super vector space with a basis of degrees `ε`, if on every closed diagram
`D` the value `φ_g D` in `U(g)` of the universal weight system acts in the representation as the
multiple of the identity by `w D`: `U(ρ) (φ_g D) = w D • 1`, where `U(ρ)` is the homomorphism of
algebras from `U(g)` to the matrices that extends `ρ`.

See more: lieberum-vassiliev-not-from-semisimple p.2
Convention: over any field of characteristic zero, the complex numbers in the source; a predicate on linear forms, which at most one form satisfies; the Casimir element is given by the form B; representations are by matrices on a super vector space with a homogeneous basis. -/
def IsScalarWeightSystem (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) (w : Jacobi.ClosedSpace K →ₗ[K] K) : Prop :=
  g.IsMetrized B ∧ IsIrreducible ε ρ ∧ ∃ h : g.IsRepresentation ε ρ,
    ∀ D : Jacobi.TangleDiagram Unit,
      h.envelopingMap (g.closedUniversalWeightSystem B (Jacobi.TangleSpace.of _ _ D)) =
        w (Jacobi.TangleSpace.of K _ D) • (1 : Matrix κ κ K)

end LieSuperalgebraB

/-- The space of the **weight systems coming from Lie superalgebras**: the linear forms on the
space `A` of closed Jacobi diagrams that are linear combinations of finitely many forms
`W_{g,ρ,B}`, each for a Lie superalgebra `g` of finite dimension of its own, metrized by an even,
supersymmetric, invariant, non-degenerate form `B`, and for an irreducible representation `ρ` of
`g` of finite dimension. Here `W_{g,ρ,B}` is the linear form on `A` determined by the universal
weight system `φ_g` with values in `U(g)` through `ρ (φ_g D) = W_{g,ρ,B} D • 1` for every closed
diagram `D`; it is described by `LieSuperalgebraB.IsScalarWeightSystem`.

See more: lieberum-vassiliev-not-from-semisimple p.2
See more: cdm-vassiliev-book p.198
See more: cdm-vassiliev-book p.199
Convention: over any field of characteristic zero, the complex numbers in the source; the Casimir element is given by the form B; representations are by matrices on a super vector space with a homogeneous basis; irreducible: the space is not zero and has no graded stable subspace but zero and itself. -/
noncomputable def Jacobi.ClosedSpace.fromLieSuperalgebras (K : Type u) [Field K] [CharZero K] :
    Submodule K (Jacobi.ClosedSpace K →ₗ[K] K) :=
  Submodule.span K {w | ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L)
    (_ : FiniteDimensional K L) (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (r : ℕ)
    (ε : Fin r → ZMod 2) (ρ : L →ₗ[K] Matrix (Fin r) (Fin r) K), g.IsScalarWeightSystem B ε ρ w}
