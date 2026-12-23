import Canon.LieSuper.SymmetricAlgebra

/-!
# The adjoint action on the symmetric algebra: invariants and coinvariants

A Lie superalgebra `g` acts on its symmetric algebra `S(g)`: an element `x` acts by the
derivation `ad_x` that extends `y ↦ [x, y]`. The elements of `S(g)` killed by every `ad_x` are
the invariants `S(g)^g`. The coinvariants `S(g)_g` are the largest quotient of `S(g)` on which
`g` acts by zero: the quotient of `S(g)` by the linear span of the elements `ad_x(s)` for `x` in
`g` and `s` in `S(g)`. The linear forms on `S(g)_g` are the linear forms on `S(g)` that vanish
on every `ad_x(s)`. The component of degree zero of `S(g)` maps isomorphically to `S(g)_g`, and
the component of degree one maps onto the quotient of `g` by the span of its brackets.

## Main definitions

* `LieAlgebra.symmetricAdjoint g x`: the map `ad_x` on `S(g)`.
* `LieAlgebra.symmetricCoinvariantRel g`: the span in `S(g)` of the elements `ad_x(s)`.
* `LieAlgebra.SymmetricCoinvariants g`: the coinvariants `S(g)_g`.
* `LieAlgebra.symmetricInvariants g`: the invariants `S(g)^g`.
-/

noncomputable section

namespace LieAlgebra

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]

/-- The **adjoint action** `ad_x` of an element `x` of a Lie superalgebra `g` on the symmetric
algebra `S(g)`: the linear map `S(g) → S(g)` given by `u ↦ ∑ [x, pr₁ u'] u''` for
`Δ u = ∑ u' ⊗ u''`, where `pr₁` is the projection of `S(g)` onto `g`. It is `y ↦ [x, y]` on `g`,
it kills the unit and, for homogeneous `x`, it is a derivation of `S(g)` in the graded sense.

See more: bar-natan-le-thurston-wheels p.22
See more: bar-natan-le-thurston-wheels p.23
Convention: for a Lie superalgebra the symmetric algebra is taken in super vector spaces and an odd element acts by an odd derivation, with the Koszul sign in the Leibniz rule; the ground ring is one in which 2 is invertible; no form on g is needed. -/
def symmetricAdjoint (g : LieSuperalgebraB R L) (x : L) :
    LieSuper.SuperSymmetricAlgebra g →ₗ[R] LieSuper.SuperSymmetricAlgebra g :=
  LieSuper.UniversalEnveloping.convolve _
    (LieSuper.SuperSymmetricAlgebra.ι g ∘ₗ g.bracket x ∘ₗ
      LieSuper.SuperSymmetricAlgebra.linearPart g)
    LinearMap.id

/-- The linear span in the symmetric algebra `S(g)` of a Lie superalgebra `g` of the elements
`ad_x(s)`, for `x` in `g` and `s` in `S(g)`, where `ad_x` is the adjoint action of `x` on
`S(g)`: the subspace that is divided out in the coinvariants.

See more: bar-natan-le-thurston-wheels p.22
See more: bar-natan-le-thurston-wheels p.23
Convention: for any Lie superalgebra over a ring in which 2 is invertible, with the symmetric algebra taken in super vector spaces; no form on g is needed. -/
def symmetricCoinvariantRel (g : LieSuperalgebraB R L) :
    Submodule R (LieSuper.SuperSymmetricAlgebra g) :=
  Submodule.span R
    {w | ∃ (x : L) (s : LieSuper.SuperSymmetricAlgebra g), symmetricAdjoint g x s = w}

/-- The **coinvariants** `S(g)_g` of the symmetric algebra of a Lie superalgebra `g` under the
adjoint action: the quotient of the module `S(g)` by the linear span of the elements `ad_x(s)`,
for `x` in `g` and `s` in `S(g)`.

See more: bar-natan-le-thurston-wheels p.22
See more: bar-natan-le-thurston-wheels p.23
Convention: for any Lie superalgebra over a ring in which 2 is invertible, with the symmetric algebra taken in super vector spaces; no form on g is needed. -/
def SymmetricCoinvariants (g : LieSuperalgebraB R L) : Type _ :=
  LieSuper.SuperSymmetricAlgebra g ⧸ symmetricCoinvariantRel g
deriving AddCommGroup, Module R

/-- The quotient map from the symmetric algebra `S(g)` to the coinvariants `S(g)_g`. -/
def SymmetricCoinvariants.mk (g : LieSuperalgebraB R L) :
    LieSuper.SuperSymmetricAlgebra g →ₗ[R] SymmetricCoinvariants g :=
  Submodule.mkQ _

/-- The **invariants** `S(g)^g` of the symmetric algebra of a Lie superalgebra `g`: the subspace
of the elements of `S(g)` killed by the adjoint action `ad_x` of every element `x` of `g`. It is
the same submodule as `LieSuper.symmetricInvariants g`, the invariants in the statement of the
Duflo isomorphism.

See more: cdm-vassiliev-book p.469
See more: cdm-vassiliev-book p.468
Convention: the invariant subspace alone, not the maps out of it; for any Lie superalgebra over a ring in which 2 is invertible, an odd element acting by an odd derivation with the Koszul sign; neither a form on g nor finite dimension is needed. -/
def symmetricInvariants (g : LieSuperalgebraB R L) :
    Submodule R (LieSuper.SuperSymmetricAlgebra g) :=
  ⨅ x : L, LinearMap.ker (symmetricAdjoint g x)

end LieAlgebra

end
