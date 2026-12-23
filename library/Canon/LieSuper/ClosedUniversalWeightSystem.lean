import Canon.Jacobi.TangleLift
import Canon.LieSuper.EnvelopingValue
import Canon.Lemmas.LieSuper.BasedEnveloping

/-!
# The universal weight system of a metrized Lie superalgebra on closed diagrams

A closed Jacobi diagram, with its legs on the Wilson loop, gives for each cut of the loop a tensor
in a tensor power of a metrized Lie superalgebra `g`, one factor for each leg. Multiplying the
factors in the universal enveloping superalgebra `U(g)` gives an element that does not depend on
the cut and respects the relations AS, IHX and STU. So it defines a linear map on the space of
closed diagrams, the universal weight system of `g`.

## Main definitions

* `LieSuperalgebraB.closedUniversalWeightSystem`: the universal weight system, a linear map from
  the space of closed diagrams to `U(g)`.
-/

noncomputable section

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]

/-- The **universal weight system** `φ_g` of a metrized Lie superalgebra `g` with form `B`, of
finite dimension over a field of characteristic zero: the linear map from the space
`Jacobi.ClosedSpace K` of closed Jacobi diagrams to the universal enveloping superalgebra `U(g)`
that sends the class of a closed diagram `D` to the image in `U(g)` of the tensor `T_g(D)`. To
compute it, the Wilson loop is cut at any point, so that the `m` legs are listed in the order of
the loop; `T_g(D)` lies in the `m`-th tensor power of `g`, with one factor for each leg in this
order, and its image is obtained by multiplying the factors. In a homogeneous basis `b` of `g`
this is the sum, over the labellings `a` of the legs by basis vectors, of
`T(a) • ι (b (a 0)) * ⋯ * ι (b (a (m - 1)))`, where `T(a)` is the coefficient of `T_g(D)` at
`b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))`, given by `LieSuperalgebraB.tensorCoeff` with its signs for the
vectors of odd degree, and `ι` is the canonical map from `g` to `U(g)`. As for Lie algebras, the
tensor `T_g(D)` has the tensor of the form `B` on every chord and the tensor `-J` on every
tripod, where `J` is the tensor of the bracket: the sign belongs to the cyclic orders at the
trivalent vertices and to the signs of the STU relation. The proofs given to
`Jacobi.TangleSpace.lift` show that the value does not depend on the cut of the loop and respects
the relations of the space.

See more: cdm-vassiliev-book p.198
See more: cdm-vassiliev-book p.199; cdm-vassiliev-book p.198 ; cdm-vassiliev-book p.199
Convention: characteristic zero, as the book's Lie algebras (p.463); zero when B does not metrize g; a tripod gets −J, as in the recalled Lie algebra construction (cdm-vassiliev-book p.182); linear on the space of closed diagrams, its value on a diagram's class being the value on that diagram. -/
def closedUniversalWeightSystem [CharZero K] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) :
    Jacobi.ClosedSpace K →ₗ[K] LieSuper.UniversalEnveloping g :=
  Jacobi.TangleSpace.lift (g.basedEnvelopingValue B)
    (fun _ _ hDE => basedEnvelopingValue_iso hDE)
    (fun D v _ _ hij => basedEnvelopingValue_swapSlots D v hij)
    (fun D _ _ hD hvw => basedEnvelopingValue_ihx D hD hvw)
    (fun D _ _ _ _ _ hpq _ hl => basedEnvelopingValue_fuse D hpq hl)
    (fun _ _ _ hs _ => absurd hs (by simp))

end LieSuperalgebraB
