import Canon.LieSuper.DiagramTensor
import Canon.LieSuper.EnvelopingValue

/-!
# The weight system of a metrized Lie superalgebra on trivalent graphs

A Lie algebra `g` with a non-degenerate invariant symmetric bilinear form gives a number `Γ(g)`
to every vertex-oriented trivalent graph `Γ`: the structure tensor of the bracket is put at every
vertex, the inverse of the form at every edge, and all indices are contracted. These numbers
respect the relations AS and IHX, so they are the values of a linear form on the space of
vertex-oriented trivalent graphs modulo AS and IHX. The same construction works for a metrized
Lie superalgebra, with the signs of the super vector spaces.

## Main definition

* `LieSuperalgebraB.graphWeightSystem`: the linear form `Γ ↦ Γ(g)` on the space of
  vertex-oriented trivalent graphs modulo AS and IHX.
-/

noncomputable section

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]

/-- The **weight system on trivalent graphs** of a Lie superalgebra `g` of finite dimension over
a field, metrized by a form `B`: the linear form on the space of vertex-oriented trivalent graphs
modulo AS and IHX that sends the class of a graph `Γ` to the number `Γ(g)` obtained by
substituting `g` into `Γ`. The structure tensor of the bracket, `-B([x, y], z)`, is attached to
each trivalent vertex, with its three factors at the three half-edges in their cyclic order, the
inverse of the form `B`, its Casimir tensor, is attached to each edge, and all indices are
contracted. The number is the tensor of `Γ` as a diagram without legs, the case `m = 0` of
`LieSuperalgebraB.diagramTensor`, which has one coefficient; it is computed in a homogeneous
basis of `g` and does not depend on the basis. For a Lie algebra, the case of zero odd part, `B`
is a non-degenerate invariant symmetric bilinear form and no signs occur.

See more: le-murakami-ohtsuki p.2
Convention: the zero map if B does not metrize g; for a Lie superalgebra of finite dimension over a field, a Lie algebra when its odd part is zero, and then B is symmetric; the Lie group of the source enters only through its Lie algebra; graphs may be empty, disconnected, with loops and multiple edges. -/
def graphWeightSystem (k : Type*) [CommRing k] [Algebra k K] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) : Jacobi.Space k (Fin 0) →ₗ[k] K :=
  LinearMap.proj (R := k) (φ := fun _ => K) Fin.elim0 ∘ₗ
    g.diagramTensor k B g.finiteHomogeneousBasis 0

end LieSuperalgebraB
