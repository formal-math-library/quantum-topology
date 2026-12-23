import Canon.LieSuper.TensorCoeff
import Canon.LieSuper.WeightSystem
import Canon.Jacobi.TangleDiagram
import Mathlib.Data.List.NodupEquivFin

/-!
# The image of the tensor of a diagram in the universal enveloping superalgebra

A Jacobi diagram with `m` numbered legs gives, for a metrized Lie superalgebra `g`, a tensor in
the `m`-th tensor power of `g`. Multiplying its factors in the universal enveloping superalgebra
`U(g)`, in the order of the numbers of the legs, gives an element of `U(g)`. For a closed
diagram the legs are numbered along the Wilson loop.

## Main definitions

* `Jacobi.TangleDiagram.legIndex`: the numbering of the legs of a closed diagram along the
  Wilson loop.
* `LieSuperalgebraB.envelopingValue`: the image in `U(g)` of the tensor of a diagram with numbered
  vertices and legs, computed in a homogeneous basis.
* `LieSuperalgebraB.finiteHomogeneousBasis`: a homogeneous basis of a finite-dimensional Lie
  superalgebra, with its degrees.
* `LieSuperalgebraB.basedEnvelopingValue`: the image in `U(g)` of the tensor of a presentation of
  a closed diagram, in which the Wilson loop is cut at a base point.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- The numbering of the legs of a closed diagram along the Wilson loop: the leg at the place `i`
of the list of legs gets the number `i`. -/
def legIndex (D : TangleDiagram Unit) : D.L ≃ Fin (D.legs ()).length :=
  (List.Nodup.getEquivOfForallMemList (D.legs ()) (D.legs_nodup ())
    fun l => (D.legs_cover l).elim fun _ h => h).symm

end TangleDiagram

end Jacobi

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- The image in the universal enveloping superalgebra of the tensor of a diagram whose trivalent
vertices and legs are numbered, computed in a homogeneous basis `b`: the sum, over the labellings
`a` of the legs by basis vectors, of the coefficient of the tensor at
`b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))` times the product `ι (b (a 0)) * ⋯ * ι (b (a (m - 1)))` of the
images of these vectors in `U(g)`, in the order of the numbers of the legs. -/
def envelopingValue {ι : Type*} [Fintype ι] [DecidableEq ι] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) (b : g.HomogeneousBasis ι) {n m : ℕ}
    (D : Jacobi.Diagram (Fin n) (Fin m)) : LieSuper.UniversalEnveloping g :=
  ∑ a : Fin m → ι, g.tensorCoeff B b D a •
    (List.ofFn fun i => LieSuper.UniversalEnveloping.ι g (b.basis (a i))).prod

/-- A homogeneous basis of a finite-dimensional Lie superalgebra, with the degrees of its
vectors: a basis of the even part together with a basis of the odd part, the vector with index
`⟨i, k⟩` having the degree `i`. -/
def finiteHomogeneousBasis [FiniteDimensional K L] (g : LieSuperalgebraB K L) :
    g.HomogeneousBasis (Σ i : ZMod 2, Module.Free.ChooseBasisIndex K (g.part i)) where
  basis := LieSuper.universalWeightSystem.homogeneousBasis g
  degree := Sigma.fst
  mem_part := fun i => DirectSum.IsInternal.collectedBasis_mem _ _ i

/-- The image in `U(g)` of the tensor of a presentation of a closed diagram: the Wilson loop is cut
at a base point, the legs are numbered in the order in which they follow it, and the value is that
of the numbered diagram in a homogeneous basis. It is zero when the form does not metrize `g`. -/
def basedEnvelopingValue [FiniteDimensional K L] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) (D : Jacobi.TangleDiagram Unit) :
    LieSuper.UniversalEnveloping g :=
  open Classical in
  if g.IsMetrized B then
    g.envelopingValue B g.finiteHomogeneousBasis (D.graph.map
      (Equiv.sumCongr (Equiv.prodCongr (Fintype.equivFin D.V) (Equiv.refl (Fin 3))) D.legIndex))
  else 0

end LieSuperalgebraB
