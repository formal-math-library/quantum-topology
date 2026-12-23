import Canon.LieSuper.TensorCoeff
import Canon.Jacobi.VertexAction
import Canon.Lemmas.LieSuper.StateSum

/-!
# The tensor of Jacobi diagrams and the character of Vogel's algebra for a metrized Lie superalgebra

The tensors of the numbered Jacobi diagrams with `m` legs for a metrized Lie superalgebra `g`
respect the relations AS and IHX, so they define a linear map on the space of diagrams. An element
of Vogel's `Λ` multiplies the tensors of the connected diagrams, on which it acts at a vertex, by a
scalar, its character.

## Main definitions

* `LieSuperalgebraB.diagramTensor`: the tensor `T_g`, in the coordinates of a homogeneous basis,
  as a linear map on the space of diagrams with `m` numbered legs.
* `LieSuperalgebraB.vogelCharacter`: the scalar `χ_g(u)` by which `u ∈ Λ` multiplies the tensors.
-/

noncomputable section

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor `T_g` of the diagrams with `m` numbered legs for a Lie superalgebra `g` over a
field, metrized by a form `B`, in the coordinates of a homogeneous basis `b`: the linear map on
the space of diagrams modulo AS and IHX that sends the class of a diagram `D` to the family of
the coefficients of `T_g(D)` at the basis tensors `b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))`, computed by
`LieSuperalgebraB.tensorCoeff` for any numbering of the trivalent vertices of `D`. To each edge
goes the Casimir tensor of `B`, to each trivalent vertex minus the tensor of the bracket, and the
indices at the trivalent vertices are summed over. Since the form is invariant, supersymmetric
and non-degenerate and the bracket satisfies the Jacobi identity, these tensors do not depend on
the numbering of the vertices and respect the relations AS and IHX, so they define the map on the
classes.

See more: cdm-vassiliev-book p.182 ; cdm-vassiliev-book p.183 ; cdm-vassiliev-book p.198
Convention: the tensor is given by its coordinates in a homogeneous basis b; it is the zero map if the form B does not metrize g. -/
def diagramTensor (k : Type*) [CommRing k] [Algebra k K] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) (b : g.HomogeneousBasis ι) (m : ℕ) :
    Jacobi.Space k (Fin m) →ₗ[k] ((Fin m → ι) → K) :=
  open Classical in
  if h : g.IsMetrized B then
    Jacobi.Space.lift (fun _ D => g.tensorCoeff B b D)
      (fun _ D e => tensorCoeff_relabel h b (h.isUnit_det_toMatrix b.basis) D e)
      (fun _ D v _ _ hij => tensorCoeff_swap_slots h b (h.isUnit_det_toMatrix b.basis) D v hij)
      (fun _ D _ _ hvw hD => tensorCoeff_ihx h b (h.isUnit_det_toMatrix b.basis) D hvw hD)
  else 0

/-- The character `χ_g` of Vogel's `Λ` for a Lie superalgebra `g` over a field of characteristic
zero, metrized by a form `B`: the value at `u ∈ Λ` is the scalar `c` by which the vertex action
of `u` multiplies the tensors of diagrams, `T_g(u · D) = c • T_g(D)` for every connected diagram
`D` with at least one trivalent vertex and any number of legs. The tensors are written in
coordinates, and the equation is asked in every finite homogeneous basis of `g`; it holds in all
of them if it holds in one. The weight systems of `g` are obtained from these tensors by applying
a representation to the factors and taking the supertrace of the product, so the vertex action of
`u` multiplies them by the same scalar.

See more: standard textbooks
Convention: the value is 0 if the form B does not metrize g, and if there is no such scalar or more than one, as for a Lie superalgebra with zero bracket or with no finite homogeneous basis. -/
def vogelCharacter (g : LieSuperalgebraB K L) [Algebra ℚ K] (B : LinearMap.BilinForm K L)
    (u : Jacobi.Lambda) : K :=
  open Classical in
  if h : g.IsMetrized B ∧ ∃! c : K, ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Jacobi.Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Jacobi.Lambda.act (Fin m) u (Jacobi.Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Jacobi.Space.of ℚ n D)
  then h.2.choose else 0

end LieSuperalgebraB
