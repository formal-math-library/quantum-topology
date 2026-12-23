import Canon.LieSuper.ClosedUniversalWeightSystem
import Canon.LieSuper.SuperMatrix
import Canon.Jacobi.TangleLift
import Canon.Lemmas.LieSuper.ClosedEnveloping

/-!
# The weight system of a metrized Lie superalgebra with a representation on closed diagrams

The universal weight system of a metrized Lie superalgebra `g` sends a closed Jacobi diagram to
an element of the universal enveloping superalgebra `U(g)`. A finite-dimensional representation
of `g` extends to a homomorphism of algebras from `U(g)` to the matrices; composing with it and
with the supertrace gives the weight system of `g` with this representation, a linear form on the
space of closed diagrams.

## Main definitions

* `LieSuperalgebraB.IsRepresentation`: a representation of a Lie superalgebra by matrices on a
  super vector space with a homogeneous basis.
* `LieSuperalgebraB.IsRepresentation.envelopingMap`: the homomorphism of algebras from `U(g)` to
  the matrices that extends a representation.
* `LieSuperalgebraB.weightSystem`: the weight system of a metrized Lie superalgebra with a
  representation, a linear form on the space of closed Jacobi diagrams.
-/

noncomputable section

namespace LieSuperalgebraB

section Representation

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A linear map `ρ` from a Lie superalgebra `g` to the square matrices indexed by `κ` is a
**representation** of `g` on the super vector space with a basis indexed by `κ`, of degrees `ε`,
if it respects the degrees, so that `ρ x` has degree `i` for `x` of degree `i`, and sends the
bracket to the supercommutator: `ρ [x, y] = ρ x * ρ y - (-1)^(i j) ρ y * ρ x` for homogeneous `x`,
`y` of degrees `i`, `j`.

See more: standard textbooks
Convention: a representation on a free module of finite rank with a chosen homogeneous basis, written in matrices. -/
def IsRepresentation (g : LieSuperalgebraB R L) (ε : κ → ZMod 2) (ρ : L →ₗ[R] Matrix κ κ R) :
    Prop :=
  (∀ (i : ZMod 2) (x : L), x ∈ g.part i → ρ x ∈ Matrix.parityPart ε i) ∧
    ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      ρ (g.bracket x y) = ρ x * ρ y - (-1 : R) ^ (i.val * j.val) • (ρ y * ρ x)

/-- The homomorphism of algebras `U(ρ)` from the universal enveloping superalgebra `U(g)` to the
matrices that extends a representation `ρ` of `g`: it sends the image in `U(g)` of an element
`x` of `g` to the matrix `ρ x`, and a product of such images to the product of the matrices. -/
def IsRepresentation.envelopingMap {g : LieSuperalgebraB R L} {ε : κ → ZMod 2}
    {ρ : L →ₗ[R] Matrix κ κ R} (h : g.IsRepresentation ε ρ) :
    LieSuper.UniversalEnveloping g →ₐ[R] Matrix κ κ R :=
  LieSuper.UniversalEnveloping.lift ρ fun i j x y hx hy => by
    rw [h.2 i j x y hx hy, add_sub_cancel]

end Representation

section WeightSystem

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The **weight system** of a metrized Lie superalgebra `g` of finite dimension with form `B`
associated with a representation `ρ` of `g` by matrices on a super vector space with a basis of
degrees `ε`: the linear form on the space of closed Jacobi diagrams obtained by composing three
maps, the universal weight system `φ_g` with values in the universal enveloping superalgebra
`U(g)`, the homomorphism of algebras `U(ρ)` from `U(g)` to the matrices that extends `ρ`, and the
supertrace. Its value on the class of a closed diagram `D` is `sTr (U(ρ) (φ_g D))`, where `φ_g D`
is `LieSuperalgebraB.closedUniversalWeightSystem`; these values respect the identification of
diagrams and the relations AS, IHX and STU, as those of `φ_g` do.

See more: cdm-vassiliev-book p.175 ; cdm-vassiliev-book p.176
Convention: it is the zero map when ρ is not a representation of g, when g has infinite dimension, and when the form B does not metrize g; the universal weight system is taken on the closed diagrams, of which the chord diagrams are a part, and for a Lie superalgebra the trace is the supertrace. -/
def weightSystem (k : Type*) [CommRing k] [Algebra k K] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) :
    Jacobi.ClosedSpace k →ₗ[k] K :=
  open Classical in
  if h : g.IsRepresentation ε ρ ∧ FiniteDimensional K L then
    haveI := h.2
    Jacobi.TangleSpace.lift
      (fun D => Matrix.supertrace ε (h.1.envelopingMap (g.closedUniversalWeightSystem B
          (Jacobi.TangleSpace.of _ _ D))))
      (fun _ _ hDE => by rw [closedUniversalWeightSystem_iso hDE])
      (fun D v _ _ hij => by
        rw [closedUniversalWeightSystem_swapSlots D v hij, map_neg, map_neg])
      (fun D _ _ hD hvw => by
        rw [closedUniversalWeightSystem_ihx D hD hvw, map_add, map_add])
      (fun D _ _ _ _ _ hpq _ hl => by
        rw [closedUniversalWeightSystem_fuse D hpq hl, map_sub, map_sub])
      (fun _ _ _ hs _ => absurd hs (by simp))
  else 0

end WeightSystem

end LieSuperalgebraB
