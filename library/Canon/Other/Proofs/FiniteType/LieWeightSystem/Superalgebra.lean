import Canon.Other.Proofs.FiniteType.LieWeightSystem.SuperGrading
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace

/-!
# Lie superalgebras with invariant forms

Super vector spaces, the supertrace, Lie superalgebras, invariant forms on them and their
representations: the data from which Lie algebra and Lie superalgebra weight systems are built.
-/

namespace Canon.FiniteType

open Module

/-- The Koszul sign `(-1) ^ (i * j)` that appears when homogeneous elements of parities `i` and `j`
are exchanged. -/
def koszulSign (R : Type*) [CommRing R] (i j : ZMod 2) : R :=
  (-1) ^ (i.val * j.val)

namespace SuperGrading

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (G : SuperGrading K V)

/-- The parity operator: `1` on the even part and `-1` on the odd part. -/
noncomputable def parityOperator : Module.End K V :=
  (G.part 0).projection (G.part 1) G.isCompl - (G.part 1).projection (G.part 0) G.isCompl.symm

/-- The endomorphisms of parity `j`: those sending `part i` into `part (i + j)`. -/
def endPart (j : ZMod 2) : Submodule K (Module.End K V) where
  carrier := {f | ∀ i, ∀ v ∈ G.part i, f v ∈ G.part (i + j)}
  add_mem' hf hg i v hv := add_mem (hf i v hv) (hg i v hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf i v hv := (G.part _).smul_mem c (hf i v hv)

/-- The supertrace of an endomorphism of a finite-dimensional super vector space: the trace of its
block from the even part to itself minus the trace of its block from the odd part to itself,
written as the trace of its composite with the parity operator.

-/
noncomputable def supertrace [FiniteDimensional K V] : Module.End K V →ₗ[K] K :=
  LinearMap.trace K V ∘ₗ LinearMap.mulLeft K G.parityOperator

end SuperGrading

/-- A Lie superalgebra structure on `L`: a super vector space with a bilinear bracket which respects
parity, is super skew-symmetric and satisfies the super Jacobi identity.


-/
structure LieSuperalgebra (K : Type*) (L : Type*) [Field K] [AddCommGroup L] [Module K L]
    extends SuperGrading K L where
  /-- The bracket. -/
  bracket : L →ₗ[K] L →ₗ[K] L
  bracket_mem : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ part i, ∀ y ∈ part j, bracket x y ∈ part (i + j)
  skew : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ part i, ∀ y ∈ part j,
    bracket x y = -(koszulSign K i j • bracket y x)
  jacobi : ∀ ⦃i j k : ZMod 2⦄, ∀ x ∈ part i, ∀ y ∈ part j, ∀ z ∈ part k,
    koszulSign K k i • bracket x (bracket y z) + koszulSign K j k • bracket z (bracket x y)
      + koszulSign K i j • bracket y (bracket z x) = 0

namespace LieSuperalgebra

/-- A Lie algebra, regarded as a Lie superalgebra whose odd part is zero.

-/
def ofLieAlgebra (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    LieSuperalgebra K L where
  part i := if i = 0 then ⊤ else ⊥
  isCompl := by simpa using isCompl_top_bot (α := Submodule K L)
  bracket := LinearMap.mk₂ K (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add
    fun c x y => lie_smul c x y
  bracket_mem i j x hx y hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi, hj]
    all_goals simp_all
  skew i j x hx y hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi, hj, koszulSign, lie_skew]
    all_goals simp_all
  jacobi i j k x hx y hy z hz := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0
    · simp only [hi, hj, hk, koszulSign, ZMod.val_zero, mul_zero, pow_zero, one_smul]
      rw [add_right_comm]
      exact lie_jacobi x y z
    all_goals simp_all

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- A bilinear form metrises a Lie superalgebra when it pairs even with odd elements to zero, is
supersymmetric, invariant and non-degenerate.

-/
structure IsMetric (g : LieSuperalgebra K L) (B : LinearMap.BilinForm K L) : Prop where
  even : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ x ∈ g.part i, ∀ y ∈ g.part j, B x y = 0
  supersymm : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
    B x y = koszulSign K i j * B y x
  invariant : ∀ x y z : L, B (g.bracket x z) y = B x (g.bracket z y)
  nondegenerate : B.Nondegenerate

/-- A representation of a Lie superalgebra on a super vector space: a parity-preserving linear map
to endomorphisms which sends the bracket to the supercommutator.

-/
structure Representation (g : LieSuperalgebra K L) {V : Type*} [AddCommGroup V] [Module K V]
    (G : SuperGrading K V) where
  /-- The action. -/
  toLinearMap : L →ₗ[K] Module.End K V
  map_mem : ∀ ⦃i : ZMod 2⦄, ∀ x ∈ g.part i, toLinearMap x ∈ G.endPart i
  map_bracket : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
    toLinearMap (g.bracket x y) =
      toLinearMap x * toLinearMap y - koszulSign K i j • (toLinearMap y * toLinearMap x)

/-- An isomorphism of Lie superalgebras: a linear bijection which preserves parity and brackets.


-/
structure Equiv {L' : Type*} [AddCommGroup L'] [Module K L'] (g : LieSuperalgebra K L)
    (g' : LieSuperalgebra K L') extends L ≃ₗ[K] L' where
  map_mem : ∀ ⦃i : ZMod 2⦄, ∀ x ∈ g.part i, toLinearEquiv x ∈ g'.part i
  map_bracket : ∀ x y,
    toLinearEquiv (g.bracket x y) = g'.bracket (toLinearEquiv x) (toLinearEquiv y)

end LieSuperalgebra

end Canon.FiniteType
