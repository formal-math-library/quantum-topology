import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Canon.Lemmas.Port.Notions.CharacterVariety.Representation
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Canon.Lemmas.Port.CharacterVariety.UniversalProperty
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Nilpotent.Defs
import Canon.Lemmas.Port.CharacterVariety.GroupEquiv
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Character rings of the surface groups of non-negative Euler characteristic

The groups of the sphere, the projective plane and the torus are abelian, and the character ring
of the Klein bottle is `ℂ[x, y]` modulo `x (y² - 4)`. So all four character rings are reduced.
-/

noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups commutatorElement

namespace Port.CharacterVariety

open Port.SurfaceWord (orientableWord squaresWord nonorientableWord)

/-- The group of the torus is `ℤ × ℤ`. -/
theorem nonempty_mulEquiv_orientableWord_one :
    Nonempty (PresentedGroup {orientableWord 1} ≃* Multiplicative (ℤ × ℤ)) := by
  let f : Fin 1 × Fin 2 → Multiplicative (ℤ × ℤ) := fun p =>
    Multiplicative.ofAdd (if p.2 = 0 then (1, 0) else (0, 1))
  let p : PresentedGroup {orientableWord 1} →* Multiplicative (ℤ × ℤ) :=
    PresentedGroup.toGroup (f := f) (by
      simp [orientableWord, commutatorElement_eq_one_iff_mul_comm, mul_comm])
  set u : PresentedGroup {orientableWord 1} := PresentedGroup.of (0, 0)
  set v : PresentedGroup {orientableWord 1} := PresentedGroup.of (0, 1)
  have huv : Commute u v := by
    have e : orientableWord 1 = ⁅FreeGroup.of ((0 : Fin 1), (0 : Fin 2)),
        FreeGroup.of ((0 : Fin 1), (1 : Fin 2))⁆ := by simp [orientableWord]
    refine commutatorElement_eq_one_iff_mul_comm.1 ?_
    change ⁅PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (0 : Fin 2))),
      PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (1 : Fin 2)))⁆ = 1
    rw [← map_commutatorElement]
    exact (congrArg _ e.symm).trans (PresentedGroup.one_of_mem rfl)
  let q : Multiplicative (ℤ × ℤ) →* PresentedGroup {orientableWord 1} :=
    { toFun := fun a => u ^ a.toAdd.1 * v ^ a.toAdd.2
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, _root_.zpow_add]
        exact Commute.mul_mul_mul_comm (huv.zpow_zpow b.toAdd.1 a.toAdd.2) _ _ }
  refine ⟨MonoidHom.toMulEquiv p q ?_ ?_⟩
  · ext ⟨i, b⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases b <;> simp [p, q, f, u, v]
  · ext a <;> simp [p, q, f, u, v]

end Port.CharacterVariety
