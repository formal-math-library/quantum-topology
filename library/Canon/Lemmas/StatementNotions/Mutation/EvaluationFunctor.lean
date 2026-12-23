/-
The evaluation of Wehrli's cobordism category in matrices.
-/
import Canon.Khovanov.Mutation
import Canon.Lemmas.StatementNotions.Mutation.Evaluation
import Mathlib.Algebra.Algebra.ZMod

/-!
# Wehrli's cobordism category has a free three-dotted sphere

Over a commutative `𝔽₂`-algebra `R` with a unit `u`, the matrices of
`KhovanovB.Wehrli.dotEntry` respect the sphere, dot and neck-cutting relations, so they are
defined on the morphisms of `KhovanovB.Wehrli.CobEll 0` and are multiplicative.

## Main results

* `KhovanovB.Wehrli.evalMatrix_homMk`, `evalMatrix_comp`, `evalMatrix_id`.
-/

open CategoryTheory BarNatan Finset

noncomputable section

namespace KhovanovB.Wehrli

variable {R : Type} [CommRing R] [Algebra (ZMod 2) R] (u : Rˣ) {O O' O'' : Smoothing 0}

/-- Two is zero in an algebra over the field with two elements. -/
theorem two_eq_zero_of_algebra : (2 : R) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) R) 2]
  exact map_zero _

/-- The matrix of a formal combination of dotted cobordisms. -/
def freeEval (O O' : Smoothing 0) :
    (Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O') →ₗ[ZMod 2]
      Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  Finsupp.linearCombination (ZMod 2) fun C : DottedCobordism O O' => Matrix.of (dotEntry u C)

/-- The matrix of a dotted cobordism. -/
theorem freeEval_freeMk (C : DottedCobordism O O') :
    freeEval u O O' (Cob3Dot.freeMk (ZMod 2) C) = Matrix.of (dotEntry u C) :=
  (Finsupp.linearCombination_single (ZMod 2) 1 C).trans (one_smul _ _)

/-- The matrices are multiplicative. -/
theorem freeEval_comp (f : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O')
    (g : Cob3Dot.freeOf (ZMod 2) O' ⟶ Cob3Dot.freeOf (ZMod 2) O'') :
    freeEval u O O'' (f ≫ g) = freeEval u O O' f * freeEval u O' O'' g := by
  induction f using Cob3Dot.hom_induction with
  | zero => rw [Limits.zero_comp, map_zero, map_zero, Matrix.zero_mul]
  | add f₁ f₂ h₁ h₂ => rw [Preadditive.add_comp, map_add, map_add, Matrix.add_mul, h₁, h₂]
  | smul c f h => rw [Linear.smul_comp, map_smul, map_smul, Matrix.smul_mul, h]
  | freeMk C =>
    induction g using Cob3Dot.hom_induction with
    | zero => rw [Limits.comp_zero, map_zero, map_zero, Matrix.mul_zero]
    | add g₁ g₂ h₁ h₂ => rw [Preadditive.comp_add, map_add, map_add, Matrix.mul_add, h₁, h₂]
    | smul c g h => rw [Linear.comp_smul, map_smul, map_smul, Matrix.mul_smul, h]
    | freeMk C' =>
      rw [Cob3Dot.freeMk_comp, freeEval_freeMk, freeEval_freeMk, freeEval_freeMk]
      ext S S''
      rw [Matrix.mul_apply]
      exact dotEntry_comp u C C' S S''

/-- The matrices vanish on the three local relations. -/
theorem freeEval_eq_zero_of_mem_localGen
    {x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'} (hx : x ∈ localGen O O') :
    freeEval u O O' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · ext S S'
    rw [freeEval_freeMk]
    exact dotEntry_eq_zero_of_mem_closed u C hC S S'
  · ext S S'
    rw [map_sub, Matrix.sub_apply, freeEval_freeMk, freeEval_freeMk, Matrix.of_apply,
      Matrix.of_apply, dotEntry_addClosed]
    simp [dotValue, BarNatan.loadValue]
  · ext S S'
    simp only [map_sub, map_add, Matrix.sub_apply, Matrix.add_apply, freeEval_freeMk,
      Matrix.of_apply, dotEntry_neck_comp u (two_eq_zero_of_algebra (R := R)) D S S', sub_self,
      Matrix.zero_apply]

/-- The matrices are constant on related combinations. -/
theorem freeEval_eq_of_localRel {f g : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'}
    (h : localRel 0 f g) : freeEval u O O' f = freeEval u O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine (AddSubgroup.closure_le (freeEval u O O').toAddMonoidHom.ker).2 ?_ h
  rintro y ⟨P, P', a, x, b, hx, rfl⟩
  change freeEval u O O' (a ≫ x ≫ b) = 0
  rw [freeEval_comp, freeEval_comp, freeEval_eq_zero_of_mem_localGen u hx, Matrix.zero_mul,
    Matrix.mul_zero]

/-- The matrix of a morphism of `CobEll 0`. -/
def evalMatrix (O O' : Smoothing 0) (f : CobEll.of O ⟶ CobEll.of O') :
    Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  freeEval u O O' ((CobEll.quotient 0).preimage f)

/-- The matrix of the class of a formal combination. -/
theorem evalMatrix_map (f : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O') :
    evalMatrix u O O' ((CobEll.quotient 0).map f) = freeEval u O O' f :=
  freeEval_eq_of_localRel u
    ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 ((CobEll.quotient 0).map_preimage _))

/-- The matrix of a dotted cobordism has the entries of `dotEntry`. -/
theorem evalMatrix_homMk (C : DottedCobordism O O') :
    evalMatrix u O O' (CobEll.homMk C) = Matrix.of (dotEntry u C) := by
  rw [CobEll.homMk, evalMatrix_map, freeEval_freeMk]

/-- The matrix of zero is zero. -/
theorem evalMatrix_zero : evalMatrix u O O' 0 = 0 := by
  have h : (0 : CobEll.of O ⟶ CobEll.of O') = (CobEll.quotient 0).map 0 :=
    (Functor.map_zero _ _ _).symm
  rw [h, evalMatrix_map, map_zero]

/-- The matrix of a composite is the product of the matrices. -/
theorem evalMatrix_comp (f : CobEll.of O ⟶ CobEll.of O') (g : CobEll.of O' ⟶ CobEll.of O'') :
    evalMatrix u O O'' (f ≫ g) = evalMatrix u O O' f * evalMatrix u O' O'' g := by
  have h : f ≫ g = (CobEll.quotient 0).map
      ((CobEll.quotient 0).preimage f ≫ (CobEll.quotient 0).preimage g) :=
    (((CobEll.quotient 0).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) ((CobEll.quotient 0).map_preimage f)
        ((CobEll.quotient 0).map_preimage g))).symm
  rw [h, evalMatrix_map, freeEval_comp]
  rfl

/-- The matrix of an identity is the identity matrix. -/
theorem evalMatrix_id : evalMatrix u O O (𝟙 (CobEll.of O)) = 1 := by
  rw [← CobEll.homMk_id, evalMatrix_homMk]
  ext S S'
  rw [Matrix.of_apply, dotEntry_id, Matrix.one_apply]

end KhovanovB.Wehrli
