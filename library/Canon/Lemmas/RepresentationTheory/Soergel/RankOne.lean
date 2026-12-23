/-
The realization of `A₁` on a line, and evaluation of polynomial functions and of their tensors.
-/
import Canon.RepresentationTheory.Soergel.Bimodule
import Mathlib.RingTheory.PiTensorProduct

/-!
# The realization of `A₁` on a line

The Coxeter matrix `A₁` has the realization `h = ℚ` with coroot `1` and root `2`.  Its reflection
is `x ↦ -x`, so that it acts on the polynomial functions `R = Sym(h*)` by `f(x) ↦ f(-x)`.

An element of `R` is evaluated at a point of `h`, and a tensor `f₁ ⊗ ⋯ ⊗ fₙ` of elements of an
algebra is evaluated by a family of algebra maps to a commutative algebra.  These evaluations
separate the elements of the Bott–Samelson bimodules of the realization in tests.

## Main definitions

* `CoxeterMatrix.Realization.rankOne`: the realization of `A₁` on `ℚ`.
* `CoxeterMatrix.Realization.pointEval x`: evaluation of polynomial functions at the point `x`.
* `PiTensorProduct.evalAlgHom g`: `f₁ ⊗ ⋯ ⊗ fₙ ↦ ∏ gᵢ(fᵢ)`.
-/

open Module

namespace PiTensorProduct

variable {ι R A S : Type*} [Fintype ι] [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring S] [Algebra R S]

/-- The algebra map `f₁ ⊗ ⋯ ⊗ fₙ ↦ ∏ gᵢ(fᵢ)` out of a tensor power of an algebra, for a family
`g` of algebra maps to a commutative algebra. -/
noncomputable def evalAlgHom (g : ι → A →ₐ[R] S) : (PiTensorProduct R fun _ : ι ↦ A) →ₐ[R] S :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i ↦ (g i).toLinearMap)
    (by simp) (fun x y ↦ by simp [Finset.prod_mul_distrib])

theorem evalAlgHom_single [DecidableEq ι] (g : ι → A →ₐ[R] S) (i : ι) (a : A) :
    evalAlgHom g (singleAlgHom (A := fun _ ↦ A) i a) = g i a := by
  show lift ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i ↦ (g i).toLinearMap)
    (tprod R (Pi.mulSingle i a)) = g i a
  rw [lift.tprod, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fintype.prod_eq_single i fun j hj ↦ by simp [Pi.mulSingle_eq_of_ne hj]]
  simp

end PiTensorProduct

namespace CoxeterMatrix.Realization

section Eval

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]

/-- Evaluation of the polynomial functions `Sym(h*)` at a point `x` of `h`. -/
noncomputable def pointEval (x : h) : SymmetricAlgebra k (Dual k h) →ₐ[k] k :=
  SymmetricAlgebra.lift (LinearMap.applyₗ x)

@[simp]
theorem pointEval_ι (x : h) (φ : Dual k h) : pointEval x (SymmetricAlgebra.ι k _ φ) = φ x :=
  SymmetricAlgebra.lift_ι_apply _ φ

variable {B : Type*} {M : CoxeterMatrix B} [Module.Free k h] [Module.Finite k h]
  (P : M.Realization k h) {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The action of the Coxeter group on polynomial functions is `(w f)(x) = f(w⁻¹ x)`. -/
theorem pointEval_polyAction (w : W) (x : h) (f : SymmetricAlgebra k (Dual k h)) :
    pointEval x (P.polyAction cs w f) = pointEval (P.representation cs w⁻¹ x) f := by
  have key : (pointEval x).comp (P.polyAction cs w) = pointEval (P.representation cs w⁻¹ x) := by
    apply SymmetricAlgebra.algHom_ext
    ext φ
    simp [polyAction]
  exact DFunLike.congr_fun key f

end Eval

/-- The realization of `A₁` on the line `h = ℚ`: the coroot is `1` and the root is `2`. -/
def rankOne : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ involutive_preReflection (by norm_num) v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- The root of `rankOne` as a polynomial function: `x ↦ 2 x`. -/
noncomputable def rankOneRoot : SymmetricAlgebra ℚ (Dual ℚ ℚ) :=
  SymmetricAlgebra.ι ℚ _ (rankOne.root 0)

@[simp]
theorem pointEval_rankOneRoot (x : ℚ) : pointEval x rankOneRoot = 2 * x := by
  simp [rankOneRoot, rankOne]

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 1) W)

/-- The reflection of `rankOne` is `x ↦ -x`. -/
theorem rankOne_representation_simple (x : ℚ) :
    rankOne.representation cs (cs.simple 0) x = -x := by
  rw [representation_simple]
  simp [rankOne, preReflection_apply]
  ring

/-- The reflection of `rankOne` acts on polynomial functions by `f(x) ↦ f(-x)`. -/
theorem pointEval_rankOne_polyAction_simple (x : ℚ) (f : SymmetricAlgebra ℚ (Dual ℚ ℚ)) :
    pointEval x (rankOne.polyAction cs (cs.simple 0) f) = pointEval (-x) f := by
  rw [pointEval_polyAction, CoxeterSystem.inv_simple, rankOne_representation_simple]

/-- The reflection of `rankOne` sends the root to its negative. -/
theorem rankOne_polyAction_simple_root :
    rankOne.polyAction cs (cs.simple 0) rankOneRoot = -rankOneRoot := by
  simp only [rankOneRoot, polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_neg]
  congr 1
  ext
  simp [rankOne, preReflection_apply]
  ring

/-- The square of the root of `rankOne` is invariant under the reflection. -/
theorem rankOne_polyAction_simple_root_sq :
    rankOne.polyAction cs (cs.simple 0) (rankOneRoot * rankOneRoot) =
      rankOneRoot * rankOneRoot := by
  rw [map_mul, rankOne_polyAction_simple_root, neg_mul_neg]

end CoxeterMatrix.Realization
