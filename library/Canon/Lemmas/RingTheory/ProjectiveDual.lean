import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Duals of finitely generated projective modules over a ring that need not be commutative

The dual `M →ₗ[D] D` of a left module is a module over the opposite ring. On finitely generated
projective modules taking it twice gives the module back, naturally; so it keeps and reflects
exactness of sequences of such modules when applied twice.
-/

namespace ProjectiveDual

open MulOpposite

variable {D : Type*} [Ring D] {M N L : Type*} [AddCommGroup M] [Module D M] [AddCommGroup N]
  [Module D N] [AddCommGroup L] [Module D L]

variable (D M) in
/-- Evaluation of functionals, into the double dual. -/
def eval : M →ₗ[D] ((M →ₗ[D] D) →ₗ[Dᵐᵒᵖ] D) where
  toFun x :=
    { toFun := fun φ => φ x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' x y := LinearMap.ext fun φ => map_add φ x y
  map_smul' c x := LinearMap.ext fun φ => map_smul φ c x

@[simp]
theorem eval_apply (x : M) (φ : M →ₗ[D] D) : eval D M x φ = φ x := rfl

/-- Evaluation is natural. -/
theorem eval_map (f : M →ₗ[D] N) (x : M) :
    LinearMap.lcomp D D (LinearMap.lcomp Dᵐᵒᵖ D f) (eval D M x) = eval D N (f x) := rfl

variable (D) in
/-- A finitely generated projective module is reflexive. -/
theorem bijective_eval [Module.Finite D M] [Module.Projective D M] :
    Function.Bijective (eval D M) := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' D M
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  classical
  let φ : Fin m → (M →ₗ[D] D) := fun i => (LinearMap.proj i).comp σ
  let b : Fin m → M := fun i => π (Pi.single i 1)
  have hx : ∀ x : M, x = ∑ i, φ i x • b i := fun x => by
    conv_lhs => rw [show x = π (σ x) from (LinearMap.congr_fun hσ x).symm, pi_eq_sum_univ' (σ x)]
    simp [φ, b]
  refine ⟨(injective_iff_map_eq_zero (eval D M)).2 fun x h => ?_, fun Φ => ?_⟩
  · rw [hx x]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← eval_apply x (φ i), h, LinearMap.zero_apply, zero_smul]
  · refine ⟨∑ i, Φ (φ i) • b i, LinearMap.ext fun ψ => ?_⟩
    have hψ : ψ = ∑ i, op (ψ (b i)) • φ i := LinearMap.ext fun x => by
      conv_lhs => rw [hx x]
      simp [map_sum]
    conv_rhs => rw [hψ, map_sum]
    simp [map_sum]

/-- Taking the dual twice keeps exactness between finitely generated projective modules. -/
theorem exact_dual_dual_iff [Module.Finite D M] [Module.Projective D M] [Module.Finite D N]
    [Module.Projective D N] [Module.Finite D L] [Module.Projective D L] (f : M →ₗ[D] N)
    (g : N →ₗ[D] L) :
    Function.Exact (LinearMap.lcomp D D (LinearMap.lcomp Dᵐᵒᵖ D f))
        (LinearMap.lcomp D D (LinearMap.lcomp Dᵐᵒᵖ D g)) ↔ Function.Exact f g := by
  let eM := LinearEquiv.ofBijective (eval D M) (bijective_eval D)
  let eN := LinearEquiv.ofBijective (eval D N) (bijective_eval D)
  let eL := LinearEquiv.ofBijective (eval D L) (bijective_eval D)
  exact Function.Exact.iff_of_ladder_linearEquiv (e₁ := eM) (e₂ := eN) (e₃ := eL)
    (LinearMap.ext fun x => eval_map f x) (LinearMap.ext fun x => eval_map g x)

section Vectors

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable (D ι) in
/-- Functionals on `Dⁱ` are vectors over the opposite ring. -/
def dualVectorEquiv [DecidableEq ι] : ((ι → D) →ₗ[D] D) ≃ₗ[Dᵐᵒᵖ] (ι → Dᵐᵒᵖ) where
  toFun φ i := op (φ (Pi.single i 1))
  invFun v := Fintype.linearCombination D fun i => (v i).unop
  map_add' _ _ := rfl
  map_smul' c φ := funext fun i => unop_injective rfl
  left_inv φ := LinearMap.pi_ext' fun i => LinearMap.ext_ring (by simp)
  right_inv v := funext fun i => unop_injective (by simp)

@[simp]
theorem dualVectorEquiv_apply [DecidableEq ι] (φ : (ι → D) →ₗ[D] D) (i : ι) :
    dualVectorEquiv D ι φ i = op (φ (Pi.single i 1)) := rfl

/-- Precomposition with a matrix is the transposed matrix over the opposite ring. -/
theorem dualVectorEquiv_comp [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ D)
    (φ : (κ → D) →ₗ[D] D) :
    dualVectorEquiv D ι (φ.comp A.vecMulLinear) =
      Matrix.vecMul (dualVectorEquiv D κ φ) (A.map op).transpose := by
  funext i
  refine unop_injective ?_
  simp only [dualVectorEquiv_apply, unop_op, LinearMap.comp_apply, Matrix.vecMulLinear_apply,
    Matrix.single_one_vecMul, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Finset.unop_sum, unop_mul]
  conv_lhs => rw [pi_eq_sum_univ' (A.row i), map_sum]
  simp [Matrix.row]

end Vectors

end ProjectiveDual
