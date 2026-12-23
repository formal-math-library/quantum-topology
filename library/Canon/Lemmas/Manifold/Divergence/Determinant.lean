/-
The derivative of the determinant of a family of vector fields, and the divergence of a frame
field for the density of the frame.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The divergence of a frame field in a vector space

Let `X` be a family of vector fields on a real vector space which forms a basis `B` at the point
`y₀`.  The volume for which the frame is orthonormal has, near `y₀`, the density
`c / |det X|` with respect to Lebesgue measure, the determinant being taken in the basis `B`.
This file computes the divergence, for Lebesgue measure, of the field `(c / |det X|) • X i` at
`y₀`: it is `c` times the sum over `j` of the coefficient of `X j` in the bracket `[X j, X i]`.
This is the fact that the divergence of a frame field for the volume of the frame is a sum of
structure functions.

## Main results

* `Manifold.hasFDerivAt_basis_det`: the derivative of the determinant of a family of fields at a
  point where the family is the basis.
* `Manifold.trace_fderiv_div_abs_basis_det_smul`: the divergence of `(c / |det X|) • X i`.
* `Manifold.contDiffAt_div_abs_basis_det`: the density `c / |det X|` is as smooth as the fields.
-/

open Module

noncomputable section

namespace Manifold

section Determinant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The derivative of the determinant of a matrix of functions at a point where the matrix is
the identity: the trace of the derivative. -/
theorem hasFDerivAt_det_of_eq_one {A : E → Matrix κ κ ℝ} {A' : κ → κ → E →L[ℝ] ℝ} {y₀ : E}
    (hA : ∀ i j, HasFDerivAt (fun y => A y i j) (A' i j) y₀) (h1 : A y₀ = 1) :
    HasFDerivAt (fun y => (A y).det) (∑ i, A' i i) y₀ := by
  have hprod : ∀ σ : Equiv.Perm κ, HasFDerivAt (fun y => ∏ i, A y (σ i) i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, A y₀ (σ j) j) • A' (σ i) i) y₀ := fun σ =>
    HasFDerivAt.finsetProd fun i _ => hA (σ i) i
  have hsum : HasFDerivAt (fun y => ∑ σ : Equiv.Perm κ,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A y (σ i) i)
      (∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ∑ i, (∏ j ∈ Finset.univ.erase i, A y₀ (σ j) j) • A' (σ i) i) y₀ :=
    HasFDerivAt.fun_sum fun σ _ => (hprod σ).const_mul _
  have e1 : (fun y => (A y).det) = fun y => ∑ σ : Equiv.Perm κ,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A y (σ i) i := by
    funext y
    rw [Matrix.det_apply']
  have e2 : (∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      ∑ i, (∏ j ∈ Finset.univ.erase i, A y₀ (σ j) j) • A' (σ i) i) = ∑ i, A' i i := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm κ)]
    · simp [h1]
    · intro σ _ hσ
      have hzero : ∀ i, (∏ j ∈ Finset.univ.erase i, A y₀ (σ j) j) = 0 := by
        intro i
        obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
          by_contra h
          exact hσ (Equiv.ext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
        by_cases hji : j = i
        · subst hji
          refine Finset.prod_eq_zero (i := σ j) (by simp [hj]) ?_
          rw [h1, Matrix.one_apply_ne]
          exact fun h => hj (σ.injective h)
        · refine Finset.prod_eq_zero (i := j) (by simp [hji]) ?_
          rw [h1, Matrix.one_apply_ne hj]
      simp [hzero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e1, ← e2]
  exact hsum

variable [FiniteDimensional ℝ E]

/-- The derivative at `y₀` of the determinant of a family of vector fields, in the basis which
the family forms at `y₀`: the sum of the diagonal coordinates of the derivatives of the fields. -/
theorem hasFDerivAt_basis_det {X : κ → E → E} {y₀ : E} (hX : ∀ j, DifferentiableAt ℝ (X j) y₀)
    (B : Basis κ ℝ E) (hB : ∀ j, B j = X j y₀) :
    HasFDerivAt (fun y => B.det fun j => X j y)
      (∑ j, (B.coord j).toContinuousLinearMap.comp (fderiv ℝ (X j) y₀)) y₀ := by
  have h := hasFDerivAt_det_of_eq_one (A := fun y => B.toMatrix fun j => X j y)
    (A' := fun i j => (B.coord i).toContinuousLinearMap.comp (fderiv ℝ (X j) y₀)) (y₀ := y₀)
    (fun i j => by
      have := (B.coord i).toContinuousLinearMap.hasFDerivAt.comp y₀ (hX j).hasFDerivAt
      simpa [Basis.toMatrix_apply, Function.comp_def] using this)
    (by
      have : (fun j => X j y₀) = B := funext fun j => (hB j).symm
      rw [this, Basis.toMatrix_self])
  simpa [Basis.det_apply] using h

/-- The derivative at `y₀` of the density `c / |det|` of a family of vector fields, where the
determinant is taken in the basis which the family forms at `y₀`. -/
theorem hasFDerivAt_div_abs_basis_det {X : κ → E → E} {y₀ : E}
    (hX : ∀ j, DifferentiableAt ℝ (X j) y₀) (B : Basis κ ℝ E) (hB : ∀ j, B j = X j y₀) (c : ℝ) :
    HasFDerivAt (fun y => c / |B.det fun j => X j y|)
      (-c • ∑ j, (B.coord j).toContinuousLinearMap.comp (fderiv ℝ (X j) y₀)) y₀ := by
  have hd := hasFDerivAt_basis_det hX B hB
  have h1 : (B.det fun j => X j y₀) = 1 := by
    have : (fun j => X j y₀) = B := funext fun j => (hB j).symm
    rw [this, B.det_self]
  have hpos : ∀ᶠ y in nhds y₀, 0 < B.det fun j => X j y := by
    have := hd.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < B.det fun j => X j y₀ by
      rw [h1]; exact one_pos))
    exact this
  have heq : (fun y => c / |B.det fun j => X j y|) =ᶠ[nhds y₀]
      fun y => c * (B.det fun j => X j y)⁻¹ := by
    filter_upwards [hpos] with y hy
    rw [abs_of_pos hy, div_eq_mul_inv]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hinv : HasFDerivAt (fun y => c * (B.det fun j => X j y)⁻¹)
      (c • (-((B.det fun j => X j y₀) ^ 2)⁻¹ •
        ∑ j, (B.coord j).toContinuousLinearMap.comp (fderiv ℝ (X j) y₀))) y₀ :=
    ((hasDerivAt_inv (x := B.det fun j => X j y₀)
      (by rw [h1]; exact one_ne_zero)).comp_hasFDerivAt y₀ hd).const_mul c
  refine hinv.congr_fderiv ?_
  rw [h1, one_pow, inv_one, smul_smul, mul_neg_one]

/-- **Liouville's formula in a frame.**  Let `X` be a family of vector fields on a vector space
which is differentiable at `y₀` and forms a basis `B` there, and let `r` be differentiable at
`y₀` with the derivative of `c / |det X|`.  Then the divergence of `r • X i` at `y₀` is `r y₀`
times the sum over `j` of the coefficient of `X j` in the bracket `[X j, X i]`. -/
theorem trace_fderiv_div_abs_basis_det_smul {X : κ → E → E} {y₀ : E}
    (hX : ∀ j, DifferentiableAt ℝ (X j) y₀) (B : Basis κ ℝ E) (hB : ∀ j, B j = X j y₀) (c : ℝ)
    (i : κ) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y => (c / |B.det fun j => X j y|) • X i y) y₀ : E →ₗ[ℝ] E) =
      c * ∑ j, B.coord j (VectorField.lieBracket ℝ (X j) (X i) y₀) := by
  have hr := hasFDerivAt_div_abs_basis_det hX B hB c
  have h1 : (B.det fun j => X j y₀) = 1 := by
    have : (fun j => X j y₀) = B := funext fun j => (hB j).symm
    rw [this, B.det_self]
  have hY : HasFDerivAt (fun y => (c / |B.det fun j => X j y|) • X i y)
      ((c / |B.det fun j => X j y₀|) • fderiv ℝ (X i) y₀ +
        (-c • ∑ j, (B.coord j).toContinuousLinearMap.comp (fderiv ℝ (X j) y₀)).smulRight
          (X i y₀)) y₀ := hr.smul (hX i).hasFDerivAt
  rw [hY.fderiv, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
  have hXi : X i y₀ = ∑ j, B.coord j (X i y₀) • X j y₀ := by
    conv_lhs => rw [← B.sum_repr (X i y₀)]
    exact Finset.sum_congr rfl fun j _ => by rw [hB j]; rfl
  have hdiag : ∀ j, Matrix.diag (LinearMap.toMatrix B B
      (((c / |B.det fun j => X j y₀|) • fderiv ℝ (X i) y₀ +
        (-c • ∑ j, (B.coord j).toContinuousLinearMap.comp (fderiv ℝ (X j) y₀)).smulRight
          (X i y₀) : E →L[ℝ] E) : E →ₗ[ℝ] E)) j =
      c * B.coord j (fderiv ℝ (X i) y₀ (X j y₀)) -
        c * ∑ k, B.coord j (X i y₀) * B.coord k (fderiv ℝ (X k) y₀ (X j y₀)) := by
    intro j
    simp only [Matrix.diag, LinearMap.toMatrix_apply, h1, abs_one, div_one, hB]
    simp only [ContinuousLinearMap.coe_coe, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, sum_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Finset.mul_sum, Basis.coord_apply]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, Finset.sum_comm]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [VectorField.lieBracket, map_sub]
  congr 1
  conv_rhs => rw [hXi]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The determinant of a family of `C^n` vector fields in a basis is a `C^n` function. -/
theorem contDiffAt_basis_det {n : WithTop ℕ∞} {X : κ → E → E} {y₀ : E}
    (hX : ∀ j, ContDiffAt ℝ n (X j) y₀) (B : Basis κ ℝ E) :
    ContDiffAt ℝ n (fun y => B.det fun j => X j y) y₀ := by
  simp only [Basis.det_apply, Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.const_smul _ ?_
  refine contDiffAt_prod fun i _ => ?_
  exact (B.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp y₀ (hX i)

/-- The density `c / |det|` of a family of `C^n` vector fields is a `C^n` function near a point
where the family forms the basis in which the determinant is taken. -/
theorem contDiffAt_div_abs_basis_det {n : WithTop ℕ∞} {X : κ → E → E} {y₀ : E}
    (hX : ∀ j, ContDiffAt ℝ n (X j) y₀) (B : Basis κ ℝ E) (hB : ∀ j, B j = X j y₀) (c : ℝ) :
    ContDiffAt ℝ n (fun y => c / |B.det fun j => X j y|) y₀ := by
  have hd := contDiffAt_basis_det hX B
  have h1 : (B.det fun j => X j y₀) = 1 := by
    have : (fun j => X j y₀) = B := funext fun j => (hB j).symm
    rw [this, B.det_self]
  have hpos : ∀ᶠ y in nhds y₀, 0 < B.det fun j => X j y :=
    hd.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < B.det fun j => X j y₀ by
      rw [h1]; exact one_pos))
  have heq : (fun y => c / |B.det fun j => X j y|) =ᶠ[nhds y₀]
      fun y => c / B.det fun j => X j y := by
    filter_upwards [hpos] with y hy
    rw [abs_of_pos hy]
  exact (contDiffAt_const.div hd (by rw [h1]; exact one_ne_zero)).congr_of_eventuallyEq heq

end Determinant

end Manifold
