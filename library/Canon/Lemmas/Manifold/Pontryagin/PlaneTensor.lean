/-
The universal Pontryagin form at the tangent projector of a rank-one projection.
-/
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Canon.Lemmas.Manifold.Pontryagin.Alternation
import Canon.Lemmas.Manifold.Pontryagin.BundleData
import Mathlib.RingTheory.Complex

/-!
# The tangent projector of a rank-one projection

For an idempotent `p` of trace one in the complex `3 × 3` matrices, `X ↦ (1 - p) X p` projects
on the maps from the line of `p` to its complement, the tangent space of the projective plane at
that line.  Along `dp` its universal Pontryagin form is six times the real part of the alternating
sum of `tr (p dp dp dp dp)`: the trace of a map `X ↦ A X B` is `tr A · tr B`, doubled and made
real over `ℝ`, and only five of the sixteen terms of `d` on the two factors have nonzero traces.

## Main results

* `Manifold.PlaneProjection.trace_restrictScalars`: the real trace of a complex linear map.
* `Manifold.PlaneProjection.idemForm_tangentProjector`: the identity.
-/

open Matrix

noncomputable section

namespace Manifold.PlaneProjection

/-- The complex matrices of size three. -/
private abbrev M₃ := Matrix (Fin 3) (Fin 3) ℂ

/-- The fibre of the trivial bundle: arrays, with the norm of the supremum. -/
private abbrev F₃ := Fin 3 → Fin 3 → ℂ

/-- The trace over `ℝ` of a complex linear map is twice the real part of its trace. -/
theorem trace_restrictScalars {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℝ V (f.restrictScalars ℝ) = 2 * (LinearMap.trace ℂ V f).re := by
  classical
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower b),
    LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.re_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Module.Basis.smulTower_repr, Module.Basis.smulTower_apply, Complex.coe_basisOneI]
  ring

/-- The map `X ↦ A X B` as an endomorphism over `ℝ`. -/
def sandwich (A B : M₃) : F₃ →L[ℝ] F₃ :=
  LinearMap.toContinuousLinearMap
    (((Matrix.ofLinearEquiv ℂ).symm.conj
      (LinearMap.mulLeft ℂ A ∘ₗ LinearMap.mulRight ℂ B)).restrictScalars ℝ)

/-- The value of a sandwich. -/
theorem sandwich_apply (A B : M₃) (X : F₃) :
    sandwich A B X = Matrix.of.symm (A * (Matrix.of X * B)) :=
  rfl

/-- The trace of a sandwich. -/
theorem clmTrace_sandwich (A B : M₃) :
    clmTrace F₃ (sandwich A B) = 2 * (A.trace * B.trace).re := by
  rw [← SlTrace.trace_mulLeft_comp_mulRight A B,
    ← LinearMap.trace_conj' _ (Matrix.ofLinearEquiv ℂ (α := ℂ) (m := Fin 3) (n := Fin 3)).symm,
    ← trace_restrictScalars]
  rfl

/-- The composite of two sandwiches. -/
theorem sandwich_mul (A B C D : M₃) :
    sandwich A B * sandwich C D = sandwich (A * C) (D * B) :=
  ContinuousLinearMap.ext fun X => by
    simp [sandwich_apply, Matrix.mul_assoc]

/-- The projector on the tangent space at a projection. -/
def tangentProjector (p : M₃) : F₃ →L[ℝ] F₃ :=
  sandwich (1 - p) p

/-- The derivative of the tangent projector along `a`. -/
def tangentProjectorDeriv (p a : M₃) : F₃ →L[ℝ] F₃ :=
  sandwich (1 - p) a - sandwich a p

variable {p : M₃} {h : M₃ → M₃ → ℂ}

/-- **The identity.**  Let `p` be an idempotent of trace one and `v₀, …, v₃` tangent to the
idempotents at `p` with `p vᵢ vⱼ p = h (vᵢ, vⱼ) p`. -/
theorem idemForm_tangentProjector (hp : p * p = p) (ht : p.trace = 1) {v : Fin 4 → M₃}
    (hv : ∀ i, p * v i + v i * p = v i)
    (hh : ∀ i j, p * v i * v j * p = h (v i) (v j) • p) :
    idemForm (clmTrace F₃) (tangentProjector p) (fun i => tangentProjectorDeriv p (v i)) =
      6 * altSum fun σ => (p * v (σ 0) * v (σ 1) * v (σ 2) * v (σ 3)).trace.re := by
  set q : M₃ := 1 - p with hq
  have hqq : q * q = q := by
    simp [hq, mul_sub, sub_mul, hp]
  have hpq : p * q = 0 := by simp [hq, mul_sub, hp]
  have hqp : q * p = 0 := by simp [hq, sub_mul, hp]
  -- moving the projection through a tangent vector
  have hpv : ∀ i, p * v i = v i * q := fun i => by
    rw [hq, mul_sub, mul_one]
    exact eq_sub_of_add_eq (hv i)
  have hqv : ∀ i, q * v i = v i * p := fun i => by
    rw [hq, sub_mul, one_mul, hpv, hq, mul_sub, mul_one, sub_sub_cancel]
  have hpv' : ∀ i (X : M₃), p * (v i * X) = v i * (q * X) := fun i X => by
    rw [← mul_assoc, hpv, mul_assoc]
  have hqv' : ∀ i (X : M₃), q * (v i * X) = v i * (p * X) := fun i X => by
    rw [← mul_assoc, hqv, mul_assoc]
  -- the traces of the products
  have htq : q.trace = 2 := by rw [hq, Matrix.trace_sub, Matrix.trace_one, ht]; norm_num
  have h1 : ∀ i, (v i * p).trace = 0 := fun i => by
    rw [← hp, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, hpv, mul_assoc, hqp, mul_zero,
      Matrix.trace_zero]
  have h2 : ∀ i j, (v i * (v j * p)).trace = h (v i) (v j) := fun i j => by
    have h2' := congrArg Matrix.trace (hh i j)
    rw [Matrix.trace_smul, ht, smul_eq_mul, mul_one, Matrix.trace_mul_comm, ← mul_assoc,
      ← mul_assoc, hp, mul_assoc, Matrix.trace_mul_comm, mul_assoc] at h2'
    exact h2'
  have h2q : ∀ i j, (v i * (v j * q)).trace = h (v j) (v i) := fun i j => by
    rw [← hpv, ← mul_assoc, Matrix.trace_mul_comm, h2]
  have h4 : ∀ i j k l, (v i * (v j * (v k * (v l * p)))).trace =
      h (v i) (v j) * h (v k) (v l) := fun i j k l => by
    have e : v i * (v j * (v k * (v l * p))) = v i * (v j * p) * (v k * (v l * p)) := by
      simp only [mul_assoc, hpv', hqv', hp]
    have e2 : v i * (v j * p) = p * v i * v j * p := by
      simp only [mul_assoc, hp, hpv, hqv]
    rw [e, e2, hh, smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]
    simp only [mul_assoc, hp]
    rw [h2]
  have h4q : ∀ i j k l, (v i * (v j * (v k * (v l * q)))).trace =
      h (v j) (v k) * h (v l) (v i) := fun i j k l => by
    rw [← hpv, ← mul_assoc (v k), ← mul_assoc (v j), ← mul_assoc (v i),
      Matrix.trace_mul_comm, h4, mul_comm]
  have h3 : ∀ i j k, (v i * (v j * (v k * p))).trace = 0 := fun i j k => by
    have e : v i * (v j * (v k * p)) = q * (v i * (v j * (v k * p))) * p := by
      simp only [mul_assoc, hpv', hqv', hp]
    rw [e, Matrix.trace_mul_comm, ← mul_assoc, hpq, zero_mul, Matrix.trace_zero]
  -- one term
  have key : ∀ a b c d : Fin 4,
      clmTrace F₃ (tangentProjector p * tangentProjectorDeriv p (v a) *
          tangentProjectorDeriv p (v b) * tangentProjectorDeriv p (v c) *
          tangentProjectorDeriv p (v d)) =
        2 * (p * v b * v c * v d * v a).trace.re + 8 * (p * v d * v c * v b * v a).trace.re := by
    intro a b c d
    simp only [tangentProjector, tangentProjectorDeriv, ← hq, mul_sub, sub_mul, sandwich_mul,
      map_sub, clmTrace_sandwich]
    simp only [mul_assoc, hpv', hqv', hpv, hqv, hp, hqq, hpq, hqp,
      mul_zero, zero_mul, Matrix.trace_zero, ht, htq, h1, h2, h2q, h3, h4, h4q]
    simp [Complex.mul_re]
    ring
  rw [idemForm_apply]
  simp only [key]
  show altSum (fun σ => 2 * (p * v (σ 1) * v (σ 2) * v (σ 3) * v (σ 0)).trace.re +
    8 * (p * v (σ 3) * v (σ 2) * v (σ 1) * v (σ 0)).trace.re) = _
  rw [altSum_add, altSum_const_mul, altSum_const_mul]
  set C := altSum fun σ => (p * v (σ 0) * v (σ 1) * v (σ 2) * v (σ 3)).trace.re
  have e1 : altSum (fun σ => (p * v (σ 1) * v (σ 2) * v (σ 3) * v (σ 0)).trace.re) = -C :=
    altSum_eq_neg_of_odd (τ := finRotate 4) (by simp [sign_finRotate]; decide) fun σ => by
      simp [Equiv.Perm.mul_apply]
  have e2 : altSum (fun σ => (p * v (σ 3) * v (σ 2) * v (σ 1) * v (σ 0)).trace.re) = C :=
    altSum_eq_of_even (τ := Equiv.swap 0 3 * Equiv.swap 1 2) (by simp) fun σ => by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e1, e2]
  ring

end Manifold.PlaneProjection

end
