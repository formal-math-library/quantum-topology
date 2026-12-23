/-
Closedness of the two-form along a chain of group-valued functions.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Closedness of the two-form along a chain

For a function `P` with values in a normed algebra and an inverse `Q` of it write
`θ v = dP(v) * Q`, the right logarithmic derivative, so that `dθ = θ ∧ θ`. For a chain
`P 0, …, P N` and a trace `tr` the two-form is the sum over the edges of
`tr (θ_j u * θ_{j+1} v) - tr (θ_j v * θ_{j+1} u)`. Its exterior derivative is the sum over the
edges of the invariant three-form of `θ_{j+1} - θ_j`, less the three-form at the last vertex, plus
the one at the first. Along a word in which every letter occurs as often as its inverse this is
zero, so the form is closed on the tuples where the value of the word is constant.

## Main definitions

* `FarTopology.SkeinFloer.edgeForm`
* `FarTopology.SkeinFloer.tripleForm`

## Main results

* `FarTopology.SkeinFloer.fderiv_logDeriv_sub_swap`: `dθ = θ ∧ θ`.
* `FarTopology.SkeinFloer.sum_fderiv_chainForm`: the exterior derivative along a chain.
-/

open scoped ContDiff

namespace FarTopology.SkeinFloer

section Algebra

variable {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]

/-- The two-form of one edge of a chain, on the values of the logarithmic derivatives at its two
vertices in the two directions. -/
def edgeForm (tr : A →ₗ[𝕜] 𝕜) (xu xv yu yv : A) : 𝕜 :=
  tr (xu * yv) - tr (xv * yu)

/-- The invariant three-form `tr (a [b, c])`. -/
def tripleForm (tr : A →ₗ[𝕜] 𝕜) (a b c : A) : 𝕜 :=
  tr (a * (b * c - c * b))

variable (tr : A →ₗ[𝕜] 𝕜)

/-- The three-form changes sign with all three arguments. -/
theorem tripleForm_neg (a b c : A) : tripleForm tr (-a) (-b) (-c) = -tripleForm tr a b c := by
  simp [tripleForm, ← map_neg]

/-- The three-form is invariant under conjugation. -/
theorem tripleForm_conj (htr : ∀ a b, tr (a * b) = tr (b * a)) {P Q : A} (hQP : Q * P = 1)
    (a b c : A) :
    tripleForm tr (P * a * Q) (P * b * Q) (P * c * Q) = tripleForm tr a b c := by
  have h : ∀ y z : A, P * y * Q * (P * z * Q) = P * (y * z) * Q := fun y z => by
    simp only [mul_assoc]
    rw [← mul_assoc Q P, hQP, one_mul]
  have hc : ∀ y, tr (P * y * Q) = tr y := fun y => by rw [htr, ← mul_assoc, hQP, one_mul]
  simp only [tripleForm, mul_sub, map_sub, h, hc]

/-- The identity behind closedness: for one edge the cyclic sum of the derivative is the
three-form of the difference, less the one at the head, plus the one at the tail. -/
theorem edge_identity (htr : ∀ a b, tr (a * b) = tr (b * a)) (xu xv xw yu yv yw : A) :
    tr ((xu * xv - xv * xu) * yw) - tr (xu * (yv * yw - yw * yv)) +
        (tr ((xv * xw - xw * xv) * yu) - tr (xv * (yw * yu - yu * yw))) +
        (tr ((xw * xu - xu * xw) * yv) - tr (xw * (yu * yv - yv * yu))) =
      tripleForm tr (yu - xu) (yv - xv) (yw - xw) - tripleForm tr yu yv yw +
        tripleForm tr xu xv xw := by
  have r : ∀ a b c : A, tr (a * b * c) = tr (b * c * a) := fun a b c => by
    rw [mul_assoc, htr]
  simp only [tripleForm, sub_mul, mul_sub, map_sub, ← mul_assoc]
  linear_combination r yu xv yw + r xv yu yw - r xw yu yv - r yu xw yv - r xv xu yw +
    r xw xu yv - r yu xv xw + r yu xw xv

end Algebra

section Calculus

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedRing A] [NormedAlgebra ℂ A]

/-- The right logarithmic derivative of `P` with inverse `Q`. -/
noncomputable def logDeriv' (P Q : E → A) (y v : E) : A :=
  fderiv ℂ P y v * Q y

variable {P Q : E → A} {x : E}

/-- The logarithmic derivative is differentiable in the point. -/
theorem differentiableAt_logDeriv' (hP : ContDiffAt ℂ ω P x) (hQ : DifferentiableAt ℂ Q x)
    (v : E) : DifferentiableAt ℂ (fun y => logDeriv' P Q y v) x :=
  (((hP.fderiv_right (m := ω) le_rfl).differentiableAt (by simp)).clm_apply
    (differentiableAt_const v)).mul hQ

/-- **The Maurer–Cartan equation** `dθ = θ ∧ θ` at a point where `Q` is the inverse of `P` to
first order. -/
theorem fderiv_logDeriv_sub_swap (hP : ContDiffAt ℂ ω P x) (hQ : DifferentiableAt ℂ Q x)
    {u v : E} (hu : fderiv ℂ Q x u = -(Q x * fderiv ℂ P x u * Q x))
    (hv : fderiv ℂ Q x v = -(Q x * fderiv ℂ P x v * Q x)) :
    fderiv ℂ (fun y => logDeriv' P Q y v) x u - fderiv ℂ (fun y => logDeriv' P Q y u) x v =
      logDeriv' P Q x u * logDeriv' P Q x v - logDeriv' P Q x v * logDeriv' P Q x u := by
  have hd : DifferentiableAt ℂ (fderiv ℂ P) x :=
    (hP.fderiv_right (m := ω) le_rfl).differentiableAt (by simp)
  have hval : ∀ a b : E, fderiv ℂ (fun y => logDeriv' P Q y b) x a =
      fderiv ℂ P x b * fderiv ℂ Q x a + fderiv ℂ (fderiv ℂ P) x a b * Q x := by
    intro a b
    have h1 : DifferentiableAt ℂ (fun y => fderiv ℂ P y b) x :=
      hd.clm_apply (differentiableAt_const b)
    simp only [logDeriv']
    rw [fderiv_fun_mul' h1 hQ, fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [hval, hval, hu, hv, (hP.isSymmSndFDerivAt_of_omega).eq u v]
  simp only [logDeriv']
  noncomm_ring

/-- **The exterior derivative of the two-form along a chain.** For tangent vectors `u`, `v`, `w`
along which the `Q j` are inverse to the `P j` to first order. -/
theorem sum_fderiv_chainForm (tr : A →L[ℂ] ℂ) (htr : ∀ a b, tr (a * b) = tr (b * a))
    {P Q : ℕ → E → A} {x : E} {N : ℕ} (hP : ∀ j ≤ N, ContDiffAt ℂ ω (P j) x)
    (hQ : ∀ j ≤ N, DifferentiableAt ℂ (Q j) x) {u v w : E}
    (hinv : ∀ j ≤ N, ∀ a ∈ ({u, v, w} : Set E),
      fderiv ℂ (Q j) x a = -(Q j x * fderiv ℂ (P j) x a * Q j x)) :
    let ω₂ := fun (a b : E) (y : E) => ∑ j ∈ Finset.range N,
      edgeForm tr.toLinearMap (logDeriv' (P j) (Q j) y a) (logDeriv' (P j) (Q j) y b)
        (logDeriv' (P (j + 1)) (Q (j + 1)) y a) (logDeriv' (P (j + 1)) (Q (j + 1)) y b)
    let θ := fun j => logDeriv' (P j) (Q j) x
    fderiv ℂ (ω₂ v w) x u + fderiv ℂ (ω₂ w u) x v + fderiv ℂ (ω₂ u v) x w =
      (∑ j ∈ Finset.range N, tripleForm tr.toLinearMap (θ (j + 1) u - θ j u)
          (θ (j + 1) v - θ j v) (θ (j + 1) w - θ j w)) -
        tripleForm tr.toLinearMap (θ N u) (θ N v) (θ N w) +
        tripleForm tr.toLinearMap (θ 0 u) (θ 0 v) (θ 0 w) := by
  intro ω₂ θ
  have hθ : ∀ j ≤ N, ∀ a, DifferentiableAt ℂ (fun y => logDeriv' (P j) (Q j) y a) x :=
    fun j hj a => differentiableAt_logDeriv' (hP j hj) (hQ j hj) a
  -- the derivative of a product of two logarithmic derivatives
  have hprod : ∀ j ≤ N, ∀ k ≤ N, ∀ a b c : E,
      fderiv ℂ (fun y => tr (logDeriv' (P j) (Q j) y a * logDeriv' (P k) (Q k) y b)) x c =
        tr (θ j a * fderiv ℂ (fun y => logDeriv' (P k) (Q k) y b) x c) +
          tr (fderiv ℂ (fun y => logDeriv' (P j) (Q j) y a) x c * θ k b) := by
    intro j hj k hk a b c
    have h := (tr.hasFDerivAt.comp x ((hθ j hj a).fun_mul (hθ k hk b)).hasFDerivAt).fderiv
    simp only [Function.comp_def] at h
    rw [h, fderiv_fun_mul' (hθ j hj a) (hθ k hk b)]
    simp [θ]
  have hd : ∀ j ≤ N, ∀ k ≤ N, ∀ a b, DifferentiableAt ℂ
      (fun y => tr (logDeriv' (P j) (Q j) y a * logDeriv' (P k) (Q k) y b)) x :=
    fun j hj k hk a b => tr.differentiableAt.comp x ((hθ j hj a).fun_mul (hθ k hk b))
  have hω : ∀ a b c, fderiv ℂ (ω₂ a b) x c = ∑ j ∈ Finset.range N,
      ((tr (θ j a * fderiv ℂ (fun y => logDeriv' (P (j + 1)) (Q (j + 1)) y b) x c) +
          tr (fderiv ℂ (fun y => logDeriv' (P j) (Q j) y a) x c * θ (j + 1) b)) -
        (tr (θ j b * fderiv ℂ (fun y => logDeriv' (P (j + 1)) (Q (j + 1)) y a) x c) +
          tr (fderiv ℂ (fun y => logDeriv' (P j) (Q j) y b) x c * θ (j + 1) a))) := by
    intro a b c
    have hj : ∀ j ∈ Finset.range N, j ≤ N ∧ j + 1 ≤ N := fun j h => by
      have := Finset.mem_range.1 h; omega
    simp only [ω₂, edgeForm, ContinuousLinearMap.coe_coe]
    rw [fderiv_fun_sum (fun j h => (hd j (hj j h).1 _ (hj j h).2 _ _).fun_sub
      (hd j (hj j h).1 _ (hj j h).2 _ _)), FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j h => ?_
    rw [fderiv_fun_sub (hd j (hj j h).1 _ (hj j h).2 _ _) (hd j (hj j h).1 _ (hj j h).2 _ _),
      _root_.sub_apply, hprod j (hj j h).1 _ (hj j h).2,
      hprod j (hj j h).1 _ (hj j h).2]
  -- the last and first vertex come from a telescoping sum
  have htel : (∑ j ∈ Finset.range N,
      (tripleForm tr.toLinearMap (θ (j + 1) u) (θ (j + 1) v) (θ (j + 1) w) -
        tripleForm tr.toLinearMap (θ j u) (θ j v) (θ j w))) =
      tripleForm tr.toLinearMap (θ N u) (θ N v) (θ N w) -
        tripleForm tr.toLinearMap (θ 0 u) (θ 0 v) (θ 0 w) :=
    Finset.sum_range_sub (fun j => tripleForm tr.toLinearMap (θ j u) (θ j v) (θ j w)) N
  rw [hω, hω, hω, sub_add, ← htel, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j h => ?_
  have hj : j ≤ N ∧ j + 1 ≤ N := by have := Finset.mem_range.1 h; omega
  have hmc : ∀ k ≤ N, ∀ a ∈ ({u, v, w} : Set E), ∀ b ∈ ({u, v, w} : Set E),
      fderiv ℂ (fun y => logDeriv' (P k) (Q k) y b) x a -
          fderiv ℂ (fun y => logDeriv' (P k) (Q k) y a) x b = θ k a * θ k b - θ k b * θ k a :=
    fun k hk a ha b hb =>
      fderiv_logDeriv_sub_swap (hP k hk) (hQ k hk) (hinv k hk a ha) (hinv k hk b hb)
  have hkey := edge_identity tr.toLinearMap htr (θ j u) (θ j v) (θ j w) (θ (j + 1) u)
    (θ (j + 1) v) (θ (j + 1) w)
  simp only [ContinuousLinearMap.coe_coe] at hkey ⊢
  rw [← hmc j hj.1 u (by simp) v (by simp), ← hmc j hj.1 v (by simp) w (by simp),
    ← hmc j hj.1 w (by simp) u (by simp), ← hmc (j + 1) hj.2 u (by simp) v (by simp),
    ← hmc (j + 1) hj.2 v (by simp) w (by simp),
    ← hmc (j + 1) hj.2 w (by simp) u (by simp)] at hkey
  simp only [sub_mul, mul_sub, map_sub] at hkey
  linear_combination hkey

end Calculus

end FarTopology.SkeinFloer
