import Canon.Lemmas.VonNeumann.Modular.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The bounded modular data of a standard real subspace

A standard real subspace of a complex Hilbert space `H` is a closed real subspace `K` whose
complex span is dense and which meets `i K` only in zero. With `P` and `Q` the real orthogonal
projections on `K` and `i K`, the operator `R = P + Q` is complex linear, `0 ≤ R ≤ 2`, and
`P - Q` is conjugate linear with polar decomposition `P - Q = J T`, where `T = (R (2 - R))^(1/2)`
and `J` is a conjugate linear isometric involution.

## Main results

* `TomitaTakesaki.StandardSubspace.isGapOperator`: `R` is a gap operator.
* `TomitaTakesaki.StandardSubspace.conjugation`: the conjugation `J`.
* `TomitaTakesaki.StandardSubspace.J_fc`: `J f(R) = f(2 - R) J` for a real function `f`.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- A standard real subspace: closed, with dense complex span, and meeting its image under `i`
only in zero. -/
structure StandardSubspace where
  /-- The real subspace. -/
  carrier : Submodule ℝ H
  isClosed : IsClosed (carrier : Set H)
  dense_span : Dense (Submodule.span ℂ (carrier : Set H) : Set H)
  eq_zero_of_smul_I_mem : ∀ v ∈ carrier, Complex.I • v ∈ carrier → v = 0

omit [CompleteSpace H] in
/-- The two vectors are equal when the real parts of their inner products with every vector
agree. -/
theorem ext_re_inner {x y : H} (h : ∀ w : H, (⟪w, x⟫_ℂ).re = (⟪w, y⟫_ℂ).re) : x = y := by
  refine ext_inner_left ℂ fun w => Complex.ext (h w) ?_
  have := h (Complex.I • w)
  simp only [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg] at this
  exact this

namespace StandardSubspace

variable (K : StandardSubspace H)

instance : CompleteSpace K.carrier := K.isClosed.completeSpace_coe

/-- The real orthogonal projection on the subspace. -/
noncomputable def P : H →L[ℝ] H := K.carrier.starProjection

/-- The real orthogonal projection on `i` times the subspace. -/
noncomputable def Q : H →L[ℝ] H :=
  Complex.I • K.P.comp ((-Complex.I) • ContinuousLinearMap.id ℝ H)

/-- The value of the second projection. -/
theorem Q_apply (v : H) : K.Q v = Complex.I • K.P ((-Complex.I) • v) := rfl

/-- The first projection has values in the subspace. -/
theorem P_mem (v : H) : K.P v ∈ K.carrier := K.carrier.starProjection_apply_mem v

/-- The first projection fixes exactly the subspace. -/
theorem P_eq_self_iff {v : H} : K.P v = v ↔ v ∈ K.carrier :=
  Submodule.starProjection_eq_self_iff

/-- The first projection is idempotent. -/
theorem P_P (v : H) : K.P (K.P v) = K.P v := K.P_eq_self_iff.2 (K.P_mem v)

/-- The first projection is symmetric for the real inner product. -/
theorem re_inner_P (u v : H) : (⟪K.P u, v⟫_ℂ).re = (⟪u, K.P v⟫_ℂ).re :=
  K.carrier.inner_starProjection_left_eq_right u v

/-- The difference of a vector and its projection is orthogonal to the subspace. -/
theorem re_inner_sub_P {v w : H} (hw : w ∈ K.carrier) : (⟪v - K.P v, w⟫_ℂ).re = 0 :=
  K.carrier.starProjection_inner_eq_zero v w hw

/-- The projection of a vector orthogonal to the subspace is zero. -/
theorem P_eq_zero {v : H} (h : ∀ w ∈ K.carrier, (⟪v, w⟫_ℂ).re = 0) : K.P v = 0 :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K.carrier) (u := v) (zero_mem _)
    fun w hw => by rw [sub_zero]; exact h w hw)

/-- The second projection intertwines multiplication by `i` with the first. -/
theorem Q_smul_I (v : H) : K.Q (Complex.I • v) = Complex.I • K.P v := by
  rw [Q_apply, smul_smul]; simp

/-- The first projection at `i v`, in terms of the second. -/
theorem P_smul_I (v : H) : K.P (Complex.I • v) = Complex.I • K.Q v := by
  rw [Q_apply, smul_smul, Complex.I_mul_I, neg_smul, neg_smul, one_smul, map_neg, neg_neg]

/-- The second projection is idempotent. -/
theorem Q_Q (v : H) : K.Q (K.Q v) = K.Q v := by
  rw [Q_apply K v, Q_smul_I, P_P]

/-- The second projection is symmetric for the real inner product. -/
theorem re_inner_Q (u v : H) : (⟪K.Q u, v⟫_ℂ).re = (⟪u, K.Q v⟫_ℂ).re := by
  have h := K.re_inner_P ((-Complex.I) • u) ((-Complex.I) • v)
  simpa [Q_apply, inner_smul_left, inner_smul_right, mul_comm] using h

/-- The sum of the two projections, a complex linear operator. -/
noncomputable def R : H →L[ℂ] H where
  toFun v := K.P v + K.Q v
  map_add' u v := by simp only [map_add]; abel
  map_smul' c v := by
    have hI : ∀ w : H, K.P (Complex.I • w) + K.Q (Complex.I • w) =
        Complex.I • (K.P w + K.Q w) := fun w => by
      rw [P_smul_I, Q_smul_I, smul_add, add_comm]
    have hc : ∀ w : H, c • w = c.re • w + c.im • (Complex.I • w) := fun w => by
      rw [← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
        Complex.re_add_im]
    rw [RingHom.id_apply, hc v, hc (K.P v + K.Q v), ← hI]
    simp only [map_add, map_smul, smul_add]
    abel
  cont := K.P.continuous.add K.Q.continuous

/-- The value of `R`. -/
theorem R_apply (v : H) : K.R v = K.P v + K.Q v := rfl

/-- `R` is symmetric. -/
theorem inner_R_left (u v : H) : ⟪K.R u, v⟫_ℂ = ⟪u, K.R v⟫_ℂ := by
  have h : ∀ a b : H, (⟪K.R a, b⟫_ℂ).re = (⟪a, K.R b⟫_ℂ).re := fun a b => by
    simp only [R_apply, inner_add_left, inner_add_right, Complex.add_re, re_inner_P, re_inner_Q]
  refine Complex.ext (h u v) ?_
  have := h (Complex.I • u) v
  rw [map_smul] at this
  simpa [inner_smul_left] using this

/-- The real part of `⟪R v, v⟫` is the sum of the squared norms of the two projections. -/
theorem re_inner_R_self (v : H) :
    (⟪K.R v, v⟫_ℂ).re = ‖K.P v‖ ^ 2 + ‖K.Q v‖ ^ 2 := by
  have hP : (⟪K.P v, v⟫_ℂ).re = ‖K.P v‖ ^ 2 := by
    conv_lhs => rw [← K.P_P v, re_inner_P]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hQ : (⟪K.Q v, v⟫_ℂ).re = ‖K.Q v‖ ^ 2 := by
    conv_lhs => rw [← K.Q_Q v, re_inner_Q]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [R_apply, inner_add_left, Complex.add_re, hP, hQ]

/-- The squared norm splits along the first projection. -/
theorem norm_sq_P_add (v : H) : ‖K.P v‖ ^ 2 + ‖v - K.P v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := @norm_add_sq ℂ H _ _ _ (v - K.P v) (K.P v)
  rw [sub_add_cancel, RCLike.re_to_complex, K.re_inner_sub_P (K.P_mem v)] at h
  linarith

/-- The squared norm splits along the second projection. -/
theorem norm_sq_Q_add (v : H) : ‖K.Q v‖ ^ 2 + ‖v - K.Q v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := K.norm_sq_P_add ((-Complex.I) • v)
  have e : v - K.Q v = Complex.I • ((-Complex.I) • v - K.P ((-Complex.I) • v)) := by
    rw [smul_sub, smul_smul, ← Q_apply]; simp
  rw [e, Q_apply, norm_smul, norm_smul]
  simpa [norm_smul] using h

/-- A vector orthogonal to the subspace and to `i` times it is zero. -/
theorem eq_zero_of_P_Q {v : H} (hP : K.P v = 0) (hQ : K.Q v = 0) : v = 0 := by
  have h1 : ∀ w ∈ K.carrier, ⟪v, w⟫_ℂ = 0 := by
    intro w hw
    refine Complex.ext ?_ ?_
    · simpa [hP] using K.re_inner_sub_P (v := v) hw
    · have h0 : K.P ((-Complex.I) • v) = 0 := by
        have := congrArg (fun x => (-Complex.I) • x) hQ
        simpa [Q_apply, smul_smul] using this
      have := K.re_inner_sub_P (v := (-Complex.I) • v) hw
      rw [h0, sub_zero] at this
      simpa [inner_smul_left] using this
  refine K.dense_span.eq_zero_of_inner_left (𝕜 := ℂ) ?_
  intro w hw
  refine Submodule.span_induction (p := fun x _ => ⟪v, x⟫_ℂ = 0) h1 (inner_zero_right v) ?_ ?_ hw
  · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]

/-- `R` is a gap operator. -/
theorem isGapOperator : IsGapOperator K.R where
  nonneg := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
    refine ⟨K.inner_R_left, fun v => ?_⟩
    show 0 ≤ (⟪K.R v, v⟫_ℂ).re
    rw [re_inner_R_self]; positivity
  le_two := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def]
    refine ⟨fun u v => ?_, fun v => ?_⟩
    · simp [inner_sub_left, inner_sub_right, Algebra.algebraMap_eq_smul_one, K.inner_R_left,
        inner_smul_left, inner_smul_right, ← Complex.coe_smul, Complex.conj_ofNat]
    · show 0 ≤ (⟪(algebraMap ℝ (H →L[ℂ] H) 2 - K.R) v, v⟫_ℂ).re
      have hv : (algebraMap ℝ (H →L[ℂ] H) 2 - K.R) v = (2 : ℝ) • v - K.R v := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hv, inner_sub_left, Complex.sub_re, re_inner_R_self, ← Complex.coe_smul,
        inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        ← RCLike.re_to_complex, inner_self_eq_norm_sq]
      have := K.norm_sq_P_add v
      have := K.norm_sq_Q_add v
      nlinarith [sq_nonneg ‖v - K.P v‖, sq_nonneg ‖v - K.Q v‖]
  eq_zero_of_apply v hv := by
    have h := K.re_inner_R_self v
    rw [hv, inner_zero_left, Complex.zero_re] at h
    have h1 : ‖K.P v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖K.P v‖, sq_nonneg ‖K.Q v‖]
    have h2 : ‖K.Q v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖K.P v‖, sq_nonneg ‖K.Q v‖]
    exact K.eq_zero_of_P_Q (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
      (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  eq_zero_of_apply_eq_smul v hv := by
    have h := K.re_inner_R_self v
    rw [hv, inner_smul_left, inner_self_eq_norm_sq_to_K] at h
    have hP := K.norm_sq_P_add v
    have hQ := K.norm_sq_Q_add v
    have h' : 2 * ‖v‖ ^ 2 = ‖K.P v‖ ^ 2 + ‖K.Q v‖ ^ 2 := by
      rw [← h]
      simp [← Complex.ofReal_pow]
    have h1 : v - K.P v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg ‖v - K.P v‖, sq_nonneg ‖v - K.Q v‖]))
    have h2 : v - K.Q v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg ‖v - K.P v‖, sq_nonneg ‖v - K.Q v‖]))
    have hm : (-Complex.I) • v ∈ K.carrier := by
      have e := congrArg (fun x => (-Complex.I) • x) (sub_eq_zero.1 h2)
      simp only [Q_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at e
      rw [e]; exact K.P_mem _
    refine K.eq_zero_of_smul_I_mem v (K.P_eq_self_iff.1 (sub_eq_zero.1 h1).symm) ?_
    simpa [neg_smul] using K.carrier.neg_mem hm

/-- The difference of the two projections, a conjugate linear operator. -/
noncomputable def D : H →L[ℝ] H := K.P - K.Q

/-- The value of `D`. -/
theorem D_apply (v : H) : K.D v = K.P v - K.Q v := rfl

/-- `D` anticommutes with multiplication by `i`. -/
theorem D_smul_I (v : H) : K.D (Complex.I • v) = -(Complex.I • K.D v) := by
  simp [D_apply, P_smul_I, Q_smul_I, smul_sub]

/-- `D` is conjugate linear. -/
theorem D_smul (c : ℂ) (v : H) : K.D (c • v) = star c • K.D v := by
  have hc : ∀ (d : ℂ) (w : H), d • w = d.re • w + d.im • (Complex.I • w) := fun d w => by
    rw [← Complex.coe_smul d.re, ← Complex.coe_smul d.im, smul_smul, ← add_smul,
      Complex.re_add_im]
  rw [hc c v, hc (star c) (K.D v)]
  simp only [map_add, map_smul, D_smul_I, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_smul, smul_neg]

/-- `D` is symmetric for the real inner product. -/
theorem re_inner_D (u v : H) : (⟪K.D u, v⟫_ℂ).re = (⟪u, K.D v⟫_ℂ).re := by
  simp [D_apply, inner_sub_left, inner_sub_right, re_inner_P, re_inner_Q]

/-- The square of `D` is `R (2 - R)`. -/
theorem D_D (v : H) : K.D (K.D v) = fc K.R (fun r => (r : ℂ) * (2 - r)) v := by
  rw [K.isGapOperator.fc_gap]
  simp only [D_apply, R_apply, map_sub, map_add, P_P, Q_Q, two_smul]
  abel

/-- `D` intertwines `R` with `2 - R`. -/
theorem D_R (v : H) : K.D (K.R v) = (2 : ℂ) • K.D v - K.R (K.D v) := by
  simp only [D_apply, R_apply, map_sub, map_add, P_P, Q_Q, two_smul]
  abel

/-- `D` intertwines `f(R)` with `f(2 - R)`, for a polynomial. -/
theorem D_fc_polynomial (p : Polynomial ℝ) (v : H) :
    K.D (fc K.R (fun r => ((p.eval r : ℝ) : ℂ)) v) =
      fc K.R (fun r => ((p.eval (2 - r) : ℝ) : ℂ)) (K.D v) := by
  have hG := K.isGapOperator
  induction p using Polynomial.induction_on generalizing v with
  | C a =>
    simp only [Polynomial.eval_C, hG.fc_const, smul_apply, one_apply_eq_self, D_smul,
      Complex.star_def, Complex.conj_ofReal]
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Complex.ofReal_add]
    rw [hG.fc_add (by fun_prop) (by fun_prop), hG.fc_add (by fun_prop) (by fun_prop)]
    simp only [add_apply, map_add, hp, hq]
  | monomial n a h =>
    have e : ∀ r : ℝ, (((Polynomial.C a * Polynomial.X ^ (n + 1)).eval r : ℝ) : ℂ) =
        ((Polynomial.C a * Polynomial.X ^ n).eval r : ℝ) * (r : ℂ) := fun r => by
      simp [pow_succ, mul_assoc]
    simp only [e]
    rw [hG.fc_mul_apply (by fun_prop) (by fun_prop), hG.fc_mul_apply (by fun_prop) (by fun_prop),
      h, hG.fc_id, D_R]
    congr 1
    have e2 : (fun r : ℝ => (((2 : ℝ) - r : ℝ) : ℂ)) = fun r : ℝ => (2 : ℂ) - (r : ℂ) := by
      funext r; push_cast; rfl
    rw [e2, hG.fc_sub (by fun_prop) (by fun_prop), hG.fc_const, hG.fc_id]
    simp

/-- `D` intertwines `f(R)` with `f(2 - R)`, for a continuous real function. -/
theorem D_fc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 2)) (v : H) :
    K.D (fc K.R (fun r => (f r : ℂ)) v) = fc K.R (fun r => (f (2 - r) : ℂ)) (K.D v) := by
  have hG := K.isGapOperator
  have hmaps : Set.MapsTo (fun r : ℝ => 2 - r) (Set.Icc 0 2) (Set.Icc 0 2) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hf' : ContinuousOn (fun r => (f r : ℂ)) (Set.Icc 0 2) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have hf2 : ContinuousOn (fun r => (f (2 - r) : ℂ)) (Set.Icc 0 2) :=
    Complex.continuous_ofReal.comp_continuousOn (hf.comp (by fun_prop) hmaps)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  set C := ‖K.D‖ * ‖v‖ + ‖K.D v‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 2 f hf (ε / C) (div_pos hε hC)
  have hb : ∀ (g : ℝ → ℝ), ContinuousOn (fun r => (g r : ℂ)) (Set.Icc 0 2) →
      ∀ (q : ℝ → ℝ), ContinuousOn (fun r => (q r : ℂ)) (Set.Icc 0 2) →
      (∀ r ∈ Set.Icc (0 : ℝ) 2, |q r - g r| ≤ ε / C) → ∀ w,
      ‖fc K.R (fun r => (g r : ℂ)) w - fc K.R (fun r => (q r : ℂ)) w‖ ≤ ε / C * ‖w‖ := by
    intro g hg q hq hd w
    rw [← sub_apply, ← hG.fc_sub hg hq]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hG.norm_fc_le (div_pos hε hC).le fun r hr => ?_) (norm_nonneg w))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hd r hr
  have h1 := hb f hf' (fun r => p.eval r) (by fun_prop) (fun r hr => (hp r hr).le) v
  have h2 := hb (fun r => f (2 - r)) hf2 (fun r => p.eval (2 - r)) (by fun_prop)
    (fun r hr => (hp _ (hmaps hr)).le) (K.D v)
  have h3 : ‖K.D (fc K.R (fun r => (f r : ℂ)) v - fc K.R (fun r => ((p.eval r : ℝ) : ℂ)) v)‖ ≤
      ‖K.D‖ * (ε / C * ‖v‖) :=
    (K.D.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  rw [map_sub, D_fc_polynomial] at h3
  calc ‖_‖ = ‖(K.D (fc K.R (fun r => (f r : ℂ)) v) -
          fc K.R (fun r => ((p.eval (2 - r) : ℝ) : ℂ)) (K.D v)) -
        (fc K.R (fun r => (f (2 - r) : ℂ)) (K.D v) -
          fc K.R (fun r => ((p.eval (2 - r) : ℝ) : ℂ)) (K.D v))‖ := by congr 1; abel
    _ ≤ ‖K.D‖ * (ε / C * ‖v‖) + ε / C * ‖K.D v‖ := (norm_sub_le _ _).trans (add_le_add h3 h2)
    _ = ε / C * (C - 1) := by ring
    _ ≤ ε / C * C := by have := (div_pos hε hC).le; nlinarith
    _ = 0 + ε := by rw [zero_add, div_mul_cancel₀ _ hC.ne']

/-- The positive square root of `R (2 - R)`. -/
noncomputable def T : H →L[ℂ] H := fc K.R fun r => (Real.sqrt (r * (2 - r)) : ℂ)

/-- The square of `T`. -/
theorem T_T (v : H) : K.T (K.T v) = fc K.R (fun r => (r : ℂ) * (2 - r)) v := by
  rw [T, ← K.isGapOperator.fc_mul_apply (by fun_prop) (by fun_prop)]
  refine congrArg (fun A : H →L[ℂ] H => A v) (K.isGapOperator.fc_congr fun r hr => ?_)
  show (Real.sqrt (r * (2 - r)) : ℂ) * Real.sqrt (r * (2 - r)) = (r : ℂ) * (2 - r)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hr.1 (by linarith [hr.2]))]
  push_cast; rfl

/-- `T` is symmetric. -/
theorem inner_T_left (u v : H) : ⟪K.T u, v⟫_ℂ = ⟪u, K.T v⟫_ℂ :=
  IsGapOperator.inner_fc_left (fun r => by simp) u v

/-- `T` is injective. -/
theorem eq_zero_of_T {v : H} (h : K.T v = 0) : v = 0 :=
  K.isGapOperator.eq_zero_of_fc_gap (by rw [← T_T, h, map_zero])

/-- `T` has dense range. -/
theorem denseRange_T : DenseRange K.T :=
  IsGapOperator.denseRange_of_injective (fun r => by simp) fun _ h => K.eq_zero_of_T h

/-- `D` commutes with `T`. -/
theorem D_T (v : H) : K.D (K.T v) = K.T (K.D v) := by
  rw [T, K.D_fc (by fun_prop)]
  refine congrArg (fun A : H →L[ℂ] H => A (K.D v)) (K.isGapOperator.fc_congr fun r _ => ?_)
  simp [mul_comm]

/-- `D` and `T` give every vector the same norm. -/
theorem norm_D (v : H) : ‖K.D v‖ = ‖K.T v‖ := by
  have h : (⟪K.D v, K.D v⟫_ℂ).re = (⟪K.T v, K.T v⟫_ℂ).re := by
    rw [re_inner_D, D_D, inner_T_left, T_T]
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The conjugate linear polar part of `D`, as a real linear map. -/
noncomputable def J : H →L[ℝ] H :=
  K.D.toLinearMap.extendOfNorm (K.T.restrictScalars ℝ).toLinearMap

/-- The defining relation of `J`. -/
theorem J_T (v : H) : K.J (K.T v) = K.D v :=
  LinearMap.extendOfNorm_eq (f := K.D.toLinearMap) (e := (K.T.restrictScalars ℝ).toLinearMap)
    K.denseRange_T ⟨1, fun x => (K.norm_D x).le.trans (one_mul _).ge⟩ v

/-- `J` preserves the norm. -/
theorem norm_J (v : H) : ‖K.J v‖ = ‖v‖ :=
  K.denseRange_T.induction_on v (isClosed_eq (by fun_prop) continuous_norm)
    fun w => by rw [J_T, norm_D]

/-- `J` is conjugate linear. -/
theorem J_smul (c : ℂ) (v : H) : K.J (c • v) = star c • K.J v :=
  K.denseRange_T.induction_on v
    (isClosed_eq (K.J.continuous.comp (continuous_const_smul c))
      (K.J.continuous.const_smul (star c)))
    fun w => by rw [← map_smul, J_T, J_T, D_smul]

/-- `J` commutes with `T`. -/
theorem T_J (v : H) : K.T (K.J v) = K.J (K.T v) :=
  K.denseRange_T.induction_on v (isClosed_eq (by fun_prop) (by fun_prop))
    fun w => by rw [J_T, J_T, ← D_T]

/-- `T` followed by `J` is `D`. -/
theorem T_J_eq (v : H) : K.T (K.J v) = K.D v := by rw [T_J, J_T]

/-- `J` sends `D v` to `T v`. -/
theorem J_D (v : H) : K.J (K.D v) = K.T v :=
  K.denseRange_T.induction_on v (isClosed_eq (by fun_prop) (by fun_prop))
    fun w => by rw [D_T, J_T, D_D, T_T]

/-- `J` is an involution. -/
theorem J_J (v : H) : K.J (K.J v) = v :=
  K.denseRange_T.induction_on v (isClosed_eq (by fun_prop) continuous_id)
    fun w => by rw [J_T, J_D]

/-- `J` intertwines `f(R)` with `f(2 - R)`. -/
theorem J_fc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 2)) (v : H) :
    K.J (fc K.R (fun r => (f r : ℂ)) v) = fc K.R (fun r => (f (2 - r) : ℂ)) (K.J v) :=
  K.denseRange_T.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w => by
    rw [T, IsGapOperator.fc_comm, ← T, J_T, J_T, D_fc _ hf]

/-- The conjugation of a standard subspace. -/
noncomputable def conjugation : H ≃ₗᵢ⋆[ℂ] H where
  toFun := K.J
  invFun := K.J
  left_inv := K.J_J
  right_inv := K.J_J
  map_add' := map_add K.J
  map_smul' := K.J_smul
  norm_map' := K.norm_J

/-- The value of the conjugation. -/
theorem conjugation_apply (v : H) : K.conjugation v = K.J v := rfl

/-- `J` reverses inner products. -/
theorem inner_J_J (u v : H) : ⟪K.J u, K.J v⟫_ℂ = ⟪v, u⟫_ℂ := by
  have hre : ∀ a b : H, (⟪K.J a, K.J b⟫_ℂ).re = (⟪a, b⟫_ℂ).re := fun a b => by
    have h1 := @norm_add_sq ℂ H _ _ _ (K.J a) (K.J b)
    rw [← map_add, norm_J, norm_J, norm_J, @norm_add_sq ℂ H _ _ _ a b] at h1
    simp only [RCLike.re_to_complex] at h1
    linarith
  refine Complex.ext (by rw [hre, ← inner_conj_symm u v, Complex.conj_re]) ?_
  have h := hre (Complex.I • u) v
  rw [J_smul, inner_smul_left, inner_smul_left] at h
  rw [← inner_conj_symm v u, Complex.conj_im]
  simp at h
  linarith

/-- `J` moves across an inner product. -/
theorem inner_J_left (u v : H) : ⟪K.J u, v⟫_ℂ = ⟪K.J v, u⟫_ℂ := by
  conv_lhs => rw [← K.J_J v, inner_J_J]

/-- `J` exchanges the subspace with the orthogonal complement of `i` times it. -/
theorem J_P (v : H) : K.J (K.P v) = K.J v - K.Q (K.J v) := by
  refine sub_eq_zero.1 (K.eq_zero_of_T ?_)
  simp only [map_sub, T_J_eq]
  have hQ : ∀ w, K.T (K.Q w) = K.Q (K.T w) := by
    intro w
    have e : ∀ x, K.Q x = (2⁻¹ : ℂ) • (K.R x - K.D x) := fun x => by
      rw [R_apply, D_apply]; module
    have hR : K.T (K.R w) = K.R (K.T w) := by
      have := IsGapOperator.fc_comm (R := K.R) (fun r => (Real.sqrt (r * (2 - r)) : ℂ))
        (fun r => (r : ℂ)) w
      rwa [K.isGapOperator.fc_id] at this
    rw [e w, e (K.T w), map_smul, map_sub, D_T, hR]
  rw [hQ, T_J_eq]
  simp only [D_apply, map_sub, P_P, Q_Q]
  abel

/-- The subspace is the set of fixed vectors of `J` composed with its complement. -/
theorem Q_J_eq_zero {v : H} (hv : v ∈ K.carrier) : K.Q (K.J v) = 0 := by
  have h := K.J_P v
  rw [K.P_eq_self_iff.2 hv] at h
  simpa using h.symm

/-- On the subspace, `R` after `J` is `T`. -/
theorem R_J {v : H} (hv : v ∈ K.carrier) : K.R (K.J v) = K.T v := by
  have hQ := K.Q_J_eq_zero hv
  rw [R_apply, hQ, add_zero]
  have := K.T_J_eq (K.J v)
  rw [J_J, D_apply, hQ, sub_zero] at this
  exact this.symm

/-- A vector whose image under `J` is orthogonal to `i` times the subspace lies in it. -/
theorem mem_of_Q_J_eq_zero {v : H} (h : K.Q (K.J v) = 0) : v ∈ K.carrier := by
  have := K.J_P v
  rw [h, sub_zero] at this
  exact K.P_eq_self_iff.1 (K.conjugation.injective this)

end StandardSubspace

end TomitaTakesaki
