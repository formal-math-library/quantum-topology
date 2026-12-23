/-
Iterated forward differences: products, approximation by derivatives, and interpolation.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Bounds
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Forward differences

The product rule and the doubling of the step of iterated forward differences, their comparison
with derivatives along lines, and the interpolation of a first difference between the values at
equally spaced points and a derivative of high order.

## Main results

* `KapustinWitten.StatementNotions.fwdDiff_iter_bilinear`: the product rule.
* `KapustinWitten.StatementNotions.fwdDiff_iter_double`: the doubled step.
* `KapustinWitten.StatementNotions.norm_fwdDiff_iter_sub_le`: the approximation by a derivative.
* `KapustinWitten.StatementNotions.exists_norm_sub_le_sum`: the interpolation.
-/

open Set Filter Topology Finset Polynomial
open scoped ContDiff fwdDiff

noncomputable section

namespace KapustinWitten.StatementNotions

/-- Iterates of the difference with a doubled step. -/
theorem fwdDiff_iter_double {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (h : M) (f : M → G)
    (p : ℕ) (x : M) :
    Δ_[h + h]^[p] f x =
      ∑ l ∈ range (p + 1), ((2 : ℤ) ^ (p - l) * p.choose l) • Δ_[h]^[p + l] f x := by
  set D : Module.End ℤ (M → G) := fwdDiff_aux.fwdDiffₗ M G h with hD
  have h2 : fwdDiff_aux.fwdDiffₗ M G (h + h) = D ^ 2 + (2 : ℤ) • D := by
    refine LinearMap.ext fun g => funext fun y => ?_
    simp [hD, pow_two, fwdDiff, two_smul, add_assoc, add_comm]
    abel_nf
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow (h + h), h2,
    (((Commute.refl D).pow_left 2).smul_right (2 : ℤ)).add_pow, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlp : l ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  rw [smul_pow, mul_smul_comm, ← pow_mul, ← pow_add, show 2 * l + (p - l) = p + l by omega,
    ← nsmul_eq_mul', ← fwdDiff_aux.coe_fwdDiffₗ_pow]
  simp only [LinearMap.smul_apply, Pi.smul_apply, hD, mul_smul, natCast_zsmul]
  rw [smul_comm]

variable {F : Type*} [NormedAddCommGroup F]

/-- An iterated difference is bounded by the values. -/
theorem norm_fwdDiff_iter_le_sum {M : Type*} [AddCommMonoid M] (h : M) (f : M → F) (m : ℕ) (x : M) :
    ‖Δ_[h]^[m] f x‖ ≤ ∑ k ∈ range (m + 1), (m.choose k : ℝ) * ‖f (x + k • h)‖ := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_zsmul_le _ _).trans_eq ?_)
  rcases neg_one_pow_eq_or ℤ (m - k) with hs | hs <;> simp [hs]

/-- An iterated difference where the values are bounded. -/
theorem norm_fwdDiff_iter_le_of_bound {M : Type*} [AddCommMonoid M] (h : M) {f : M → F} (m : ℕ)
    {x : M} {B : ℝ} (hB : ∀ k ≤ m, ‖f (x + k • h)‖ ≤ B) :
    ‖Δ_[h]^[m] f x‖ ≤ 2 ^ m * B := by
  refine (norm_fwdDiff_iter_le_sum h f m x).trans ((Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
      (Nat.cast_nonneg _)).trans_eq ?_)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  simp

variable [NormedSpace ℝ F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **The product rule** of iterated differences. -/
theorem fwdDiff_iter_bilinear {M : Type*} [AddCommMonoid M] (h : M) (B : F →L[ℝ] G →L[ℝ] H)
    (m : ℕ) (f : M → F) (g : M → G) (x : M) :
    Δ_[h]^[m] (fun y => B (f y) (g y)) x =
      ∑ i ∈ range (m + 1), m.choose i • B (Δ_[h]^[i] f x) (Δ_[h]^[m - i] g (x + i • h)) := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    have e : Δ_[h] (fun y => B (f y) (g y)) =
        (fun y => B (f y) (Δ_[h] g y)) + fun y => B (Δ_[h] f y) (g (y + h)) := by
      funext y
      simp [fwdDiff, map_sub]
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_add, Pi.add_apply, ih, ih]
    refine ((Finset.sum_choose_succ_nsmul
      (fun i j => B (Δ_[h]^[i] f x) (Δ_[h]^[j] g (x + i • h))) m).trans ?_).symm
    congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [Nat.sub_add_comm hi', Function.iterate_succ_apply]
    · rw [Function.iterate_succ_apply, fwdDiff_iter_comp_add, add_assoc, ← succ_nsmul]

/-- A bounded linear map commutes with iterated differences. -/
theorem fwdDiff_iter_clm {M : Type*} [AddCommMonoid M] (h : M) (L : F →L[ℝ] G) (m : ℕ)
    (f : M → F) (x : M) : Δ_[h]^[m] (fun y => L (f y)) x = L (Δ_[h]^[m] f x) := by
  simp [fwdDiff_iter_eq_sum_shift]

/-- Multiples by a function invariant under the step commute with iterated differences. -/
theorem fwdDiff_iter_smul_invariant {M : Type*} [AddCommMonoid M] (h : M) {c : M → ℝ}
    (hc : ∀ y, c (y + h) = c y) (m : ℕ) (f : M → F) (x : M) :
    Δ_[h]^[m] (fun y => c y • f y) x = c x • Δ_[h]^[m] f x := by
  have hk : ∀ (k : ℕ) y, c (y + k • h) = c y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro y; rw [succ_nsmul, ← add_assoc, hc, ih]
  simp [fwdDiff_iter_eq_sum_shift, hk, Finset.smul_sum, smul_comm (c x)]

/-- The derivative of an iterated difference. -/
theorem hasFDerivAt_fwdDiff_iter (h : E) {f : E → F} (m : ℕ) {x : E}
    (hf : ∀ k ≤ m, DifferentiableAt ℝ f (x + k • h)) :
    HasFDerivAt (Δ_[h]^[m] f) (Δ_[h]^[m] (fderiv ℝ f) x) x := by
  rw [fwdDiff_iter_eq_sum_shift, show Δ_[h]^[m] f = fun y => ∑ k ∈ range (m + 1),
    ((-1 : ℤ) ^ (m - k) * m.choose k) • f (y + k • h) from
    funext fun y => fwdDiff_iter_eq_sum_shift h f m y]
  refine HasFDerivAt.fun_sum fun k hk => ?_
  exact (((hf k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (k • h))).const_smul ((-1 : ℤ) ^ (m - k) * m.choose k))

/-- An iterated difference is smooth where the translates are. -/
theorem contDiffAt_fwdDiff_iter (h : E) {f : E → F} (m : ℕ) {x : E} {n : WithTop ℕ∞}
    (hf : ∀ k ≤ m, ContDiffAt ℝ n f (x + k • h)) : ContDiffAt ℝ n (Δ_[h]^[m] f) x := by
  rw [show Δ_[h]^[m] f = fun y => ∑ k ∈ range (m + 1),
    ((-1 : ℤ) ^ (m - k) * m.choose k) • f (y + k • h) from
    funext fun y => fwdDiff_iter_eq_sum_shift h f m y]
  refine ContDiffAt.sum fun k hk => ?_
  exact (((hf k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).comp x
    (contDiffAt_id.add contDiffAt_const)).const_smul ((-1 : ℤ) ^ (m - k) * m.choose k))

omit [NormedSpace ℝ F] in
/-- An iterated difference along a line. -/
theorem fwdDiff_iter_line (f : E → F) (w x : E) (s : ℝ) (m : ℕ) :
    Δ_[s • w]^[m] f x = Δ_[s]^[m] (fun r : ℝ => f (x + r • w)) 0 := by
  simp [fwdDiff_iter_eq_sum_shift, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Iterated differences of a function of one variable are bounded by the derivative of the same
order. -/
theorem norm_fwdDiff_iter_le {s : ℝ} (hs : 0 ≤ s) (j : ℕ) {B : ℝ} (f : ℕ → ℝ → F) (x : ℝ)
    (hd : ∀ p < j, ∀ r ∈ Set.Icc x (x + j * s), HasDerivAt (f p) (f (p + 1) r) r)
    (hb : ∀ r ∈ Set.Icc x (x + j * s), ‖f j r‖ ≤ B) :
    ‖Δ_[s]^[j] (f 0) x‖ ≤ s ^ j * B := by
  induction j generalizing f B with
  | zero => simpa using hb x (by simp)
  | succ j ih =>
    push_cast at hd hb
    set g : ℕ → ℝ → F := fun p r => f p (r + s) - f p r
    have hsub : ∀ r ∈ Set.Icc x (x + j * s), r ∈ Set.Icc x (x + (j + 1) * s) ∧
        r + s ∈ Set.Icc x (x + (j + 1) * s) := fun r ⟨h1, h2⟩ =>
      ⟨⟨h1, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    refine ih g (fun p hp r hr => ?_) fun r hr => ?_
    · exact ((hd p (hp.trans (Nat.lt_succ_self j)) _ (hsub r hr).2).comp_add_const r s).sub
        (hd p (hp.trans (Nat.lt_succ_self j)) r (hsub r hr).1)
    · have hI : Set.Icc r (r + s) ⊆ Set.Icc x (x + (j + 1) * s) :=
        Set.Icc_subset_Icc (hsub r hr).1.1 (hsub r hr).2.2
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f j) (f' := f (j + 1))
        (fun u hu => (hd j (Nat.lt_succ_self j) u (hI hu)).hasDerivWithinAt)
        (fun u hu => hb u (hI hu)) (convex_Icc _ _) (left_mem_Icc.2 (by linarith))
        (right_mem_Icc.2 (by linarith))
      simpa [g, abs_of_nonneg hs, mul_comm] using this

/-- **The approximation**: an iterated difference is the power of the step times the derivative, up
to the next power times the next derivative. -/
theorem norm_fwdDiff_iter_sub_le {s : ℝ} (hs : 0 ≤ s) (j : ℕ) {B : ℝ} (f : ℕ → ℝ → F) (x : ℝ)
    (hd : ∀ p ≤ j, ∀ r ∈ Set.Icc x (x + j * s), HasDerivAt (f p) (f (p + 1) r) r)
    (hb : ∀ r ∈ Set.Icc x (x + j * s), ‖f (j + 1) r‖ ≤ B) :
    ‖Δ_[s]^[j] (f 0) x - s ^ j • f j x‖ ≤ j * (s ^ (j + 1) * B) := by
  induction j generalizing f B with
  | zero => simp
  | succ j ih =>
    push_cast at hd hb ⊢
    set g : ℕ → ℝ → F := fun p r => f p (r + s) - f p r
    have hsub : ∀ r ∈ Set.Icc x (x + j * s), r ∈ Set.Icc x (x + (j + 1) * s) ∧
        r + s ∈ Set.Icc x (x + (j + 1) * s) := fun r ⟨h1, h2⟩ =>
      ⟨⟨h1, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩
    have hB : 0 ≤ B := (norm_nonneg _).trans (hb x ⟨le_rfl, by nlinarith⟩)
    have h1 := ih (B := s * B) g (fun p hp r hr => ((hd p (hp.trans (Nat.le_succ j)) _
      (hsub r hr).2).comp_add_const r s).sub (hd p (hp.trans (Nat.le_succ j)) r (hsub r hr).1))
      fun r hr => by
        have hI : Set.Icc r (r + s) ⊆ Set.Icc x (x + (j + 1) * s) :=
          Set.Icc_subset_Icc (hsub r hr).1.1 (hsub r hr).2.2
        have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f (j + 1))
          (f' := f (j + 1 + 1)) (fun u hu => (hd (j + 1) le_rfl u (hI hu)).hasDerivWithinAt)
          (fun u hu => hb u (hI hu)) (convex_Icc _ _) (left_mem_Icc.2 (by linarith))
          (right_mem_Icc.2 (by linarith))
        simpa [g, abs_of_nonneg hs, mul_comm] using this
    have hI : Set.Icc x (x + s) ⊆ Set.Icc x (x + (j + 1) * s) :=
      Set.Icc_subset_Icc le_rfl (by nlinarith)
    have h2 : ‖g j x - s • f (j + 1) x‖ ≤ s * B * s := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => f j u - (u - x) • f (j + 1) x) (f' := fun u => f (j + 1) u - f (j + 1) x)
        (C := s * B) (s := Set.Icc x (x + s))
        (fun u hu => (((hd j (Nat.le_succ j) u (hI hu)).sub
          (((hasDerivAt_id u).sub_const x).smul_const (f (j + 1) x))).congr_deriv
            (by simp)).hasDerivWithinAt)
        (fun u hu => by
          have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f (j + 1))
            (f' := f (j + 1 + 1)) (C := B)
            (fun v hv => (hd (j + 1) le_rfl v (hI hv)).hasDerivWithinAt)
            (fun v hv => hb v (hI hv)) (convex_Icc _ _) (left_mem_Icc.2 (by linarith)) hu
          refine this.trans ?_
          rw [mul_comm s]
          exact mul_le_mul_of_nonneg_left
            (by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]) hB)
        (convex_Icc _ _) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      simpa [g, abs_of_nonneg hs, sub_right_comm] using this
    have e : Δ_[s]^[j + 1] (f 0) x - s ^ (j + 1) • f (j + 1) x =
        (Δ_[s]^[j] (g 0) x - s ^ j • g j x) + s ^ j • (g j x - s • f (j + 1) x) := by
      rw [Function.iterate_succ_apply, show g 0 = Δ_[s] (f 0) from rfl, pow_succ]
      module
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 (le_of_eq_of_le (norm_smul _ _)
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))).trans_eq ?_)
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hs]
    ring

/-- **Interpolation**: a difference at distance `t S` and the first derivative times `S` are
bounded, by a multiple of `t` and of `1`, by values at multiples of `S` and `S ^ M` times a
derivative of order `M`. -/
theorem exists_norm_sub_le_sum (M : ℕ) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℕ → ℝ → F) (S B : ℝ), 0 < S →
      (∀ p < M, ∀ r ∈ Set.Icc 0 (M * S), HasDerivAt (f p) (f (p + 1) r) r) →
      (∀ r ∈ Set.Icc 0 (M * S), ‖f M r‖ ≤ B) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f 0 (t * S) - f 0 0‖ ≤
        C * t * ((∑ i ∈ range M, ‖f 0 (i * S)‖) + S ^ M * B)) ∧
      S * ‖f 1 0‖ ≤ C * ((∑ i ∈ range M, ‖f 0 (i * S)‖) + S ^ M * B) := by
  set v : ℕ → ℝ := fun i => (i : ℝ)
  have hv : Set.InjOn v (range M : Finset ℕ) := Nat.cast_injective.injOn
  set l : ℕ → ℝ[X] := fun i => Lagrange.basis (range M) v i
  set d : ℕ → ℝ → ℝ := fun i t => (l i).eval t - (l i).eval 0
  have hrep : ∀ p < M, ∀ t : ℝ, ∑ i ∈ range M, d i t * (i : ℝ) ^ p = t ^ p - 0 ^ p := by
    intro p hp t
    have hdeg : (Polynomial.X ^ p : ℝ[X]).degree < (range M).card := by
      rw [degree_X_pow, Finset.card_range]
      exact_mod_cast hp
    have h := Lagrange.eq_interpolate hv hdeg
    rw [Lagrange.interpolate_apply] at h
    have ht : ∀ u : ℝ, u ^ p = ∑ i ∈ range M, (i : ℝ) ^ p * (l i).eval u := fun u => by
      have := congrArg (Polynomial.eval u) h
      simpa [eval_finsetSum, v, l] using this
    rw [ht t, ht 0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbd : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |d i t| ≤ c * t := fun i => by
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (l i).divX.continuous.continuousOn
    refine ⟨max c 0, le_max_right _ _, fun t ht => ?_⟩
    have e : d i t = (l i).divX.eval t * t := by
      have := congrArg (fun q => Polynomial.eval t q) (divX_mul_X_add (l i))
      simp only [eval_add, eval_mul, eval_X, eval_C] at this
      simp only [d]
      rw [← coeff_zero_eq_eval_zero]
      linarith
    rw [e, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ((hc t ht).trans (le_max_left _ _)) ht.1
  choose c hc0 hc using hbd
  have hS0 : 0 ≤ ∑ i ∈ range M, c i * ((1 : ℝ) + (i : ℝ) ^ M) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (by positivity)
  set C := 1 + ∑ i ∈ range M, c i * ((1 : ℝ) + (i : ℝ) ^ M)
  refine ⟨C, by positivity, fun f S B hS hd hb => ?_⟩
  set T := (∑ i ∈ range M, ‖f 0 (i * S)‖) + S ^ M * B with hsum
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 ⟨le_rfl, by positivity⟩)
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f 0 (t * S) - f 0 0‖ ≤ C * t * T := by
    intro t ht
    set g : ℕ → ℝ → F := fun p r => t ^ p • f p (t * r) - (0 : ℝ) ^ p • f p 0 -
      ∑ i ∈ range M, (d i t * (i : ℝ) ^ p) • f p (i * r)
    have hmemt : ∀ r ∈ Set.Icc (0 : ℝ) S, t * r ∈ Set.Icc 0 (M * S) := fun r hr =>
      ⟨mul_nonneg ht.1 hr.1, (mul_le_mul ht.2 hr.2 hr.1 zero_le_one).trans (by
        rw [one_mul]
        exact le_mul_of_one_le_left hS.le (by exact_mod_cast (by omega : 1 ≤ M)))⟩
    have hmemi : ∀ i ∈ range M, ∀ r ∈ Set.Icc (0 : ℝ) S, (i : ℝ) * r ∈ Set.Icc 0 (M * S) :=
      fun i hi r hr => ⟨mul_nonneg (Nat.cast_nonneg i) hr.1,
        mul_le_mul (Nat.cast_le.2 (Finset.mem_range.1 hi).le) hr.2 hr.1 (Nat.cast_nonneg M)⟩
    have hg : ∀ p < M, ∀ r ∈ Set.Icc (0 : ℝ) S, HasDerivAt (g p) (g (p + 1) r) r := by
      intro p hp r hr
      have hm : ∀ {u : ℝ}, u * r ∈ Set.Icc (0 : ℝ) (M * S) →
          HasDerivAt (fun r => f p (u * r)) (u • f (p + 1) (u * r)) r := fun {u} hu => by
        simpa [Function.comp_def] using (hd p hp _ hu).scomp r ((hasDerivAt_id r).const_mul u)
      have := (((hm (hmemt r hr)).const_smul (t ^ p)).sub_const ((0 : ℝ) ^ p • f p 0)).sub
        (HasDerivAt.fun_sum (u := range M) fun i hi =>
          (hm (hmemi i hi r hr)).const_smul (d i t * (i : ℝ) ^ p))
      refine this.congr_deriv ?_
      simp [g, pow_succ, smul_smul, mul_assoc]
    have hgM : ∀ r ∈ Set.Icc (0 : ℝ) S, ‖g M r‖ ≤ C * t * B := fun r hr => by
      simp only [g, zero_pow (show M ≠ 0 by omega), zero_smul, sub_zero]
      refine (norm_sub_le _ _).trans ?_
      have e1 : ‖t ^ M • f M (t * r)‖ ≤ t * B := by
        rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_mul (pow_le_of_le_one ht.1 ht.2 (by omega)) (hb _ (hmemt r hr))
          (norm_nonneg _) ht.1
      have e2 : ‖∑ i ∈ range M, (d i t * (i : ℝ) ^ M) • f M (i * r)‖ ≤
          (∑ i ∈ range M, c i * ((1 : ℝ) + (i : ℝ) ^ M)) * t * B := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_smul, norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_natCast]
        refine mul_le_mul ?_ (hb _ (hmemi i hi r hr)) (norm_nonneg _) (by positivity [hc0 i, ht.1])
        calc |d i t| * (i : ℝ) ^ M ≤ c i * t * (1 + (i : ℝ) ^ M) :=
              mul_le_mul (hc i t ht) (le_add_of_nonneg_left zero_le_one) (by positivity)
                (mul_nonneg (hc0 i) ht.1)
          _ = _ := by ring
      refine (add_le_add e1 e2).trans_eq ?_
      simp only [C]
      ring
    have hg0 : ∀ p < M, g p 0 = 0 := fun p hp => by
      simp only [g, mul_zero, ← Finset.sum_smul, hrep p hp t, ← sub_smul, sub_self]
    have hdown : ∀ k ≤ M, ∀ r ∈ Set.Icc (0 : ℝ) S, ‖g (M - k) r‖ ≤ C * t * B * S ^ k := by
      intro k
      induction k with
      | zero => simpa using hgM
      | succ k ih =>
        intro hk r hr
        have hlt : M - (k + 1) < M := by omega
        have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g (M - (k + 1)))
          (f' := g (M - k)) (C := C * t * B * S ^ k)
          (fun u hu => by
            simpa [show M - (k + 1) + 1 = M - k by omega] using
              (hg _ hlt u hu).hasDerivWithinAt)
          (fun u hu => ih (by omega) u hu) (convex_Icc 0 S) (left_mem_Icc.2 hS.le) hr
        rw [hg0 _ hlt, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr.1] at this
        refine this.trans ((mul_le_mul_of_nonneg_left hr.2 ?_).trans_eq ?_)
        · have : 0 ≤ C := by positivity
          have := ht.1
          positivity
        · ring
    have h0 := hdown M le_rfl S (right_mem_Icc.2 hS.le)
    rw [Nat.sub_self] at h0
    have e : f 0 (t * S) - f 0 0 = g 0 S + ∑ i ∈ range M, d i t • f 0 (i * S) := by
      simp [g]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have e2 : ‖∑ i ∈ range M, d i t • f 0 (i * S)‖ ≤ C * t * ∑ i ∈ range M, ‖f 0 (i * S)‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((hc i t ht).trans ?_) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ ht.1
      refine le_trans (le_mul_of_one_le_right (hc0 i)
        (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (i : ℝ) ^ M))) ?_
      refine (Finset.single_le_sum (f := fun i => c i * ((1 : ℝ) + (i : ℝ) ^ M))
        (fun i _ => mul_nonneg (hc0 i) (by positivity)) hi).trans ?_
      simp [C]
    refine (add_le_add h0 e2).trans_eq ?_
    simp only [hsum]
    ring
  refine ⟨h1, ?_⟩
  have hder : HasDerivAt (fun t => f 0 (t * S)) (S • f 1 0) 0 := by
    have h0 : HasDerivAt (f 0) (f 1 0) (0 * S) := by
      simpa using hd 0 (by omega) 0 ⟨le_rfl, by positivity⟩
    simpa [Function.comp_def] using h0.scomp 0 ((hasDerivAt_id (0 : ℝ)).mul_const S)
  have hlim := ((hasDerivAt_iff_tendsto_slope_zero.1 hder).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))).norm
  simp only [zero_add, zero_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hS] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [abs_inv, abs_of_pos ht.1, inv_mul_le_iff₀ ht.1]
  exact (h1 t ⟨ht.1.le, ht.2⟩).trans_eq (by ring)

/-- The iterated derivative along a fixed vector. -/
abbrev dirIter (w : E) (p : ℕ) (f : E → F) : E → F :=
  NahmPole.tangentialDeriv (fun _ : Unit => w) (List.replicate p ()) f

/-- The iterated derivatives along a vector as derivatives along a line. -/
theorem hasDerivAt_dirIter {f : E → F} {w x : E} {r : ℝ} (hf : ContDiffAt ℝ ∞ f (x + r • w))
    (p : ℕ) : HasDerivAt (fun u : ℝ => dirIter w p f (x + u • w))
      (dirIter w (p + 1) f (x + r • w)) r := by
  have h1 : HasDerivAt (fun u : ℝ => x + u • w) w r := by
    simpa using ((hasDerivAt_id r).smul_const w).const_add x
  exact ((NahmPole.contDiffAt_tangentialDeriv hf _).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt r h1

end KapustinWitten.StatementNotions

end
