/-
Minimisers of coercive periodic sums of squares, and estimates for the phase of a spinor.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# Tools for fixing the gauge

A continuous non-negative function of the value of a compact map plus the square of the norm of an
affine map attains its infimum, if the two maps together bound the norm and every vector can be
moved, without raising the sum, to one bounded by the affine map.  The phase `exp (-i t)` of a
spinor is Lipschitz in `t` and agrees with its linearisation to second order.

## Main results

* `SeibergWitten.Cylinder.exists_forall_add_norm_sq_le`: the minimiser.
* `SeibergWitten.Cylinder.norm_phase_sub_le`: the phase is Lipschitz.
* `SeibergWitten.Cylinder.norm_phase_sub_linear_le`: its linearisation.
-/

open Set Filter Quaternion
open scoped Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten.Cylinder

/-- **A minimiser.**  Midpoints of a minimising sequence show that it converges, after the
compact map has been made to converge along a subsequence. -/
theorem exists_forall_add_norm_sq_le {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {K : X →L[ℝ] Y} (hK : IsCompactOperator K) {A : X →L[ℝ] W} {b : W}
    {S : Y → ℝ} (hS : Continuous S) (hS0 : ∀ y, 0 ≤ S y) {C C' : ℝ} (hC' : 0 ≤ C')
    (hest : ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖K x‖))
    (hnorm : ∀ x, ∃ x', A x' = A x ∧ S (K x') ≤ S (K x) ∧ ‖x'‖ ≤ C' * (1 + ‖A x‖)) :
    ∃ x, ∀ y, S (K x) + ‖A x + b‖ ^ 2 ≤ S (K y) + ‖A y + b‖ ^ 2 := by
  set F : X → ℝ := fun x => S (K x) + ‖A x + b‖ ^ 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => add_nonneg (hS0 _) (sq_nonneg _)
  set d := ⨅ x, F x
  have hd : ∀ x, d ≤ F x := fun x => ciInf_le ⟨0, forall_mem_range.2 hF0⟩ x
  choose x hx using fun n : ℕ => exists_lt_of_ciInf_lt
    (lt_add_of_pos_right d (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
  choose x' hA' hS' hx' using fun n => hnorm (x n)
  have hF' : ∀ n, F (x' n) ≤ d + 1 / (n + 1) := fun n =>
    (add_le_add (hS' n) (le_of_eq (by rw [hA' n]))).trans (hx n).le
  have hAb : ∀ n, ‖A (x' n)‖ ≤ Real.sqrt (d + 1) + ‖b‖ := fun n => by
    have h1 : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ‖A (x' n) + b‖ ≤ Real.sqrt (d + 1) := Real.le_sqrt_of_sq_le
      ((le_add_of_nonneg_left (hS0 _)).trans ((hF' n).trans (by linarith)))
    linarith [norm_le_norm_add_norm_sub' (A (x' n)) (-b), norm_neg b,
      show ‖A (x' n) - -b‖ = ‖A (x' n) + b‖ by rw [sub_neg_eq_add]]
  have hbd : ∀ n, ‖x' n‖ ≤ C' * (1 + (Real.sqrt (d + 1) + ‖b‖)) := fun n => by
    refine (hx' n).trans (mul_le_mul_of_nonneg_left ?_ hC')
    linarith [hAb n, congrArg norm (hA' n)]
  obtain ⟨B, hB, hKB⟩ :=
    hK.image_closedBall_subset_compact (C' * (1 + (Real.sqrt (d + 1) + ‖b‖)))
  obtain ⟨y₀, -, φ, hφ, hy₀⟩ := hB.tendsto_subseq (x := fun n => K (x' n)) fun n =>
    hKB ⟨x' n, mem_closedBall_zero_iff.2 (hbd n), rfl⟩
  set z : ℕ → X := fun n => x' (φ n)
  have hdist : ∀ m n, ‖A (z m) - A (z n)‖ ^ 2 ≤ 2 * (F (z m) - d) + 2 * (F (z n) - d)
      + (4 * S ((1 / 2 : ℝ) • (K (z m) + K (z n))) - 2 * S (K (z m)) - 2 * S (K (z n))) :=
    fun m n => by
    have h := hd ((1 / 2 : ℝ) • (z m + z n))
    have e1 : A ((1 / 2 : ℝ) • (z m + z n)) + b =
        (1 / 2 : ℝ) • ((A (z m) + b) + (A (z n) + b)) := by
      simp only [map_smul, map_add]
      module
    have hp := parallelogram_law_with_norm ℝ (A (z m) + b) (A (z n) + b)
    simp only [add_sub_add_right_eq_sub] at hp
    simp only [F] at h ⊢
    rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, map_smul, map_add] at h
    linarith
  have hlim : Tendsto (fun p : ℕ × ℕ => 2 * (F (z p.1) - d) + 2 * (F (z p.2) - d)
      + (4 * S ((1 / 2 : ℝ) • (K (z p.1) + K (z p.2))) - 2 * S (K (z p.1)) - 2 * S (K (z p.2))))
      atTop (𝓝 0) := by
    have hFz : Tendsto (fun n => F (z n) - d) atTop (𝓝 0) :=
      squeeze_zero (fun n => sub_nonneg.2 (hd _))
        (fun n => show F (z n) - d ≤ 1 / ((φ n : ℝ) + 1) by linarith [hF' (φ n)])
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have hmid : Tendsto (fun p : ℕ × ℕ => S ((1 / 2 : ℝ) • (K (z p.1) + K (z p.2)))) atTop
        (𝓝 (S y₀)) := by
      have h := (hS.tendsto _).comp (((hy₀.comp hfst).add (hy₀.comp hsnd)).const_smul (1 / 2 : ℝ))
      rwa [← two_smul ℝ y₀, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
    have hS1 := (hS.tendsto _).comp hy₀
    have h := (((hFz.comp hfst).const_mul 2).add ((hFz.comp hsnd).const_mul 2)).add
      (((hmid.const_mul 4).sub ((hS1.comp hfst).const_mul 2)).sub ((hS1.comp hsnd).const_mul 2))
    simpa [show 4 * S y₀ - 2 * S y₀ - 2 * S y₀ = 0 by ring] using h
  have hcau : CauchySeq z := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    have hA : Tendsto (fun p : ℕ × ℕ => ‖A (z p.1) - A (z p.2)‖) atTop (𝓝 0) := by
      have h := squeeze_zero (fun p : ℕ × ℕ => sq_nonneg _) (fun p => hdist p.1 p.2) hlim
      simpa [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
    have hKc : Tendsto (fun p : ℕ × ℕ => dist (K (z p.1)) (K (z p.2))) atTop (𝓝 0) :=
      cauchySeq_iff_tendsto_dist_atTop_0.1 hy₀.cauchySeq
    refine squeeze_zero (fun p => dist_nonneg) (fun p => ?_)
      (by simpa using (hA.add hKc).const_mul C)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact hest _
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨w, fun y => le_trans ?_ (hd y)⟩
  refine le_of_tendsto_of_tendsto' (b := atTop)
    (((hS.comp K.continuous).add ((A.continuous.add continuous_const).norm.pow 2)).tendsto w |>.comp
      hw) (g := fun n => d + 1 / ((φ n : ℕ) + 1 : ℝ)) ?_ fun n => hF' (φ n)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add d

variable {n : Fin 3 → ℝ}

/-- For a unit vector, multiplication of a spinor by a complex number scales the norm by its
modulus. -/
theorem norm_spinorSMul_eq (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (z : ℂ) (ψ : ℍ[ℝ]) :
    ‖spinorSMul n z ψ‖ = ‖z‖ * ‖ψ‖ := by
  have hq : ‖((z.re : ℍ[ℝ]) - z.im • imQ n)‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination z.im ^ 2 * hn
  rw [spinorSMul, norm_mul, hq, mul_comm]

/-- The complex structure is linear in the complex number. -/
theorem spinorSMul_sub_left (n : Fin 3 → ℝ) (z w : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n (z - w) ψ = spinorSMul n z ψ - spinorSMul n w ψ := by
  simp only [spinorSMul, Complex.sub_re, Complex.sub_im, sub_smul, ← mul_sub]
  congr 1
  push_cast
  abel

/-- The phase of a spinor is continuous in the direction, the angle and the spinor. -/
theorem continuous_phase : Continuous fun p : (Fin 3 → ℝ) × ℝ × ℍ[ℝ] =>
    spinorSMul p.1 (Complex.exp (-(p.2.1 * Complex.I))) p.2.2 := by
  have hi : Continuous fun p : (Fin 3 → ℝ) × ℝ × ℍ[ℝ] => imQ p.1 :=
    continuous_imQ.comp continuous_fst
  have hz : Continuous fun p : (Fin 3 → ℝ) × ℝ × ℍ[ℝ] => Complex.exp (-(p.2.1 * Complex.I)) := by
    fun_prop
  exact (continuous_snd.comp continuous_snd).mul
    ((Quaternion.continuous_coe.comp (Complex.continuous_re.comp hz)).sub
      ((Complex.continuous_im.comp hz).smul hi))

/-- **The phase is Lipschitz.** -/
theorem norm_phase_sub_le (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (s t : ℝ) (ψ : ℍ[ℝ]) :
    ‖spinorSMul n (Complex.exp (-(s * Complex.I))) ψ -
        spinorSMul n (Complex.exp (-(t * Complex.I))) ψ‖ ≤ |s - t| * ‖ψ‖ := by
  rw [← spinorSMul_sub_left, norm_spinorSMul_eq hn]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h : Complex.exp (-(s * Complex.I)) - Complex.exp (-(t * Complex.I)) =
      Complex.exp (-(t * Complex.I)) * (Complex.exp (Complex.I * ((t - s : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, show ‖Complex.exp (-(t * Complex.I))‖ = 1 by simp [Complex.norm_exp], one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t - s)).trans_eq
    (by rw [Real.norm_eq_abs, abs_sub_comm])

/-- **The linearisation of the phase**: the derivative of the phase at `t` is right
multiplication of the rotated spinor by the direction. -/
theorem norm_phase_sub_linear_le (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (s t : ℝ) (ψ : ℍ[ℝ]) :
    ‖spinorSMul n (Complex.exp (-((t + s : ℝ) * Complex.I))) ψ -
        spinorSMul n (Complex.exp (-(t * Complex.I))) ψ -
        s • (spinorSMul n (Complex.exp (-(t * Complex.I))) ψ * imQ n)‖ ≤ 3 * s ^ 2 * ‖ψ‖ := by
  set a := Complex.exp (-(t * Complex.I))
  have hmul : s • (spinorSMul n a ψ * imQ n) = spinorSMul n (-(s * Complex.I) * a) ψ := by
    simp only [spinorSMul, mul_assoc, ← mul_smul_comm]
    congr 1
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · refine Or.inl ?_
      linear_combination a.im * hn
    all_goals ring
  rw [hmul, ← spinorSMul_sub_left, ← spinorSMul_sub_left, norm_spinorSMul_eq hn]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h : Complex.exp (-((t + s : ℝ) * Complex.I)) - a - -(s * Complex.I) * a =
      a * (Complex.exp (-(s * Complex.I)) - 1 - -(s * Complex.I)) := by
    simp only [a, mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul, show ‖a‖ = 1 by simp [a, Complex.norm_exp], one_mul]
  have hns : ‖-(s * Complex.I : ℂ)‖ = |s| := by simp
  rcases le_or_gt |s| 1 with hs | hs
  · refine (Complex.norm_exp_sub_one_sub_id_le (hns.le.trans hs)).trans ?_
    rw [hns, sq_abs]
    linarith [sq_nonneg s]
  · refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [hns, norm_one, show ‖Complex.exp (-(s * Complex.I))‖ = 1 by simp [Complex.norm_exp]]
    nlinarith [sq_abs s]

end SeibergWitten.Cylinder
