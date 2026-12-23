/-
Weak solutions of the linearised vortex equation.
-/
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.SeibergWitten.PlaneVortex.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Weak solutions of the linearised vortex equation

The linearised vortex equation is a system of Dirac type on the plane, so its square integrable weak
solutions are smooth.

## Main results

* `SeibergWitten.PlaneVortex.exists_contDiff_of_weak`: weak solutions are smooth.
-/

open Complex MeasureTheory Metric Set StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

/-- A function that is almost everywhere equal to a smooth one on every ball about the origin is
almost everywhere equal to a smooth one. -/
theorem exists_contDiff_ae_eq_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E → F}
    (h : ∀ n : ℕ, ∃ u, ContDiffOn ℝ ∞ u (ball 0 n) ∧ w =ᵐ[μ.restrict (ball 0 n)] u) :
    ∃ u, ContDiff ℝ ∞ u ∧ w =ᵐ[μ] u := by
  choose u hu hwu using h
  have hlt : ∀ z : E, z ∈ ball (0 : E) (⌊‖z‖⌋₊ + 1 : ℕ) := fun z => by
    rw [mem_ball_zero_iff]
    exact_mod_cast Nat.lt_floor_add_one ‖z‖
  -- the functions agree where both are smooth
  have he : ∀ {m n : ℕ}, m ≤ n → EqOn (u m) (u n) (ball 0 m) := fun {m n} hmn => by
    have hs : ball (0 : E) m ⊆ ball 0 n := ball_subset_ball (by exact_mod_cast hmn)
    exact Measure.eqOn_open_of_ae_eq ((hwu m).symm.trans (ae_restrict_of_ae_restrict_of_subset hs
      (hwu n))) isOpen_ball (hu m).continuousOn ((hu n).continuousOn.mono hs)
  set v : E → F := fun z => u (⌊‖z‖⌋₊ + 1) z
  have hv : ∀ n : ℕ, EqOn v (u n) (ball 0 n) := fun n z hz => by
    refine he ?_ (hlt z)
    rw [mem_ball_zero_iff] at hz
    exact (Nat.floor_lt (norm_nonneg z)).2 hz
  refine ⟨v, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · refine ((hu _).contDiffAt (isOpen_ball.mem_nhds (hlt z))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (hlt z)] with y hy using hv _ hy
  · have hall : ∀ᵐ z ∂μ, ∀ n : ℕ, z ∈ ball (0 : E) n → w z = u n z :=
      ae_all_iff.2 fun n => (ae_restrict_iff' isOpen_ball.measurableSet).1 (hwu n)
    filter_upwards [hall] with z hz using hz _ (hlt z)

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ}

/-- The map of pairs with given entries. -/
def pairMatrix (A : Fin 2 → Fin 2 → ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of A)).restrictScalars ℝ

/-- The components of the image. -/
theorem pairMatrix_apply (A : Fin 2 → Fin 2 → ℂ) (p : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    pairMatrix A p i = A i 0 * p 0 + A i 1 * p 1 := by
  simp [pairMatrix, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Maps of pairs with smooth entries are smooth. -/
theorem contDiff_pairMatrix {A : ℂ → Fin 2 → Fin 2 → ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun z => A z i j) :
    ContDiff ℝ ∞ fun z => pairMatrix (A z) := by
  refine contDiff_clm_apply_iff.2 fun p => (contDiff_piLp 2).2 fun i => ?_
  simp only [pairMatrix_apply]
  exact ((hA i 0).mul contDiff_const).add ((hA i 1).mul contDiff_const)

/-- The real derivative of a component. -/
theorem fderiv_coordinate {y : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ} (hy : DifferentiableAt ℝ y z)
    (i : Fin 2) (v : ℂ) : fderiv ℝ (fun w => y w i) z v = fderiv ℝ y z v i := by
  have h := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp z hy.hasFDerivAt).fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h

/-- The formal adjoint in the notation of first order systems. -/
theorem re_inner_adjointLinearised {y : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (p : EuclideanSpace ℂ (Fin 2)) :
    (inner ℂ p (adjointLinearised κ q α y z)).re =
      -(⟪fderiv ℝ y z 1, p⟫ + ⟪fderiv ℝ y z I, pairMatrix ![![-I, 0], ![0, I]] p⟫) +
        ⟪y z, pairMatrix ![![0, I * √(2 * κ) * conj (α z)],
          ![-(I * √(2 * κ) * α z), -(I * q z)]] p⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, adjointLinearised, pairMatrix_apply, wirtingerBar,
    del, wirtinger, fderiv_coordinate hy, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize fderiv ℝ y z 1 = a
  generalize fderiv ℝ y z I = b
  simp only [RCLike.inner_apply, Complex.inner, add_re, mul_re, sub_re, neg_re, add_im, mul_im,
    sub_im, neg_im, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im, zero_re, zero_im,
    div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat]
  ring

/-- The pairing of square integrable functions is integrable. -/
theorem integrable_inner {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : MemLp x 2) (hy : MemLp y 2) :
    Integrable fun z => inner ℂ (x z) (y z) :=
  (L2.integrable_inner (𝕜 := ℂ) (hx.toLp x) (hy.toLp y)).congr (by
    filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with z h1 h2
    rw [h1, h2])

/-- The pairing of a continuous function and one with compact support is integrable. -/
theorem integrable_inner_test {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : Continuous x)
    (hy : Continuous y) (hs : HasCompactSupport y) : Integrable fun z => inner ℂ (x z) (y z) :=
  (hx.inner hy).integrable_of_hasCompactSupport (hs.mono fun w hw hn => hw (by simp [hn]))

/-- A smooth function that is orthogonal to all test functions vanishes. -/
theorem eq_zero_of_integral_inner {g : ℂ → EuclideanSpace ℂ (Fin 2)} (hg : ContDiff ℝ ∞ g)
    (h : ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y → HasCompactSupport y →
      ∫ z, inner ℂ (g z) (y z) = 0) (z : ℂ) : g z = 0 := by
  by_contra hz
  obtain ⟨χ, hχ, hχs, -, hχr, W, hW, hzW, hW1⟩ := DiracSystem.exists_cutoff
    (isCompact_singleton (x := z)) isOpen_univ (subset_univ _)
  have h1 := h (fun w => χ w • g w) (hχ.smul hg) hχs.smul_right
  have h2 : ∀ w, inner ℂ (g w) (χ w • g w) = ((χ w * ‖g w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [h2] at h1
  have hc : Continuous fun w => χ w * ‖g w‖ ^ 2 := hχ.continuous.mul (hg.continuous.norm.pow 2)
  have h3 := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := z)
    (hχs.mul_right) (fun w => mul_nonneg (hχr w).1 (sq_nonneg _)) (by
      rw [hW1 z (hzW rfl), one_mul]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hz))
  exact h3.ne' (by exact_mod_cast h1)

/-- **Weak solutions of the linearised vortex equation are smooth.** -/
theorem exists_contDiff_of_weak (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    {x f : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : MemLp x 2) (hf : ContDiff ℝ ∞ f)
    (h : ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y → HasCompactSupport y →
      ∫ z, inner ℂ (x z) (adjointLinearised κ q α y z) = ∫ z, inner ℂ (f z) (y z)) :
    ∃ x', ContDiff ℝ ∞ x' ∧ x =ᵐ[volume] x' ∧ ∀ z, linearised κ q α x' z = f z := by
  set b : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) := fun z =>
    pairMatrix ![![0, I * √(2 * κ) * conj (α z)], ![-(I * √(2 * κ) * α z), -(I * q z)]]
  have hb : ContDiff ℝ ∞ b := contDiff_pairMatrix fun i j => by
    fin_cases i <;> fin_cases j
    · exact contDiff_const
    · exact contDiff_const.mul (conjCLE.contDiff.comp hα)
    · exact (contDiff_const.mul hα).neg
    · exact (contDiff_const.mul hq).neg
  have hsys : ∀ n : ℕ, ∃ u, ContDiffOn ℝ ∞ u (ball 0 n) ∧
      x =ᵐ[volume.restrict (ball 0 n)] u := fun n => by
    refine DiracSystem.exists_contDiffOn_ae_eq_of_weak_eq (μ := volume) basisOneI isOpen_ball
      ((isCompact_closedBall 0 n).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (a := ![fun _ => ContinuousLinearMap.id ℝ _, fun _ => pairMatrix ![![-I, 0], ![0, I]]])
      (fun i => by fin_cases i <;> exact contDiffOn_const)
      (G := fun i j _ => if i = j then 1 else 0) (fun i j => contDiffOn_const)
      (fun i j z _ p p' => ?_) (fun z _ p hp => ?_)
      hb.contDiffOn hf.contDiffOn hx fun y hy hys _ => ?_
    · fin_cases i <;> fin_cases j <;>
        simp [PiLp.inner_apply, pairMatrix_apply, Complex.inner] <;> ring
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
      exact Finset.sum_pos' (fun i _ => real_inner_self_nonneg) ⟨i, Finset.mem_univ i,
        real_inner_self_pos.2 hi⟩
    · have hd : ∀ v, Continuous fun z => fderiv ℝ y z v := fun v =>
        (hy.continuous_fderiv (by simp)).clm_apply continuous_const
      have h1 : Integrable fun z => ⟪fderiv ℝ y z 1, x z⟫ :=
        DiracSystem.integrable_inner_test (hd 1) (hys.fderiv_apply ℝ 1) hx
      have h2 : Integrable fun z => ⟪fderiv ℝ y z I, pairMatrix ![![-I, 0], ![0, I]] (x z)⟫ :=
        DiracSystem.integrable_inner_test (hd I) (hys.fderiv_apply ℝ I)
          ((pairMatrix ![![-I, 0], ![0, I]]).comp_memLp' hx)
      have h3 : Integrable fun z => ⟪y z, b z (x z)⟫ := by
        obtain ⟨χ, hχ, hχs, hχy, -⟩ := DiracSystem.exists_transpose (a := b) hb hy hys
        simpa only [hχy] using DiracSystem.integrable_inner_test hχ.continuous hχs hx
      have hL := (contDiff_adjointLinearised (κ := κ) hq hα
        hy).continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (hasCompactSupport_adjointLinearised (κ := κ) (q := q) (α := α) hys)
      have h4 : ∫ z, (inner ℂ (x z) (adjointLinearised κ q α y z)).re = ∫ z, ⟪f z, y z⟫ :=
        (integral_re (𝕜 := ℂ) (integrable_inner hx hL)).trans ((congrArg re (h y hy hys)).trans
          (integral_re (𝕜 := ℂ) (integrable_inner_test hf.continuous hy.continuous hys)).symm)
      simp only [real_inner_comm (y _)] at h4
      rw [← h4]
      simp only [re_inner_adjointLinearised (hy.differentiable (by simp) _)]
      refine Eq.trans ?_ (integral_add (h1.add h2).neg h3).symm
      rw [integral_neg', integral_add' h1 h2]
      simp [Fin.sum_univ_two]
  obtain ⟨u, hu, hxu⟩ := exists_contDiff_ae_eq_of_ball hsys
  refine ⟨u, hu, hxu, fun z => sub_eq_zero.1 (eq_zero_of_integral_inner (g := fun z =>
    linearised κ q α u z - f z) ((contDiff_linearised hq hα hu).sub hf) (fun y hy hys => ?_) z)⟩
  simp only [inner_sub_left]
  rw [integral_sub, integral_inner_linearised hq hα hu hy (.inr hys), ← h y hy hys, sub_eq_zero]
  · refine integral_congr_ae ?_
    filter_upwards [hxu] with w hw
    rw [hw]
  · exact integrable_inner_test (contDiff_linearised hq hα hu).continuous hy.continuous hys
  · exact integrable_inner_test hf.continuous hy.continuous hys

end SeibergWitten.PlaneVortex
