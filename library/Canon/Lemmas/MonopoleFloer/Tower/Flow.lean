/-
The linear flow of the Dirac operator at a reducible zero of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorGradient
import Canon.Lemmas.MonopoleFloer.Tower.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseSmooth

/-!
# The linear flow over a flat connection

The complex multiples of the eigenvectors of the Dirac operator at a flat connection are orthogonal
for different eigenvalues, and the operator multiplies them by the eigenvalue.  So the sums of them
with exponential factors solve the linear flow equation, and their coefficients are known.

## Main definition

* `MonopoleFloer.DiracBasis.line F n w`: the multiple of the `n`-th eigenvector by `w`.

## Main results

* `MonopoleFloer.DiracBasis.integral_inner_line`: the eigenvectors are orthogonal.
* `MonopoleFloer.DiracBasis.hasDerivAt_flow`: the linear flow equation.
* `MonopoleFloer.DiracBasis.integral_inner_line_flow`: the coefficients of the solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer.DiracBasis

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (F : DiracBasis he u q a)

/-- The multiple by `w` of the eigenvector with the number `n`. -/
def line (n : ℤ) (w : ℂ) : Y → ℍ[ℝ] := fun y =>
  spinorSMul (direction he u y) w (F.vector n y)

/-- The multiples are real linear in the number. -/
theorem line_eq (n : ℤ) (w : ℂ) : F.line n w = w.re • F.line n 1 + w.im • F.line n Complex.I :=
  funext fun y => by
    have h1 : spinorSMul (direction he u y) 1 (F.vector n y) = F.vector n y := by simp [spinorSMul]
    simp [line, h1, spinorSMul_re_add_im _ w]

/-- The multiple by the number one. -/
theorem line_one (n : ℤ) : F.line n 1 = F.vector n :=
  funext fun y => by simp [line, spinorSMul]

/-- The multiple by a real multiple of a number. -/
theorem line_smul (n : ℤ) (r : ℝ) (w : ℂ) : F.line n (r • w) = r • F.line n w := by
  rw [F.line_eq, F.line_eq n w, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  module

/-- A solution of the linear flow equation as a sum over the support. -/
theorem flow_eq (z : ℤ →₀ ℂ) (t : ℝ) :
    F.flow z t = ∑ n ∈ z.support, Real.exp (-(F.value n * t)) • F.line n (z n) :=
  funext fun y => by simp [flow, line, Finsupp.sum]

variable [T2Space Y] [CompactSpace Y] (h : HasOneZero he u q a)
include h

/-- The multiples of the eigenvectors are smooth. -/
theorem contMDiff_line (n : ℤ) (w : ℂ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (F.line n w) :=
  contMDiff_spinorSMul (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
    (g := fun _ => w) contMDiff_const (F.contMDiff_vector n)

/-- The Dirac operator multiplies the multiples of an eigenvector by the eigenvalue. -/
theorem reducibleDirac_line (n : ℤ) (w : ℂ) :
    reducibleDirac he u q a (F.line n w) = F.value n • F.line n w := by
  refine (reducibleDirac_spinorSMul h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
    (F.contMDiff_vector n) w).trans (funext fun y => ?_)
  rw [F.reducibleDirac_vector, Pi.smul_apply, SeibergWitten.spinorSMul_smul]
  rfl

/-- **The eigenvectors are orthogonal.** -/
theorem integral_inner_line (n m : ℤ) (w z : ℂ) :
    ∫ y, ⟪F.line n w y, F.line m z y⟫ ∂frameVolume e = if n = m then (conj w * z).re else 0 := by
  split_ifs with hnm
  · subst hnm
    have h1 (y : Y) : ⟪F.line n w y, F.line n z y⟫ = (conj w * z).re * ‖F.vector n y‖ ^ 2 := by
      have h2 := SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u
        (h.field_ne_zero y)) Complex.norm_I (F.vector n y)
      rw [line, line, spinorSMul_re_add_im, spinorSMul_re_add_im _ z]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_spinorSMul_I, real_inner_comm (F.vector n y), real_inner_self_eq_norm_sq, h2]
      simp
      ring
    simp_rw [h1, integral_const_mul, F.integral_norm_sq, mul_one]
  · have h1 := integral_inner_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
      (F.contMDiff_line h n w) (F.contMDiff_line h m z)
    rw [F.reducibleDirac_line h, F.reducibleDirac_line h] at h1
    simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, integral_const_mul] at h1
    have h2 := sub_eq_zero.2 h1
    rw [← sub_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (F.strictMono_value.injective.ne hnm))

/-- The solutions of the linear flow equation are smooth in the time and the point together. -/
theorem isSmoothFunctionFamily_flow (z : ℤ →₀ ℂ) : IsSmoothFunctionFamily (F.flow z) := by
  have h1 (n : ℤ) : IsSmoothFunctionFamily fun (t : ℝ) (y : Y) =>
      Real.exp (-(F.value n * t)) • F.line n (z n) y :=
    IsSmoothFunctionFamily.smul (f := fun t _ => Real.exp (-(F.value n * t)))
      ((contDiff_const.mul contDiff_id).neg.exp.contMDiff.comp contMDiff_fst)
      ((F.contMDiff_line h n (z n)).comp contMDiff_snd)
  exact (IsSmoothFunctionFamily.sum (s := z.support) h1).congr fun p => by
    rw [F.flow_eq, Finset.sum_apply]
    rfl

/-- The scalar products of the eigenvectors with a solution of the linear flow equation. -/
theorem integral_inner_line_flow (n : ℤ) (w : ℂ) (z : ℤ →₀ ℂ) (t : ℝ) :
    ∫ y, ⟪F.line n w y, F.flow z t y⟫ ∂frameVolume e =
      Real.exp (-(F.value n * t)) * (conj w * z n).re := by
  have h1 (k : ℤ) : Integrable (fun y => ⟪F.line n w y, F.line k (z k) y⟫) (frameVolume e) :=
    integrable_frameVolume he
      ((F.contMDiff_line h n w).continuous.inner (F.contMDiff_line h k (z k)).continuous)
  simp only [F.flow_eq, Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right]
  rw [integral_finsetSum _ fun k _ => (h1 k).const_mul _]
  simp only [integral_const_mul, F.integral_inner_line h, mul_ite, mul_zero, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Finsupp.notMem_support_iff.1 hn, mul_zero, Complex.zero_re, mul_zero]

/-- The scalar products of two solutions of the linear flow equation. -/
theorem integral_inner_flow (x z : ℤ →₀ ℂ) (s t : ℝ) :
    ∫ y, ⟪F.flow x s y, F.flow z t y⟫ ∂frameVolume e =
      ∑ n ∈ x.support, Real.exp (-(F.value n * s)) * (Real.exp (-(F.value n * t)) *
        (conj (x n) * z n).re) := by
  have h1 (k : ℤ) : Integrable (fun y => ⟪F.line k (x k) y, F.flow z t y⟫) (frameVolume e) :=
    integrable_frameVolume he ((F.contMDiff_line h k (x k)).continuous.inner
      ((F.isSmoothFunctionFamily_flow h z).contMDiff t).continuous)
  simp only [F.flow_eq x, Finset.sum_apply, Pi.smul_apply, sum_inner, real_inner_smul_left]
  rw [integral_finsetSum _ fun k _ => (h1 k).const_mul _]
  simp only [integral_const_mul, F.integral_inner_line_flow h]

/-- A solution of the linear flow equation with a coefficient vanishes at no time. -/
theorem integral_norm_sq_flow_pos {z : ℤ →₀ ℂ} (hz : z ≠ 0) (t : ℝ) :
    0 < ∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e := by
  simp_rw [← real_inner_self_eq_norm_sq, F.integral_inner_flow h]
  refine Finset.sum_pos (fun n hn => ?_) (Finsupp.support_nonempty_iff.2 hz)
  have h1 : 0 < (conj (z n) * z n).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (Finsupp.mem_support_iff.1 hn)
  positivity

/-- The Dirac operator on a solution of the linear flow equation. -/
theorem reducibleDirac_flow (z : ℤ →₀ ℂ) (t : ℝ) : reducibleDirac he u q a (F.flow z t) =
    ∑ n ∈ z.support, (F.value n * Real.exp (-(F.value n * t))) • F.line n (z n) := by
  have hc (c : ℝ) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c • φ) := (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
  have key (s : Finset ℤ) (c : ℤ → ℝ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ n ∈ s, c n • F.line n (z n)) ∧
        reducibleDirac he u q a (∑ n ∈ s, c n • F.line n (z n)) =
          ∑ n ∈ s, (F.value n * c n) • F.line n (z n) := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 := reducibleDirac_smul h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
        (F.contMDiff_line h 0 0) 0
      rw [zero_smul, zero_smul] at h1
      exact ⟨contMDiff_const, h1⟩
    | insert k s hk ih =>
      have h1 := F.contMDiff_line h k (z k)
      simp only [Finset.sum_insert hk]
      refine ⟨(hc _ h1).add ih.1, ?_⟩
      rw [reducibleDirac_add h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff (hc _ h1) ih.1,
        ih.2, reducibleDirac_smul h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff h1,
        F.reducibleDirac_line h, smul_smul, mul_comm]
  rw [F.flow_eq]
  exact (key _ _).2

/-- **The linear flow equation.** -/
theorem hasDerivAt_flow (z : ℤ →₀ ℂ) (t : ℝ) (y : Y) : HasDerivAt (fun s => F.flow z s y)
    (-reducibleDirac he u q a (F.flow z t) y) t := by
  have h1 (n : ℤ) : HasDerivAt (fun s => Real.exp (-(F.value n * s)) • F.line n (z n) y)
      (-((F.value n * Real.exp (-(F.value n * t))) • F.line n (z n) y)) t := by
    have h2 := (((hasDerivAt_id t).const_mul (F.value n)).neg.exp).smul_const (F.line n (z n) y)
    refine h2.congr_deriv ?_
    rw [← neg_smul]
    congr 1
    simp
    ring
  rw [F.reducibleDirac_flow h, Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun n _ => h1 n).congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [F.flow_eq, Finset.sum_apply, Pi.smul_apply]

end MonopoleFloer.DiracBasis
