/-
Covariant derivatives in a new gauge.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.FrameCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# A change of gauge

For a gauge `h` with inverse `k`, smooth on an open set, the covariant derivatives of `k f h` for
the connection `k A h + k dh` are the conjugates of those of `f` for `A`.

## Main results

* `KapustinWitten.StatementNotions.fderiv_conjugate`: the derivative of a conjugate.
* `KapustinWitten.StatementNotions.covIter_regauge`: the covariant derivatives.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {O : Set Coord} {h k : Coord → 𝔸}

/-- The derivative of an inverse gauge. -/
theorem fderiv_inverse_gauge (hO : IsOpen O) (hk : ContDiffOn ℝ ∞ k O) (hh : ContDiffOn ℝ ∞ h O)
    (hinv : ∀ z ∈ O, h z * k z = 1 ∧ k z * h z = 1) {z : Coord} (hz : z ∈ O) (v : Coord) :
    fderiv ℝ k z v = -(k z * fderiv ℝ h z v * k z) := by
  have hn := hO.mem_nhds hz
  have hkd := ((hk.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hhd := ((hh.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hkd.mul' hhd).congr_of_eventuallyEq
    (eventually_of_mem hn fun w hw => (hinv w hw).2.symm : (fun _ => (1 : 𝔸)) =ᶠ[𝓝 z] _)
  have h2 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const 1 z)) v
  simp only [add_apply, smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_apply] at h2
  have h3 := congrArg (· * k z) (eq_neg_of_add_eq_zero_right h2)
  simp only [mul_assoc, (hinv z hz).1, mul_one, neg_mul] at h3
  rw [h3, mul_assoc]

/-- The derivative of a conjugate. -/
theorem fderiv_conjugate (hO : IsOpen O) (hk : ContDiffOn ℝ ∞ k O) (hh : ContDiffOn ℝ ∞ h O)
    (hinv : ∀ z ∈ O, h z * k z = 1 ∧ k z * h z = 1) {f : Coord → 𝔸} {z : Coord} (hz : z ∈ O)
    (hf : DifferentiableAt ℝ f z) (v : Coord) :
    fderiv ℝ (fun w => k w * f w * h w) z v = k z * fderiv ℝ f z v * h z +
      (k z * f z * h z * (k z * fderiv ℝ h z v) - k z * fderiv ℝ h z v * (k z * f z * h z)) := by
  have hn := hO.mem_nhds hz
  have hkd := ((hk.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hhd := ((hh.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  rw [fderiv_fun_mul' (hkd.differentiableAt.fun_mul hf) hhd.differentiableAt,
    fderiv_fun_mul' hkd.differentiableAt hf]
  simp only [add_apply, smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, fderiv_inverse_gauge hO hk hh hinv hz v]
  have hX : ∀ X, h z * (k z * X) = X := fun X => by rw [← mul_assoc, (hinv z hz).1, one_mul]
  simp only [add_mul, neg_mul, mul_assoc, hX]
  abel

/-- **The covariant derivatives in the new gauge.** -/
theorem covIter_regauge (hO : IsOpen O) (hk : ContDiffOn ℝ ∞ k O) (hh : ContDiffOn ℝ ∞ h O)
    (hinv : ∀ z ∈ O, h z * k z = 1 ∧ k z * h z = 1)
    {E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A A' : Coord → Fin 4 → 𝔸}
    (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) O)
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z => A z a) O)
    (hA' : ∀ z ∈ O, ∀ a, A' z a = k z * A z a * h z + k z * frameDeriv E₀ a h z)
    {f : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f O) :
    ∀ l, EqOn (covIter E₀ A' l fun w => k w * f w * h w) (fun w => k w * covIter E₀ A l f w * h w) O
  | [] => fun _ _ => rfl
  | a :: l => fun z hz => by
    have ih := covIter_regauge hO hk hh hinv hE hA hA' hf l
    show covDeriv E₀ A' a _ z = k z * covDeriv E₀ A a (covIter E₀ A l f) z * h z
    rw [covDeriv_congr hO ih a hz]
    simp only [covDeriv, frameDeriv, hA' z hz a, fderiv_conjugate hO hk hh hinv hz
      (((contDiffOn_covIter hO hE hA hf l).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
    have hX : ∀ X, h z * (k z * X) = X := fun X => by rw [← mul_assoc, (hinv z hz).1, one_mul]
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, hX]
    abel

end KapustinWitten.StatementNotions

end
