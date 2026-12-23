/-
The distance of slow functions of a normal plane from the modes.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCovariant
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatFibre
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowFrame

/-!
# The nearest mode

The mode that is nearest to a function of a normal plane is an integral over this plane, which does
not involve a frame. So it is smooth where the functions and the planes are.

## Main definition

* `SeibergWitten.VortexSurface.nearSpinor`: the spinor of the nearest mode.

## Main result

* `SeibergWitten.VortexSurface.exists_integral_norm_sub_modeValue_le`: the distance.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {κ : ℝ} {g : ℂ → ℝ} {ρ : ℝ}

/-- The modes are smooth functions of the point of the normal plane. -/
theorem contDiff_modeValue (hg : IsProfile κ g) (hρ : 0 < ρ) : ContDiff ℝ ∞
    fun p : ℂ × ℍ[ℝ] × ℍ[ℝ] => modeValue κ g ρ ‖p.1‖ p.2.1 p.2.2 := by
  have hT := hg.isVortex.contDiff_translationMode
  have h1 (i : Fin 2) : ContDiff ℝ ∞ fun z : ℂ =>
      translationMode κ (realConnection g) (profileSection g) (ρ * z) i :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp
      (hT.comp (contDiff_const.mul contDiff_id))
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℍ[ℝ] × ℍ[ℝ] => ρ • WithLp.toLp 2
      (-(translationMode κ (realConnection g) (profileSection g) (ρ * p.1) 0).im • p.2.1,
        (translationMode κ (realConnection g) (profileSection g) (ρ * p.1) 1).re • p.2.2) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp
      (((imCLM.contDiff.comp ((h1 0).comp contDiff_fst)).neg.smul contDiff_snd.fst).prodMk
        ((reCLM.contDiff.comp ((h1 1).comp contDiff_fst)).smul contDiff_snd.snd))).const_smul ρ
  convert h2 using 2 with p
  have hz : ‖(ρ * p.1 : ℂ)‖ = ρ * ‖p.1‖ := by simp [abs_of_pos hρ]
  simp only [modeValue, hg.translationMode_eq, hz]
  generalize √(κ / 2) * (1 - (ρ * ‖p.1‖ * Real.exp (g (ρ * ‖p.1‖ : ℝ))) ^ 2) = c
  generalize Real.exp (g (ρ * ‖p.1‖ : ℝ)) * (1 + (ρ * ‖p.1‖) ^ 2 * slope g (ρ * ‖p.1‖)) = d
  simp

theorem modeValue_add (r : ℝ) (q q' w w' : ℍ[ℝ]) : modeValue κ g ρ r (q + q') (w + w') =
    modeValue κ g ρ r q w + modeValue κ g ρ r q' w' := by
  refine pair_ext ?_ ?_
  · simp [modeValue]
  · simp [modeValue]

theorem modeValue_smul (r c : ℝ) (q w : ℍ[ℝ]) :
    modeValue κ g ρ r (c • q) (c • w) = c • modeValue κ g ρ r q w := by
  refine pair_ext ?_ ?_
  · simp [modeValue]
    module
  · simp [modeValue]
    module

/-- The spinor of the mode that is nearest to `U`, where `N` is the square of the length of the
modes and `F` is the one-form of a mode in terms of its spinor. The spinors of the modes anticommute
with `m` and `n`. -/
def nearSpinor (κ : ℝ) (g : ℂ → ℝ) (ρ N : ℝ) (m n : Fin 3 → ℝ) (F : ℍ[ℝ] → ℍ[ℝ])
    (U : ℂ → SpinorPair) : ℍ[ℝ] :=
  ∑ k, ((∫ z, ⟪modeValue κ g ρ ‖z‖ (F (betaPart m n (unit k))) (betaPart m n (unit k)), U z⟫) / N) •
    unit k

section Spinor

variable {m n : Fin 3 → ℝ} {w : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1) (hw : ‖w‖ = 1)
include hn hw

/-- Linear functions of the spinors of the modes. -/
private theorem sum_betaPart_smul_unit (hm : m ⬝ᵥ m = 1) (hmw : imQ m * w = -(w * imQ n))
    (L : ℍ[ℝ] →ₗ[ℝ] ℝ) :
    ∑ k, L (betaPart m n (unit k)) • unit k = L w • w + L (w * imQ n) • (w * imQ n) := by
  have hN : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  have h1 (y : ℍ[ℝ]) (hy : imQ m * y = -(y * imQ n)) :
      betaPart m n y = y ∧ imQ (-m) * y = y * imQ n := by
    have h2 : imQ (-m) = -imQ m := map_neg imQCLM m
    rw [betaPart, h2, neg_mul, hy, neg_neg, neg_mul, mul_assoc, hN, mul_neg_one, neg_neg]
    refine ⟨?_, rfl⟩
    module
  have h2 (x : ℍ[ℝ]) : betaPart m n x = ⟪w, x⟫ • w + ⟪w * imQ n, x⟫ • (w * imQ n) := by
    have h3 := eq_inner_smul_sub hn hw (h1 w hmw).2 (h1 _ (imQ_mul_betaPart (φ := x) hm hn)).2
    have h4 : imQ m * (w * imQ n) = -(w * imQ n * imQ n) := by rw [← mul_assoc, hmw, neg_mul]
    rw [h3, inner_mul_imQ, neg_smul, sub_neg_eq_add, real_inner_comm, real_inner_comm (w * imQ n),
      ← inner_betaPart, ← inner_betaPart, (h1 w hmw).1, (h1 _ h4).1]
  simp only [h2, map_add, map_smul, smul_eq_mul, add_smul, Finset.sum_add_distrib]
  have h1 (a : ℍ[ℝ]) : ∑ k, (⟪a, unit k⟫ * L a) • unit k = L a • a := by
    simp only [mul_comm _ (L a), mul_smul, ← Finset.smul_sum, real_inner_comm (unit _),
      sum_inner_unit_smul]
  rw [h1, h1]

/-- The length of a spinor in terms of a frame. -/
private theorem norm_smul_add_smul_sq (a b : ℝ) :
    ‖a • w + b • (w * imQ n)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 := inner_mul_imQ n w w
  rw [real_inner_comm] at h2
  have h3 : ⟪w, w * imQ n⟫ = 0 := by linarith
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_mul _ (imQ n), norm_imQ hn, hw,
    real_inner_smul_left, real_inner_smul_right, h3]
  simp

end Spinor

/-- **The distance from the nearest mode** in a normal plane. -/
theorem exists_integral_norm_sub_modeValue_le (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ {v n m : Fin 3 → ℝ} {τ ν w a : ℍ[ℝ]} (h : IsFlatFrame v n τ ν w)
      {s : ℝ}, s = 1 ∨ s = -1 → ‖a‖ = 1 → m ⬝ᵥ m = 1 → imQ m * a = -(a * imQ n) →
      ∀ {F : ℍ[ℝ] → ℍ[ℝ]}, IsLinearMap ℝ F → ∀ {ρ : ℝ}, 0 < ρ →
      (∀ c z : ℂ, modeValue κ g ρ ‖z‖ (F (c.re • a + c.im • (a * imQ n)))
        (c.re • a + c.im • (a * imQ n)) = h.halfIsometry s (WithLp.toLp 2 ((ρ * conj c) •
          translationMode κ (realConnection g) (profileSection g) (ρ * z), 0))) →
      ∀ {U : ℂ → SpinorPair}, ContDiff ℝ ∞ U → HasCompactSupport U →
      ∀ {W : ℍ[ℝ]}, nearSpinor κ g ρ N m n F U = W →
        (∃ c : ℂ, W = c.re • a + c.im • (a * imQ n)) ∧
        N * ‖W‖ ^ 2 ≤ ∫ z, ‖U z‖ ^ 2 ∧
        Integrable (fun z => ‖U z - modeValue κ g ρ ‖z‖ (F W) W‖ ^ 2) ∧
        ρ ^ 2 * ∫ z, ‖U z - modeValue κ g ρ ‖z‖ (F W) W‖ ^ 2 ≤
          C * ∫ z, (‖((h.halfIsometry (-s)).symm (flatHessian s v n τ ν (flatForm g ρ v ν)
            (flatSpinor κ g ρ n w) (fun _ => U) 0 z)).snd‖ ^ 2 +
              ρ ^ 2 * ‖((h.halfIsometry s).symm (U z)).snd‖ ^ 2) := by
  obtain ⟨C, N, hC, hN, hle⟩ := exists_integral_norm_sub_halfIsometry_le hg hκ
  refine ⟨C, N, hC, hN,
    fun {v n m τ ν w a} h {s} hs ha hm hma {F} hF {ρ} hρ hM {U} hU hUc {W} hW => ?_⟩
  have hi (x : ℍ[ℝ]) : Integrable fun z => ⟪modeValue κ g ρ ‖z‖ (F x) x, U z⟫ :=
    (((contDiff_modeValue hg hρ).continuous.comp (continuous_id.prodMk
      (continuous_const (y := (F x, x))))).inner hU.continuous).integrable_of_hasCompactSupport
        (hUc.mono fun z hz h0 => hz (by simp [h0]))
  let L : ℍ[ℝ] →ₗ[ℝ] ℝ :=
    { toFun := fun x => (∫ z, ⟪modeValue κ g ρ ‖z‖ (F x) x, U z⟫) / N
      map_add' := fun x y => by
        simp only [hF.map_add, modeValue_add, inner_add_left]
        rw [integral_add (hi x) (hi y), add_div]
      map_smul' := fun c x => by
        simp only [hF.map_smul, modeValue_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, mul_div_assoc] }
  have hW1 : W = L a • a + L (a * imQ n) • (a * imQ n) := by
    rw [← hW, ← sum_betaPart_smul_unit h.spinorDirection ha hm hma]
    rfl
  obtain ⟨h1, h2, h3⟩ := hle h hs hρ hM hU hUc (c := ⟨L a, L (a * imQ n)⟩) (by
    simp only [one_re, one_im, I_re, I_im, one_smul, zero_smul, add_zero, zero_add]
    rfl)
  simp only [← hW1] at h2 h3
  refine ⟨⟨⟨L a, L (a * imQ n)⟩, hW1⟩, ?_, h2, h3⟩
  rw [hW1, norm_smul_add_smul_sq h.spinorDirection ha]
  refine Eq.trans_le ?_ h1
  rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]

end SeibergWitten.VortexSurface
