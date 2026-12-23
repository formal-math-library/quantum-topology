/-
Pointwise estimates for the static equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.DecayWeight
import Canon.Lemmas.SeibergWitten.ZeroLine.LocalEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticMass

/-!
# Pointwise estimates for the static equations

Near a line of zeros of the perturbation take the linearised static equations at the solutions on
the planes, with any further small terms of order zero. We bound the value of a solution at a point
by the right side near this point: far away the right side may grow like a power of the distance in
units of the local scale.

The linear estimate of `ZeroLine.StaticEstimate` with a weight which decreases with the distance
from the point bounds the integral over the ball of the local scale about the point, and the local
estimate of `ZeroLine.LocalEstimate` then bounds the value.

## Main results

* `SeibergWitten.ZeroLine.exists_norm_le`: the bound for solutions of the size of the spinor.
* `SeibergWitten.ZeroLine.exists_norm_le_of_integrable`: solutions which do not grow too fast, for
  example square integrable ones.
-/

open Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.ZeroLine

/-- Even cut-off functions on the product of the line and the plane, with small derivatives. -/
private theorem exists_cutoff : ∃ (χ : ℕ → ℝ × ℂ → ℝ) (C : ℝ), 0 < C ∧ ∀ n : ℕ,
    ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ (∀ q, χ n q ∈ Set.Icc 0 1) ∧
      (∀ q, ‖q‖ ≤ n → χ n q = 1) ∧ (∀ q, ‖fderiv ℝ (χ n) q‖ ≤ C / (n + 1)) ∧
        ∀ t z, χ n (t, -z) = χ n (t, z) := by
  set f : ℝ × ℂ → ℝ := fun q => Real.smoothTransition (3 - (q.1 ^ 2 + ‖q.2‖ ^ 2)) with hf
  have h1 : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_fst.pow 2).add (contDiff_snd.norm_sq ℝ)))
  have h2 : HasCompactSupport f := by
    refine .intro (isCompact_closedBall 0 2) fun q hq => Real.smoothTransition.zero_of_nonpos ?_
    have h3 := norm_sub_sq_le 0 q
    rw [sub_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at h3
    rw [mem_closedBall_zero_iff, not_le] at hq
    nlinarith
  obtain ⟨C, hC⟩ := (h2.fderiv ℝ).exists_bound_of_continuous (h1.continuous_fderiv (by simp))
  have h3 (n : ℕ) : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  refine ⟨fun n q => f ((n + 1 : ℝ)⁻¹ • q), C + 1, by linarith [(norm_nonneg _).trans (hC 0)],
    fun n => ⟨h1.comp (contDiff_const_smul _), h2.comp_smul (h3 n).ne',
      fun q => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun q hq => ?_,
      fun q => ?_, fun t z => ?_⟩⟩
  · refine Real.smoothTransition.one_of_one_le ?_
    have h4 : ‖(n + 1 : ℝ)⁻¹ • q‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (h3 n).le, inv_mul_le_one₀ (by positivity)]
      linarith
    have h5 := (norm_fst_le ((n + 1 : ℝ)⁻¹ • q)).trans h4
    have h6 := (norm_snd_le ((n + 1 : ℝ)⁻¹ • q)).trans h4
    rw [Real.norm_eq_abs] at h5
    have h7 := sq_abs ((n + 1 : ℝ)⁻¹ • q).1
    nlinarith [abs_nonneg ((n + 1 : ℝ)⁻¹ • q).1, norm_nonneg ((n + 1 : ℝ)⁻¹ • q).2]
  · rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (h3 n).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hC _).trans (le_add_of_nonneg_right zero_le_one)) (h3 n).le
  · simp [hf]

/-- Integrals do not change under the half turn. -/
private theorem integral_comp_turn (f : ℝ × ℂ → ℝ) : ∫ q : ℝ × ℂ, f (q.1, -q.2) = ∫ q, f q := by
  have h1 : MeasurePreserving (Prod.map id Neg.neg) (volume : Measure (ℝ × ℂ)) volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact h1.integral_comp ((MeasurableEquiv.refl ℝ).prodCongr (.neg ℂ)).measurableEmbedding f

theorem contDiff_staticHessian {κ : ℝ} {m : ℂ} {g : ℝ → ℂ → ℝ}
    {V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (staticHessian κ m g V) :=
  ((staticSymbol 0).contDiff.comp ((hV.fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const)).add (contDiff_hessian_family (x := fun t z => (V (t, z)).fst)
      (y := fun t z => (V (t, z)).snd) hg
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).contDiff.comp hV)
      ((WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).contDiff.comp hV))

section Absorb

variable {κ : ℝ} {m : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {C η ε D : ℝ} {w χ b : ℝ × ℂ → ℝ}
  {V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}

private theorem norm_staticHessian_smul_sq_le {W : ℝ × ℂ → ℝ} {l : ℝ} {q : ℝ × ℂ}
    (hV : DifferentiableAt ℝ V q) (hW : DifferentiableAt ℝ W q) (hχ : DifferentiableAt ℝ χ q)
    (hW0 : 0 ≤ W q) (hχ0 : 0 ≤ χ q)
    (hWd : ‖fderiv ℝ W q‖ ≤ η * l * W q) (hχd : ‖fderiv ℝ χ q‖ ≤ D) (g : ℝ → ℂ → ℝ) :
    ‖staticHessian κ m g (fun q => (χ q * W q) • V q) q‖ ^ 2 ≤
      3 * ((χ q * W q) ^ 2 * ‖staticHessian κ m g V q‖ ^ 2) +
        27 * η ^ 2 * (l ^ 2 * ‖(χ q * W q) • V q‖ ^ 2) + 27 * D ^ 2 * (W q ^ 2 * ‖V q‖ ^ 2) := by
  have h1 := norm_staticHessian_smul_sub_le (κ := κ) (m := m) g (hχ.fun_mul hW) hV
  have h2 : ‖fderiv ℝ (fun q => χ q * W q) q‖ ≤ χ q * (η * l * W q) + W q * D := by
    rw [fderiv_fun_mul hχ hW]
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg hχ0]
      exact mul_le_mul_of_nonneg_left hWd hχ0
    · rw [norm_smul, Real.norm_of_nonneg hW0]
      exact mul_le_mul_of_nonneg_left hχd hW0
  have h3 := norm_le_norm_add_norm_sub' (staticHessian κ m g (fun q => (χ q * W q) • V q) q)
    ((χ q * W q) • staticHessian κ m g V q)
  have h4 : 0 ≤ χ q * W q := mul_nonneg hχ0 hW0
  rw [norm_smul, Real.norm_of_nonneg h4] at h3 ⊢
  have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (V q))
  have h6 : ‖staticHessian κ m g (fun q => (χ q * W q) • V q) q‖ ≤
      χ q * W q * ‖staticHessian κ m g V q‖ + 3 * η * (l * (χ q * W q * ‖V q‖)) +
        3 * D * (W q * ‖V q‖) := by
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans ?_
  have h7 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
    linarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  refine (h7 _ _ _).trans_eq ?_
  ring

/-- **The weighted estimate**, cut off. -/
private theorem integral_cutoff_le (hc : ContDiff ℝ ∞ c) (hC : 0 ≤ C)
    (h0 : ∀ V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      ContDiff ℝ ∞ V → HasCompactSupport V → IsEquivariant V →
        ∫ p, fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2 ≤ C * ∫ p, ‖staticHessian κ m g V p‖ ^ 2)
    (hgs : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2) (hg : ∀ t z, g t (-z) = g t z)
    (hCη : C * η ^ 2 ≤ 1 / 108) (hCε : C * ε ^ 2 ≤ 1 / 96)
    (hV : ContDiff ℝ ∞ V) (hVt : IsEquivariant V) (hw : ContDiff ℝ ∞ w) (hw0 : ∀ q, 0 ≤ w q)
    (hwd : ∀ q, ‖fderiv ℝ (fun q => w q + w (q.1, -q.2)) q‖ ≤
      η * √(fieldSize (c q.1) m q.2) * (w q + w (q.1, -q.2)))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ q, χ q ∈ Set.Icc 0 1)
    (hχd : ∀ q, ‖fderiv ℝ χ q‖ ≤ D) (hχt : ∀ t z, χ (t, -z) = χ (t, z))
    (hb : Integrable fun q => (w q * b q) ^ 2)
    (hVb : ∀ q, ‖staticHessian κ m g V q‖ ≤ b q + ε * √(fieldSize (c q.1) m q.2) * ‖V q‖)
    (hY : Integrable fun q => (w q + w (q.1, -q.2)) ^ 2 * ‖V q‖ ^ 2) :
    ∫ q, fieldSize (c q.1) m q.2 * ‖(χ q * (w q + w (q.1, -q.2))) • V q‖ ^ 2 ≤
      48 * C * (∫ q, (w q * b q) ^ 2) +
        54 * C * D ^ 2 * ∫ q, (w q + w (q.1, -q.2)) ^ 2 * ‖V q‖ ^ 2 := by
  have := isAddHaarMeasure_volume
  set W : ℝ × ℂ → ℝ := fun q => w q + w (q.1, -q.2) with hW
  have hL0 (q : ℝ × ℂ) : 0 ≤ fieldSize (c q.1) m q.2 := by unfold fieldSize; positivity
  have hLs (q : ℝ × ℂ) := Real.sq_sqrt (hL0 q)
  have hLc : Continuous fun q : ℝ × ℂ => fieldSize (c q.1) m q.2 :=
    continuous_fieldSize.comp ((hc.continuous.comp continuous_fst).prodMk continuous_snd)
  have hWs : ContDiff ℝ ∞ W := hw.add (hw.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have hW0 (q : ℝ × ℂ) : 0 ≤ W q := add_nonneg (hw0 _) (hw0 _)
  have hWt (t : ℝ) (z : ℂ) : W (t, -z) = W (t, z) := by simp [hW, add_comm]
  have hUs : ContDiff ℝ ∞ fun q => (χ q * W q) • V q := (hχ.mul hWs).smul hV
  have hUc : HasCompactSupport fun q => (χ q * W q) • V q := by
    refine hχc.mono fun q hq hq' => hq ?_
    simp [show χ q = 0 from hq']
  have hUt : IsEquivariant fun q => (χ q * W q) • V q := fun t z => by
    dsimp only
    rw [hχt, hWt, hVt]
    simp [← WithLp.toLp_smul]
  have hH := (contDiff_staticHessian (κ := κ) (m := m) hgs hV).continuous
  have h1 := h0 _ hUs hUc hUt
  have hi1 : Integrable fun q => fieldSize (c q.1) m q.2 * ‖(χ q * W q) • V q‖ ^ 2 :=
    (hLc.mul (hUs.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hUc.mono fun q hq hq' => hq (by simp [show (χ q * W q) • V q = 0 from hq']))
  have hi2 {u : ℝ × ℂ → ℝ} (hu : Continuous u) :
      Integrable fun q => (χ q * u q) ^ 2 * ‖staticHessian κ m g V q‖ ^ 2 :=
    (((hχ.continuous.mul hu).pow 2).mul (hH.norm.pow 2)).integrable_of_hasCompactSupport
      (hχc.mono fun q hq hq' => hq (by simp [show χ q = 0 from hq']))
  have hHt := IsEquivariant.staticHessian (κ := κ) (m := m) hg (hV.differentiable (by simp)) hVt
  have h2 : ∫ q, ‖staticHessian κ m g (fun q => (χ q * W q) • V q) q‖ ^ 2 ≤
      3 * (∫ q, (χ q * W q) ^ 2 * ‖staticHessian κ m g V q‖ ^ 2) +
        27 * η ^ 2 * (∫ q, fieldSize (c q.1) m q.2 * ‖(χ q * W q) • V q‖ ^ 2) +
          27 * D ^ 2 * ∫ q, W q ^ 2 * ‖V q‖ ^ 2 := by
    have h3 := (((hi2 hWs.continuous).const_mul 3).fun_add (hi1.const_mul (27 * η ^ 2))).fun_add
      (hY.const_mul (27 * D ^ 2))
    refine (integral_mono_of_nonneg (.of_forall fun q => sq_nonneg _) h3 (.of_forall fun q =>
      ?_)).trans_eq ?_
    · have h4 := norm_staticHessian_smul_sq_le (κ := κ) (m := m) (hV.differentiable (by simp) q)
        (hWs.differentiable (by simp) q) (hχ.differentiable (by simp) q) (hW0 q) (hχ0 q).1 (hwd q)
          (hχd q) g
      rwa [hLs] at h4
    · rw [integral_add (((hi2 hWs.continuous).const_mul 3).fun_add (hi1.const_mul (27 * η ^ 2)))
        (hY.const_mul (27 * D ^ 2)), integral_add ((hi2 hWs.continuous).const_mul 3)
          (hi1.const_mul (27 * η ^ 2)), integral_const_mul, integral_const_mul, integral_const_mul]
  have h3 : ∫ q, (χ q * W q) ^ 2 * ‖staticHessian κ m g V q‖ ^ 2 ≤
      4 * ∫ q, (χ q * w q) ^ 2 * ‖staticHessian κ m g V q‖ ^ 2 := by
    have h4 (q : ℝ × ℂ) : ‖staticHessian κ m g V (q.1, -q.2)‖ = ‖staticHessian κ m g V q‖ := by
      rw [hHt, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      simp
    have h5 := integral_comp_turn fun q => (χ q * w q) ^ 2 * ‖staticHessian κ m g V q‖ ^ 2
    simp only [h4, hχt, Prod.mk.eta] at h5
    have h6 := hi2 hw.continuous
    have h7 := hi2 (u := fun q => w (q.1, -q.2))
      (hw.continuous.comp (continuous_fst.prodMk continuous_snd.neg))
    refine (integral_mono (hi2 hWs.continuous) ((h6.const_mul 2).fun_add (h7.const_mul 2))
      fun q => ?_).trans_eq ?_
    · have h8 : (χ q * W q) ^ 2 ≤ 2 * (χ q * w q) ^ 2 + 2 * (χ q * w (q.1, -q.2)) ^ 2 := by
        simp only [hW]
        linarith [sq_nonneg (χ q * w q - χ q * w (q.1, -q.2))]
      have h9 := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖staticHessian κ m g V q‖)
      linarith
    · rw [integral_add (h6.const_mul 2) (h7.const_mul 2), integral_const_mul, integral_const_mul,
        h5]
      ring
  have h4 : ∫ q, (χ q * w q) ^ 2 * ‖staticHessian κ m g V q‖ ^ 2 ≤ 2 * (∫ q, (w q * b q) ^ 2) +
      2 * ε ^ 2 * ∫ q, fieldSize (c q.1) m q.2 * ‖(χ q * W q) • V q‖ ^ 2 := by
    refine (integral_mono (hi2 hw.continuous) ((hb.const_mul 2).fun_add
      (hi1.const_mul (2 * ε ^ 2))) fun q => ?_).trans_eq ?_
    · have h5 := pow_le_pow_left₀ (norm_nonneg _) (hVb q) 2
      have h6 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by linarith [sq_nonneg (x - y)]
      have h7 := h5.trans (h6 _ _)
      rw [mul_pow, mul_pow, hLs] at h7
      have h8 : (χ q * w q) ^ 2 ≤ w q ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ0 q).1 (hχ0 q).2)
      have h9 : (χ q * w q) ^ 2 ≤ (χ q * W q) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (hχ0 q).1 (hw0 q)) (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (hw0 _)) (hχ0 q).1) 2
      have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (χ q * w q))
      have h11 := mul_le_mul_of_nonneg_right h8 (sq_nonneg (b q))
      have h12 := mul_le_mul_of_nonneg_right h9
        (show 0 ≤ ε ^ 2 * (fieldSize (c q.1) m q.2 * ‖V q‖ ^ 2) from
          mul_nonneg (sq_nonneg _) (mul_nonneg (hL0 q) (sq_nonneg _)))
      dsimp only
      rw [norm_smul, mul_pow ‖_‖, Real.norm_eq_abs, sq_abs, mul_pow (w q)]
      linarith
    · rw [integral_add (hb.const_mul 2) (hi1.const_mul (2 * ε ^ 2)), integral_const_mul,
        integral_const_mul]
  have h5 : 0 ≤ ∫ q, fieldSize (c q.1) m q.2 * ‖(χ q * W q) • V q‖ ^ 2 :=
    integral_nonneg fun q => mul_nonneg (hL0 q) (sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_right hCη h5
  have h7 := mul_le_mul_of_nonneg_right hCε h5
  have h8 := mul_le_mul_of_nonneg_left h2 hC
  have h9 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))) hC
  linarith

end Absorb

section Decay

variable {κ : ℝ}

/-- Integrals of fields which do not grow fast, with the weight. -/
private theorem integrable_decay_mul {F : Type*} [NormedAddCommGroup F] {V : ℝ × ℂ → F} {ε r : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r) (K : ℕ) (p : ℝ × ℂ) (hV : Continuous V)
    (h : Integrable fun q => (1 + ‖q‖) ^ (-5 : ℝ) * ‖V q‖ ^ 2) :
    Integrable fun q => decayWeight (ε * r) (K + 2) p q ^ 2 * ‖V q‖ ^ 2 := by
  set M := (1 + ‖p‖) * (1 + r⁻¹)
  refine (h.const_mul (((2 / ε ^ 2) ^ (K + 2)) ^ 2 * M ^ 5)).mono'
    (((contDiff_decayWeight _ _ _).continuous.pow 2).mul (hV.norm.pow 2)).aestronglyMeasurable
      (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := pow_le_pow_left₀ (decayWeight_pos _ _ _ _).le
    (decayWeight_le hε hε1 hr.le (K + 2) p q) 2
  refine h1.trans ?_
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : 1 + ‖q‖ ≤ M * (1 + r * ‖q - p‖) := by
    have h3 := norm_le_norm_add_norm_sub' q p
    have h4 : (1 + r⁻¹) * (1 + r * ‖q - p‖) = 1 + r⁻¹ + r * ‖q - p‖ + ‖q - p‖ := by
      field_simp
      ring
    have h5 : 0 ≤ r⁻¹ + r * ‖q - p‖ := by positivity
    rw [mul_assoc, h4]
    nlinarith [mul_nonneg (norm_nonneg p) (norm_nonneg (q - p)), norm_nonneg p,
      mul_nonneg (norm_nonneg p) h5]
  have h3 := pow_le_pow_left₀ (by positivity) h2 5
  have h4 : 1 ≤ 1 + r * ‖q - p‖ := le_add_of_nonneg_right (by positivity)
  rw [Real.rpow_neg (by positivity), show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_pow, ← pow_mul,
    inv_mul_le_iff₀ (by positivity), mul_comm]
  rw [mul_pow] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4 (by omega)) (by positivity))

/-- The integral over a ball at the scale of the perturbation. -/
private theorem exists_integral_ball_le (hκ : 0 < κ) (K : ℕ) : ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
    ∀ {m : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, |deriv c t| ≤ ε * ‖m‖) →
      (∀ t, IsPotential κ (c t) m (g t)) →
        ∀ V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
          ContDiff ℝ ∞ V → IsEquivariant V →
            Integrable (fun q => (1 + ‖q‖) ^ (-5 : ℝ) * ‖V q‖ ^ 2) →
              ∀ (p : ℝ × ℂ) {r η : ℝ}, 0 < r → r ^ 2 = fieldSize (c p.1) m p.2 →
                (∀ q, ‖staticHessian κ m g V q‖ ≤
                  η * ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2) +
                    ε * √(fieldSize (c q.1) m q.2) * ‖V q‖) →
                  ∫ q in Metric.closedBall p r⁻¹, ‖V q‖ ^ 2 ≤ C * η ^ 2 * r⁻¹ := by
  have := isAddHaarMeasure_volume
  obtain ⟨ε₀, C₁, hε₀, hC₁, h₁⟩ := exists_le_static hκ
  set η₀ := 1 / (108 * (C₁ + 1)) with hη₀
  have hη₀p : 0 < η₀ := by positivity
  have hη₀1 : η₀ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hη₀2 : C₁ * η₀ ≤ 1 / 108 := by
    rw [hη₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨ε₂, hε₂, hε₂1, h₂⟩ := exists_norm_fderiv_decayWeight_le (K + 2) hη₀p
  obtain ⟨C₃, hC₃, h₃⟩ := exists_integral_decay_le K hε₂ hε₂1
  obtain ⟨χ, C₄, hC₄, hχ⟩ := exists_cutoff
  set ε := min ε₀ η₀ with hε
  have hεp : 0 < ε := lt_min hε₀ hη₀p
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans hη₀1
  have hε2 {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ η₀) : C₁ * x ^ 2 ≤ 1 / 108 := by
    nlinarith [mul_le_mul hx' (hx'.trans hη₀1) hx hη₀p.le]
  refine ⟨ε, 4 * (3 ^ (K + 2)) ^ 2 * (48 * C₁ * C₃), hεp, hε1, by positivity,
    fun {m c g} hm hc hcm hg V hV hVt hVi p r η hr hrp hVη => ?_⟩
  have hcm₀ (t : ℝ) : |deriv c t| ≤ ε₀ * ‖m‖ :=
    (hcm t).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg m))
  have hcm₁ (t : ℝ) : |deriv c t| ≤ ‖m‖ :=
    (hcm t).trans (mul_le_of_le_one_left (norm_nonneg m) hε1)
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  -- the potentials
  have hge (t : ℝ) (z : ℂ) : g t (-z) = g t z := (hg t).eq_of_norm_eq hκ hm (norm_neg z)
  have hgs := contDiff_potential hκ hm hc hg
  -- the weight
  set w := decayWeight (ε₂ * r) (K + 2) p with hw
  have hw0 (q : ℝ × ℂ) : 0 < w q := decayWeight_pos _ _ _ _
  have hws : ContDiff ℝ ∞ w := contDiff_decayWeight _ _ _
  have hw' (q : ℝ × ℂ) : w (q.1, -q.2) = decayWeight (ε₂ * r) (K + 2) (p.1, -p.2) q :=
    decayWeight_neg _ _ _ _
  have hwd (q : ℝ × ℂ) : ‖fderiv ℝ (fun q => w q + w (q.1, -q.2)) q‖ ≤
      η₀ * √(fieldSize (c q.1) m q.2) * (w q + w (q.1, -q.2)) := by
    simp only [hw']
    rw [fderiv_fun_add (hws.differentiable (by simp) q)
      ((contDiff_decayWeight _ _ _).differentiable (by simp) q), mul_add]
    exact norm_add_le_of_le (h₂ hcd hcm₁ p q hr.le hrp) (h₂ hcd hcm₁ (p.1, -p.2) q hr.le
      (by simpa [fieldSize] using hrp))
  have hY : Integrable fun q => (w q + w (q.1, -q.2)) ^ 2 * ‖V q‖ ^ 2 := by
    have h4 := ((integrable_decay_mul hε₂ hε₂1 hr K p hV.continuous hVi).const_mul 2).fun_add
      ((integrable_decay_mul hε₂ hε₂1 hr K (p.1, -p.2) hV.continuous hVi).const_mul 2)
    refine h4.mono' ((((hws.continuous.add (hws.continuous.comp (continuous_fst.prodMk
      continuous_snd.neg))).pow 2).mul (hV.continuous.norm.pow 2)).aestronglyMeasurable)
        (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← hw', ← hw]
    linarith [mul_nonneg (sq_nonneg (w q - w (q.1, -q.2))) (sq_nonneg ‖V q‖)]
  obtain ⟨h5, h6⟩ := h₃ hm hcd hcm₁ p hr hrp
  have h7 (q : ℝ × ℂ) : (w q * (η * ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2))) ^ 2 =
      η ^ 2 * (w q * ((1 + r * ‖q - p‖) ^ K * fieldSize (c q.1) m q.2)) ^ 2 := by
    ring
  set Y := ∫ q, (w q + w (q.1, -q.2)) ^ 2 * ‖V q‖ ^ 2 with hYd
  have key (n : ℕ) : ∫ q, fieldSize (c q.1) m q.2 *
      ‖(χ n q * (w q + w (q.1, -q.2))) • V q‖ ^ 2 ≤
        48 * C₁ * (η ^ 2 * (C₃ * r)) + 54 * C₁ * (C₄ / (n + 1)) ^ 2 * Y := by
    obtain ⟨hχs, hχc, hχ0, -, hχd, hχt⟩ := hχ n
    refine (integral_cutoff_le hc hC₁.le (h₁ hm hc hcm₀ hg) hgs hge (hε2 hη₀p.le le_rfl)
      ((hε2 hεp.le (min_le_right _ _)).trans (by norm_num)) hV hVt hws (fun q => (hw0 q).le) hwd
        hχs hχc hχ0 hχd hχt (by simpa only [h7] using h5.const_mul (η ^ 2)) hVη hY).trans ?_
    simp only [h7]
    rw [integral_const_mul]
    gcongr
  -- the ball
  have hB (q : ℝ × ℂ) (hq : q ∈ Metric.closedBall p r⁻¹) (n : ℕ) (hn : ‖p‖ + r⁻¹ ≤ n) :
      r ^ 2 / 4 * ((3 ^ (K + 2))⁻¹ ^ 2 * ‖V q‖ ^ 2) ≤
        fieldSize (c q.1) m q.2 * ‖(χ n q * (w q + w (q.1, -q.2))) • V q‖ ^ 2 := by
    rw [mem_closedBall_iff_norm] at hq
    obtain ⟨-, -, -, hχ1, -, -⟩ := hχ n
    rw [hχ1 q (by linarith [norm_le_norm_add_norm_sub' q p]), one_mul, norm_smul, mul_pow]
    have h8 : r ^ 2 / 4 ≤ fieldSize (c q.1) m q.2 := by
      have h9 := fieldSize_le_mul hcd hcm₁ p q
      have h10 := Real.sq_sqrt (fieldSize_pos hm (c q.1) q.2).le
      rw [← hrp, norm_sub_rev] at h9
      set l := √(fieldSize (c q.1) m q.2)
      by_contra! h11
      have h12 : l < r / 2 := abs_lt_of_sq_lt_sq' (by linarith) (by positivity) |>.2
      have h13 : l * ‖q - p‖ ≤ 1 / 2 := by
        refine (mul_le_mul h12.le hq (norm_nonneg _) (by positivity)).trans_eq ?_
        field_simp
      nlinarith [fieldSize_pos hm (c q.1) q.2]
    have h9 : (3 ^ (K + 2))⁻¹ ≤ w q + w (q.1, -q.2) := by
      refine le_add_of_le_of_nonneg (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        ?_ _)) (hw0 _).le
      have h10 {x : ℝ} (hx : |x| ≤ ‖q - p‖) : r ^ 2 * x ^ 2 ≤ 1 := by
        rw [← sq_abs x, ← mul_pow]
        refine pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left (hx.trans hq) hr.le).trans_eq
          (mul_inv_cancel₀ hr.ne'))
      have h11 := h10 (norm_fst_le (q - p))
      have h12 := h10 ((abs_norm _).trans_le (norm_snd_le (q - p)))
      have h13 : ε₂ ^ 2 ≤ 1 := pow_le_one₀ hε₂.le hε₂1
      rw [Prod.fst_sub] at h11
      rw [Prod.snd_sub] at h12
      have h14 : (ε₂ * r) ^ 2 * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2) =
          ε₂ ^ 2 * (r ^ 2 * (q.1 - p.1) ^ 2 + r ^ 2 * ‖q.2 - p.2‖ ^ 2) := by ring
      rw [h14]
      nlinarith [mul_le_mul h13 (add_le_add h11 h12) (by positivity) zero_le_one]
    refine mul_le_mul h8 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (h9.trans (le_abs_self _)) 2) (sq_nonneg _)) (by positivity) (fieldSize_pos hm _ _).le
  have low (n : ℕ) (hn : ‖p‖ + r⁻¹ ≤ n) :
      r ^ 2 / 4 * ((3 ^ (K + 2))⁻¹ ^ 2 * ∫ q in Metric.closedBall p r⁻¹, ‖V q‖ ^ 2) ≤
        ∫ q, fieldSize (c q.1) m q.2 * ‖(χ n q * (w q + w (q.1, -q.2))) • V q‖ ^ 2 := by
    obtain ⟨hχs, hχc, -⟩ := hχ n
    have h8 : Continuous fun q => (χ n q * (w q + w (q.1, -q.2))) • V q :=
      (hχs.continuous.mul (hws.continuous.add (hws.continuous.comp (continuous_fst.prodMk
        continuous_snd.neg)))).smul hV.continuous
    have h9 : Continuous fun q : ℝ × ℂ => fieldSize (c q.1) m q.2 :=
      continuous_fieldSize.comp ((hc.continuous.comp continuous_fst).prodMk continuous_snd)
    have h10 : Integrable fun q =>
        fieldSize (c q.1) m q.2 * ‖(χ n q * (w q + w (q.1, -q.2))) • V q‖ ^ 2 :=
      (h9.mul (h8.norm.pow 2)).integrable_of_hasCompactSupport
        (hχc.mono fun q hq hq' => hq (by simp [show χ n q = 0 from hq']))
    refine le_trans ?_ (setIntegral_le_integral (s := Metric.closedBall p r⁻¹) h10
      (.of_forall fun q => mul_nonneg (fieldSize_pos hm _ _).le (sq_nonneg _)))
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (((hV.continuous.norm.pow 2).const_mul _ |>.const_mul _).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _)) h10.integrableOn measurableSet_closedBall
        fun q hq => hB q hq n hn
  have lim : Tendsto (fun n : ℕ => 48 * C₁ * (η ^ 2 * (C₃ * r)) +
      54 * C₁ * (C₄ / (n + 1)) ^ 2 * Y) atTop (𝓝 (48 * C₁ * (η ^ 2 * (C₃ * r)))) := by
    have h8 := ((((tendsto_const_div_atTop_nhds_zero_nat C₄).comp (tendsto_add_atTop_nat 1)).pow
      2).const_mul (54 * C₁)).mul_const Y |>.const_add (48 * C₁ * (η ^ 2 * (C₃ * r)))
    simpa using h8
  have h8 := ge_of_tendsto lim (eventually_atTop.2 ⟨⌈‖p‖ + r⁻¹⌉₊, fun n hn =>
    (low n (Nat.ceil_le.1 hn)).trans (key n)⟩)
  rw [inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h8
  rw [← div_eq_mul_inv, le_div_iff₀ hr]
  refine le_of_mul_le_mul_right ?_ hr
  linarith

/-- **The pointwise estimate** for solutions of the linearised static equations which do not grow
too fast. The right side may grow with the distance from the point. -/
theorem exists_norm_le_of_integrable (hκ : 0 < κ) (K : ℕ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {m : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ t, IsPotential κ (c t) m (g t)) → (∀ t, |deriv c t| ≤ ε * ‖m‖) →
        ∀ V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
          ContDiff ℝ ∞ V → IsEquivariant V →
            Integrable (fun q => (1 + ‖q‖) ^ (-5 : ℝ) * ‖V q‖ ^ 2) →
              ∀ T : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
                WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
              (∀ q v, ‖T q v‖ ≤ ε * √(fieldSize (c q.1) m q.2) * ‖v‖) → ∀ p η,
                (∀ q, ‖staticHessian κ m g V q + T q (V q)‖ ≤
                  η * (1 + √(fieldSize (c p.1) m p.2) * ‖p - q‖) ^ K * fieldSize (c q.1) m q.2) →
                    ‖V p‖ ≤ C * η * √(fieldSize (c p.1) m p.2) := by
  have := isAddHaarMeasure_volume
  obtain ⟨ε, C₁, hε, hε1, hC₁, h₁⟩ := exists_integral_ball_le hκ K
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_staticMass_le hκ
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_le_sqrt_integral (μ := (volume : Measure (ℝ × ℂ))) staticBasis
    (fun i a b => inner_staticSymbol a b i) (fun i j a => staticSymbol_staticSymbol a i j)
      (2 * (1 + C₂))
  refine ⟨ε, C₃ * (√C₁ + 3 * 2 ^ K) + 1, hε, by positivity,
    fun {m c g} hm hc hg hcm V hV hVt hVi T hT p η hη => ?_⟩
  simp only [mul_assoc η, norm_sub_rev p] at hη
  have hL (q : ℝ × ℂ) : 0 < fieldSize (c q.1) m q.2 := fieldSize_pos hm _ _
  have hrp := Real.sq_sqrt (hL p).le
  have hr := Real.sqrt_pos.2 (hL p)
  set r := √(fieldSize (c p.1) m p.2)
  have hη0 : 0 ≤ η := by
    have h4 := (norm_nonneg _).trans (hη p)
    rw [sub_self, norm_zero, mul_zero, add_zero, one_pow, one_mul] at h4
    exact nonneg_of_mul_nonneg_left h4 (hL p)
  have h4 := h₁ hm hc hcm hg V hV hVt hVi p hr hrp (η := η) fun q => by
    refine (norm_le_norm_add_norm_sub (staticHessian κ m g V q + T q (V q)) _).trans
      (add_le_add (hη q) ?_)
    rw [add_sub_cancel_left]
    exact hT q _
  have h5 := h₃ V (hV.of_le (by simp)) p r⁻¹ (3 * 2 ^ K * η * r ^ 2) (inv_pos.2 hr) (by positivity)
    fun q hq => by
    rw [mem_closedBall_iff_norm, ← one_div, le_div_iff₀' hr] at hq
    have h6 := fieldSize_le_mul (hc.differentiable (by simp)) (fun t =>
      (hcm t).trans (mul_le_of_le_one_left (norm_nonneg m) hε1)) q p
    rw [← hrp, Real.sqrt_sq hr.le] at h6
    have h7 : fieldSize (c q.1) m q.2 ≤ 3 * r ^ 2 := by nlinarith [sq_nonneg r]
    have h8 : √(fieldSize (c q.1) m q.2) ≤ 2 * r :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg r]⟩
    have h9 : (1 + r * ‖q - p‖) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    rw [show ∑ i, staticSymbol i (fderiv ℝ V q (staticBasis i)) =
      staticHessian κ m g V q + T q (V q) - (T q (V q) + staticMass κ m (g q.1) q.2 (V q)) by
        rw [staticHessian_eq g (hV.differentiable (by simp) q)]; abel, div_inv_eq_mul,
      add_comm (_ * ‖V q‖)]
    refine norm_sub_le_of_le ((hη q).trans ?_)
      ((norm_add_le_of_le (hT q _) (h₂ hm (hg q.1) q.2 _)).trans ?_)
    · linarith [mul_le_mul_of_nonneg_left (mul_le_mul h9 h7 (hL q).le (by positivity)) hη0]
    · have h10 := mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add_left hε1 C₂) h8
        (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg (V q))
      linarith
  refine h5.trans ?_
  have h6 : r⁻¹ ^ (-3 / 2 : ℝ) * √(∫ q in Metric.closedBall p r⁻¹, ‖V q‖ ^ 2) ≤ √C₁ * η * r := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (by positivity)).trans_eq ?_
    have h7 : r⁻¹ ^ (-3 / 2 : ℝ) * r⁻¹ ^ (1 / 2 : ℝ) = r := by
      rw [← Real.rpow_add (inv_pos.2 hr), show (-3 / 2 + 1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, inv_inv]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₁.le, Real.sqrt_sq hη0,
      Real.sqrt_eq_rpow r⁻¹, mul_left_comm, h7]
  have h7 : r⁻¹ * (3 * 2 ^ K * η * r ^ 2) = 3 * 2 ^ K * η * r := by
    field_simp
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h6 h7.le) hC₃
  linarith [mul_nonneg hη0 hr.le]


/-- **The pointwise estimate** for bounded solutions of the linearised static equations. -/
theorem exists_norm_le (hκ : 0 < κ) (K : ℕ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, IsPotential κ (c t) m (g t)) →
    (∀ t, |deriv c t| ≤ ε * ‖m‖) →
    ∀ V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      ContDiff ℝ ∞ V → IsEquivariant V → (∃ B, ∀ q, ‖V q‖ ≤ B * √(fieldSize (c q.1) m q.2)) →
      ∀ T : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      (∀ q v, ‖T q v‖ ≤ ε * √(fieldSize (c q.1) m q.2) * ‖v‖) → ∀ p η,
        (∀ q, ‖staticHessian κ m g V q + T q (V q)‖ ≤
          η * (1 + √(fieldSize (c p.1) m p.2) * ‖p - q‖) ^ K * fieldSize (c q.1) m q.2) →
            ‖V p‖ ≤ C * η * √(fieldSize (c p.1) m p.2) := by
  have := isAddHaarMeasure_volume
  obtain ⟨ε, C, hε, hC, h⟩ := exists_norm_le_of_integrable hκ K
  refine ⟨min ε 1, C, by positivity, hC, fun {m c g} hm hc hg hcm V hV hVt ⟨B, hB⟩ T hT =>
    h hm hc hg (fun t => (hcm t).trans (by gcongr; exact min_le_left _ _)) V hV hVt ?_ T
      fun q v => (hT q v).trans (by gcongr; exact min_le_left _ _)⟩
  have h1 : Integrable fun q : ℝ × ℂ => (1 + ‖q‖) ^ (-4 : ℝ) :=
    integrable_one_add_norm (by simp; norm_num)
  refine (h1.const_mul (B ^ 2 * (fieldSize (c 0) m 0 + 2 * ‖m‖))).mono'
    (((continuous_const.add continuous_norm).rpow_const fun q =>
      .inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg q)).ne').mul
      (hV.continuous.norm.pow 2)).aestronglyMeasurable (.of_forall fun q => ?_)
  have h2 := fieldSize_le_add (hc.differentiable (by simp)) (fun t => (hcm t).trans
    (mul_le_of_le_one_left (norm_nonneg m) (min_le_right _ _))) q 0
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hB q) 2
  have h4 := fieldSize_pos hm
  rw [mul_pow, Real.sq_sqrt (h4 _ _).le] at h3
  have h5 : ‖V q‖ ^ 2 ≤ B ^ 2 * (fieldSize (c 0) m 0 + 2 * ‖m‖) * (1 + ‖q‖) := by
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (sq_nonneg B)
    rw [sub_zero, Prod.fst_zero, Prod.snd_zero]
    linarith [mul_nonneg (h4 (c 0) 0).le (norm_nonneg q), norm_nonneg m]
  have h6 : (1 + ‖q‖) ^ (-4 : ℝ) = (1 + ‖q‖) ^ (-5 : ℝ) * (1 + ‖q‖) := by
    rw [← Real.rpow_add_one (by positivity)]
    norm_num
  rw [Real.norm_of_nonneg (by positivity), h6]
  linarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ (1 + ‖q‖) ^ (-5 : ℝ) by positivity)]

end Decay

end SeibergWitten.ZeroLine
