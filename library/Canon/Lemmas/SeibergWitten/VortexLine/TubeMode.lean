/-
The zero modes of a vortex in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.OuterPart
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode.Basic

/-!
# The zero modes of a vortex in a linear tube

The zero modes of a vortex along a closed orbit give fields in the tube. They are small outside the
smaller tubes.

## Main definition

* `SeibergWitten.VortexLine.secondPart`: the part `y` of a pair `(x, y)`.

## Main results

* `SeibergWitten.VortexLine.norm_parts_sq`: the lengths of the parts.
* `SeibergWitten.VortexLine.LinearTube.integral_norm_smul_firstField_sq_le`: the square mean of a
  zero mode.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

section Parts

variable (x y x' y' : EuclideanSpace ℂ (Fin 2)) (V : SpinorPair)

theorem firstPart_pairValue : firstPart (pairValue x y) = x :=
  congrArg Prod.fst (pairEquiv.symm_apply_apply (x, y))

theorem secondPart_pairValue : secondPart (pairValue x y) = y :=
  congrArg Prod.snd (pairEquiv.symm_apply_apply (x, y))

theorem pairValue_zero : pairValue 0 0 = 0 :=
  map_zero pairEquiv

/-- The square of the length of a pair is the sum of those of its parts. -/
theorem norm_parts_sq : ‖firstPart V‖ ^ 2 + ‖secondPart V‖ ^ 2 = ‖V‖ ^ 2 := by
  rw [← norm_pairValue_sq, pairValue_parts]

theorem pairValue_add_smul (c : ℝ) : pairValue x y + c • pairValue x' y' =
    pairValue (x + (c : ℂ) • x') (y + (c : ℂ) • y') := by
  rw [Complex.coe_smul, Complex.coe_smul]
  exact ((map_add pairEquiv (x, y) (c • (x', y'))).trans
    (congrArg _ (map_smul pairEquiv c (x', y')))).symm

end Parts

namespace LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) {κ ρ R : ℝ} {q α : ℂ → ℂ}
  {f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {p : ℝ × ℂ}

theorem firstField_apply (t : ℝ) (z : ℂ) : T.firstField ρ f (t, z) =
    pairValue ((T.cutoff z : ℂ) • (ρ : ℂ) • f t (ρ * z)) 0 := by
  have h := pairValue_add_smul 0 0 (f t (ρ * z)) 0 (ρ * T.cutoff z)
  rw [pairValue_zero, zero_add, zero_add, smul_zero, zero_add] at h
  refine h.trans ?_
  rw [smul_smul, ofReal_mul, mul_comm (ρ : ℂ)]

theorem firstField_eq_zero (hp : 2 * T.radius / 3 ≤ ‖p.2‖) : T.firstField ρ f p = 0 := by
  rw [show p = (p.1, p.2) from rfl, firstField_apply, T.cutoff_eq_zero hp, ofReal_zero, zero_smul,
    pairValue_zero]

theorem firstField_add_period (hf : ∀ t, f (t + T.period) = f t) (t : ℝ) (z : ℂ) :
    T.firstField ρ f (t + T.period, z) = T.firstField ρ f (t, z) := by
  rw [firstField_apply, firstField_apply, hf]

theorem continuous_firstField (hf : Continuous fun p : ℝ × ℂ => f p.1 p.2) :
    Continuous (T.firstField ρ f) := by
  have h1 : Continuous fun p : ℝ × ℂ => f p.1 (ρ * p.2) :=
    hf.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have h2 : Continuous fun p : ℝ × ℂ => (T.cutoff p.2 : ℂ) • (ρ : ℂ) • f p.1 (ρ * p.2) :=
    (continuous_ofReal.comp (T.contDiff_cutoff.continuous.comp continuous_snd)).smul
      (h1.const_smul (ρ : ℂ))
  exact (pairEquiv.continuous.comp (h2.prodMk continuous_const)).congr fun p =>
    (T.firstField_apply p.1 p.2).symm

/-- **The square mean of a zero mode** outside the discs of radius `R / ρ`. -/
theorem integral_norm_smul_firstField_sq_le {t : ℝ} (hf : f t ∈ zeroModes κ q α) (hρ : 0 < ρ)
    {a : ℂ → ℝ} (ha : ∀ z, |a z| ≤ 1) (ha0 : ∀ z, ‖z‖ < R / ρ → a z = 0) :
    ∫ z, ‖a z • T.firstField ρ f (t, z)‖ ^ 2 ≤ outerPart κ q α R * ∫ z, ‖f t z‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := sq_mul_setIntegral_norm_sq hf hρ R
  refine le_trans ?_ (setIntegral_norm_sq_le hf R)
  rw [← h2, ← integral_indicator (measurableSet_outside _), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
    ((h1.integrable_indicator (measurableSet_outside _)).const_mul _) (ae_of_all _ fun z => ?_)
  simp only [firstField_apply]
  rcases lt_or_ge ‖z‖ (R / ρ) with h3 | h3
  · rw [ha0 z h3, zero_smul, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  · rw [Set.indicator_of_mem (s := {z : ℂ | R / ρ ≤ ‖z‖}) h3, norm_smul, mul_pow,
      norm_pairValue_sq, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul, norm_smul,
      norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (ha z) 2
    have h5 := pow_le_one₀ (n := 2) (abs_nonneg _) ((abs_of_nonneg (T.cutoff_mem_Icc z).1).trans_le
      (T.cutoff_mem_Icc z).2)
    rw [one_pow] at h4
    refine (mul_le_of_le_one_left (sq_nonneg _) h4).trans ?_
    rw [mul_pow, mul_pow, sq_abs ρ]
    exact mul_le_of_le_one_left (by positivity) h5

/-- The functions of the linear vector field are bounded. -/
theorem exists_norm_le :
    ∃ B, ∀ t, |T.rotation t| ≤ B ∧ ‖T.shear t‖ ≤ B := by
  obtain ⟨B₁, h₁⟩ := (Function.Periodic.isBounded_of_continuous (f := T.rotation) T.rotation_add
    T.period_pos.ne' T.contDiff_rotation.continuous).exists_norm_le
  obtain ⟨B₂, h₂⟩ := (Function.Periodic.isBounded_of_continuous (f := T.shear) T.shear_add
    T.period_pos.ne' T.contDiff_shear.continuous).exists_norm_le
  exact ⟨max B₁ B₂, fun t => ⟨(h₁ _ ⟨t, rfl⟩).trans (le_max_left _ _),
    (h₂ _ ⟨t, rfl⟩).trans (le_max_right _ _)⟩⟩

end LinearTube

end SeibergWitten.VortexLine
