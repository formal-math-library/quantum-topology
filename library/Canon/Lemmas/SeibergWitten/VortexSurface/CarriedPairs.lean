/-
Isometries of pairs of a one-form and a spinor as turns of frames.
-/
import Canon.Lemmas.MonopoleFloer.Copies.PairIso
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameTurns

/-!
# Isometries of pairs as turns of frames

A bijection of the pairs of a one-form and a spinor that carries one gradient of the
Chern-Simons-Dirac functional to another one respects Clifford multiplication. So it turns the frame
and the unit field, and carries one Dirac operator to the other one.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.carries_of_carriesGradient`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Rotations with the columns `a`, `b` and `a × b`. -/
private theorem det_eq_one_of_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (h : imQ (A *ᵥ Pi.single 0 1) * imQ (A *ᵥ Pi.single 1 1) = imQ (A *ᵥ Pi.single 2 1)) :
    A.det = 1 := by
  have h1 : (Aᵀ * A) 2 2 = 1 := by rw [mul_eq_one_comm.1 hA, Matrix.one_apply_eq]
  have h2 := congrArg (fun p : ℍ[ℝ] => p.imI) h
  have h3 := congrArg (fun p : ℍ[ℝ] => p.imJ) h
  have h4 := congrArg (fun p : ℍ[ℝ] => p.imK) h
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2 h3 h4
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h1
  rw [Matrix.det_fin_three]
  linear_combination h1 + A 0 2 * h2 + A 1 2 * h3 + A 2 2 * h4

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Isometries of pairs** turn the frames: a bijection of pairs that carries one gradient to the
other one is a turn which carries one Dirac operator to the other one. -/
theorem FrameTurn.carries_of_carriesGradient {F : PairIso Y Y}
    (h : F.CarriesGradient he u q he' u' q') (hq : ∀ x, (q x).2 = 0) (hq' : ∀ x, (q' x).2 = 0)
    (hu' : ∀ x, u' x ≠ 0)
    {j : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (hj : F.map = j.toEquiv) {R : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ y, R y * (R y)ᵀ = 1)
    (hframe : ∀ y i, mfderiv (𝓡 3) (𝓡 3) j y (e' i y) = ∑ k, R y i k • e k (j y))
    (hF : ∀ y a, F.form y a = R y *ᵥ a) (hn : ∀ y p, ‖F.spinor y p‖ = ‖p‖) :
    let T : FrameTurn Y := { map := j, matrix := R, unit := fun y => F.spinor y 1, base := F.base }
    T.Carries he u he' u' ∧ ∀ y p, T.turn y p = F.spinor y p := by
  have hj' (y : Y) : F.map y = j y := congrFun (congrArg _ hj) y
  -- the unit fields
  have h1 (y : Y) (p : ℍ[ℝ]) : F.spinor y (p * imQ (direction he u (j y))) =
      F.spinor y p * imQ (direction he' u' y) := by
    have h2 := congrFun (congrArg Prod.snd (h.gaugeField_pair (fun _ => Complex.I)
      ⟨contMDiff_const, fun _ => by simp⟩ (0, fun _ => p))) y
    have h3 : spinorSMul (direction he' u' y) Complex.I (F.spinor y p + 0) =
        F.spinor y (spinorSMul (direction he u (F.map y)) Complex.I p) + 0 := h2
    simpa [spinorSMul, hj', eq_comm] using h3
  -- the gradients
  have h2 {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
      (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (y : Y) :
      dirac he' u' y (R y *ᵥ a (j y) + F.base y) (F.spinor y (φ (j y)))
        (fun i => frameDeriv e' i (fun y => F.spinor y (φ (j y))) y) =
      F.spinor y (dirac he u (j y) (a (j y)) (φ (j y)) fun i => frameDeriv e i φ (j y)) := by
    have h3 := congrFun (congrArg Prod.snd (h.gradient_pair (a, φ) ⟨ha, hφ⟩)) y
    have h4 : -dirac he' u' y (F.form y (a (F.map y)) + F.base y) (F.spinor y (φ (F.map y)) + 0)
        (fun i => frameDeriv e' i (fun y => F.spinor y (φ (F.map y)) + 0) y) +
          (q' (F.pair (a, φ))).2 y = F.spinor y (-dirac he u (F.map y) (a (F.map y)) (φ (F.map y))
            (fun i => frameDeriv e i φ (F.map y)) + (q (a, φ)).2 (F.map y)) := h3
    simpa [hj', hq, hq', hF] using h4
  have hn1 (y : Y) := dotProduct_direction_self he' u' (hu' y)
  -- Clifford multiplication
  have h3 (y : Y) (a : Fin 3 → ℝ) (p : ℍ[ℝ]) :
      F.spinor y (imQ a * p) = imQ (R y *ᵥ a) * F.spinor y p := by
    have h4 := h2 (a := fun _ => 0) (φ := fun _ => p) contMDiff_const contMDiff_const y
    have h5 := h2 (a := fun _ => a) (φ := fun _ => p) contMDiff_const contMDiff_const y
    rw [Matrix.mulVec_zero, zero_add] at h4
    rw [add_comm, dirac_add_form, h4, ← zero_add a, dirac_add_form, map_sub, sub_right_inj,
      map_smul, h1, zero_add] at h5
    have h6 : imQ (direction he' u' y) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_imQ (hn1 y)])
    exact (mul_right_cancel₀ h6 (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h5)).symm
  have h4 (y : Y) (p : ℍ[ℝ]) : F.spinor y p = rotQ (R y) p * F.spinor y 1 := by
    have h5 := h3 y (imVec p) 1
    rw [mul_one] at h5
    have h6 (r : ℝ) : F.spinor y (r : ℍ[ℝ]) = r * F.spinor y 1 := by
      rw [Quaternion.coe_mul_eq_smul, ← map_smul, ← Quaternion.coe_mul_eq_smul, mul_one]
    conv_lhs => rw [← rotQ_one p, rotQ_eq_coe_add_imQ, Matrix.one_mulVec, map_add, h5]
    rw [rotQ_eq_coe_add_imQ, add_mul]
    exact congrArg (· + _) (h6 _)
  have h5 (y : Y) : ‖F.spinor y 1‖ = 1 := by rw [hn, norm_one]
  have h6 {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) : IsSmoothField (F.variation v) :=
    h.isSmoothField_variation_iff.2 hv
  refine ⟨⟨fun i k => ?_, ?_, ?_, hR, fun y => ?_, h5, hframe, fun y => ?_, fun {φ} hφ y => ?_⟩,
    fun y p => (h4 y p).symm⟩
  · have h7 := contMDiff_pi_space.1 (h6 (v := (fun _ => Pi.single k 1, 0))
      ⟨contMDiff_const, contMDiff_const⟩).1 i
    refine h7.congr fun y => ?_
    simp [PairIso.variation, hF]
  · exact (h6 (v := (0, fun _ => 1)) ⟨contMDiff_const, contMDiff_const⟩).2
  · have h7 := ((h.isSmoothField_pair_iff 0).2 ⟨contMDiff_const, contMDiff_const⟩).1
    refine h7.congr fun y => ?_
    simp [PairIso.pair, PairIso.variation]
  · have h7 : imQ (Pi.single 0 1) * (imQ (Pi.single 1 1) * 1) = imQ (Pi.single 2 1) * 1 := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h8 := congrArg (F.spinor y) h7
    rw [h3, h3, h3, ← mul_assoc] at h8
    exact det_eq_one_of_mul (hR y)
      (mul_right_cancel₀ (norm_ne_zero_iff.1 (by rw [h5]; exact one_ne_zero)) h8)
  · have h7 := h1 y 1
    rw [one_mul, ← mul_one (imQ _), h3] at h7
    have h8 : star (F.spinor y 1) * F.spinor y 1 = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h5, mul_one,
        Quaternion.coe_one]
    rw [mul_assoc]
    refine Eq.trans ?_ (congrArg _ h7.symm)
    rw [← mul_assoc, h8, one_mul]
  · have h7 := h2 (a := 0) contMDiff_const hφ y
    rw [Pi.zero_apply, Matrix.mulVec_zero, zero_add] at h7
    simp only [h4 _ (φ _), h4 _ (dirac _ _ _ _ _ _)] at h7
    exact h7

end SeibergWitten.VortexSurface
