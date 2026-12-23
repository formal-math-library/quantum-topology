/-
Solutions in the end frame with the constant limit are gauge images of vortices.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.RotatedFlat
import Canon.Lemmas.SeibergWitten.Cylinder.NeckEnergy
import Canon.Lemmas.SeibergWitten.FrameRotation.Inverse
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothJets
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Degree

/-!
# Solutions in the end frame are vortices up to gauge

A periodic solution for the core field in the end frame, whose spinor tends to the constant one
in norm, is, in the frame of the solid torus, a monopole of the solid torus.  So it is a gauge
image of a vortex, by a smooth angle, and in the end frame it is the conjugate of that vortex by
the phase about the core field.

## Main results

* `SeibergWitten.SolidTorus.betaSq_rotQ_transpose`: `|β|²` in the frame of the solid torus.
* `SeibergWitten.SolidTorus.contDiff_angle`: an angle with smooth frame derivatives is smooth.
* `SeibergWitten.SolidTorus.isTorusMonopole_rotatedConfiguration`: the monopole.
* `SeibergWitten.SolidTorus.exists_eq_conjugated_endMonopole`: the classification.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion Manifold Real SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

/-- Turned back, `|β|²` is taken about the first column. -/
theorem betaSq_rotQ_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (p : ℍ[ℝ]) :
    betaSq (rotQ Aᵀ p) = normalBetaSq (fun k => A k 0) p := by
  have hA' : Aᵀ * Aᵀᵀ = 1 := by rw [Matrix.transpose_transpose, mul_eq_one_comm.1 hA]
  have h := norm_sq_rotQ hA' p
  rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Quaternion.normSq_def'] at h
  have h1 : (rotQ Aᵀ p).imI = A 0 0 * p.imI + A 1 0 * p.imJ + A 2 0 * p.imK := by
    simp [rotQ, imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [rotQ_re, h1] at h
  simp only [betaSq, normalBetaSq]
  linarith

variable {q : ℝ → ℝ} {s ℓ r : ℝ}

/-- An angle with smooth derivatives along the frame is smooth. -/
theorem contDiff_angle (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {θ : (Fin 3 → ℝ) → ℝ} (hθ : Differentiable ℝ θ)
    (hd : ∀ k, ContDiff ℝ ∞ fun y => frameD q s k θ y) : ContDiff ℝ ∞ θ := by
  have hg : ∀ y, scale q y ≠ 0 := fun y => (scale_pos hq y).ne'
  have hE : ∀ j : Fin 3, ContDiff ℝ ∞ fun y => fderiv ℝ θ y (Pi.single j 1) := fun j => by
    set w : Fin 3 → ℝ := Pi.single j 1
    have he : (fun y => fderiv ℝ θ y w) = fun y => ∑ k, ![w 0, (w 1 - w 0 * (s * y 2)) / scale q y,
        (w 2 + w 0 * (s * y 1)) / scale q y] k * frameD q s k θ y := funext fun y => by
      have hw : w = ∑ k, ![w 0, (w 1 - w 0 * (s * y 2)) / scale q y,
          (w 2 + w 0 * (s * y 1)) / scale q y] k • frameField q s k y := by
        rw [sum_smul_frameField]
        have := hg y
        funext i
        fin_cases i <;> simp [this]
      conv_lhs => rw [hw, map_sum]
      simp [frameD]
    rw [he]
    refine ContDiff.sum fun k _ => ContDiff.mul ?_ (hd k)
    fin_cases k
    · exact contDiff_const
    · exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul
        (contDiff_apply ℝ ℝ 2)))).div (contDiff_scale hqs hq) hg
    · exact (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
        (contDiff_apply ℝ ℝ 1)))).div (contDiff_scale hqs hq) hg
  refine contDiff_infty_iff_fderiv.2 ⟨hθ, contDiff_clm_apply_iff.2 fun w => ?_⟩
  have hw : (fun y => fderiv ℝ θ y w) = fun y => ∑ j, w j * fderiv ℝ θ y (Pi.single j 1) :=
    funext fun y => by
      conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul (fderiv ℝ θ y) (w j) _
  rw [hw]
  exact ContDiff.sum fun j _ => contDiff_const.mul (hE j)

/-- Phases of smooth angles about smooth vectors are smooth. -/
theorem contDiff_phaseQuat {n : (Fin 3 → ℝ) → Fin 3 → ℝ} (hn : ContDiff ℝ ∞ n)
    {θ : (Fin 3 → ℝ) → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun y => phaseQuat (n y) (θ y) :=
  ((algebraMapCLM ℝ ℍ[ℝ]).contDiff.comp hθ.cos).add (hθ.sin.smul (imQCLM.contDiff.comp hn))

/-- Phases do not see whole turns. -/
theorem phaseQuat_add_two_pi_mul (n : Fin 3 → ℝ) (φ : ℝ) (m : ℤ) :
    phaseQuat n (φ + 2 * π * m) = phaseQuat n φ := by
  rw [show φ + 2 * π * (m : ℝ) = φ + (m : ℝ) * (2 * π) by ring]
  simp [phaseQuat, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- A solution of the core field in the end frame with the constant limit is, turned back, a
monopole of the solid torus. -/
theorem isTorusMonopole_rotatedConfiguration (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (hℓ : 0 < ℓ) {F : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hF : ContDiff ℝ ∞ F)
    (hFp : Periodic F (Pi.single 0 ℓ))
    (heq : ∀ y, seibergWittenAt (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
      (endPerturbation hqs hq s r) y (F y, fun i => frameDeriv (endFrame q s) i F y) = 0)
    (hlim : ∀ ε > 0, ∃ T, ∀ y, T ≤ coreDistSq y →
      |‖(F y).1‖ ^ 2 - normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq)
          (torusFrame q s 0) y) (F y).1 - 4 * r| ≤ ε ∧
        normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)
          (F y).1 ≤ ε) :
    ContDiff ℝ ∞ (rotatedConfiguration (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s)
        (torusFrame q s 0) (fun z => (F z).1) fun z => (F z).2) ∧
      IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r)
        (fun y => (rotatedConfiguration (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s)
          (torusFrame q s 0) (fun z => (F z).1) (fun z => (F z).2) y).1)
        fun y => (rotatedConfiguration (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s)
          (torusFrame q s 0) (fun z => (F z).1) (fun z => (F z).2) y).2 := by
  set he := isLocalFrameOn_endFrame (s := s) hqs hq
  set ht := isLocalFrameOn_torusFrame (s := s) hqs hq
  set u₀ := torusFrame q s 0
  have hu := contMDiff_torusFrame_zero (s := s) hqs hq
  have hu0 := torusFrame_zero_ne_zero (q := q) (s := s)
  obtain ⟨hA, hdet⟩ := endFrameMatrix_isRotation (s := s) hqs hq
  have hT : ∀ y, frameMatrix he (torusFrame q s) y = (endFrameMatrix y)ᵀ := fun y => by
    rw [frameMatrix_eq_transpose ht he (hA y), frameMatrix_endFrame hqs hq]
  have hA' : ∀ y, frameMatrix he (torusFrame q s) y *
      (frameMatrix he (torusFrame q s) y)ᵀ = 1 := fun y => by
    rw [hT, Matrix.transpose_transpose, mul_eq_one_comm.1 (endFrameMatrix_mul_transpose y)]
  have hdet' : ∀ y, (frameMatrix he (torusFrame q s) y).det = 1 := fun y => by
    rw [hT, Matrix.det_transpose, det_endFrameMatrix]
  have hFm := hF.contMDiff
  set p := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set p' := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have hd1 : ∀ i y, frameDeriv (endFrame q s) i (fun z => (F z).1) y =
      (frameDeriv (endFrame q s) i F y).1 := fun i y =>
    frameDeriv_clm_apply _ i p (hFm.mdifferentiableAt (by simp))
  have hd2 : ∀ i y, frameDeriv (endFrame q s) i (fun z => (F z).2) y =
      (frameDeriv (endFrame q s) i F y).2 := fun i y =>
    frameDeriv_clm_apply _ i p' (hFm.mdifferentiableAt (by simp))
  set G := rotatedConfiguration he (torusFrame q s) u₀ (fun z => (F z).1) fun z => (F z).2
  have hG : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.1 fun y =>
    contMDiffAt_rotatedConfiguration he ht hu hu0 (hFm y)
  have hβ : ∀ n y, frameRotationForm he (torusFrame q s) u₀ n (y + Pi.single 0 ℓ) =
      frameRotationForm he (torusFrame q s) u₀ n y := fun n y => by
    rw [frameRotationForm_symm ht he hA hdet, frameRotationForm_symm ht he hA hdet]
    simp only [frameMatrix_endFrame hqs hq, endFrameMatrix_add,
      frameRotationForm_endFrame_add hqs hq, u₀]
  have hGp : Periodic G (Pi.single 0 ℓ) := fun y => by
    simp only [G, rotatedConfiguration, hT, endFrameMatrix_add, hFp y, hβ]
  have hm : IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) (fun y => (G y).1)
      fun y => (G y).2 := by
    refine ⟨hG.fst.of_le (WithTop.coe_le_coe.2 le_top), hG.snd.of_le (WithTop.coe_le_coe.2 le_top),
      hℓ, fun y => congrArg Prod.fst (hGp y), fun y => congrArg Prod.snd (hGp y),
      fun y k => endPerturbation_apply hqs hq y k, fun y => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · have h := seibergWittenAt_rotatedConfiguration he ht hA' hdet' hu hu0
        (endPerturbation hqs hq s r) (ψ := fun z => (F z).1) (a := fun z => (F z).2) (x := y)
        (hF.fst.contMDiff.mdifferentiableAt (by simp))
        (hF.snd.contMDiff.mdifferentiableAt (by simp))
        (by simp only [hd1, hd2]; exact heq y)
      simp only [frameDeriv_torusFrame] at h
      exact h
    all_goals obtain ⟨T, hT'⟩ := hlim ε hε
    all_goals refine ⟨T, fun y hy => ?_⟩
    all_goals
      have hb : betaSq (G y).1 = normalBetaSq (direction he u₀ y) (F y).1 := by
        rw [show direction he u₀ y = fun k => endFrameMatrix y k 0 from
          funext (direction_endFrame_eq hqs hq y)]
        show betaSq (rotQ (frameMatrix he (torusFrame q s) y) (F y).1) = _
        rw [hT, betaSq_rotQ_transpose (endFrameMatrix_mul_transpose y)]
    · rw [hb]
      exact (hT' y hy).2
    · have hn : ‖(G y).1‖ ^ 2 = ‖(F y).1‖ ^ 2 := by
        show ‖rotQ (frameMatrix he (torusFrame q s) y) (F y).1‖ ^ 2 = _
        exact norm_sq_rotQ (hA' y) _
      rw [← alphaSq_add_betaSq, hb] at hn
      rw [show alphaSq (G y).1 = ‖(F y).1‖ ^ 2 - normalBetaSq (direction he u₀ y) (F y).1 by
        linarith]
      exact (hT' y hy).1
  exact ⟨hG, hm⟩

/-- A configuration which, turned back, is the gauge image of a vortex by a smooth angle is the
conjugate of the vortex by the phase about the core field. -/
theorem eq_conjugated_endMonopole_of_gauge (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {k : ℕ} {v u : ℝ → ℝ} (F : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)) {θ : (Fin 3 → ℝ) → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (y : Fin 3 → ℝ)
    (h1 : (rotatedConfiguration (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s)
        (torusFrame q s 0) (fun z => (F z).1) (fun z => (F z).2) y).1 =
      spinorSMul (Pi.single 0 1) (Complex.exp ((θ y : ℂ) * Complex.I))⁻¹ (vortexSpinor r k v y))
    (h2 : ∀ n, (rotatedConfiguration (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s)
        (torusFrame q s 0) (fun z => (F z).1) (fun z => (F z).2) y).2 n =
      vortexGauge q s k u y n + 2 * frameD q s n θ y) :
    F y = ((endMonopole hqs hq s r k v u y).1 *
        phaseQuat (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) (θ y),
      (endMonopole hqs hq s r k v u y).2 + conjugationForm (isLocalFrameOn_endFrame (s := s) hqs hq)
        (torusFrame q s 0) (fun z => phaseQuat (direction (isLocalFrameOn_endFrame (s := s) hqs hq)
          (torusFrame q s 0) z) (θ z)) y) := by
  obtain ⟨hA, hdet⟩ := endFrameMatrix_isRotation (s := s) hqs hq
  have ht := isLocalFrameOn_torusFrame (s := s) hqs hq
  have hb := fst_rotatedJet_rotatedJet (isLocalFrameOn_endFrame (s := s) hqs hq) ht
    (fun y => by
      rw [frameMatrix_eq_transpose ht _ (hA y), Matrix.transpose_transpose,
        mul_eq_one_comm.1 (hA y)])
    (fun y => by rw [frameMatrix_eq_transpose ht _ (hA y), Matrix.det_transpose, hdet y])
    (torusFrame q s 0) y (F y, fun i => frameDeriv (endFrame q s) i F y)
  change (rotQ (frameMatrix ht (endFrame q s) y)
      (rotatedConfiguration (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s)
        (torusFrame q s 0) (fun z => (F z).1) (fun z => (F z).2) y).1,
    fun j => ∑ n, frameMatrix ht (endFrame q s) y j n *
      ((rotatedConfiguration (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s)
        (torusFrame q s 0) (fun z => (F z).1) (fun z => (F z).2) y).2 n -
        frameRotationForm ht (endFrame q s) (torusFrame q s 0) n y)) = F y at hb
  rw [← hb]
  refine Prod.ext ?_ ?_
  · rw [h1, rotQ_spinorSMul (hA y) (hdet y)]
    have he0 : frameMatrix ht (endFrame q s) y *ᵥ Pi.single 0 1 =
        direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y := by
      rw [direction_eq_mulVec ht _ (hA y), direction_torusFrame hqs hq]
    rw [he0, ← Complex.exp_neg]
    simp [spinorSMul, phaseQuat, endMonopole, rotatedConfiguration, Complex.exp_re,
      Complex.exp_im, sub_eq_add_neg]
  · funext j
    dsimp only
    simp only [h2]
    rw [Pi.add_apply, congrFun (conjugationForm_phaseQuat (contMDiff_direction_endFrame hqs hq)
      (direction_endFrame_dotProduct_self hqs hq) (hθ.contMDiff.mdifferentiableAt (by simp))) j,
      frameDeriv_eq_sum_frameMatrix_smul ht (endFrame q s) j]
    simp only [frameDeriv_torusFrame, smul_eq_mul, Finset.mul_sum, endMonopole,
      rotatedConfiguration, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [frameD]; ring

/-- **Solutions of the core field with the constant limit are conjugates of vortices**, by a
phase about the core field. -/
theorem exists_eq_conjugated_endMonopole (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {v u : ℕ → ℝ → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (vortexGauge q s k (u k)))
    (huniq : ∀ ψ a, IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) ψ a →
      ∃ k : ℕ, TorusGaugeEquivalent q s ℓ (vortexSpinor r k (v k)) (vortexGauge q s k (u k)) ψ a)
    (hℓ : 0 < ℓ) {F : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hF : ContDiff ℝ ∞ F)
    (hFp : Periodic F (Pi.single 0 ℓ))
    (heq : ∀ y, seibergWittenAt (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
      (endPerturbation hqs hq s r) y (F y, fun i => frameDeriv (endFrame q s) i F y) = 0)
    (hlim : ∀ ε > 0, ∃ T, ∀ y, T ≤ coreDistSq y →
      |‖(F y).1‖ ^ 2 - normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq)
          (torusFrame q s 0) y) (F y).1 - 4 * r| ≤ ε ∧
        normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)
          (F y).1 ≤ ε) :
    ∃ (k : ℕ) (h : (Fin 3 → ℝ) → ℍ[ℝ]), ContDiff ℝ ∞ h ∧ Periodic h (Pi.single 0 ℓ) ∧
      ∀ y, normSq (h y) = 1 ∧
        imQ (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) =
          star (h y) *
            imQ (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) *
              h y ∧
        F y = ((endMonopole hqs hq s r k (v k) (u k) y).1 * h y,
          (endMonopole hqs hq s r k (v k) (u k) y).2 +
            conjugationForm (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) h y) := by
  obtain ⟨hG, hm⟩ := isTorusMonopole_rotatedConfiguration (r := r) hqs hq hℓ hF hFp heq hlim
  obtain ⟨k, θ, hθ, ⟨m, hθm⟩, hθψ, hθa⟩ := huniq _ _ hm
  beta_reduce at hθψ hθa
  have hθs : ContDiff ℝ ∞ θ := contDiff_angle hqs hq (hθ.differentiable (by simp)) fun j => by
    refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun y => ?_))
      (((contDiff_pi.1 hG.snd j).sub (contDiff_pi.1 (ha k) j)).div_const 2)
    simp only [hθa]
    ring
  have hn : ∀ y, direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y ⬝ᵥ
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y = 1 :=
    direction_endFrame_dotProduct_self hqs hq
  refine ⟨k, fun y => phaseQuat (direction (isLocalFrameOn_endFrame (s := s) hqs hq)
    (torusFrame q s 0) y) (θ y), ?_, fun y => ?_, fun y => ⟨normSq_phaseQuat (hn y) _,
    (star_phaseQuat_mul_imQ_mul (hn y) _).symm,
    eq_conjugated_endMonopole_of_gauge hqs hq F hθs y (hθψ y) (hθa y)⟩⟩
  · exact contDiff_phaseQuat (contMDiff_iff_contDiff.1 (contMDiff_direction_endFrame hqs hq)) hθs
  · show phaseQuat _ _ = phaseQuat _ _
    rw [periodic_direction_endFrame hqs hq y, hθm, phaseQuat_add_two_pi_mul]

end SeibergWitten.SolidTorus

end
