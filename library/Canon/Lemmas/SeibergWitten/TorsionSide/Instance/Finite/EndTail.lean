/-
Square integrals over the tail of an end of a datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.TailBound
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Control

/-!
# Tails of the ends of a datum

Where a configuration, read in the turned frame along the coordinates of an end, is a field of
small energy on the pieces of length two, its square and those of its derivatives along the frame
have small integral over the part of the end beyond a depth, with one constant for all data with
common bounds.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_tail_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **The tail of an end** is bounded by the energies on its pieces of length two, with a
constant in the bound of the datum only. -/
theorem exists_tail_le (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (d : P.PreData b),
      d.IsControlled r 𝓛 B → ∀ (i : Fin P.numEnds) (p : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ p →
      ∀ (W : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)) (a₀ : ℝ), 0 ≤ a₀ →
      (∀ y : Fin 3 → ℝ, a₀ < y 2 →
        flatReading d.isFrame d.endField p (d.endChart i y) = W y) →
      ∀ a, a₀ < a → ∀ bd : ℕ → ℝ,
      (∀ m : ℕ, neckEnergy (d.endCoord i).symm W (a + 2 * m) (a + 2 * m + 2) ≤ bd m) →
        (∫⁻ x in d.endChart i '' {y | a ≤ y 2}, ‖p x‖ₑ ^ 2 ∂frameVolume d.frame ≤
          ENNReal.ofReal C * ∑' m, ENNReal.ofReal (bd m)) ∧
        ∀ k, ∫⁻ x in d.endChart i '' {y | a ≤ y 2}, ‖frameDeriv d.frame k p x‖ₑ ^ 2
            ∂frameVolume d.frame ≤
          ENNReal.ofReal C * ∑' m, ENNReal.ofReal (bd m) := by
  obtain ⟨C, hC0, hC⟩ := exists_sq_le_energyDensity (𝓡 3) P.carrier
  refine ⟨|B| * (C * (1 + 3 * |B|) ^ 2), by positivity,
    fun r 𝓛 d hd i p hp W a₀ ha₀ hW a ha bd hbd => ?_⟩
  set K := 3 * |B|
  have hK0 : 0 ≤ K := by positivity
  set Φ := d.endChart i
  set A := (d.endCoord i).symm
  set O : Set (Fin 3 → ℝ) := {y | 0 < y 2}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_apply 2)
  have hU := d.isRotatedFlatRegion
  have hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ Φ O := (d.contMDiff_endChart i).contMDiffOn
  have hΦU : MapsTo Φ O {x | 0 < d.exhaustion x} := fun y hy =>
    show 0 < d.exhaustion (Φ y) by linarith [show 1 < d.exhaustion (Φ y) from d.mapsTo_endChart i hy]
  have hΦd : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y (Pi.single k 1) =
        flatField d.isFrame d.endField k (Φ y) := fun y hy => d.mfderiv_endChart i hy
  have hK : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      ‖fderiv ℝ (fun z => direction d.isFrame d.endField (Φ z)) y (Pi.single k 1)‖ ≤ K :=
    fun y hy k => by
      show ‖fderiv ℝ (fun z => (fun w => direction d.isFrame d.endField
        (P.endMap i (d.endCoord i) w)) (z + Pi.single 2 1)) y (Pi.single k 1)‖ ≤ K
      rw [fderiv_comp_add_right (f := fun w => direction d.isFrame d.endField
          (P.endMap i (d.endCoord i) w)) (Pi.single 2 1),
        d.fderiv_comp_endMap i (by simp; linarith)
          (d.contMDiff_direction_endField.mdifferentiableAt (by simp)) k]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => |B|) fun l _ => ?_).trans
        (le_of_eq (by simp [K])))
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (d.abs_axisTurn_le _ k l)).trans
        ((hd.norm_frameDeriv_direction_le _ l).trans (le_abs_self B))
  set O' : Set (Fin 3 → ℝ) := {y | a₀ < y 2}
  have hO' : IsOpen O' := isOpen_lt continuous_const (continuous_apply 2)
  have hsub : O' ⊆ O := fun y hy => ha₀.trans_lt hy
  have hWs : ContDiffOn ℝ ∞ W O' := ((((hU.contMDiffOn_flatReading d.isEndField.contMDiff
    d.isEndField.ne_zero hp.contMDiffOn).comp hΦ hΦU).contDiffOn).mono hsub).congr
      fun y hy => (hW y hy).symm
  have hden : ∀ y ∈ O', energyDensity (fun z => flatReading d.isFrame d.endField p (Φ z)) y =
      energyDensity W y := fun y hy => by
    have h : (fun z => flatReading d.isFrame d.endField p (Φ z)) =ᶠ[𝓝 y] W :=
      eventually_of_mem (hO'.mem_nhds hy) hW
    simp only [energyDensity, h.eq_of_nhds, h.fderiv_eq]
  have hbound : ∀ y ∈ O', ‖p (Φ y)‖ ^ 2 ≤ C * (1 + K) ^ 2 * energyDensity W y ∧
      ∀ k, ‖frameDeriv d.frame k p (Φ y)‖ ^ 2 ≤ C * (1 + K) ^ 2 * energyDensity W y :=
    fun y hy => by
      rw [← hden y hy]
      refine hC _ d.isFrame d.endField _ K hK0 O Φ hO hΦ hU hΦU hΦd p y (hsub hy) (hK y (hsub hy))
        (hp.mdifferentiableAt (by simp)) ?_
      exact ((hWs.congr fun z hz => hW z hz).differentiableOn (by simp)).differentiableAt
        (hO'.mem_nhds hy)
  have hcont : ContinuousOn (energyDensity W) O' := by
    have hW0 := hWs.continuousOn
    have hW1 := hWs.continuousOn_fderiv_of_isOpen hO' (by simp)
    have hI : Continuous fun q : ℍ[ℝ] => q.imI := Quaternion.continuous_imI
    have hJ : Continuous fun q : ℍ[ℝ] => q.imJ := Quaternion.continuous_imJ
    have hK : Continuous fun q : ℍ[ℝ] => q.imK := Quaternion.continuous_imK
    have hre : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
    have hpair : Continuous fun v : ℍ[ℝ] × (Fin 3 → ℝ) => pairing v v := by
      simp only [pairing]
      fun_prop
    exact (hpair.comp_continuousOn hW0).add (continuousOn_finsetSum _ fun k _ =>
      hpair.comp_continuousOn (hW1.clm_apply continuousOn_const))
  have key : ∀ g : P.carrier → ℝ, Continuous g →
      (∀ y ∈ O', g (Φ y) ≤ C * (1 + K) ^ 2 * energyDensity W y) →
      ∫⁻ x in Φ '' {y | a ≤ y 2}, ENNReal.ofReal (g x) ∂frameVolume d.frame ≤
        ENNReal.ofReal (|B| * (C * (1 + K) ^ 2)) *
          ∑' m, ENNReal.ofReal (bd m) := fun g hg hgle => by
    refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((hd.abs_det_le i).trans (le_abs_self B))
        (by positivity : (0 : ℝ) ≤ C * (1 + K) ^ 2))) _)
    refine (hU.setLIntegral_tail_le hΦ hΦU hΦd A (d.endCoord_symm_two i)
      (fun k y _ => d.endChart_add i (d.add_int_mem_endPeriods i k) y)
      (N := ⌈B⌉₊) (fun y z _ _ => hd.eq_of_endChart_eq_nat i) (ha₀.trans_lt ha) hg.measurable.ennreal_ofReal).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => ?_
    set S := neckBox (a + 2 * m) (a + 2 * m + 2)
    have hS : ∀ y ∈ S, A y ∈ O' := fun y hy => by
      show a₀ < A y 2
      rw [d.endCoord_symm_two i]
      linarith [(mem_neckBox.1 hy).2.2.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hc : ContinuousOn (fun y => energyDensity W (A y)) S :=
      hcont.comp A.continuous.continuousOn hS
    rw [ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    refine mul_le_mul_right ((setLIntegral_mono' measurableSet_Icc fun y hy =>
      ENNReal.ofReal_le_ofReal (hgle _ (hS y hy))).trans ?_) _
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_compact isCompact_Icc).const_mul _)
      (ae_of_all _ fun y => mul_nonneg (by positivity) (energyDensity_nonneg _ _)),
      integral_const_mul, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hbd m)) _
  have he : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ), ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [he]
  exact ⟨key _ (hp.continuous.norm.pow 2) fun y hy => (hbound y hy).1,
    fun k => key _ ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame k)
      hp).continuous.norm.pow 2) fun y hy => (hbound y hy).2 k⟩

end SeibergWitten.TorsionSide.TorusManifold.PreData
