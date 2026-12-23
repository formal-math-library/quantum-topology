/-
The masses of stationary solutions of the Seiberg-Witten equations for exact fields.
-/
import Canon.Lemmas.Manifold.SmoothFamilyIntegral
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The mass from the energy

The curvature of a stationary solution for the multiple `r G` of an exact field `G` is `r` times the
difference of the vector of the spinor and the field.  If the zeros of the field are mild, then the
integral of its length is bounded by the energy of the solution.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.four_pi_mul_energy`: the energy by the vector of the
  spinor.
* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros.exists_integral_le`: the bound.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {n : M → Fin 3 → ℝ}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The direction of a unit field. -/
theorem direction_eq (hn1 : ∀ x, n x ⬝ᵥ n x = 1) :
    SeibergWitten.direction G.isFrame (fun x => G.vector (n x) x) = n :=
  funext fun x => direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hn1 x

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The vector of the spinor of a solution is continuous. -/
private theorem continuous_spinorVector (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {r : ℝ} {x : MonopoleFloer.Field M}
    (hx : IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r fun _ => x) :
    Continuous fun y => spinorVector (n y) (x.2 y) := continuous_pi fun k => by
  have hdir := hn
  rw [← direction_eq (G := G) hn1] at hdir
  have h := ((isSmoothFunctionFamily_spinorVector hdir
    (isSmoothFunctionFamily_const (isPath_const_iff.1 hx).1.2) k).contMDiff 0).continuous
  rwa [direction_eq hn1] at h

/-- **The energy of a stationary solution** for a one-form. -/
theorem four_pi_mul_energy (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {W : M → Fin 3 → ℝ} (hWi : Integrable W (frameVolume G.frame)) {η : M → Fin 3 → ℝ}
    (hη : Continuous η) {r : ℝ} {x : MonopoleFloer.Field M}
    (hx : IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r fun _ => x) :
    4 * π * VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W x =
      ∫ y, η y ⬝ᵥ W y ∂frameVolume G.frame +
        ∫ y, r * (η y ⬝ᵥ (G.field y - spinorVector (n y) (x.2 y))) ∂frameVolume G.frame := by
  have := isLocallyFiniteMeasure_frameVolume G.isFrame
  have hξ := continuous_spinorVector hn hn1 hx
  obtain ⟨-, hxF, -⟩ := isPath_const_iff.1 hx
  rw [direction_eq hn1] at hxF
  have hi : Integrable (fun y => r * (η y ⬝ᵥ (G.field y - spinorVector (n y) (x.2 y))))
      (frameVolume G.frame) :=
    (continuous_const.mul (hη.dotProduct (G.contMDiff.continuous.sub
      hξ))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_add (integrable_dotProduct hη hWi) hi, VortexLine.energy,
    mul_inv_cancel_left₀ (by positivity)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : starCurvature G.isFrame (fun y => G.vector (n y) y) x.1 y =
      r • (spinorVector (n y) (x.2 y) - G.field y) := funext fun k => by
    rw [hxF y k]
    simp
  simp only [h, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- The energy for a one-form is bounded by its largest value and the mass on a set off which it
vanishes. -/
theorem abs_energy_le_setIntegral (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : M → Fin 3 → ℝ} (hWi : Integrable W (frameVolume G.frame))
    {η : M → Fin 3 → ℝ} (hη : Continuous η) {B : ℝ} (hB : ∀ y, ‖η y‖ ≤ B) {U : Set M}
    (hU : ∀ y ∉ U, η y = 0) {r : ℝ} (hr : 0 ≤ r) {x : MonopoleFloer.Field M}
    (hx : IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r fun _ => x) :
    |VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W x| ≤
      B * (∫ y, ‖W y‖ ∂frameVolume G.frame +
        ∫ y in U, r * ‖spinorVector (n y) (x.2 y) - G.field y‖ ∂frameVolume G.frame) := by
  have := isLocallyFiniteMeasure_frameVolume G.isFrame
  have hξ : Continuous fun y => r * ‖spinorVector (n y) (x.2 y) - G.field y‖ :=
    continuous_const.mul ((continuous_spinorVector hn hn1 hx).sub G.contMDiff.continuous).norm
  have h1 (f : M → Fin 3 → ℝ) (y : M) : ‖η y ⬝ᵥ f y‖ ≤ 3 * B * ‖f y‖ := by
    refine (abs_dotProduct_le (η y) _).trans ?_
    rw [mul_assoc]
    gcongr
    exact hB y
  have h2 := norm_integral_le_of_norm_le (hWi.norm.const_mul (3 * B)) (ae_of_all _ (h1 W))
  have h3 : ‖∫ y, r * (η y ⬝ᵥ (G.field y - spinorVector (n y) (x.2 y))) ∂frameVolume G.frame‖ ≤
      3 * B * ∫ y in U, r * ‖spinorVector (n y) (x.2 y) - G.field y‖ ∂frameVolume G.frame := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun y hy => by simp [hU y hy]]
    refine (norm_integral_le_of_norm_le ((hξ.integrable_of_hasCompactSupport
      (.of_compactSpace _)).integrableOn.const_mul (3 * B)) (ae_of_all _ fun y => ?_)).trans_eq
        (integral_const_mul _ _)
    rw [norm_mul, Real.norm_of_nonneg hr, mul_left_comm, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (h1 (fun y => G.field y - spinorVector (n y) (x.2 y)) y) hr
  rw [integral_const_mul] at h2
  have h4 := four_pi_mul_energy hn hn1 hWi hη hx
  have h5 := Real.pi_gt_three
  have h6 := (norm_add_le _ _).trans (add_le_add h2 h3)
  rw [← h4, ← mul_add, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs] at h6
  have h7 := abs_nonneg (VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W x)
  nlinarith

/-- The energy for a one-form is bounded by its largest value and the mass. -/
theorem abs_energy_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {W : M → Fin 3 → ℝ} (hWi : Integrable W (frameVolume G.frame)) {η : M → Fin 3 → ℝ}
    (hη : Continuous η) {B : ℝ} (hB : ∀ y, ‖η y‖ ≤ B) {r : ℝ} (hr : 0 ≤ r)
    {x : MonopoleFloer.Field M}
    (hx : IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r fun _ => x) :
    |VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W x| ≤
      B * (∫ y, ‖W y‖ ∂frameVolume G.frame +
        ∫ y, r * ‖spinorVector (n y) (x.2 y) - G.field y‖ ∂frameVolume G.frame) := by
  simpa using abs_energy_le_setIntegral hn hn1 hWi hη hB (U := univ) (by simp) hr hx

/-- The mass of a stationary solution grows at most linearly with its energy. -/
theorem HasMildZeros.exists_integral_le_mul_energy_add [T2Space M] (hG : G.HasMildZeros)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : M → Fin 3 → ℝ}
    (hWi : Integrable W (frameVolume G.frame)) : ∃ a b : ℝ, 0 ≤ a ∧ ∀ r ≥ 1, ∀ x,
      IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r (fun _ => x) →
        ∫ y, r * ‖spinorVector (n y) (x.2 y) - G.field y‖ ∂frameVolume G.frame ≤
          a * VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
            (fun y k => G.form y fun _ => G.frame k y) W x + b := by
  have hdir := hn
  rw [← direction_eq (G := G) hn1] at hdir
  have hl := G.contMDiff_form
  obtain ⟨K, c, hc, -, hg⟩ := hG.isGrowing.exists_energy (isCompact_singleton (x := 0))
  have hvol : ∃ C k : ℝ, 2 < k ∧ ∀ p ∈ ({0} : Set ℝ), ∀ ε > 0, (frameVolume G.frame).real
      {y | √(G.field y ⬝ᵥ G.field y) ≤ ε} ≤ C * ε ^ k := by
    borelize M
    exact hG.exists_volume_le.imp fun C hC => hC.imp fun k hk => ⟨hk.1, fun _ _ => hk.2⟩
  obtain ⟨κ, hκ, h⟩ := exists_integral_norm_spinorVector_sub_le_family (Λ := ℝ) (Ω := {0})
    (he := fun _ => G.isFrame) (u := fun _ y => G.vector (n y) y) (v := fun _ => G.field) (b := 0)
    (isFrameFamily_const G.isFrame) (fun _ => hdir) (fun _ y => by rw [direction_eq hn1, hn1])
    isCompact_singleton (isSmoothFunctionFamily_const G.contMDiff)
    (isSmoothFunctionFamily_const contMDiff_const) (isSmoothFunctionFamily_const hl) hc
    (fun p hp ε hε => (hg ε hε).imp fun g h => ⟨h.1, h.2 p hp⟩) hvol
  rw [direction_eq hn1] at h
  refine ⟨8 / c * (4 * π), κ - 8 / c * ∫ y, (fun k => G.form y fun _ => G.frame k y) ⬝ᵥ W y
    ∂frameVolume G.frame, by positivity, fun r hr x hx => (h 0 rfl r hr x hx).trans_eq ?_⟩
  rw [mul_assoc, four_pi_mul_energy hn hn1 hWi hl.continuous hx]
  ring

/-- **The mass** of a stationary solution is bounded by its energy. -/
theorem HasMildZeros.exists_integral_le [T2Space M] (hG : G.HasMildZeros)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : M → Fin 3 → ℝ}
    (hWi : Integrable W (frameVolume G.frame)) (E : ℝ) : ∃ C, ∀ r ≥ 1, ∀ x,
      IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r (fun _ => x) →
        VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
          (fun y k => G.form y fun _ => G.frame k y) W x ≤ E →
            ∫ y, r * ‖spinorVector (n y) (x.2 y) - G.field y‖ ∂frameVolume G.frame ≤ C := by
  obtain ⟨a, b, ha, h⟩ := hG.exists_integral_le_mul_energy_add hn hn1 hWi
  exact ⟨a * E + b, fun r hr x hx hE =>
    (h r hr x hx).trans (add_le_add_left (mul_le_mul_of_nonneg_left hE ha) b)⟩

end SeibergWitten.HeegaardPlug.ExactField
