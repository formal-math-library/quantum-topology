/-
Sums of cosines of the coordinates on the torus of flat connections have tame gradients.
-/
import Canon.Lemmas.MonopoleFloer.Reducible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineTame

/-!
# Functions on the torus of flat connections

The gauge group acts on the coordinates of a connection by integral translations.  So the sum of the
cosines of the coordinates is gauge invariant, and its gradient is a tame perturbation.

## Main result

* `MonopoleFloer.isTame_coordinatePerturbation`
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {n : ℕ} {h : Fin n → Y → Fin 3 → ℝ}
include he

/-- The gauge group moves the coordinates on the torus by the periods of the forms. -/
theorem torusCoordinates_gaugeField (hh : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (h i))
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : Field Y} (hx : IsSmoothField x) (i : Fin n) :
    torusCoordinates e h (gaugeField he u g x).1 i = torusCoordinates e h x.1 i +
      ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k ∂frameVolume e := by
  have h0 (y : Y) : g y ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.2 y]; exact one_ne_zero)
  have h1 (k : Fin 3) : Continuous fun y => h i y k := (continuous_apply k).comp (hh i).continuous
  have h2 (k : Fin 3) : Continuous fun y => x.1 y k := (continuous_apply k).comp hx.1.continuous
  have h3 (k : Fin 3) : Continuous fun y => ((g y)⁻¹ * frameDeriv e k g y).im :=
    Complex.continuous_im.comp ((hg.1.continuous.inv₀ h0).mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1).continuous)
  have h4 := integral_sub (integrable_frameVolume he (G := fun y => ∑ k, x.1 y k * h i y k)
    (continuous_finsetSum _ fun k _ => (h2 k).mul (h1 k))) ((integrable_frameVolume he
      (G := fun y => ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k)
        (continuous_finsetSum _ fun k _ => (h3 k).mul (h1 k))).const_mul 2)
  rw [integral_const_mul] at h4
  have h5 (y : Y) : ∑ k, (gaugeField he u g x).1 y k * h i y k = ∑ k, x.1 y k * h i y k -
      2 * ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k := by
    simp only [gaugeField, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [torusCoordinates, h5]
  rw [h4]
  ring

variable [T2Space Y] [Nonempty Y]

/-- **The sum of the cosines of the coordinates on the torus of flat connections has a tame
gradient.** -/
theorem isTame_coordinatePerturbation
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hh : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (h i))
    (hg : ∀ g ∈ gaugeGroup Y, ∃ m : Fin n → ℤ, ∀ i,
      ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k ∂frameVolume e = m i) :
    IsTame he u (coordinatePerturbation e h fun x => ∑ i, Real.cos (2 * π * x i)) := by
  have hν : IsSmoothFunctionFamily fun (s : Fin n → ℝ) y k => -π * ∑ i, s i * h i y k := by
    refine contMDiff_pi_space.2 fun k => contMDiff_const.mul (ContMDiff.sum fun i _ => ?_)
    exact ((contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_fst).mul
      ((contMDiff_pi_space.1 (hh i) k).comp contMDiff_snd)
  have hc := IsPhaseFunction.form (e := e) hν
  set c : (Fin n → ℝ) → Field Y → ℝ := fun s x =>
    ∫ y, ∑ k, x.1 y k * (-π * ∑ i, s i * h i y k) ∂frameVolume e
  set m : Measure (Fin n → ℝ) := ∑ i, Measure.dirac (Pi.single i 1)
  set K : Set (Fin n → ℝ) := range fun i => Pi.single i 1
  have hK : IsCompact K := (finite_range _).isCompact
  have hm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : (Fin n → ℝ) → V) : ∫ s in K, f s ∂m = ∑ i, f (Pi.single i 1) := by
    rw [Measure.restrict_eq_self_of_ae_mem, integral_finsetSum_measure fun i _ =>
      integrable_dirac enorm_lt_top]
    · simp only [integral_dirac]
    · refine ae_finsetSum_measure_iff.2 fun i _ => ?_
      rw [ae_dirac_eq]
      exact mem_range_self i
  have h0 (i : Fin n) (y : Y) (k : Fin 3) :
      ∑ j, (Pi.single i 1 : Fin n → ℝ) j * h j y k = h i y k := by simp [Pi.single_apply]
  have h1 (x : Field Y) (i : Fin n) : c (Pi.single i 1) x = 2 * π * torusCoordinates e h x.1 i := by
    simp only [c, h0, torusCoordinates, mul_left_comm _ (-π), ← Finset.mul_sum]
    rw [integral_const_mul]
    ring
  have h2 : coordinatePerturbation e h (fun x => ∑ i, Real.cos (2 * π * x i)) =
      cosineGradient m K c fun s _ => (fun y k => 4 * (-π * ∑ i, s i * h i y k), 0) := by
    funext x
    have h2 (z : Fin n → ℝ) (i : Fin n) :
        fderiv ℝ (fun x : Fin n → ℝ => ∑ i, Real.cos (2 * π * x i)) z (Pi.single i 1) =
          -Real.sin (2 * π * z i) * (2 * π) := by
      have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin n) _ =>
        ((hasFDerivAt_apply (𝕜 := ℝ) i z).const_mul (2 * π)).cos
      rw [h3.fderiv]
      simp [Pi.single_apply]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp only [cosineGradient, hm, h0, h1, coordinatePerturbation, h2]
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [cosineGradient, coordinatePerturbation]
  rw [h2]
  refine hc.isTame he ⟨hu, hu0⟩ hK fun g hgg x hx => ?_
  obtain ⟨l, hl⟩ := hg g hgg
  rw [hm, hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, h1, torusCoordinates_gaugeField he hh hgg hx, hl, mul_add, mul_comm (2 * π) (l i : ℝ),
    Real.cos_add_int_mul_two_pi]

end MonopoleFloer
