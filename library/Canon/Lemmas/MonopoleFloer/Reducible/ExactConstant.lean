/-
Tame perturbations with a constant gradient.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.MonopoleFloer.Reducible.Periods

/-!
# Constant perturbations are exact

A tame perturbation whose gradient is the same one-form `c` at every field is the gradient of a
function that is affine and gauge invariant. So `c` is orthogonal to the forms `g⁻¹ dg` of the
gauge transformations `g`. These contain the exact forms and enough others to find the harmonic
part of `c`, and what remains of `c` is `*dξ` for a one-form `ξ`.

## Main results

* `MonopoleFloer.IsTame.integral_sum_mul_eq_zero`: the orthogonality.
* `MonopoleFloer.IsTame.exists_exactPerturbation_eq`: the perturbation is exact.
-/

open Manifold Manifold.FrameHodge MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten (imQCLM spinorSMul)
open scoped ContDiff

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The imaginary part of the form `g⁻¹ dg` of a gauge transformation `g` is smooth. -/
theorem contMDiff_im_inv_mul_frameDeriv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => ((g y)⁻¹ * frameDeriv e k g y).im :=
  contMDiff_pi_space.2 fun k => Complex.imCLM.contMDiff.comp
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) (inv_mem_gaugeGroup hg).1
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1))

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : Y → Fin 3 → ℝ}

/-- A constant tame perturbation is orthogonal to the forms `g⁻¹ dg` of gauge transformations. -/
theorem IsTame.integral_sum_mul_eq_zero (h : IsTame he u fun _ => (c, 0)) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) :
    ∫ y, ∑ k, c y k * ((g y)⁻¹ * frameDeriv e k g y).im ∂frameVolume e = 0 := by
  obtain ⟨F, hF, hd⟩ := h.exists_gradient
  have h0 : gaugeField he u g 0 = (-2 : ℝ) •
      ((fun y k => ((g y)⁻¹ * frameDeriv e k g y).im, 0) : Field Y) := by
    ext <;> simp [gaugeField, spinorSMul]
  have hb : IsSmoothField (gaugeField he u g 0) := by
    rw [h0, Prod.smul_mk, smul_zero]
    exact ⟨((-2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      (contMDiff_im_inv_mul_frameDeriv he hg), contMDiff_const⟩
  have h00 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  -- the function is affine on the line through the transform of zero
  have h1 (s : ℝ) := IsGradientOf.hasDerivAt_line hd h00 hb s
  obtain ⟨-, -, h2⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s _ => h1 s
  rw [one_smul, zero_smul, zero_add, add_zero, hF g hg 0 h00, sub_self, zero_div] at h2
  have h3 : fieldInner e (c, 0) (gaugeField he u g 0) =
      -(1 / 2) * ∫ y, ∑ k, c y k * ((g y)⁻¹ * frameDeriv e k g y).im ∂frameVolume e := by
    rw [← integral_const_mul, h0]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Fin.sum_univ_three]
    simp
    ring
  linarith

/-- **Constant perturbations are exact.** -/
theorem IsTame.exists_exactPerturbation_eq (h : IsTame he u fun _ => (c, 0)) :
    ∃ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ ∧
      exactPerturbation he ξ = fun _ => (c, 0) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c :=
    (h.smooth 0 0 ⟨contMDiff_const, contMDiff_const⟩).1.comp
      (contMDiff_const (c := 0) |>.prodMk contMDiff_id)
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ := exists_signature_decomposition_smooth he (contMDiff_imQCLM hc)
  obtain ⟨-, hη⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq
  set f : Y → ℝ := fun y => reCoord (p y)
  set ξ : Y → Fin 3 → ℝ := fun y => imCoords (p y)
  set η : Y → Fin 3 → ℝ := fun y => imCoords (q y)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f := reCoord.contMDiff.comp hp
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ := imCoords.contMDiff.comp hp
  have hdf := contMDiff_frameDeriv_pi he hf
  have hη1 := (contMDiff_and_signature_eq_zero hη).1
  have hsum (y : Y) (k : Fin 3) : c y k = frameDeriv e k f y + exactForm he ξ y k + η y k := by
    have h1 := congrArg (imCoord k) (hpq y)
    rw [map_add, imCoord_signature he (hp.mdifferentiableAt (by simp)), imCoord_imQCLM] at h1
    exact h1.symm
  have hint {a b : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
      (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
      Integrable (fun y => ∑ k, a y k * b y k) (frameVolume e) :=
    integrable_pairing he ha.continuous hb.continuous
  have key {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
      ∫ y, ∑ k, frameDeriv e k f y * ((g y)⁻¹ * frameDeriv e k g y).im ∂frameVolume e +
        ∫ y, ∑ k, η y k * ((g y)⁻¹ * frameDeriv e k g y).im ∂frameVolume e = 0 := by
    have hA := contMDiff_im_inv_mul_frameDeriv he hg
    have h1 := h.integral_sum_mul_eq_zero hg
    have h2 := hint (contMDiff_exactForm (he := he) hξ) hA
    simp only [hsum, add_mul, Finset.sum_add_distrib] at h1
    rwa [integral_add ((hint hdf hA).fun_add h2) (hint hη1 hA), integral_add (hint hdf hA) h2,
      integral_exactForm_mul_eq_zero hξ hg, add_zero] at h1
  -- the exact part vanishes
  have hdf0 : (fun y k => frameDeriv e k f y) = 0 := by
    have h1 (y : Y) (k : Fin 3) : ((Complex.exp ((1 * f y : ℝ) * Complex.I))⁻¹ * frameDeriv e k
        (fun y => Complex.exp ((1 * f y : ℝ) * Complex.I)) y).im = frameDeriv e k f y := by
      have h2 := congrArg (fun z : Field Y => z.1 y k) (gaugeField_exp (he := he) (u := u) hf 0 1)
      simp only [gaugeField, orbitPath] at h2
      linarith
    have h2 := key (exp_mem_gaugeGroup hf 1)
    simp only [h1, mul_comm (η _ _), integral_frameDeriv_mul_eq_zero hf hη, add_zero] at h2
    exact eq_zero_of_pairing_self he hdf.continuous h2
  replace hdf0 (y : Y) (k : Fin 3) : frameDeriv e k f y = 0 := congrFun (congrFun hdf0 y) k
  -- the harmonic part vanishes
  have hη0 : η = 0 := by
    obtain ⟨n, b, hb, -, hspan, -, hper⟩ := exists_periods he
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan ▸ hη)
    have hr0 (i : Fin n) : r i = 0 := by
      obtain ⟨g, hg, hgi⟩ := hper (Pi.single i 1)
      have h1 := key hg
      have h2 (y : Y) : ∑ k, η y k * ((g y)⁻¹ * frameDeriv e k g y).im =
          ∑ j, r j * ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * b j y k := by
        simp only [← hr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      simp only [hdf0, zero_mul, Finset.sum_const_zero, integral_zero, zero_add, h2] at h1
      rw [integral_finsetSum _ fun j _ => (hint (contMDiff_im_inv_mul_frameDeriv he hg)
        ((mem_harmonicForms he).1 (hb j)).1).const_mul _] at h1
      simp only [integral_const_mul, hgi] at h1
      simpa [Pi.single_apply] using h1
    simp [← hr, hr0]
  refine ⟨ξ, hξ, funext fun _ => Prod.ext (funext fun y => funext fun k => ?_) rfl⟩
  simp [exactPerturbation, hsum, hdf0, hη0]

end MonopoleFloer
