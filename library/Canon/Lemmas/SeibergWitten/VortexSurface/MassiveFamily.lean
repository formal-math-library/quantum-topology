/-
The linearised Seiberg-Witten equations where the spinor is large, for a family of frames.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The estimate where the spinor is large, for a family of frames

The constant in the estimate for the linearised Seiberg-Witten equations where the spinor is large
depends on bounds for the frame of the three-manifold. So there is one constant for a smooth family
of frames in which the direction of the field is the same.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_integral_massive_le`: the estimate with one constant.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The terms of order zero of the extended Hessians for a smooth family of frames. -/
theorem isSmoothFunctionFamily_sliceTerm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : W → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (hE : IsFrameFamily e)
    (he : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e s) univ)
    {u : W → (y : Y) → TangentSpace (𝓡 3) y}
    (hn : IsSmoothFunctionFamily fun s => direction (he s) (u s)) :
    IsSmoothFunctionFamily fun s => sliceTerm (u s) 0 (he s) := by
  have hq : IsSmoothFunctionFamily fun s y => imQ (direction (he s) (u s) y) :=
    imQCLM.contMDiff.comp hn
  have hmul {p q : W → Y → ℍ[ℝ]} (hp : IsSmoothFunctionFamily p) (hq : IsSmoothFunctionFamily q) :
      IsSmoothFunctionFamily fun s y => p s y * q s y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq
  have hc (c : ℍ[ℝ]) : IsSmoothFunctionFamily fun (_ : W) (_ : Y) => c := contMDiff_const
  have hs := hE.structureFunction he
  refine contMDiff_clm_of_apply fun v => ?_
  set J := valueTriple v
  have h1 : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ fun p : W × Y =>
      linearizationSymbol (he p.1) (u p.1) p.2 0 0 (J, 0) := by
    refine ContMDiff.prodMk_space ?_ (ContMDiff.prodMk_space (contMDiff_pi_space.2 fun k => ?_) ?_)
    · simp only [linearizationSpinor, dirac, SeibergWitten.spinorDeriv, clifford, spinorSMul,
        zero_mul, mul_zero, smul_zero, sub_zero, add_zero]
      exact ContMDiff.sum fun i _ => ContMDiff.congr (hmul (hc (imQ (Pi.single i 1)))
        (((hmul (hE.spinCoeff he i) (hc J.1)).const_smul (1 / 2)).sub
          ((hmul (hmul (hc J.1) (hE.frameDeriv hq i)) hq).const_smul (1 / 2)))) fun p => by simp
    · have h0 (p : W × Y) : (quadraticPolar (direction (he p.1) (u p.1) p.2) (0 : ℍ[ℝ]) J.1
          (Pi.single k 1)).im = 0 := by
        simp [quadraticPolar_im, spinorInner, spinorSMul, clifford]
      simp only [linearizationForm, h0]
      exact (contMDiff_const.sub (contMDiff_const.sub (ContMDiff.sum fun m _ =>
        (hs _ _ m).mul contMDiff_const))).add contMDiff_const
    · have h0 (p : W × Y) : (spinorInner (direction (he p.1) (u p.1) p.2) J.1 (0 : ℍ[ℝ])).im =
          0 := by
        simp [spinorInner, spinorSMul]
      simp only [linearizationFunction, h0, sub_zero]
      exact contMDiff_const.mul (ContMDiff.sum fun i _ => contMDiff_const.add
        ((ContMDiff.sum fun j _ => hs j i j).mul contMDiff_const))
  exact (tripleValue.contMDiff.comp h1).congr fun p => by
    simp [sliceTerm]
    rfl

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Integrals of derivatives** are of lower order. The constant is a bound for the divergences of
the frame. -/
theorem abs_integral_pathDeriv_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k y, |frameDivergence he k y| ≤ C) {f : ℝ → Y → ℝ} (hf : IsTestField univ f)
    (k : Fin 4) : |∫ p : ℝ × Y, pathDeriv e f p.1 p.2 (unit k) ∂(volume.prod (frameVolume e))| ≤
      C * ∫ p : ℝ × Y, |f p.1 p.2| ∂(volume.prod (frameVolume e)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hF : IsLocalFrameOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × EuclideanSpace ℝ (Fin 3)) ∞ (cylinderFrame e)
    univ := isLocalFrameOn_cylinderFrame he
  have hd (p : ℝ × Y) : |frameDivergence hF k p| ≤ C := by
    rw [show frameDivergence hF k p = _ from
      FurtherProofs.PropertyP.frameDivergence_cylinderFrame he k p]
    exact Fin.cases (by simpa using hC0) (fun k => hC k p.2) k
  have h1 := integral_frameDeriv_add_frameDivergence_smul hF k (hf.1.of_le (by simp)) hf.2.1
  have h2 : IsTestField univ fun t y => frameDivergence hF k (t, y) * f t y :=
    ⟨(contMDiff_frameDivergence hF k).mul hf.1, hf.2.1.mul_left, subset_univ _⟩
  have h0 : frameVolume (cylinderFrame e) = volume.prod (frameVolume e) :=
    frameVolume_cylinderFrame he
  have h3 := integral_add ((hf.pathDeriv he (unit k)).integrable he) (h2.integrable he)
  rw [h0] at h1
  have h4 (p : ℝ × Y) := pathDeriv_unit_eq_frameDeriv (e := e)
    (hf.1.mdifferentiableAt (x := p) (by simp)) k
  rw [eq_neg_of_add_eq_zero_left (h3.symm.trans ((integral_congr_ae (ae_of_all _ fun p =>
    congrArg (· + _) (h4 p))).trans h1)), abs_neg, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (h2.integrable he).abs
    ((hf.integrable he).abs.const_mul C) fun p => ?_)
  exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hd p) (abs_nonneg _))

/-- **The estimate where the spinor is large** and nearly parallel, with one constant for a smooth
family of frames. -/
theorem exists_forall_integral_massive_le {e : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (hE : IsFrameFamily e)
    (he : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e s) univ) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {S : Set ℝ}
    (hS : IsCompact S) : ∃ C : ℝ, ∀ s ∈ S, ∀ (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (ς : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsTestField univ V → ς = 1 ∨ ς = -1 →
      let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • e s k y
      ∫ p : ℝ × Y, (‖φ p.1 p.2‖ ^ 2 - (∑ k, ‖spinorDeriv (he s) u A φ p.1 p.2 (unit k)‖) -
          C * ‖φ p.1 p.2‖) * ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume (e s))) ≤
        pathMean (e s) (pathHessian (he s) u ς A φ V) ^ 2 := by
  let u (s : ℝ) (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • e s k y
  have hdir (s : ℝ) : direction (he s) (u s) = m := funext fun y =>
    direction_sum_smul (he s) (by simpa only [dotProduct, ← sq] using hm1 y)
  have hu (s : ℝ) : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, u s y⟩ : TangentBundle (𝓡 3) Y) :=
    ContMDiff.sum_section fun k _ => (contMDiff_pi_space.1 hm k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn (he s) k)
  have hu0 (s : ℝ) (y : Y) : u s y ≠ 0 := fun h => by
    have h1 := hm1 y
    rw [← hdir s] at h1
    simp [direction, h] at h1
  have hq : IsSmoothFunctionFamily fun (_ : ℝ) y => imQ (m y) :=
    LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hm)
  obtain ⟨B₀, -, hB₀⟩ := exists_norm_le_of_isCompact hS (ι := Unit)
    (f := fun _ s => sliceTerm (u s) 0 (he s)) fun _ => isSmoothFunctionFamily_sliceTerm hE he
      (by simpa only [hdir] using LargeField.isSmoothFunctionFamily_const hm)
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_le_of_isCompact hS fun k => hE.frameDeriv hq k
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_le_of_isCompact hS
    (f := fun k s => frameDivergence (he s) k) fun k => ContMDiff.sum fun j _ =>
      hE.structureFunction he j k j
  refine ⟨2 * B₀ + 4 * B₁ + 4 * C₁, fun s hs A φ V ς hA hφ hV hς => integral_massive_le (hu s)
    (hu0 s) (hB₀ () s hs) (fun k t y => ?_) hC₁0 (fun f k hf => abs_integral_pathDeriv_le (he s)
      hC₁0 (fun k y => hC₁ k s hs y) hf k) hA hφ hV hς⟩
  rw [hdir]
  cases k using Fin.cases with
  | zero => rwa [pathDeriv_unit_zero, deriv_const, norm_zero]
  | succ k =>
    rw [pathDeriv_unit_succ]
    exact hB₁ k s hs y

end SeibergWitten.VortexSurface
