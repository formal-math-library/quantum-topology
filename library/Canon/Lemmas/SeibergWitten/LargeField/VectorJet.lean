/-
The derivatives of a harmonic spinor and those of its vector.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.LargeField.CoefficientBound

/-!
# Derivatives of harmonic spinors

Let `φ` be a spinor that solves the Dirac equation, on a three-manifold with a spin-c structure
given by a unit field `n`.  Then the first derivatives of its vector determine the products of its
covariant derivatives with `n` and with the conjugate of `φ`.

## Main definition

* `SeibergWitten.LargeField.vectorJet`

## Main results

* `SeibergWitten.LargeField.vectorJet_spinorVector`
* `SeibergWitten.LargeField.exists_integral_inner_vectorJet`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Quaternion Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Jet

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Half the derivative of a field of vectors along `e j`, with half the component of its exterior
derivative as the real part. -/
def vectorJet (f : Y → Fin 3 → ℝ) (j : Fin 3) (y : Y) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (unitDeriv he (some j) (fun y => imQ (f y)) y -
    (frameCurl he (fun i y => f y i) j y : ℍ[ℝ]))

variable {he}

/-- The derivatives of the vector of a harmonic spinor. -/
theorem vectorJet_spinorVector (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsSmoothField x)
    (hd : ∀ᶠ z in 𝓝 y, dirac he u z (x.1 z) (x.2 z) (fun i => frameDeriv e i x.2 z) = 0)
    (j : Fin 3) :
    vectorJet he (fun y => spinorVector (direction he u y) (x.2 y)) j y =
      covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y * imQ (direction he u y) *
        star (x.2 y) := by
  have hφ : IsSmoothFunctionFamily fun (_ : ℝ) => x.2 := isSmoothFunctionFamily_const hx.2
  have hφN : IsSmoothFunctionFamily fun (_ : ℝ) y => x.2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have hz : IsPathAt he u 0 (MonopoleFloer.starCurvature he u x.1) 0 (fun _ => x) 0 y := by
    refine ⟨⟨isSmoothFunctionFamily_const hx.1, hφ⟩, .of_forall fun p k => by simp, ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually hd] with p hp
    rw [deriv_const, hp]
  have h1 := (spinorVector_system hdir hn hz).2 j
  set P := covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y *
    imQ (direction he u y) * star (x.2 y)
  have h2 : unitDeriv he (some j) (fun y => imQ (spinorVector (direction he u y) (x.2 y))) y =
      P - star P := by
    simp only [imQ_spinorVector]
    rw [unitDeriv_mul_star (a := fun _ => x.1) hφN hφ hdir hn (t := 0),
      covariantPath_mul_direction hdir hn _ hφ, sub_eq_add_neg]
    congr 1
    simp only [P, star_mul, star_star, star_imQ]
    noncomm_ring
  have h3 : phaseDeriv he u (fun _ => x.1) (fun _ => x.2) (some j) 0 y = P.re :=
    Quaternion.inner_def _ _
  rw [deriv_const, h3, zero_sub] at h1
  rw [vectorJet, h2, h1]
  ext <;> simp <;> ring

/-- The derivatives of a difference. -/
theorem vectorJet_sub {f g : Y → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ g) (j : Fin 3) (y : Y) :
    vectorJet he (fun y => f y - g y) j y = vectorJet he f j y - vectorJet he g j y := by
  have h1 := frameCurl_add_mul (he := he) hf hg (-1) j y
  have h2 : frameDeriv e j (fun y => imQ (f y) - imQ (g y)) y =
      frameDeriv e j (fun y => imQ (f y)) y - frameDeriv e j (fun y => imQ (g y)) y :=
    congrFun (congrFun (pathDeriv_sub (e := e)
      (isSmoothFunctionFamily_const (P := ℝ) (imQCLM.contMDiff.comp hf))
      (isSmoothFunctionFamily_const (P := ℝ) (imQCLM.contMDiff.comp hg)) (some j)) 0) y
  have h3 (y : Y) : imQ (f y - g y) = imQ (f y) - imQ (g y) := map_sub imQCLM _ _
  have h4 : (fun i y => (f y - g y) i) = fun i y => f y i + -1 * g y i := by
    funext i y
    rw [Pi.sub_apply]
    ring
  have h5 : ((frameCurl he (fun i y => f y i) j y + -1 * frameCurl he (fun i y => g y i) j y : ℝ) :
      ℍ[ℝ]) = frameCurl he (fun i y => f y i) j y - frameCurl he (fun i y => g y i) j y := by
    rw [neg_one_mul, ← sub_eq_add_neg, Quaternion.coe_sub]
  simp only [vectorJet, unitDeriv, h3, h2, h4, h1, h5, mul_sub, sub_mul]
  module

/-- The derivatives at a point depend on the field near the point only. -/
theorem vectorJet_congr {f g : Y → Fin 3 → ℝ} {y : Y} (h : f =ᶠ[𝓝 y] g) (j : Fin 3) :
    vectorJet he f j y = vectorJet he g j y := by
  rw [vectorJet, vectorJet, frameCurl_congr he fun i => h.mono fun z hz => congrFun hz i,
    unitDeriv, unitDeriv, frameDeriv_eq_of_eventuallyEq (h.mono fun z hz => congrArg imQ hz),
    h.self_of_nhds]

end Jet

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (hE : IsFrameFamily e)
  (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ)
include hE

/-- The derivatives of a smooth family of fields. -/
theorem IsFrameFamily.vectorJet {f : W → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f)
    (j : Fin 3) : IsSmoothFunctionFamily fun w => LargeField.vectorJet (he w) (f w) j :=
  ((hE.unitDeriv he (hf.clm_comp imQCLM) (some j)).sub ((hE.frameCurl (he := he) hf).clm_comp
    ((algebraMapCLM ℝ ℍ[ℝ]).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      j)))).const_smul (1 / 2)

/-- **Integration by parts.** -/
theorem exists_integral_inner_vectorJet [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {G : Fin 3 → W → Y → ℍ[ℝ]} (hG : ∀ j, IsSmoothFunctionFamily (G j)) :
    ∃ H : W → Y → ℍ[ℝ], IsSmoothFunctionFamily H ∧ ∀ w (f : Y → Fin 3 → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
        ∫ y, ∑ j, ⟪G j w y, LargeField.vectorJet (he w) f j y⟫ ∂frameVolume (e w) =
          ∫ y, ⟪H w y, imQ (f y)⟫ ∂frameVolume (e w) := by
  have hre : IsSmoothFunctionFamily fun w y j => FrameHodge.reCoord (G j w y) :=
    contMDiff_pi_space.2 fun j => (hG j).clm_comp FrameHodge.reCoord
  obtain ⟨H, hH, hH'⟩ : ∃ H : W → Y → ℍ[ℝ], IsSmoothFunctionFamily H ∧ ∀ w y, H w y =
      -(1 / 2 : ℝ) • (∑ j, (frameDivergence (he w) j y • G j w y +
        LargeField.unitDeriv (he w) (some j) (G j w) y) +
          imQ fun k => Manifold.frameCurl (he w) (fun i y => FrameHodge.reCoord (G i w y)) k y) :=
    ⟨_, ((IsSmoothFunctionFamily.sum fun j => ((hE.frameDivergence j).smul (hG j)).add
      (hE.unitDeriv he (hG j) (some j))).add
        ((hE.frameCurl (he := he) hre).clm_comp imQCLM)).const_smul _, fun w y => rfl⟩
  refine ⟨H, hH, fun w f hf => ?_⟩
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (f y) := imQCLM.contMDiff.comp hf
  have hGF (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ⟪G j w y, imQ (f y)⟫ :=
    contMDiff_bilin (innerSL ℝ) ((hG j).contMDiff w) hF
  have h1 (j : Fin 3) := integral_frameDeriv_add_frameDivergence_smul (he w) j
    ((hGF j).of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have h2 := FrameHodge.integral_sum_mul_frameCurl_comm (he w) (hre.contMDiff w) hf
  have hc1 := FrameHodge.contMDiff_frameCurl_pi (he w) hf
  have hc2 := FrameHodge.contMDiff_frameCurl_pi (he w) (hre.contMDiff w)
  have c1 (j : Fin 3) : Continuous fun y => Manifold.frameDeriv (e w) j
      (fun y => ⟪G j w y, imQ (f y)⟫) y + frameDivergence (he w) j y • ⟪G j w y, imQ (f y)⟫ :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn (he w) j) (hGF j)).continuous.add
      ((contMDiff_frameDivergence (he w) j).continuous.smul (hGF j).continuous)
  have c2 {a b : Y → Fin 3 → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous fun y => ∑ k, a y k * b y k :=
    continuous_finsetSum _ fun k _ => (continuous_pi_iff.1 ha k).mul (continuous_pi_iff.1 hb k)
  have c3 := c2 (hre.contMDiff w).continuous hc1.continuous
  have c4 := c2 hf.continuous hc2.continuous
  have h3 : ∫ y, (1 / 2 * ∑ j, (Manifold.frameDeriv (e w) j (fun y => ⟪G j w y, imQ (f y)⟫) y +
      frameDivergence (he w) j y • ⟪G j w y, imQ (f y)⟫) -
      1 / 2 * (∑ k, FrameHodge.reCoord (G k w y) *
          Manifold.frameCurl (he w) (fun i y => f y i) k y -
        ∑ k, f y k * Manifold.frameCurl (he w) (fun i y => FrameHodge.reCoord (G i w y)) k y))
      ∂frameVolume (e w) = 0 := by
    rw [integral_sub, integral_const_mul, integral_const_mul, integral_finsetSum, integral_sub, h2,
      Finset.sum_eq_zero fun j _ => h1 j]
    · simp
    · exact integrable_frameVolume (he w) c3
    · exact integrable_frameVolume (he w) c4
    · exact fun j _ => integrable_frameVolume (he w) (c1 j)
    · exact (integrable_frameVolume (he w) (continuous_finsetSum _ fun j _ => c1 j)).const_mul _
    · exact (integrable_frameVolume (he w) (c3.sub c4)).const_mul _
  have c5 : Continuous fun y => ⟪H w y, imQ (f y)⟫ :=
    (hH.contMDiff w).continuous.inner hF.continuous
  refine Eq.trans ?_ (add_zero _)
  rw [← h3, ← integral_add (integrable_frameVolume (he w) c5)]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    have h4 (j : Fin 3) := frameDeriv_inner_eq (he := he w) ((hG j).contMDiff w) hF j y
    have h5 (q : ℍ[ℝ]) (c : ℝ) : ⟪q, (c : ℍ[ℝ])⟫ = FrameHodge.reCoord q * c := by
      simp [FrameHodge.reCoord, Quaternion.inner_def]
    simp only [LargeField.vectorJet, hH', h4, real_inner_smul_right, real_inner_smul_left,
      inner_sub_right, inner_add_left, sum_inner, h5, inner_imQ, smul_eq_mul, mul_comm (f y _),
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  · exact integrable_frameVolume (he w) ((continuous_const.mul (continuous_finsetSum _
      fun j _ => c1 j)).sub (continuous_const.mul (c3.sub c4)))

end Family

end SeibergWitten.LargeField
