/-
The normal field of a clock along a holomorphic curve.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal

/-!
# The normal field of a clock

The mean of the curvature against a one-form `η` with the weight `b` is a clock for the solutions
with vortices along a curve. It is the integral of `b η` over the curve, up to a factor. If the
curve moves, the clock changes by the product of the velocity with a normal field, which we define
here: it belongs to the normal part of the exterior derivative of `η`.

## Main definitions

* `SeibergWitten.VortexSurface.clockNormal`: the normal field of a clock.

## Main results

* `SeibergWitten.VortexSurface.mem_tsupport_of_clockNormal_ne_zero`: where it is not zero.
* `SeibergWitten.VortexSurface.isTestField_clockNormal`: it is smooth with compact support.
* `SeibergWitten.VortexSurface.imQ_mul_clockNormal`: it is a section of the line bundle.
* `SeibergWitten.VortexSurface.IsNormalSection.clockNormal_eq`: the field on the curve.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (b : ℝ → ℝ)
  (η : Y → Fin 3 → ℝ)

/-- The normal field of the clock that is given by the one-form `η` and the weight `b`: the
derivative of `σ` along the exterior derivative of `η`, turned by a right angle. -/
def clockNormal (t : ℝ) (y : Y) : ℍ[ℝ] :=
  b t • (imQ (v t y) * alphaPart (v t y) (direction he u y)
    (pathDeriv e σ t y (imQ fun k => frameCurl he (fun i y => η y i) k y)))

variable {he u v σ b η}

/-- The normal field of a clock is a section of the line bundle. -/
theorem imQ_mul_clockNormal (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ∀ t y, v t y ⬝ᵥ v t y = 1) (t : ℝ) (y : Y) : imQ (v t y) * clockNormal he u v σ b η t y =
      clockNormal he u v σ b η t y * imQ (direction he u y) := by
  rw [clockNormal, mul_smul_comm, smul_mul_assoc, mul_assoc (imQ (v t y)),
    ← imQ_mul_alphaPart (hv t y) (hn y)]

/-- The normal field of a clock lives where the clock does. -/
theorem mem_tsupport_of_clockNormal_ne_zero {t : ℝ} {y : Y} (h : clockNormal he u v σ b η t y ≠ 0) :
    b t ≠ 0 ∧ y ∈ tsupport η := by
  refine ⟨fun h0 => h (by simp [clockNormal, h0]), by_contra fun h0 => h ?_⟩
  have h1 : imQ (fun k => frameCurl he (fun i y => η y i) k y) = 0 := by
    refine (congrArg imQ (funext fun k => ?_)).trans (map_zero imQCLM)
    exact (frameCurl_congr he (μ' := fun _ _ => 0) (fun l =>
      (notMem_tsupport_iff_eventuallyEq.1 h0).mono fun y hy => congrFun hy l) k).trans
        (by simp [frameCurl, FrameHodge.frameDeriv_constant])
  have h2 : pathDeriv e σ t y 0 = 0 := (derivMap_apply σ (t, y) 0).symm.trans (map_zero _)
  rw [clockNormal, h1, h2, ← alphaMap_apply, map_zero, mul_zero, smul_zero]

/-- The normal field of a clock is smooth and has compact support. -/
theorem isTestField_clockNormal [CompactSpace Y]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hb : ContDiff ℝ ∞ b) (hb0 : HasCompactSupport b)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) :
    IsTestField univ (clockNormal he u v σ b η) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      imQ fun k => frameCurl he (fun i y => η y i) k p.2 :=
    imQCLM.contMDiff.comp ((FrameHodge.contMDiff_frameCurl_pi he hη).comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.1 p.2) :=
    imQCLM.contMDiff.comp hv
  have h3 := (contMDiff_alphaMap hn hv).clm_apply
    ((contMDiff_derivMap (he := he) hσ).clm_apply h1)
  have h4 := (hb.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ) (N := Y))).smul
    ((contDiff_fst.mul contDiff_snd).comp_contMDiff (h2.prodMk_space h3))
  refine ⟨h4.congr fun p => ?_, ?_, subset_univ _⟩
  · simp only [clockNormal, ← derivMap_apply]
    rfl
  · refine HasCompactSupport.intro' (hb0.isCompact.prod isCompact_univ)
      (isClosed_closure.prod isClosed_univ) fun p hp => ?_
    have h5 : b p.1 = 0 := by
      by_contra h
      exact hp ⟨subset_tsupport _ h, mem_univ _⟩
    simp [clockNormal, h5]

/-- The normal field of a clock on the curve itself. -/
theorem IsNormalSection.clockNormal_eq {Ω : Set (ℝ × Y)} {P B : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hσ : IsNormalSection he u v Ω σ P B) (hp : (t, y) ∈ Ω) (h0 : σ t y = 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) : clockNormal he u v σ b η t y = -(b t • derivMap e σ (t, y)
      (imQ (v t y) * imQ fun k => frameCurl he (fun i y => η y i) k y)) := by
  have h1 := hσ.imQ_mul_derivMap (p := (t, y)) hn hv h0
    (imQ fun k => frameCurl he (fun i y => η y i) k y)
  rw [hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp, smul_neg, neg_neg]
  exact congrArg (fun w => b t • (imQ (v t y) * w)) ((congrArg (alphaPart (v t y)
    (direction he u y)) (derivMap_apply (e := e) (σ := σ) (t, y) _).symm).trans
      ((isProj_alphaMap (hv1 t y) (hn1 y)).map_id _ h1))

end SeibergWitten.VortexSurface
