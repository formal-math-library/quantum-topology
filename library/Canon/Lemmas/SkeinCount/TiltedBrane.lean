/-
Branes for a moving symplectic form.
-/
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.TiltedModel

/-!
# Tilted branes

A family of real spaces in `ℂ³` which are Lagrangian for a form that moves with them, and for the
form of another time only at the time zero.

## Main definition

* `SkeinsOnBranes.Flat.tilted`: the branes.
-/

noncomputable section

open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- The orientation of the coordinates taken pair by pair is that of the weighted form. -/
theorem isPositiveOrientation_weighted {a : ℝ} (ha : 0 < a) :
    (weighted ha).IsPositiveOrientation ambient :=
  fun _ => exists_frame_weighted ha

/-- The tilted half-spaces start along the rays. -/
theorem startsAlongRays_tilt (a s : ℝ) : StartsAlongRays (fun x => tilt a s (real x)) (IM := 𝓡 3)
    (fun _ => field) (fun w => tilt a s (chainMap w)) boundaryParam complexStructure := by
  intro m ν hν
  obtain ⟨r, w, hr, h⟩ := exists_inward m ν hν
  refine ⟨r, w, hr, ?_⟩
  have hd (x v : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real x v = real v := by
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  have hc : mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun w => tilt a s (chainMap w)) (boundaryParam m) ν =
      tilt a s (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap (boundaryParam m) ν) :=
    DFunLike.congr_fun ((tilt a s).hasFDerivAt.hasMFDerivAt.comp (boundaryParam m)
      (contMDiff_chainMap.mdifferentiable (by norm_num) (boundaryParam m)).hasMFDerivAt).mfderiv ν
  have h' := congrArg (tilt a s) h
  rw [map_neg, map_add, map_smul] at h'
  refine (congrArg Neg.neg hc).trans (h'.trans (congrArg₂ (· + ·)
    (congrArg ((sheetSign m * r) • ·) ?_) ?_))
  · exact ((congrArg (fun v => tilt a s (mulI v)) (hd _ field)).trans (tilt_mulI_field a s)).trans
      (congrArg mulI ((mfderiv_tilt_real a s _ field).trans (tilt_field a s))).symm
  · exact (congrArg (tilt a s) (hd _ w)).trans (mfderiv_tilt_real a s _ w).symm

section Moving

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {f : N → Fin 3 → ℂ}

/-- A map to `ℂ³`, moved by maps that depend on the time. -/
theorem contMDiff_moving {g : ℝ × (Fin 3 → ℂ) → Fin 3 → ℂ} (hg : ContDiff ℝ ∞ g)
    (hf : ContMDiff I 𝓘(ℝ, Fin 3 → ℂ) ∞ f) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun p : ℝ × N => g (p.1, f p.2) :=
  hg.contMDiff.comp (contMDiff_fst.prodMk_space (hf.comp contMDiff_snd))

theorem contMDiff_tilt (hf : ContMDiff I 𝓘(ℝ, Fin 3 → ℂ) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun p : ℝ × N => tilt (Real.exp p.1) p.1 (f p.2) :=
  contMDiff_moving (g := fun q => tilt (Real.exp q.1) q.1 q.2)
    (contDiff_tilt (a := Real.exp) (s := fun t => t) Real.contDiff_exp contDiff_id) hf

end Moving

/-- The tilts that grow with the time. -/
def tilting : ℝ × (Fin 3 → ℂ) ≃ₜ ℝ × (Fin 3 → ℂ) :=
  tiltHomeomorph Real.continuous_exp continuous_id

/-- **Branes for a moving form.**  At the time `s` the form has the weight `exp s`. -/
def tilted : RadialBraneFamily (fun s => weighted (Real.exp_pos s)) (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) where
  contDiffAt_form s x := by
    simp only [weighted, localTwoForm_const]
    exact (contDiff_const.add (((Real.contDiff_exp.comp contDiff_fst).sub contDiff_const).smul
      contDiff_const)).contDiffAt
  ambientOrientation := ambient
  isPositive_ambientOrientation s := isPositiveOrientation_weighted (Real.exp_pos s)
  map s x := tilt (Real.exp s) s (real x)
  contMDiff_map := contMDiff_tilt real.contMDiff
  isClosedEmbedding_map := tilting.isClosedEmbedding.comp isClosedEmbedding_track
  isLagrangian s := isLagrangian_tilt (Real.exp_pos s) s
  orientation := Manifold.Orientation.euclidean 3
  metric _ := metric
  contMDiff_metric := metric.contMDiff.comp contMDiff_snd
  vectorField _ _ := field
  contMDiff_vectorField := contMDiff_field
  transverse_vectorField _ _ h := absurd h field_ne_zero
  Chain := Chain
  chainOrientation := chainOrientation
  chainWeight := LocallyConstant.const _ 1
  chainMap s w := tilt (Real.exp s) s (chainMap w)
  contMDiff_chainMap := contMDiff_tilt contMDiff_chainMap
  isProperMap_chainMap := tilting.isProperMap.comp (isProperMap_id.prodMap isProperMap_chainMap)
  boundaryParam := boundaryParam
  boundaryOrientation := (Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := contMDiff_boundaryParam
  isBoundary := isBoundary_boundaryParam
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam s m := congrArg (tilt (Real.exp s) s) (chainMap_boundaryParam m)
  chainMap_notMem s w hw := by
    rintro ⟨x, hx⟩
    exact chainMap_notMem w hw ⟨x, (Function.LeftInverse.injective (tilt_neg_tilt _ s)) hx⟩
  startsAlongCovectors s := (startsAlongRays_tilt _ s).startsAlongCovectors
    (isLagrangian_tilt (Real.exp_pos s) s) (weighted_dual (Real.exp_pos s) s)
  isTransverse s w hw m h := absurd
    ⟨m, (Function.LeftInverse.injective (tilt_neg_tilt _ s)) h.symm⟩ (chainMap_notMem w hw)
  eventually_vectorField_eq_zero _ _ := .of_forall fun w hw m h => absurd
    ⟨m, (Function.LeftInverse.injective (tilt_neg_tilt _ _)) h.symm⟩ (chainMap_notMem w hw)
  chainComponent := LocallyConstant.const _ (0 : EuclideanSpace ℝ (Fin 3))
  chainComponent_boundaryParam _ := Subsingleton.elim _ _

/-- The forms have to move with the Lagrangians: that of the time `s` is Lagrangian for the form of
another time `t` only when `s = 0`. -/
theorem isLagrangianEmbedding_tilted_iff {s t : ℝ} :
    (weighted (Real.exp_pos t)).IsLagrangianEmbedding (𝓡 3) (tilted.map s) ↔ s = 0 ∨ s = t := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h.2.2 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    have h2 := (congrArg₂ (fun v w : Fin 3 → ℂ => weightedForm (Real.exp t) ![v, w])
      (mfderiv_tilt_real (Real.exp s) s 0 (EuclideanSpace.single 0 1))
        (mfderiv_tilt_real (Real.exp s) s 0 (EuclideanSpace.single 1 1))).symm.trans h1
    rw [weightedForm_apply, tilt_apply, tilt_apply] at h2
    have h3 : s * (Real.exp t - Real.exp s) = 0 := by
      simp [real_apply] at h2
      linear_combination h2
    exact (mul_eq_zero.1 h3).imp_right fun h => (Real.exp_injective (sub_eq_zero.1 h)).symm
  · rintro (rfl | rfl)
    · have h : tilted.map 0 = fun x => tilt (Real.exp t) 0 (real x) := funext fun x => by
        show tilt (Real.exp 0) 0 (real x) = _
        rw [tilt_apply, tilt_apply, mul_zero, mul_zero]
      exact h ▸ isLagrangian_tilt (Real.exp_pos t) 0
    · exact isLagrangian_tilt (Real.exp_pos s) s

end SkeinsOnBranes.Flat
