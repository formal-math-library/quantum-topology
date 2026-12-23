/-
The levels of the complexes of an exact field.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ComplexExists
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree
import Canon.Lemmas.MonopoleFloer.Levels.SlopeZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.LargeField.ZerosIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath

/-!
# The levels of the complexes of an exact field

Let an exact field have mild zeros.  The levels of the monopoles for a large multiple of the field
change slowly with the factor, and the reducible ones have large degrees.

## Main results

* `SeibergWitten.HeegaardPlug.IsFieldPath.exists_slope_le`: the slopes of the levels.
* `SeibergWitten.HeegaardPlug.IsFieldPath.eventually_hasHighReducibles`: the degrees.
* `SeibergWitten.HeegaardPlug.IsFieldPath.eventually_nonempty`: the complexes exist.
-/

open FarTopology.InstantonClosed Filter Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open FurtherProofs.PropertyP (frameDeriv_neg_frame frameVolume_neg_frame)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {F : ExactField o}

/-- The integral of the one-form along the field is positive. -/
theorem ExactField.HasMildZeros.integral_density_pos [Nonempty Y] [MeasurableSpace Y]
    [BorelSpace Y] (hF : F.HasMildZeros) : 0 < ∫ y, F.density y ∂frameVolume F.frame := by
  borelize Y
  have := isFiniteMeasure_frameVolume F.isFrame
  have := isOpenPosMeasure_frameVolume F.isFrame
  obtain ⟨C, p, hp, hC⟩ := hF.exists_volume_le
  obtain ⟨y, hy⟩ := (LargeField.ae_pos_of_rpow (by linarith) hC).exists
  have h1 : Continuous F.density := by
    simp only [funext F.density_eq_dotProduct]
    exact F.contMDiff_form.continuous.dotProduct F.contMDiff.continuous
  refine h1.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
    hF.density_nonneg (x := y) (hF.density_pos y fun h => ?_).ne'
  simp [h] at hy

variable [T2Space Y] {P : DataPath Y} (hP : IsFieldPath P F)

include hP

private theorem IsFieldPath.frame_opposite (t : ℝ) :
    P.opposite.frame t = fun k x => -F.frame k x :=
  funext₂ fun k x => congrArg Neg.neg (congrFun₂ (hP.frame_eq t) k x)

private theorem IsFieldPath.frameCurl_opposite (t : ℝ) (k : Fin 3) (y : Y) :
    frameCurl (P.opposite.isLocalFrameOn t) (fun k y => -F.form y fun _ => F.frame k y) k y =
      F.field y k := by
  have h0 := hP.frame_opposite t
  have h1 : (fun k y => -F.form y fun _ => F.frame k y) =
      fun k y => F.form y fun _ => P.opposite.frame t k y := funext₂ fun k y => by
    rw [h0]
    exact (map_neg ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      (0 : Fin 1)).symm (F.form y)) (F.frame k y)).symm
  rw [h1]
  refine frameCurl_eq_of_extDeriv_apply (he := P.opposite.isLocalFrameOn t) F.isSmoothForm
    (fun y a b => ?_) k y
  have h := F.extDeriv_apply y (-a) (-b)
  simp only [map_neg, LinearMap.neg_apply, neg_neg, Pi.neg_apply, neg_smul, ← smul_neg] at h
  rw [h0]
  exact h

variable [ConnectedSpace Y] (hF : F.HasMildZeros)

include hF

/-- **The slopes of the levels** of the complexes of an exact field. -/
theorem IsFieldPath.exists_slope_le {S : Set ℤ} (hS : S.Finite) (c₀ : ℝ) :
    ∃ C : ℝ, ∀ t ≥ C, ∀ x, IsStationary (P.opposite.datum t).isLocalFrameOn
        (P.opposite.datum t).field (P.opposite.datum t).perturbation x → ∀ T ∈ symmOps _,
      ‖T - (P.opposite.datum t).zeroPart x‖ ≤ 1 → ∀ m, (P.opposite.datum t).HasFlow T m → ∀ k ∈ S,
        let w := P.opposite.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) t x (m - k)
        |w t| ≤ C * t ∧ |deriv w t| ≤ C * (max (w t) 0 + 1) / t ^ (49 / 48 : ℝ) := by
  borelize Y
  have h0 := hP.frame_opposite
  obtain ⟨K, c, hc, -, h⟩ := hF.isGrowing.exists_energy (isCompact_singleton (x := 0))
  refine P.opposite.exists_slope_le_of_zeros (v := F.field) (b := 0)
    (l := fun y k => -F.form y fun _ => F.frame k y) (ξ := 0) (fun t => (h0 t).trans (h0 0).symm)
    F.contMDiff F.contMDiff_form.neg hc
    (M := K) (fun ε hε => ?_) ?_ (fun y k => hP.frameCurl_opposite 0 k y) contMDiff_const
    (fun y k => Cylinder.frameCurl_zero_form k y)
    (fun t y k => (congrFun (hP.form_eq t y) k).trans (sub_zero _).symm) hS c₀
  · obtain ⟨g, hg, h1⟩ := h ε hε
    refine ⟨-g, hg.neg, fun y => ?_⟩
    have h2 : (-fun k => -F.form y fun _ => F.frame k y) +
        (fun i => frameDeriv (P.opposite.frame 0) i (-g) y) =
          fun i => F.form y (fun _ => F.frame i y) + frameDeriv F.frame i g y := funext fun i => by
      have h3 : frameDeriv (P.opposite.frame 0) i (-g) y = frameDeriv F.frame i g y := by
        rw [h0, frameDeriv_neg_frame, frameDeriv, mfderiv_neg]
        exact neg_neg _
      exact congrArg₂ (· + ·) (neg_neg _) h3
    exact h2 ▸ h1 0 rfl y
  · rw [h0, frameVolume_neg_frame F.isFrame]
    exact hF.exists_volume_le_sq

/-- **Reducible zeros have large degrees**, for the data of an exact field. -/
theorem IsFieldPath.eventually_hasHighReducibles :
    ∀ᶠ r in atTop, (P.opposite.datum r).HasHighReducibles ⌊r⌋ := by
  borelize Y
  have h0 := hP.frame_opposite
  have h1 (t : ℝ) : frameVolume (P.opposite.frame t) = frameVolume F.frame := by
    rw [h0, frameVolume_neg_frame F.isFrame]
  obtain ⟨A, hA⟩ := hF.exists_volume_le_sq
  have h2 (t : ℝ) : ∫ y, (fun k => -F.form y fun _ => F.frame k y) ⬝ᵥ F.field y
      ∂frameVolume (P.opposite.frame t) ≤ -∫ y, F.density y ∂frameVolume F.frame := by
    rw [h1, ← integral_neg]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).le
    exact (neg_dotProduct _ _).trans (congrArg Neg.neg (F.density_eq_dotProduct y).symm)
  obtain ⟨C, hC⟩ := P.opposite.exists_hasHighReducibles_of_zeros (M := {0}) (v := fun _ => F.field)
    (l := fun _ y k => -F.form y fun _ => F.frame k y)
    (LargeField.isSmoothFunctionFamily_const F.contMDiff)
    (LargeField.isSmoothFunctionFamily_const F.contMDiff_form.neg)
    hP.frameCurl_opposite isCompact_singleton ⟨A, fun t _ => by rw [h1 t]; exact hA⟩
    hF.integral_density_pos fun t _ => h2 t
  filter_upwards [eventually_ge_atTop C] with r hr
  exact hC 0 rfl r hr P.opposite r ((h0 r).trans (h0 0).symm) rfl (funext (hP.form_eq r))

/-- **The complexes exist** at late times, for the data of an exact field. -/
theorem IsFieldPath.eventually_nonempty {N : ℕ} (hN : (P.datum 0).HasDegreePeriod N) (c : ℝ) :
    ∀ᶠ r in atTop, ∀ δ > 0, (reebComplexes P N c r δ).Nonempty := by
  filter_upwards [hP.eventually_hasHighReducibles hF] with r hr δ hδ
  exact DataPath.complexes_nonempty (hasPeriod_of_conjugate (h := 1) contMDiff_const
    (fun _ => norm_one) (fun y => by simp [DataPath.opposite]) hN) hr hδ

end SeibergWitten.HeegaardPlug
