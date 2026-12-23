/-
The levels of stationary pairs for large perturbations with zeros.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Slow
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.MonopoleFloer.Levels.ZerosValue
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Levels are energies

For a large perturbation that is the exterior derivative of a one-form and is small near curves
only, the levels of stationary pairs are their energies, up to errors that are small against the
energies.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_abs_levelAt_sub_le`
-/

open scoped ContDiff
open Manifold MonopoleFloer MeasureTheory SeibergWitten SeibergWitten.LargeField

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (P : DataPath Y) {l : ℝ → Y → Fin 3 → ℝ}
  (hl : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => l p.1 p.2)
  (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = P.form t y k)

include hl hdl in
/-- **Levels are energies**, up to errors that are small against the energies. -/
theorem exists_abs_levelAt_sub_le {M : Set ℝ} (hM : IsCompact M) (hvol : ∃ C, ∀ t ∈ M, ∀ ε > 0,
      (frameVolume (P.frame t)).real {y | √(P.form t y ⬝ᵥ P.form t y) ≤ ε} ≤ C * ε ^ 2)
    {S : Set ℤ} (hS : S.Finite) (c : ℝ → ℝ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ t ∈ M, ∀ x,
      IsStationary ((P.scale r).datum t).isLocalFrameOn ((P.scale r).datum t).field
        ((P.scale r).datum t).perturbation x →
      ∀ T ∈ FarTopology.InstantonClosed.symmOps _, ‖T - ((P.scale r).datum t).zeroPart x‖ ≤ 1 →
      ∀ m, ((P.scale r).datum t).HasFlow T m → ∀ k ∈ S,
        let D := P.datum t
        |(P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x (m - k) t - c t -
            (4 * Real.pi)⁻¹ * ∫ y, l t y ⬝ᵥ (starCurvature D.isLocalFrameOn D.field x.1 y -
              starCurvature D.isLocalFrameOn D.field 0 y) ∂frameVolume (P.frame t)| ≤
          C * r ^ (-(1 / 24) : ℝ) * (∫ y, r * ‖SeibergWitten.LargeField.spinorVector
            (SeibergWitten.direction D.isLocalFrameOn D.field y) ((√r)⁻¹ • x.2 y) - P.form t y‖
              ∂frameVolume (P.frame t) + 1) := by
  borelize Y
  obtain ⟨D, hD0, hD⟩ := P.exists_abs_chernSimonsDirac_add_le_of_zeros hM P.contMDiff_form
    (b := fun _ _ => 0) contMDiff_const hvol
  obtain ⟨N, hN⟩ := (hS.image fun k : ℤ => 2 * Real.pi ^ 2 * |(k : ℝ)|).bddAbove
  refine ⟨1 + D + |N|, by positivity, fun r hr t ht x hx T hT hTZ m hm k hk => ?_⟩
  have hN0 := abs_nonneg N
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hq : ((P.scale r).datum t).perturbation = LargeField.perturbation (P.form t) 0 r :=
    funext fun _ => Prod.ext
      (funext fun y => funext fun k => (sub_zero (r * P.form t y k)).symm) rfl
  have h1 := hD t ht r (by linarith) (P.scale r) t rfl rfl x hx.smooth
    (isPath_of_isStationary hr0 (hq ▸ hx)) T hT hTZ m hm
  -- the perturbation is the curl of `r l`
  have hlt : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (l t) :=
    hl.comp (contMDiff_const.prodMk contMDiff_id)
  have hDirac :
      diracOperator ((P.scale r).isLocalFrameOn t) ((P.scale r).datum t).field x.1 x.2 = 0 :=
    funext fun y => (add_zero _).symm.trans (congrFun (congrArg Prod.snd hx.gradient_eq_zero) y)
  have h2 := SliceDatum.value_eq_integral (D := (P.scale r).datum t) (c := r • P.form t)
    (l := r • l t) rfl ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hlt)
    (fun y k => (frameCurl_const_mul (P.isLocalFrameOn t) r (fun j =>
      (contMDiff_pi_space.1 hlt j y).mdifferentiableAt (by simp)) k).trans
        (congrArg (r * ·) (hdl t k y))) hx.smooth hDirac (m - k)
  intro D'
  set I := ∫ y, l t y ⬝ᵥ (starCurvature D'.isLocalFrameOn D'.field x.1 y -
    starCurvature D'.isLocalFrameOn D'.field 0 y) ∂frameVolume (P.frame t)
  have h3 : ∫ y, (r • l t) y ⬝ᵥ (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
      starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) =
        r * I := by
    simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]
    exact integral_const_mul r _
  set Z := chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (x.1, 0)
  set J := ∫ y, r * ‖spinorVector (SeibergWitten.direction D'.isLocalFrameOn D'.field y)
    ((√r)⁻¹ • x.2 y) - P.form t y‖ ∂frameVolume (P.frame t)
  have hJ : 0 ≤ J := integral_nonneg fun y => by positivity
  replace h1 : |Z + 2 * Real.pi ^ 2 * m| ≤ D * (r ^ (23 / 24 : ℝ) * (J + 1)) := h1
  replace h2 : ((P.scale r).datum t).value x (m - k) =
    Z + 2 * Real.pi ^ 2 * (m - k : ℤ) + 1 / 4 * (r * I) :=
      h2.trans (congrArg (fun a => Z + 2 * Real.pi ^ 2 * (m - k : ℤ) + 1 / 4 * a) h3)
  have h4 : (P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x (m - k) t =
      (Real.pi * r)⁻¹ * ((P.scale r).datum t).value x (m - k) + c t :=
    congrArg (fun z => (Real.pi * r)⁻¹ * ((P.scale r).datum t).value z (m - k) + c t) transfer_self
  have h5 : (P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x (m - k) t - c t -
      (4 * Real.pi)⁻¹ * I =
        (Real.pi * r)⁻¹ * (Z + 2 * Real.pi ^ 2 * m - 2 * Real.pi ^ 2 * k) := by
    rw [h4, h2]
    push_cast
    have := Real.pi_pos
    field_simp
    ring
  have h6 : |2 * Real.pi ^ 2 * (k : ℝ)| ≤ |N| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (hN ⟨k, hk, rfl⟩).trans (le_abs_self N)
  have h7 : r ^ (23 / 24 : ℝ) = r * r ^ (-(1 / 24) : ℝ) := by
    nth_rw 2 [← Real.rpow_one r]
    rw [← Real.rpow_add hr0]
    norm_num
  have h8 : 1 ≤ r ^ (23 / 24 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
  rw [h5, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine ((abs_sub _ _).trans (add_le_add h1 (h6.trans (le_mul_of_one_le_right hN0
    (one_le_mul_of_one_le_of_one_le h8 (by linarith : 1 ≤ J + 1)))))).trans ?_
  rw [h7]
  have h9 : D + |N| ≤ Real.pi * (1 + D + |N|) :=
    (by linarith : D + |N| ≤ 1 + D + |N|).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))
  have h10 := mul_le_mul_of_nonneg_right h9
    (by positivity : 0 ≤ r * r ^ (-(1 / 24) : ℝ) * (J + 1))
  linarith

end FurtherProofs.MonopoleKnot.DataPath
