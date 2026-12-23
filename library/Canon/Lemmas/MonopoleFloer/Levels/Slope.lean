/-
The levels of large multiples of one perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SolutionValue
import Canon.Lemmas.MonopoleFloer.Levels.StationaryDerivative
import Canon.Lemmas.SeibergWitten.LargeField.FormEnergy
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The slopes of the levels for growing perturbations

Let the perturbations be `r v` for a field `v` of length one, and let `v` be the curl of a one-form
`l` that is `-1` on it.  The levels of stationary pairs are nearly integrals of the curvature
against `l`, which do not depend on `r`, so the levels change slowly with `r`.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_abs_chernSimonsDirac_add_le_of_isStationary`: the
  functional without perturbation and the degree nearly cancel each other.
* `FurtherProofs.MonopoleKnot.DataPath.exists_slope_le`: the slopes of the levels.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Set Manifold MonopoleFloer MeasureTheory SeibergWitten SeibergWitten.LargeField
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open Real in
/-- The level and its slope, by the value `V` and the energy `I`. -/
private theorem level_slope_le {B C N c₀ t I V : ℝ} (hB : 0 < B)
    (hC : 1 + B + |c₀| + 64 * (B + |N|) ^ 2 + 8 * (B + |N|) * (1 + |c₀| + B) ≤ C) (ht : C ≤ t)
    (h1 : 1 ≤ I + B) (h2 : I ≤ B * t) (hV : |V - t / 4 * I| ≤ B * (√t * (I + B)) + N) :
    |(π * t)⁻¹ * V + c₀| ≤ C * t ∧ |(π * t ^ 2)⁻¹ * (V - t / 4 * I)| ≤
      C * (max ((π * t)⁻¹ * V + c₀) 0 + 1) / t ^ (3 / 2 : ℝ) := by
  have hπ := pi_gt_three
  set A := B + |N|
  have hA : 0 < A := by positivity
  have hc := abs_nonneg c₀
  have h3 : 0 ≤ 8 * A * (1 + |c₀| + B) := by positivity
  have h4 : 0 ≤ 64 * A ^ 2 := by positivity
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hs1 : 1 ≤ √t := one_le_sqrt.2 ht1
  have hs : 8 * A ≤ √t := le_sqrt_of_sq_le (by linarith)
  have hst : √t * √t = t := mul_self_sqrt ht0.le
  -- the error
  have h5 : |V - t / 4 * I| ≤ A * (√t * (I + B)) := by
    have h6 : 1 ≤ √t * (I + B) := one_le_mul_of_one_le_of_one_le hs1 h1
    have := mul_le_mul_of_nonneg_left h6 (abs_nonneg N)
    linarith [le_abs_self N]
  have h6 : |V - t / 4 * I| ≤ t / 8 * (I + B) := by
    refine h5.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sqrt_nonneg t))
      (by linarith : 0 ≤ I + B)
    rw [hst] at this
    linarith
  set w := (π * t)⁻¹ * V with hw
  have hVw : V = t * (π * w) := by rw [hw]; field_simp
  have h7 := abs_le.1 h6
  have h8 : I + B ≤ 8 * π * (max (w + c₀) 0 + |c₀| + B) := by
    have h9 : t * (I - B) ≤ t * (8 * (π * w)) := by rw [hVw] at h7; linarith
    have h10 := le_of_mul_le_mul_left h9 ht0
    have h11 : w ≤ max (w + c₀) 0 + |c₀| := by linarith [le_max_left (w + c₀) 0, neg_abs_le c₀]
    have h12 := mul_le_mul_of_nonneg_left h11 (by linarith : 0 ≤ π)
    have h13 := mul_le_mul_of_nonneg_right hπ.le hB.le
    linarith
  have hpt : 0 < π * t := by positivity
  constructor
  · have h9 : |I| ≤ B * t := abs_le.2 ⟨by linarith [le_mul_of_one_le_right hB.le ht1], h2⟩
    have h10 : |V| ≤ t * (B * t) := by
      have h11 := abs_add_le (V - t / 4 * I) (t / 4 * I)
      rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : 0 < t / 4)] at h11
      have h12 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ t / 4)
      have h13 := mul_le_mul_of_nonneg_left (by linarith [le_mul_of_one_le_right hB.le ht1] :
        I + B ≤ 2 * (B * t)) (by positivity : 0 ≤ t / 8)
      have h14 : 0 ≤ t * (B * t) := by positivity
      linarith
    have h11 : |w| ≤ B * t := by
      rw [hw, abs_mul, abs_of_pos (inv_pos.2 hpt), inv_mul_le_iff₀ hpt]
      refine h10.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact le_mul_of_one_le_left ht0.le (by linarith)
    refine (abs_add_le _ _).trans ?_
    have h12 := le_mul_of_one_le_right hc ht1
    have h13 : (B + |c₀|) * t ≤ C * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  · have h9 : t ^ (3 / 2 : ℝ) = t * √t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add ht0, rpow_one, sqrt_eq_rpow]
    have h10 : 0 < t * √t := by positivity
    rw [h9, le_div_iff₀ h10, abs_mul, abs_of_pos (by positivity : 0 < (π * t ^ 2)⁻¹)]
    have h11 : (π * t ^ 2)⁻¹ * |V - t / 4 * I| ≤
        (π * t ^ 2)⁻¹ * (A * (√t * (8 * π * (max (w + c₀) 0 + |c₀| + B)))) := by
      refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
      gcongr
    refine (mul_le_mul_of_nonneg_right h11 h10.le).trans ?_
    have h12 : (π * t ^ 2)⁻¹ * (A * (√t * (8 * π * (max (w + c₀) 0 + |c₀| + B)))) * (t * √t) =
        8 * A * (max (w + c₀) 0 + |c₀| + B) := by
      calc _ = (π * t ^ 2)⁻¹ * (A * (8 * π * (max (w + c₀) 0 + |c₀| + B))) * (t * (√t * √t)) := by
            ring
        _ = _ := by rw [hst]; field_simp
    rw [h12]
    have h13 : 0 ≤ max (w + c₀) 0 := le_max_right _ _
    have h14 : max (w + c₀) 0 + |c₀| + B ≤ (1 + |c₀| + B) * (max (w + c₀) 0 + 1) := by nlinarith
    calc _ ≤ 8 * A * ((1 + |c₀| + B) * (max (w + c₀) 0 + 1)) :=
          mul_le_mul_of_nonneg_left h14 (by positivity)
      _ = 8 * A * (1 + |c₀| + B) * (max (w + c₀) 0 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- The derivative of the level. -/
private theorem hasDerivAt_level {V : ℝ → ℝ} {t I : ℝ} (ht : t ≠ 0)
    (h : HasDerivAt V (1 / 4 * I) t) (c₀ : ℝ) : HasDerivAt (fun s => (Real.pi * s)⁻¹ * V s + c₀)
      (-((Real.pi * t ^ 2)⁻¹ * (V t - t / 4 * I))) t := by
  have hπt : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
  refine (((((hasDerivAt_id t).const_mul Real.pi).fun_inv hπt).fun_mul h).add_const
    c₀).congr_deriv ?_
  simp only [id]
  field_simp
  ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The functional and the degree** of stationary pairs for large multiples of one field. -/
theorem exists_abs_chernSimonsDirac_add_le_of_isStationary (P : DataPath Y) {v l : Y → Fin 3 → ℝ}
    (hv : IsStableField (P.isLocalFrameOn 0) v) (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hlv : ∀ y, l y ⬝ᵥ v y = -1) :
    ∃ C > 0, ∀ r ≥ C, ∀ τ, P.frame τ = P.frame 0 → ∀ x,
      IsStationary (P.isLocalFrameOn τ) (P.datum τ).field (fun _ => (r • v, 0)) x →
      let I := ∫ y, l y ⬝ᵥ (starCurvature (P.isLocalFrameOn τ) (P.datum τ).field x.1 y -
        starCurvature (P.isLocalFrameOn τ) (P.datum τ).field 0 y) ∂frameVolume (P.frame τ)
      1 ≤ I + C ∧ I ≤ C * r ∧ ∀ T ∈ symmOps _, ‖T - (P.datum τ).zeroPart x‖ ≤ 1 →
        ∀ m, (P.datum τ).HasFlow T m →
          |chernSimonsDirac (P.isLocalFrameOn τ) (P.datum τ).field (x.1, 0) +
            2 * Real.pi ^ 2 * m| ≤ C * (√r * (I + C)) := by
  have hn := SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  obtain ⟨K, hK, hlK⟩ := ((hv.eventually_hasFrameBounds hn
    fun y => dotProduct_direction_self (P.isLocalFrameOn 0) _ ((P.datum 0).field_ne_zero y)).and
      (Filter.eventually_all.2 fun k =>
        eventually_abs_le (contMDiff_pi_space.1 hl k).continuous)).exists
  obtain ⟨B, hB0, hB⟩ := exists_integral_le_of_dotProduct_eq_neg_one (Y := Y) K
  obtain ⟨D, hD0, hD⟩ := P.exists_abs_chernSimonsDirac_add_le_of_isPath (M := {0})
    isCompact_singleton (isSmoothFunctionFamily_const hv.smooth) (fun _ => hv.dotProduct_self)
    (b := fun _ _ => 0) contMDiff_const
  have hK0 : 0 ≤ K := measureReal_nonneg.trans hK.volume_le
  have a1 : 0 ≤ D * (D + B) := by positivity
  have a2 : 0 ≤ K ^ 2 := by positivity
  have a3 : 0 ≤ K ^ 4 := by positivity
  refine ⟨1 + B + D + D * (D + B) + 9 * K ^ 2 + 18 * K ^ 4, by positivity,
    fun r hr τ hτ x hx => ?_⟩
  set A := 1 + B + D + D * (D + B) + 9 * K ^ 2 + 18 * K ^ 4 with hA
  have hK' (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (u' : (y : Y) → TangentSpace (𝓡 3) y) (h : e' = P.frame 0) (h' : u' = (P.datum 0).field) :
      HasFrameBounds he' u' v K := by
    subst h h'
    exact hK
  have hu : (P.datum τ).field = (P.datum 0).field := by
    change (fun y => ∑ k, P.direction y k • P.frame τ k y) = _
    rw [hτ]
    rfl
  have h1 := hK' _ (P.isLocalFrameOn τ) _ hτ hu
  have hr0 : 0 < r := by linarith
  have hx' := isPath_of_isStationary (v := v) (b := 0) hr0
    ((funext fun _ => Prod.ext (funext fun y => funext fun k => (sub_zero (r * v y k)).symm) rfl :
      (fun _ => (r • v, 0)) = LargeField.perturbation v 0 r) ▸ hx)
  obtain ⟨h2, h3⟩ := hD 0 rfl r (by linarith) P τ hτ rfl x hx.smooth hx'
  obtain ⟨h4, h5, -, -⟩ := hB _ _ _ v l h1 hl hlv (fun y k => hlK k y) r (by linarith) _ hx' h2
  have h6 : ‖∫ y, l y ⬝ᵥ (starCurvature (P.isLocalFrameOn τ) (P.datum τ).field x.1 y -
      starCurvature (P.isLocalFrameOn τ) (P.datum τ).field 0 y) ∂frameVolume (P.frame τ)‖ ≤
        3 * (K * (3 * r + 6 * K ^ 2)) * K := by
    have := isFiniteMeasure_frameVolume (P.isLocalFrameOn τ)
    have h7 (y : Y) (k : Fin 3) :
        |starCurvature (P.isLocalFrameOn τ) (P.datum τ).field x.1 y k| ≤ 3 * r := by
      rw [(isPath_const_iff.1 hx').2.1 y k, Pi.zero_apply, Pi.zero_apply, add_zero, abs_mul,
        abs_of_pos hr0, mul_comm 3]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hr0.le
      have h8 : |spinorVector (SeibergWitten.direction (P.isLocalFrameOn τ) (P.datum τ).field y)
          (((√r)⁻¹ • x.2) y) k| ≤ ‖((√r)⁻¹ • x.2) y‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_imQ (by simp), norm_imQ (h1.dotProduct_direction y)]
        ring
      linarith [h2 y, abs_apply_le_one (hv.dotProduct_self y) k]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => (norm_sum_le_of_le _
      (f := fun k => l y k * (starCurvature (P.isLocalFrameOn τ) (P.datum τ).field x.1 y -
        starCurvature (P.isLocalFrameOn τ) (P.datum τ).field 0 y) k) fun k _ =>
      (norm_mul_le _ _).trans (mul_le_mul (hlK k y) ((abs_sub _ _).trans (add_le_add (h7 y k)
        (h1.abs_starCurvature_zero_le y k))) (norm_nonneg _) hK0)).trans_eq (by simp))).trans
      (mul_le_mul_of_nonneg_left h1.volume_le (by positivity))
  set I := ∫ y, l y ⬝ᵥ (starCurvature (P.isLocalFrameOn τ) (P.datum τ).field x.1 y -
    starCurvature (P.isLocalFrameOn τ) (P.datum τ).field 0 y) ∂frameVolume (P.frame τ)
  replace h4 : 1 ≤ I + B := h4
  replace h5 : -∫ y, v y ⬝ᵥ starCurvature (P.isLocalFrameOn τ) (P.datum τ).field x.1 y
    ∂frameVolume (P.frame τ) ≤ B * (I + B) := h5
  refine ⟨by linarith, ?_, fun T hT hTZ m hm => (h3 T hT hTZ m hm).trans ?_⟩
  · refine (le_abs_self I).trans (h6.trans ?_)
    have h7 : K ^ 4 ≤ K ^ 4 * r := le_mul_of_one_le_right a3 (by linarith)
    have h8 : 0 ≤ (1 + B + D + D * (D + B)) * r := by positivity
    calc _ = 9 * K ^ 2 * r + 18 * K ^ 4 := by ring
      _ ≤ A * r := by rw [hA]; linarith
  · have h7 : D - ∫ y, v y ⬝ᵥ starCurvature (P.isLocalFrameOn τ) (P.datum τ).field x.1 y
        ∂frameVolume (P.frame τ) ≤ (D + B) * (I + B) := by
      linarith [le_mul_of_one_le_right hD0.le h4]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg r))
      hD0.le).trans ?_
    have h8 : D * (D + B) * (I + B) ≤ A * (I + A) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc _ = √r * (D * (D + B) * (I + B)) := by ring
      _ ≤ √r * (A * (I + A)) := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg r)
      _ = _ := by ring

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A primitive of a multiple of the exterior derivative `v` of `l`. -/
private theorem frameCurl_smul_eq_form (P : DataPath Y) {v l : Y → Fin 3 → ℝ} {t : ℝ}
    (hP : P.frame t = P.frame 0) (hform : P.form t = t • v)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hdl : ∀ k y, frameCurl (P.isLocalFrameOn 0) (fun k y => l y k) k y = v y k) (k : Fin 3)
    (y : Y) : frameCurl (P.isLocalFrameOn t) (fun k y => (t • l) y k) k y = P.form t y k := by
  have h (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (h : e' = P.frame 0) :
      frameCurl he' (fun k y => l y k) k y = v y k := by
    subst h
    exact hdl k y
  refine (frameCurl_const_mul (P.isLocalFrameOn t) t (fun j => ((contMDiff_pi_space.1 hl j)
    y).mdifferentiableAt (by simp)) k).trans ?_
  rw [h _ _ hP, hform]
  rfl

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem diracOperator_eq_zero {P : DataPath Y} {t : ℝ} {x : MonopoleFloer.Field Y}
    (hx : IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x) :
    diracOperator (P.isLocalFrameOn t) (P.datum t).field x.1 x.2 = 0 :=
  funext fun y => (add_zero _).symm.trans (congrFun (congrArg Prod.snd hx.gradient_eq_zero) y)

/-- **The value at a stationary pair** for a multiple of the exterior derivative `v` of `l`. -/
theorem value_eq_of_isStationary (P : DataPath Y) {v l : Y → Fin 3 → ℝ} {t : ℝ}
    (hP : P.frame t = P.frame 0) (hform : P.form t = t • v)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hdl : ∀ k y, frameCurl (P.isLocalFrameOn 0) (fun k y => l y k) k y = v y k)
    {x : MonopoleFloer.Field Y} (hx : IsStationary (P.isLocalFrameOn t) (P.datum t).field
      (P.datum t).perturbation x) (m : ℤ) :
    (P.datum t).value x m = chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (x.1, 0) +
      2 * Real.pi ^ 2 * m + t / 4 * ∫ y, l y ⬝ᵥ (starCurvature (P.isLocalFrameOn t)
        (P.datum t).field x.1 y - starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y)
          ∂frameVolume (P.frame t) := by
  borelize Y
  have h := SliceDatum.value_eq_integral (D := P.datum t) (c := P.form t) (l := t • l) rfl
    ((t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hl)
    (fun y k => P.frameCurl_smul_eq_form hP hform hl hdl k y) hx.smooth
    (diracOperator_eq_zero hx) m
  have h1 : ∫ y, (t • l) y ⬝ᵥ (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
      starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) =
        t * ∫ y, l y ⬝ᵥ (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
          starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) := by
    simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]
    exact integral_const_mul t _
  set I := ∫ y, l y ⬝ᵥ (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
    starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t)
  set Z := chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (x.1, 0)
  refine (h.trans (congrArg (fun a => Z + 2 * Real.pi ^ 2 * m + 1 / 4 * a) h1)).trans ?_
  ring

/-- **The slopes of the levels** for growing multiples of one field. -/
theorem exists_slope_le (P : DataPath Y) {v l : Y → Fin 3 → ℝ} (hP : ∀ t, P.frame t = P.frame 0)
    (hform : ∀ t, P.form t = t • v) (hv : IsStableField (P.isLocalFrameOn 0) v)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = -1)
    (hdl : ∀ k y, frameCurl (P.isLocalFrameOn 0) (fun k y => l y k) k y = v y k) {S : Set ℤ}
    (hS : S.Finite) (c₀ : ℝ) :
    ∃ C : ℝ, ∀ t ≥ C, ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (P.datum t).perturbation x → ∀ T ∈ symmOps _, ‖T - (P.datum t).zeroPart x‖ ≤ 1 →
      ∀ m, (P.datum t).HasFlow T m → ∀ k ∈ S,
        let w := P.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) t x (m - k)
        |w t| ≤ C * t ∧ |deriv w t| ≤ C * (max (w t) 0 + 1) / t ^ (3 / 2 : ℝ) := by
  borelize Y
  obtain ⟨B, hB0, hB⟩ := P.exists_abs_chernSimonsDirac_add_le_of_isStationary hv hl hlv
  obtain ⟨N, hN⟩ := (hS.image fun k : ℤ => 2 * Real.pi ^ 2 * |(k : ℝ)|).bddAbove
  have hmat (s t : ℝ) (y : Y) : frameMatrix (P.isLocalFrameOn s) (P.frame t) y = 1 := by
    rw [(hP t).trans (hP s).symm, frameMatrix_self]
  have hL : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => (p.1 • l) p.2 :=
    contMDiff_fst.smul (hl.comp contMDiff_snd)
  have hdL (t : ℝ) := P.frameCurl_smul_eq_form (hP t) (hform t) hl hdl
  refine ⟨1 + B + |c₀| + 64 * (B + |N|) ^ 2 + 8 * (B + |N|) * (1 + |c₀| + B),
    fun t ht x hx T hT hTZ m hm k hk => ?_⟩
  have hBt : B ≤ t := by
    have h0 : 0 ≤ 64 * (B + |N|) ^ 2 := by positivity
    have h1 : 0 ≤ 8 * (B + |N|) * (1 + |c₀| + B) := by positivity
    linarith [abs_nonneg c₀]
  have ht0 : t ≠ 0 := (hB0.trans_le hBt).ne'
  have hq : (P.datum t).perturbation = fun _ => (t • v, 0) := funext fun _ => by
    change (P.form t, (0 : Y → ℍ[ℝ])) = _
    rw [hform]
    rfl
  obtain ⟨h1, h2, h3⟩ := hB t hBt t (hP t) x (hq ▸ hx)
  have h4 := h3 T hT hTZ m hm
  have h8 := P.value_eq_of_isStationary (hP t) (hform t) hl hdl hx (m - k)
  have h9 := P.hasDerivAt_value_of_diracOperator_eq_zero hL hdL hx.smooth
    (diracOperator_eq_zero hx) (m - k)
  have h10 (y : Y) : P.formSpeed (fun s => s • l) t y = l y := funext fun k => by
    simp only [formSpeed, hmat, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    exact (hasDerivAt_mul_const (l y k)).deriv
  have h11 (y : Y) (i j : Fin 3) : P.strain t y i j = 0 := by simp [strain, hmat]
  simp only [h10, h11, zero_mul, Finset.sum_const_zero, integral_zero, mul_zero, sub_zero] at h9
  set I := ∫ y, l y ⬝ᵥ (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
    starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t)
  have h13 : |(P.datum t).value x (m - k) - t / 4 * I| ≤ B * (√t * (I + B)) + N := by
    have h14 : |2 * Real.pi ^ 2 * (k : ℝ)| ≤ N := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact hN ⟨k, hk, rfl⟩
    refine (congrArg abs ?_).trans_le ((abs_sub _ _).trans (add_le_add h4 h14))
    rw [h8]
    push_cast
    ring
  obtain ⟨h14, h15⟩ := level_slope_le hB0 le_rfl ht h1 h2 h13
  have h16 : P.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) t x (m - k) t =
      (Real.pi * t)⁻¹ * (P.datum t).value x (m - k) + c₀ :=
    congrArg (fun z => (Real.pi * t)⁻¹ * (P.datum t).value z (m - k) + c₀) transfer_self
  have h17 : HasDerivAt (P.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) t x (m - k))
      (-((Real.pi * t ^ 2)⁻¹ * ((P.datum t).value x (m - k) - t / 4 * I))) t := by
    have h18 := hasDerivAt_level ht0 h9 c₀
    exact h18.congr_deriv (congrArg (fun z => -((Real.pi * t ^ 2)⁻¹ *
      ((P.datum t).value z (m - k) - t / 4 * I))) transfer_self)
  change |_| ≤ _ ∧ |deriv _ _| ≤ _ * (max _ _ + _) / _
  rw [h16, h17.deriv, abs_neg]
  exact ⟨h14, h15⟩

end FurtherProofs.MonopoleKnot.DataPath
