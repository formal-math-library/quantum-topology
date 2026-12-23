/-
Uniform estimates for the linearised Seiberg-Witten equations at nearby fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.PathProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformlyOnto
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The estimates at nearby fields

The uniform estimates for the linearised Seiberg-Witten equations near vortices along a surface
persist when the connection and the spinor change by a variation that moves the vortices by less
than their width.

## Main result

* `SeibergWitten.VortexSurface.exists_isUniformlyOnto_add`: the estimates at nearby fields.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The linearised equations at nearby fields. -/
theorem hessianMap_sub_apply {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      A p.1 p.2 - 2 * star (V p.1 p.2).fst)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      φ p.1 p.2 + (V p.1 p.2).snd) (W : testFields Y) (t : ℝ) (y : Y) :
    (hessianMap he (fun t y => A t y - 2 * star (V t y).fst) (fun t y => φ t y + (V t y).snd)
        hu hu0 hA' hφ' W - hessianMap he A φ hu hu0 hA hφ W).1 t y =
      shiftTerm (direction he u y) (V t y) (W.1 t y) := by
  have h := pathHessian_eq_add (he := he) (u := u) (s := 1) (V := W.1) (t := t) (y := y) A φ
    (fun t y => A t y - 2 * star (V t y).fst) (fun t y => φ t y + (V t y).snd)
  rw [sub_sub_cancel_left, add_sub_cancel_left, fieldTerm_eq_shiftTerm] at h
  exact sub_eq_iff_eq_add'.2 h

include hu hu0

omit hu [T2Space Y] in
/-- The slow values near the surface are not larger. -/
theorem IsUniformlyOnto.pathMean_slowValue_le {τ ρ : ℝ} {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} (h : IsUniformlyOnto he u v m τ ρ χ A φ)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {W : ℝ → Y → SpinorPair} (hW : IsCompactPath W) :
    pathMean e (fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y) (W t y)) ≤
      pathMean e W := by
  refine (hW.pathMean_le_mul he zero_le_one fun t y => ?_).trans_eq (one_mul _)
  have h2 := norm_slowHalf_le (hv1 t y).le (h.dotProduct_plane_le t y)
    (dotProduct_direction_self he u (hu0 y)).le (-1) (W t y)
  rw [slowHalf, if_neg (by norm_num)] at h2
  rw [norm_smul, Real.norm_of_nonneg (h.cutoff_mem t y).1, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.cutoff_mem t y).2).trans h2

omit [T2Space Y] in
/-- **Products with a slowly small variation** and their slow values. -/
theorem IsUniformlyOnto.pathMean_shiftTerm_le {τ ρ : ℝ} {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} (h : IsUniformlyOnto he u v m τ ρ χ A φ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) (hVs : IsSlowlySmall he u v m τ ρ χ V)
    (W : testFields Y) :
    pathMean e (fun t y => shiftTerm (direction he u y) (V t y) (W.1 t y)) ≤
        4 * ρ ^ (τ - 1 / 2) * pathFour e W.1 ∧
      pathMean e (fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y)
        (shiftTerm (direction he u y) (V t y) (W.1 t y))) ≤
          4 * (ρ ^ (τ - 1 / 2) * pathFour e (fastVariation he u v m χ W.1) +
            ρ ^ (τ - 1) * pathFour e W.1) := by
  have hn := (contMDiff_direction he u hu hu0).continuous
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hf {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) :
      Continuous fun p : ℝ × Y => fastVariation he u v m χ W p.1 p.2 :=
    continuous_fastMap hv h.continuous_plane h.continuous_cutoff hn hW
  refine ⟨(isTestField_coe W).isCompactPath.pathMean_le_of_windowFour_le he hV
    (by norm_num) (fun s => (hVs s).1) fun t y => norm_shiftTerm_le (hn1 y) _ _,
    pathMean_slowValue_le_mul (he := he) hV (hf hV) (isTestField_coe W).isCompactPath
      (isCompactPath_apply (fastMap he u v m χ) (fun _ => hf) W) (by norm_num : (0 : ℝ) ≤ 4)
      (fun s => (hVs s).1) (fun s => (hVs s).2) fun t y => ?_⟩
  have h2 := norm_smul_slowValue_pathQuadratic_le (hv1 t y) (h.dotProduct_plane_le t y) (hn1 y)
    (V t y) (W.1 t y) (h.cutoff_mem t y)
  rw [slowValue_shiftTerm (hv1 t y), smul_comm, norm_smul, Real.norm_of_nonneg zero_le_two]
  exact (mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq (by rw [← mul_assoc]; norm_num; rfl)

/-- **The estimates at nearby fields**: uniform estimates persist under variations that are slowly
small, with a larger power. -/
theorem exists_isUniformlyOnto_add : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ : ℝ) (v m : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => v p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      (∀ l, ∃ B, ∀ t y, ‖pathDerivs e A l t y‖ ≤ B ∧ ‖pathDerivs e φ l t y‖ ≤ B ∧
        ‖pathDerivs e V l t y‖ ≤ B) →
      IsUniformlyOnto he u v m τ ρ χ A φ → IsSlowlySmall he u v m τ ρ χ V →
      IsUniformlyOnto he u v m (N * τ) ρ χ (fun t y => A t y - 2 * star (V t y).fst)
        fun t y => φ t y + (V t y).snd := by
  refine ⟨64, by norm_num, fun τ hτ hNτ => ⟨400 ^ (1 / τ), ?_⟩⟩
  intro ρ v m χ A φ V hρ hv hv1 hA hφ hV hB h hVs
  have hρ1 : 1 ≤ ρ := (Real.one_le_rpow (by norm_num) (by positivity)).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hz : 100 * 4 ≤ ρ ^ τ := by
    have h1 := Real.rpow_le_rpow (by positivity) hρ hτ.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ.ne', Real.rpow_one] at h1
    exact le_trans (by norm_num) h1
  have hw : (ρ ^ τ) ^ 8 ≤ ρ ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by push_cast; linarith)
  have hn := contMDiff_direction he u hu hu0
  have hA' := contMDiff_sub_two_mul_star_fst hA hV
  have hφ' := contMDiff_add_snd hφ hV
  have h1 := h.isSlowlyOnto hv.continuous h.continuous_plane h.continuous_cutoff hn.continuous hu
    hu0 hA hφ hρ0 (by
      obtain ⟨C, hC⟩ := hB []
      exact ⟨C, fun t y => ⟨(hC t y).1, (hC t y).2.1⟩⟩)
  set L := hessianMap he A φ hu hu0 hA hφ
  set L' := hessianMap he (fun t y => A t y - 2 * star (V t y).fst)
    (fun t y => φ t y + (V t y).snd) hu hu0 hA' hφ'
  have hP (W : testFields Y) (t : ℝ) (y : Y) :
      ((L' - L) W).1 t y = shiftTerm (direction he u y) (V t y) (W.1 t y) :=
    hessianMap_sub_apply hu hu0 hA hφ hA' hφ' W t y
  have hz4 : ρ ^ τ / (ρ ^ (1 / 8 : ℝ)) ^ 4 = ρ ^ (τ - 1 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
    norm_num
  have hz8 : ρ ^ τ / (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ ^ (τ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
    norm_num
  have h2 := h1.add (P := L' - L) (C := 4) (by norm_num) hz hw (fun W => ?_) (fun W => ?_)
    fun W => ?_
  · rw [show L + (L' - L) = L' from LinearMap.ext fun W => add_sub_cancel _ _] at h2
    refine isUniformlyOnto_of_isSlowlyOnto hv.continuous h.continuous_plane h.continuous_cutoff
      hn.continuous hu hu0 hA' hφ' h2 hρ0 ?_ h.cutoff_mem h.dotProduct_plane_le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by push_cast; linarith)
  · exact (h.pathMean_slowValue_le hu0 hv1 (isTestField_coe W).isCompactPath).trans
      (le_mul_of_one_le_left (pathMean_nonneg _) (by norm_num))
  · have h2 := (h.pathMean_shiftTerm_le hu hu0 hv.continuous hv1 hV.continuous hVs W).1
    simp only [← hP] at h2
    rw [mul_div_assoc, hz4]
    exact h2
  · have h2 := (h.pathMean_shiftTerm_le hu hu0 hv.continuous hv1 hV.continuous hVs W).2
    simp only [← hP] at h2
    refine h2.trans_eq ?_
    change _ = 4 * ρ ^ τ * (pathFour e (fastVariation he u v m χ W.1) / _ + pathFour e W.1 / _)
    rw [← hz4, ← hz8]
    ring

end SeibergWitten.VortexSurface
