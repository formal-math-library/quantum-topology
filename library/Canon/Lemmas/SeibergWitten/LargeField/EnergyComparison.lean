/-
The density of the energy of a solution with a large perturbation, up to small terms.
-/
import Canon.Lemmas.SeibergWitten.LargeField.APriori
import Canon.Lemmas.SeibergWitten.LargeField.EnergyDensity

/-!
# Both bounds of the density of the energy

## Main result

* `SeibergWitten.LargeField.exists_abs_dotProduct_curvature_sub_le`: the density of the energy is
  `r (1 - |α|²)`, up to a small part of it and a constant.
-/

open scoped Manifold ContDiff RealInnerProductSpace Quaternion
open Set Manifold FurtherProofs.MonopoleKnot MonopoleFloer

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  [T2Space Y] [CompactSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The density of the energy** is `r (1 - |α|²)`, up to a small part of it and a constant. -/
theorem exists_abs_dotProduct_curvature_sub_le {l W : Y → Fin 3 → ℝ} (hl : Continuous l)
    (hlv : ∀ y, l y ⬝ᵥ v y = 1) (hW : Continuous W) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ x, IsPath he u v b r (fun _ => x) → ∀ y,
      |l y ⬝ᵥ (W y - starCurvature he u x.1 y) -
        r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2)| ≤
          δ * (r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2)) + C := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_le_dotProduct_curvature (he := he) hdir hn hv hv1 hb hl hlv hW hδ
    hδ1
  have hl' (y : Y) : (2 • v y - l y) ⬝ᵥ v y = 1 := by
    rw [sub_dotProduct, smul_dotProduct, hlv, hv1]
    norm_num
  obtain ⟨C₂, hC₂, h2⟩ := exists_le_dotProduct_curvature (he := he) hdir hn hv hv1 hb
    (l := fun y => 2 • v y - l y) ((hv.continuous.const_smul 2).sub hl) hl' hW hδ hδ1
  obtain ⟨K, hK, h3⟩ := exists_isBoundedSolution (he := he) hdir hn hv hv1 hb
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun y => v y ⬝ᵥ (W y - b y))
    (Continuous.continuousOn <| continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp hv.continuous).mul
        ((continuous_apply k).comp (hW.sub hb.continuous)))
  refine ⟨C₁ + C₂ + K + 2 * |D| + 4 * K, by positivity, fun r hr x hx y => ?_⟩
  have hD0 := abs_nonneg D
  have hr0 : 0 < r := by linarith
  have h4 := h1 r (by linarith) x hx y
  have h5 := h2 r (by linarith) x hx y
  have h6 := h3 r (by linarith) x hx
  have h7 := h6.norm_beta_sq_le y
  have hF := fun k => (isPath_const_iff.1 hx).2.1 y k
  have h8 := sum_spinorVector_mul (direction he u y) (v y) (x.2 y)
  change _ = ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 - ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 at h8
  set m := ‖alphaPath he u v (fun _ => x) 0 y‖
  set s := ‖betaPath he u v (fun _ => x) 0 y‖
  have h9 : v y ⬝ᵥ (W y - starCurvature he u x.1 y) =
      v y ⬝ᵥ (W y - b y) + r * (1 - m ^ 2) + r * s ^ 2 := by
    have h5 := hv1 y
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, hF] at h5 h8 ⊢
    linear_combination r * h5 - r * h8
  have h10 : r * s ^ 2 ≤ 2 * K := by
    have : K / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    refine h7.trans ?_
    rw [mul_comm]
    gcongr
    nlinarith [sq_nonneg m]
  have h11 := (le_abs_self _).trans (hD y (mem_univ y))
  have h12 := le_max_right 0 (r * (1 - m ^ 2))
  have h13 : (2 • v y - l y) ⬝ᵥ (W y - starCurvature he u x.1 y) =
      2 * (v y ⬝ᵥ (W y - starCurvature he u x.1 y)) - l y ⬝ᵥ (W y - starCurvature he u x.1 y) := by
    rw [sub_dotProduct, smul_dotProduct, nsmul_eq_mul, Nat.cast_ofNat]
  have h14 := mul_le_mul_of_nonneg_left h12 (sub_nonneg.2 hδ1.le)
  rw [abs_le]
  constructor <;> linarith [le_abs_self D]

end SeibergWitten.LargeField
