import Canon.Other.Proofs.Lemmas.Analysis.RisingFunction
import Canon.Other.Proofs.Lemmas.Analysis.SimplexDirection
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Rising of affine functions carried by a map

An affine function on a convex set, carried to another space by a section of a strictly
differentiable map whose differential is injective along the set, rises along the image of each
direction which increases it. A function constant on a simplex does not rise along it.
-/

open Set Filter Metric
open scoped Topology

namespace Canon

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V : Submodule ℝ E} {Q : E → F} {A : E →L[ℝ] F} {p : E} {π : Y → F} {L : Y →L[ℝ] F} {y₀ : Y}
  {Λ : Y → E} {B : Set Y} {v : E} {w : Y}

/-- Let `Λ` lift `π` through `Q`, with differences in a subspace along which the differential of
`Q` is injective. Steps near `y₀` in a direction near `w` lift to steps in directions near the
vector `v` of the subspace over the image of `w`. -/
theorem exists_norm_lift_step_sub_le (hQ : HasStrictFDerivAt Q A p)
    (hinj : ∀ z ∈ V, A z = 0 → z = 0) (hπ : HasStrictFDerivAt π L y₀)
    (hΛ : Tendsto Λ (𝓝[B] y₀) (𝓝 p)) (hV : ∀ y ∈ B, ∀ y' ∈ B, Λ y - Λ y' ∈ V)
    (hlift : ∀ y ∈ B, Q (Λ y) = π y) (hv : v ∈ V) (hvw : A v = L w) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (a : ℝ) (y u : Y), 0 ≤ a → y ∈ B → y + a • u ∈ B → dist y y₀ < ε →
      dist (y + a • u) y₀ < ε → dist u w ≤ ε → ‖Λ (y + a • u) - Λ y - a • v‖ ≤ η * a := by
  obtain ⟨C, hC, hCA'⟩ : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ V, ‖z‖ ≤ C * ‖A z‖ := by
    obtain ⟨C, hC, hCA⟩ := LinearMap.exists_antilipschitzWith ((A : E →ₗ[ℝ] F).comp V.subtype)
      (LinearMap.ker_eq_bot'.2 fun z hz ↦ Subtype.ext (hinj z z.2 hz))
    exact ⟨C, by exact_mod_cast hC, fun z hz ↦ by
      simpa [dist_eq_norm] using hCA.le_mul_dist ⟨z, hz⟩ 0⟩
  set T := ‖L‖ + ‖w‖ + ‖v‖ + 2
  have hT : 2 ≤ T := by simp only [T]; linarith [norm_nonneg L, norm_nonneg w, norm_nonneg v]
  obtain ⟨ν, hν, hνC, hνη⟩ : ∃ ν : ℝ, 0 < ν ∧ C * ν ≤ 1 / 2 ∧ 4 * (C * ν * T) ≤ η := by
    refine ⟨min (1 / (2 * C)) (η / (4 * C * T)), by positivity, ?_, ?_⟩
    · calc C * min (1 / (2 * C)) (η / (4 * C * T)) ≤ C * (1 / (2 * C) : ℝ) := by
            gcongr; exact min_le_left _ _
        _ = 1 / 2 := by field_simp
    · calc 4 * (C * min (1 / (2 * C)) (η / (4 * C * T)) * T)
          ≤ 4 * (C * (η / (4 * C * T)) * T) := by gcongr; exact min_le_right _ _
        _ = η := by field_simp
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1
    (show ∀ᶠ q in 𝓝 (p, p), ‖Q q.1 - Q q.2 - A (q.1 - q.2)‖ ≤ ν * ‖q.1 - q.2‖ from
      hQ.isLittleO.def hν)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1
    (show ∀ᶠ q in 𝓝 (y₀, y₀), ‖π q.1 - π q.2 - L (q.1 - q.2)‖ ≤ ν * ‖q.1 - q.2‖ from
      hπ.isLittleO.def hν)
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.tendsto_nhdsWithin_nhds.1 hΛ δ₁ hδ₁
  refine ⟨min (min δ₂ δ₃) (min ν 1), by positivity, fun a y u ha hy hy' hd hd' hu ↦ ?_⟩
  obtain ⟨⟨hd2, hd3⟩, -⟩ := lt_min_iff.1 hd |>.imp_left lt_min_iff.1
  obtain ⟨⟨hd2', hd3'⟩, -⟩ := lt_min_iff.1 hd' |>.imp_left lt_min_iff.1
  obtain ⟨-, huν, hu1⟩ := le_min_iff.1 hu |>.imp_right le_min_iff.1
  rw [dist_eq_norm] at huν hu1
  set d := Λ (y + a • u) - Λ y
  have hzV : d - a • v ∈ V := V.sub_mem (hV _ hy' _ hy) (V.smul_mem _ hv)
  have hQd : ‖Q (Λ (y + a • u)) - Q (Λ y) - A d‖ ≤ ν * ‖d‖ :=
    h1 (y := (Λ (y + a • u), Λ y)) (by simpa [Prod.dist_eq] using ⟨h3 hy' hd3', h3 hy hd3⟩)
  have hπd : ‖π (y + a • u) - π y - a • L u‖ ≤ ν * (a * ‖u‖) := by
    have := h2 (y := (y + a • u, y)) (by simpa [Prod.dist_eq] using ⟨hd2', hd2⟩)
    simpa [norm_smul, abs_of_nonneg ha] using this
  rw [hlift _ hy', hlift _ hy] at hQd
  have hun : ‖u‖ ≤ T - 1 := by
    simp only [T]; linarith [norm_sub_norm_le u w, norm_nonneg L, norm_nonneg v]
  have hLu : ‖a • L (u - w)‖ ≤ a * (‖L‖ * ν) := by
    rw [norm_smul, Real.norm_of_nonneg ha]
    gcongr
    exact (L.le_opNorm _).trans (by gcongr)
  have hAz : ‖A (d - a • v)‖ ≤ ν * ‖d‖ + ν * (a * (T - 1)) + a * (‖L‖ * ν) := by
    have he : A (d - a • v) = -(π (y + a • u) - π y - A d) + (π (y + a • u) - π y - a • L u) +
        a • L (u - w) := by
      simp only [map_sub, map_smul, hvw, smul_sub]
      abel
    rw [he]
    refine (norm_add₃_le).trans (add_le_add (add_le_add ((norm_neg _).trans_le hQd) ?_) hLu)
    exact hπd.trans (by gcongr)
  have hd'' : ‖d‖ ≤ ‖d - a • v‖ + a * ‖v‖ := by
    have := norm_add_le (d - a • v) (a • v)
    rwa [sub_add_cancel, norm_smul, Real.norm_of_nonneg ha] at this
  have hz := hCA' _ hzV
  have h4 : C * ‖A (d - a • v)‖ ≤ C * ν * ‖d - a • v‖ + a * (C * ν * (2 * T)) := by
    have : ‖A (d - a • v)‖ ≤ ν * ‖d - a • v‖ + a * (ν * (‖v‖ + (T - 1) + ‖L‖)) := by
      nlinarith [mul_le_mul_of_nonneg_left hd'' hν.le]
    calc C * ‖A (d - a • v)‖ ≤ C * (ν * ‖d - a • v‖ + a * (ν * (‖v‖ + (T - 1) + ‖L‖))) := by
          gcongr
      _ ≤ C * (ν * ‖d - a • v‖ + a * (ν * (2 * T))) := by
          gcongr
          simp only [T]; linarith [norm_nonneg w]
      _ = _ := by ring
  nlinarith [norm_nonneg (d - a • v), mul_le_mul_of_nonneg_right hνC (norm_nonneg (d - a • v))]

/-- An affine function on a set lifting part of another space rises there along the directions
over which it increases. -/
theorem RisesWithinAt.of_lift {G : E → ℝ} {ℓ : E →L[ℝ] ℝ} {C : Set E}
    (hQ : HasStrictFDerivAt Q A p) (hinj : ∀ z ∈ V, A z = 0 → z = 0)
    (hπ : HasStrictFDerivAt π L y₀) (hΛ : Tendsto Λ (𝓝[B] y₀) (𝓝 p)) (hC : MapsTo Λ B C)
    (hG : ∀ q ∈ C, ∀ q' ∈ C, q - q' ∈ V ∧ G q - G q' = ℓ (q - q'))
    (hlift : ∀ y ∈ B, Q (Λ y) = π y) (hv : v ∈ V) (hvw : A v = L w) (hℓ : 0 < ℓ v) :
    RisesWithinAt (G ∘ Λ) w B y₀ := by
  obtain ⟨ε, hε, h⟩ := exists_norm_lift_step_sub_le hQ hinj hπ hΛ
    (fun y hy y' hy' ↦ (hG _ (hC hy) _ (hC hy')).1) hlift hv hvw
    (η := ℓ v / (2 * (‖ℓ‖ + 1))) (by positivity)
  refine ⟨ε, hε, ℓ v / 2, by positivity, fun a y u ha hy hy' hd hd' hu ↦ ?_⟩
  have hstep := h a y u ha hy hy' hd hd' hu
  set d := Λ (y + a • u) - Λ y
  have hle : |ℓ (d - a • v)| ≤ ℓ v / 2 * a := by
    refine ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hstep (norm_nonneg _))).trans ?_
    rw [← mul_assoc]
    gcongr
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg ℓ]
  have hGd : G (Λ (y + a • u)) - G (Λ y) = ℓ d := (hG _ (hC hy') _ (hC hy)).2
  rw [map_sub, map_smul, smul_eq_mul] at hle
  simp only [Function.comp_apply]
  nlinarith [(abs_le.1 hle).1]

end Canon
