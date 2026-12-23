/-
Solutions of the Seiberg-Witten equations that are near each other on the sets of a cover.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.ScaledPhase

/-!
# Phases on a cover

Two sequences of solutions of the Seiberg-Witten equations may be near each other near each point,
up to a phase, with constants that depend on the part of the three-manifold. If finitely many parts
cover it, the solutions are near each other.

## Main results

* `SeibergWitten.VortexPosition.HasPhaseNear.change_scale`: other units of length.
* `SeibergWitten.VortexPosition.eventually_isNearWithin_of_iUnion`: phases on the sets of a cover.
-/

open Filter Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K X δ s : ℝ} {z z' : ℝ → MonopoleFloer.Field Y} {p : ℝ × Y}

theorem HasPhaseNear.mono {K' X' : ℝ} (h : HasPhaseNear he u K X δ s z z' p) (hs : 0 ≤ s)
    (hK : K ≤ K') (hX : X' ≤ X) : HasPhaseNear he u K' X' δ s z z' p where
  exists_phase := by
    obtain ⟨g, hg⟩ := h.exists_phase
    exact ⟨g, fun q hq => hg q (hq.mono (div_le_div_of_nonneg_right hX hs))⟩
  exists_le_norm := by
    obtain ⟨q, hq, hq'⟩ := h.exists_le_norm
    exact ⟨q, hq.mono (div_le_div_of_nonneg_right hK hs),
      hq'.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩
  norm_le := h.norm_le.trans (mul_le_mul_of_nonneg_right hK hs)

/-- **Other units of length**, up to a factor. -/
theorem HasPhaseNear.change_scale {L s' : ℝ} (h : HasPhaseNear he u K X δ s z z' p) (hs : 0 < s)
    (hs' : 0 < s') (h1 : s ≤ L * s') (h2 : s' ≤ L * s) (hX : 0 ≤ X) (hδ : 0 ≤ δ) :
    HasPhaseNear he u (K * L) (X / L) (δ * L) s' z z' p := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.norm_le) hs
  have hL : 0 < L := pos_of_mul_pos_left (hs.trans_le h1) hs'.le
  refine ⟨?_, ?_, h.norm_le.trans ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_phase
    refine ⟨g, fun q hq => (hg q (hq.mono ?_)).mono ?_ zero_le_one⟩
    · rw [div_div]
      exact div_le_div_of_nonneg_left hX hs h1
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hδ
  · obtain ⟨q, hq, hq'⟩ := h.exists_le_norm
    refine ⟨q, hq.mono ?_, h2.trans ?_⟩
    · rw [div_le_div_iff₀ hs hs', mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hK
    · linarith [mul_le_mul_of_nonneg_left hq' hL.le]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hK

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Phases on the sets of a cover** make one phase. -/
theorem eventually_isNearWithin_of_iUnion [CompactSpace Y] [T2Space Y]
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {ι : Type*} [Finite ι] {B : ι → Set Y}
    (hB : ⋃ i, B i = univ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {W : ℕ → ℝ → Y → Fin 3 → ℝ} {K : ℝ} (hW : ∀ᶠ n in atTop,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => W n p.1 p.2) ∧
        ∀ t y h, ‖VortexSurface.pathDeriv e (W n) t y h‖ ≤ K * r n * ‖h‖)
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (h : ∀ i, ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ B i,
      HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop,
      IsNearWithin he u (fun t y => ε * localScale (W n) (r n) t y) (z 0 n) (z 1 n) := by
  cases nonempty_fintype ι
  choose k hk using h
  set K' := |K| + ∑ i, |k i|
  have hK' : 0 ≤ K' := by positivity
  have h1 (i : ι) : k i ≤ K' := by
    have h2 := Finset.single_le_sum (f := fun i => |k i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [le_abs_self (k i), abs_nonneg K]
  obtain ⟨X, δ, C, hδ, h2⟩ := exists_isNearWithin_of_hasPhaseNear (he := he) hn hK' hε
  filter_upwards [hr.eventually_ge_atTop C, hr.eventually_gt_atTop 0, hW,
    eventually_all.2 fun i => hk i δ (max X 1) hδ (by positivity)] with n h3 h4 h5 h6
  refine h2 h3 h5.1 (fun t y x => (h5.2 t y x).trans ?_) fun p => ?_
  · gcongr
    exact (le_abs_self K).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hB.symm ▸ mem_univ p.2 : p.2 ∈ ⋃ i, B i)
    exact (h6 i p.1 p.2 hi).mono (localScale_pos h4).le (h1 i) (le_max_left _ _)

end SeibergWitten.VortexPosition
