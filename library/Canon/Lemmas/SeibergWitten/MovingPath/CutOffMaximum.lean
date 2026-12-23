/-
The maximum of a function on the cylinder over a three-manifold, after a cut-off.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueFamily

/-!
# The maximum after a cut-off

Let `w` be the square of a cut-off function on the cylinder over a closed three-manifold. At a
positive maximum of `w f` the number `w Δ f` is at most a multiple of `f`. So `f` is bounded inside
a compact set once its Laplacian is at least a multiple of its square.

## Main results

* `SeibergWitten.MovingPath.exists_le_of_lt_mul_metricLaplacian`: the maximum principle.
* `SeibergWitten.MovingPath.exists_le_div_of_mul_sq_le`: functions with `r f² ≤ Δ f`.
* `SeibergWitten.MovingPath.exists_le_div_of_mul_le`: bounded functions with `r f ≤ Δ f`.
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {A B : Set (ℝ × Y)}
  (hA : IsCompact A) (hB : IsCompact B) (hAB : A ⊆ interior B)

include hA hB hAB

/-- **The maximum principle after a cut-off.** -/
theorem exists_le_of_lt_mul_metricLaplacian : ∃ K, 0 ≤ K ∧ ∀ f : ℝ → Y → ℝ,
    IsSmoothFunctionFamily f → ∀ N, 0 ≤ N → (∀ p ∈ B, ∀ w, 0 < w → w ≤ 1 → N < w * f p.1 p.2 →
      K * f p.1 p.2 < w * metricLaplacian he f p.1 p.2) → ∀ p ∈ A, f p.1 p.2 ≤ N := by
  obtain ⟨ψ, hψ, hψ01, hψA, L, -, hLB, hψL⟩ := exists_cutoff isOpen_interior hA hAB
  obtain ⟨T, hT⟩ := hB.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_le (he := fun _ : ℝ => he) (isFrameFamily_const he)
    (isCompact_singleton (x := (0 : ℝ))) hψ T
  refine ⟨2 * K + 24 * K ^ 2, by positivity, fun f hf N hN hfN p hp => not_lt.1 fun hpN => ?_⟩
  have hχ : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y := ContMDiff.mul hψ hψ
  have hχf : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y * f t y := ContMDiff.mul hχ hf
  obtain ⟨q, hq, hm⟩ := hB.exists_isMaxOn ⟨p, interior_subset (hAB hp)⟩
    hχf.continuous.continuousOn
  have h1 : N < ψ q.1 q.2 * ψ q.1 q.2 * f q.1 q.2 :=
    (hpN.trans_eq (by simp [hψA p hp])).trans_le (hm (interior_subset (hAB hp)))
  have h2 : q ∈ interior B := hLB (by_contra fun h3 => by simp [hψL q h3, hN.not_gt] at h1)
  have hψ0 : 0 < ψ q.1 q.2 := (hψ01 q.1 q.2).1.lt_of_ne fun h => by simp [← h, hN.not_gt] at h1
  have hf0 : 0 < f q.1 q.2 := pos_of_mul_pos_right (hN.trans_lt h1) (mul_self_nonneg _)
  have h3 : ∀ᶠ x in 𝓝 q,
      ψ x.1 x.2 * ψ x.1 x.2 * f x.1 x.2 ≤ ψ q.1 q.2 * ψ q.1 q.2 * f q.1 q.2 :=
    eventually_of_mem (isOpen_interior.mem_nhds h2) fun x hx => hm (interior_subset hx)
  obtain ⟨h4, h5⟩ := pathLaplacian_nonpos he hχf h3
  have h6 (i : Option (Fin 3)) : pathDeriv e i (fun t y => ψ t y * ψ t y * f t y) q.1 q.2 = 0 := by
    cases i with
    | none =>
      exact IsLocalMax.deriv_eq_zero ((Continuous.prodMk_left q.2).continuousAt.eventually h3)
    | some i => exact h5 i
  obtain ⟨h7, -, h8⟩ := h 0 rfl q.1 (hT q hq) q.2
  obtain ⟨h9, h10⟩ := hψ01 q.1 q.2
  have h11 : metricLaplacian he (fun t y => ψ t y * ψ t y * f t y) q.1 q.2 ≤ 0 := by
    simpa [metricLaplacian, h5] using h4
  have h12 (i) : pathDeriv e i (fun t y => ψ t y * ψ t y) q.1 q.2 =
      2 * ψ q.1 q.2 * pathDeriv e i ψ q.1 q.2 := by
    refine (congrFun (congrFun (pathDeriv_smul hψ hψ i) q.1) q.2).trans ?_
    simp only [smul_eq_mul]
    ring
  have h13 (i) : ψ q.1 q.2 * pathDeriv e i f q.1 q.2 =
      -(2 * f q.1 q.2 * pathDeriv e i ψ q.1 q.2) := by
    have h := (congrFun (congrFun (pathDeriv_smul hχ hf i) q.1) q.2).symm.trans (h6 i)
    simp only [smul_eq_mul, h12] at h
    exact mul_left_cancel₀ hψ0.ne' (by linarith)
  have h14 : ∑ i, pathDeriv e i (fun t y => ψ t y * ψ t y) q.1 q.2 * pathDeriv e i f q.1 q.2 =
      -(4 * f q.1 q.2 * ∑ i, pathDeriv e i ψ q.1 q.2 * pathDeriv e i ψ q.1 q.2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h12]
    linear_combination 2 * pathDeriv e i ψ q.1 q.2 * h13 i
  have h15 : ∑ i, pathDeriv e i ψ q.1 q.2 * pathDeriv e i ψ q.1 q.2 ≤ 4 * K ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ (K ^ 2) fun i _ => (sq _).symm.trans_le (sq_le_sq'
      (abs_le.1 (h7 i)).1 (abs_le.1 (h7 i)).2)).trans_eq (by simp)
  have h16 := hfN q hq _ (mul_pos hψ0 hψ0) (mul_le_one₀ h10 h9 h10) h1
  rw [metricLaplacian_mul he hχ hf, metricLaplacian_mul he hψ hψ, h14] at h11
  have h17 : -K ≤ ψ q.1 q.2 * metricLaplacian he ψ q.1 q.2 := by
    have h18 := mul_le_mul_of_nonneg_left (abs_le.1 h8).1 h9
    have h19 := mul_le_of_le_one_left hK h10
    linarith
  have h18 := mul_le_mul_of_nonneg_left h17 hf0.le
  have h19 := mul_le_mul_of_nonneg_left h15 hf0.le
  linarith

/-- **Functions whose Laplacian is at least a multiple of their square.** -/
theorem exists_le_div_of_mul_sq_le : ∃ C, 0 ≤ C ∧ ∀ f : ℝ → Y → ℝ, IsSmoothFunctionFamily f →
    ∀ r, 0 < r → (∀ p ∈ B, 0 < f p.1 p.2 → r * f p.1 p.2 ^ 2 ≤ metricLaplacian he f p.1 p.2) →
      ∀ p ∈ A, f p.1 p.2 ≤ C / r := by
  obtain ⟨C, hC, h⟩ := exists_le_of_lt_mul_metricLaplacian he hA hB hAB
  refine ⟨C, hC, fun f hf r hr hfr => h f hf _ (by positivity) fun p hp w hw _ hpw => ?_⟩
  have h1 : 0 < f p.1 p.2 := pos_of_mul_pos_right ((div_nonneg hC hr.le).trans_lt hpw) hw.le
  have h2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hr).1 hpw) h1
  linarith [mul_le_mul_of_nonneg_left (hfr p hp h1) hw.le]

/-- **Bounded functions whose Laplacian is at least a multiple of them.** -/
theorem exists_le_div_of_mul_le : ∃ C, 0 ≤ C ∧ ∀ f : ℝ → Y → ℝ, IsSmoothFunctionFamily f →
    ∀ r T, 0 < r → 0 ≤ T → (∀ p ∈ B, f p.1 p.2 ≤ T) →
      (∀ p ∈ B, 0 < f p.1 p.2 → r * f p.1 p.2 ≤ metricLaplacian he f p.1 p.2) →
      ∀ p ∈ A, f p.1 p.2 ≤ C * T / r := by
  obtain ⟨C, hC, h⟩ := exists_le_of_lt_mul_metricLaplacian he hA hB hAB
  refine ⟨C, hC, fun f hf r T hr hT hfT hfr => h f hf _ (by positivity) fun p hp w hw _ hpw => ?_⟩
  have h1 : 0 < f p.1 p.2 := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hpw) hw.le
  have h2 := (div_lt_iff₀ hr).1 (hpw.trans_le (mul_le_mul_of_nonneg_left (hfT p hp) hw.le))
  have h3 : C < w * r := lt_of_mul_lt_mul_right (by linarith) hT
  linarith [mul_le_mul_of_nonneg_left (hfr p hp h1) hw.le, mul_lt_mul_of_pos_right h3 h1]

end SeibergWitten.MovingPath
