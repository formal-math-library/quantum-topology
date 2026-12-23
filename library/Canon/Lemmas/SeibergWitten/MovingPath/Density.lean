/-
A maximum principle for densities on the cylinder over a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorBarrier

/-!
# Densities inside a compact set

A density on the cylinder over a closed three-manifold with a formula of Bochner is bounded
inside a compact set, once a bounded function has a Laplacian which is large where the density is
large.  We compare the sum at its maximum, after a cut-off.

## Main results

* `SeibergWitten.MovingPath.exists_add_le_of_density`: the bound.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **A bound for a density** `u` that satisfies a formula of Bochner. -/
theorem exists_add_le_of_density {A B : Set (ℝ × Y)} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : A ⊆ interior B) : ∃ C, 0 ≤ C ∧ ∀ u f H : ℝ → Y → ℝ, IsSmoothFunctionFamily u →
      IsSmoothFunctionFamily f → ∀ a b c k l, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ k → 0 < l →
      (∀ p ∈ B, 0 ≤ u p.1 p.2 ∧ 0 ≤ H p.1 p.2 ∧ f p.1 p.2 ≤ 0) →
      (∀ p ∈ B, ∑ i, pathDeriv e i u p.1 p.2 ^ 2 ≤ 8 * u p.1 p.2 * H p.1 p.2) →
      (∀ p ∈ B, 2 * H p.1 p.2 - a * u p.1 p.2 - b ≤ metricLaplacian he u p.1 p.2) →
      (∀ p ∈ B, k * f p.1 p.2 + (a + C + k + l) * u p.1 p.2 - c ≤ metricLaplacian he f p.1 p.2) →
      ∀ p ∈ A, u p.1 p.2 + f p.1 p.2 ≤ (b + c) / l := by
  obtain ⟨ψ, hψ, hψ01, hψA, L, -, hLB, hψL⟩ := exists_cutoff isOpen_interior hA hAB
  obtain ⟨T, hT⟩ := hB.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_le (he := fun _ : ℝ => he) (isFrameFamily_const he)
    (isCompact_singleton (x := (0 : ℝ))) hψ T
  refine ⟨2 * K + 64 * K ^ 2, by positivity,
    fun u f H hu hf a b c k l ha hb hc hk hl h0 h1 h2 h3 p hp => ?_⟩
  have hχ : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y := ContMDiff.mul hψ hψ
  have hχu : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y * u t y := ContMDiff.mul hχ hu
  have hc' : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (b + c) / l := contMDiff_const
  have hbc : 0 ≤ (b + c) / l := by positivity
  have key := nonpos_of_metricLaplacian_pos he ((hχu.add hf).sub hc') hB isOpen_interior
    interior_subset (fun q hq hq' => ?_) (fun q hq h4 => ?_) (interior_subset (hAB hp))
  · rw [hψA p hp] at key
    linarith
  · rw [hψL q fun h => hq' (hLB h)]
    linarith [(h0 q hq).2.2]
  · have hqB := interior_subset hq
    obtain ⟨hψ1, -, hψ2⟩ := h 0 rfl q.1 (hT q hqB) q.2
    obtain ⟨hψ3, hψ4⟩ := hψ01 q.1 q.2
    obtain ⟨hu0, hH, hf0⟩ := h0 q hqB
    rw [metricLaplacian_sub he (hχu.add hf) hc', metricLaplacian_add he hχu hf,
      metricLaplacian_mul he hχ hu, metricLaplacian_mul he hψ hψ, metricLaplacian_const]
    have h5 (i) : pathDeriv e i (fun t y => ψ t y * ψ t y) q.1 q.2 =
        2 * ψ q.1 q.2 * pathDeriv e i ψ q.1 q.2 := by
      refine (congrFun (congrFun (pathDeriv_smul hψ hψ i) q.1) q.2).trans ?_
      simp only [smul_eq_mul]
      ring
    have h6 : ∑ i, pathDeriv e i (fun t y => ψ t y * ψ t y) q.1 q.2 * pathDeriv e i u q.1 q.2 =
        2 * ψ q.1 q.2 * ∑ i, pathDeriv e i ψ q.1 q.2 * pathDeriv e i u q.1 q.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h5]; ring
    rw [h6]
    set S := ∑ i, pathDeriv e i ψ q.1 q.2 * pathDeriv e i u q.1 q.2
    have h7 : S ^ 2 ≤ 4 * K ^ 2 * (8 * u q.1 q.2 * H q.1 q.2) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul ?_ (h1 q hqB) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      exact (Finset.sum_le_card_nsmul _ _ (K ^ 2) fun i _ => sq_le_sq' (abs_le.1 (hψ1 i)).1
        (abs_le.1 (hψ1 i)).2).trans_eq (by simp)
    set w := ψ q.1 q.2
    set x := u q.1 q.2
    set m := H q.1 q.2
    have h8 : |4 * w * S| ≤ 2 * w ^ 2 * m + 64 * K ^ 2 * x := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 16 * w ^ 2)
      linarith [sq_nonneg (2 * w ^ 2 * m - 64 * K ^ 2 * x)]
    have h9 : 0 ≤ ∑ i, pathDeriv e i ψ q.1 q.2 * pathDeriv e i ψ q.1 q.2 :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h10 : w * w ≤ 1 := mul_le_one₀ hψ4 hψ3 hψ4
    have h11 := mul_le_mul_of_nonneg_left (h2 q hqB) (mul_self_nonneg w)
    have h12 : -K ≤ w * metricLaplacian he ψ q.1 q.2 := by
      have h13 := mul_le_mul_of_nonneg_left (abs_le.1 hψ2).1 hψ3
      have h14 := mul_le_of_le_one_left hK hψ4
      linarith
    have h13 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h12 h12)
      (mul_nonneg zero_le_two h9)) hu0
    have h14 : (b + c) / l < x := by
      have h15 := mul_le_of_le_one_left hu0 h10
      linarith
    have h15 := (div_lt_iff₀ hl).1 h14
    have h16 := mul_le_of_le_one_left (mul_nonneg ha hu0) h10
    have h17 := mul_le_of_le_one_left hb h10
    have h18 : 0 ≤ k * (f q.1 q.2 + x) := by
      have h19 := mul_le_of_le_one_left hu0 h10
      exact mul_nonneg hk (by linarith)
    have h19 := h3 q hqB
    linarith [(abs_le.1 h8).1]

end SeibergWitten.MovingPath
