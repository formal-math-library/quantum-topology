/-
The small part of the spinor of a solution over an open set of the cylinder.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorSpinor

/-!
# The small part of the spinor inside an open set

Let `φ = α + β` be the spinor of a solution with the perturbation `r v - b` over an open set of the
cylinder, for large `r`.  On compact subsets `r |β|²` is at most a multiple of `1 - |α|² + κ / r`,
with the same constant for a compact family of structures.

## Main result

* `SeibergWitten.LargeField.exists_mul_norm_sq_betaPath_le_inside`: the bound of `β`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1) (hb : IsSmoothFunctionFamily b)
  {O A : Set (ℝ × Y)} (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O)

include hE hdir hn hM hv hv1 hb hO hA hAO in
/-- **The bound of the part `β` inside an open set.** -/
theorem exists_mul_norm_sq_betaPath_le_inside : ∃ κ, 1 ≤ κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ z,
    (∀ p ∈ O, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) →
    (∀ p ∈ O, ‖(z p.1).2 p.2‖ ≤ 2) → ∀ p ∈ A,
      r * ‖betaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 ≤
        κ * (1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 + κ / r) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨B, hB, hAB, hBO⟩ := exists_compact_between hA hO hAO
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨l, hl, h'⟩ := exists_norm_sq_spinor_le_inside hE hdir hn hM hv hv1 hb hO hB hBO
  obtain ⟨C, hC, H⟩ := exists_le_of_le_pathLaplacian (he := he) hE hM isOpen_interior hA hAB
  have hl0 : 0 ≤ l := by linarith
  set k := 2 * K ^ 2
  set k' := 9 * K ^ 2 + 9 / 2 * k * K + 9 / 8 * k * K ^ 2 + 9 / 4 * k ^ 2 * K ^ 2 + k * l + 2
  have hk : 0 ≤ k := by positivity
  have hk' : 0 ≤ k' := by positivity
  set k'' := k' + (C * (2 + 2 * k) + 3)
  have hk'' : 0 ≤ k'' := by positivity
  refine ⟨k + k'' + l + K ^ 2 + 1, by linarith [sq_nonneg K], fun w hw r hr z hz hφ p hp => ?_⟩
  have hvw := hv.contMDiff w
  have hz0 := (hz p (hAO hp)).smooth
  have hK2 := sq_nonneg K
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hCk : 0 ≤ C * (2 + 2 * k) := by positivity
  have hlr : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (he := he w) (u := u w) (hdir w) hvw hz0)
  have hβ := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_betaPath (he := he w) (u := u w) (hdir w) hvw hz0)
  have hs (c : ℝ) {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f) :
      IsSmoothFunctionFamily fun t y => c * f t y := hf.const_smul c
  have hN (t : ℝ) (y : Y) := norm_sq_spinor_eq (z := z) (hn w) (hv1 w) t y
  have hN1 (q : ℝ × Y) (hq : q ∈ B) := h' w hw r hr1 z hz hφ q hq
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => k + k' / r := contMDiff_const
  have key := H w hw r hr1 _ (((hs r hβ).add (hs k hα)).sub hc) ((2 + 2 * k) * r) 0 (by positivity)
    le_rfl (fun q hq => ?_) (fun q hq h0 => ?_) p hp
  · refine le_mul_add_div_of_le (k := k) (k' := k'') (l := l) hr0 hk hk'' hl0 ?_ (by linarith) ?_
    · linarith [hN p.1 p.2, hN1 p (interior_subset (hAB hp)),
        sq_nonneg ‖betaPath (he w) (u w) (v w) z p.1 p.2‖]
    · have h1 : C * ((2 + 2 * k) * r) / r ^ 2 = C * (2 + 2 * k) / r := by
        field_simp
      have h2 : k'' / r = k' / r + (C * (2 + 2 * k) / r + 3 / r) := by
        rw [← add_div, ← add_div]
      rw [h1, mul_zero, zero_add] at key
      linarith
  · have h1 := hN q.1 q.2
    have h2 := hN1 q (interior_subset hq)
    have h3 : r * ‖betaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2 ≤ r * 2 :=
      mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖]) hr0.le
    have h4 : k * ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2 ≤ k * 2 :=
      mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg ‖betaPath (he w) (u w) (v w) z q.1 q.2‖]) hk
    have h5 : 0 ≤ k' / r := by positivity
    have h6 : 2 * k ≤ 2 * k * r := le_mul_of_one_le_right (by positivity) hr1
    linarith
  · obtain ⟨h1, h2⟩ := h w hw r z q.1 q.2 (hz q (hBO (interior_subset hq)))
    rw [pathLaplacian_sub (he w) ((hs r hβ).add (hs k hα)) hc,
      pathLaplacian_add (he w) (hs r hβ) (hs k hα),
      pathLaplacian_time (fun _ => k + k' / r), deriv_const', deriv_const, sub_zero,
      pathLaplacian_const_mul (he w) hβ, pathLaplacian_const_mul (he w) hα]
    have h5 : k * (1 - ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2) + k' / r <
        r * ‖betaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2 + 0 / r := by
      rw [zero_div, add_zero]
      linarith
    have h3 := one_add_le_of_beta_bounds (k := k) (k' := k') hK hl0 hk le_rfl hr1 (by linarith)
      (by linarith) (norm_nonneg _) (norm_nonneg _) (gradientNorm_nonneg _ _)
      (gradientNorm_nonneg _ _) le_rfl (hN q.1 q.2) (hN1 q (interior_subset hq)) h1 h2 h5
    have h4 := mul_nonneg hr0.le (sq_nonneg
      (gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) q.1 q.2))
    have h6 := mul_pos hr0 h0
    simp only [k, sub_self, zero_mul, zero_div] at h3 h6 ⊢
    linarith

end SeibergWitten.LargeField
