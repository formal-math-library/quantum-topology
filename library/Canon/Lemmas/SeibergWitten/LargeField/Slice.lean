/-
Bounds for solutions with a large perturbation on a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.GradientBounds

/-!
# Bounds for solutions on a closed three-manifold

A solution of the Seiberg-Witten equations with the perturbation `r v - b` on a closed
three-manifold is a constant path.  Its curvature is bounded by a multiple of `r`, so the
derivatives of the parts `α` and `β` of its spinor are bounded without a further hypothesis.  For a
smooth family of structures the constants are the same for all parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_abs_starCurvature_le`: the bound of the curvature.
* `SeibergWitten.LargeField.exists_gradientNorm_slice_le`: the bounds of `∇ α` and `∇ β`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y]

/-- The spinor of a constant path and its derivatives are bounded. -/
theorem exists_slice_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {r : ℝ} {x : MonopoleFloer.Field Y} (hx : IsPath he u v b r fun _ => x) :
    ∃ B, (∀ y, ‖x.2 y‖ ≤ B) ∧ ∀ t y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) t y ≤ B := by
  have ha : IsSmoothFunctionFamily fun _ : ℝ => x.1 := hx.smooth.1
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  obtain ⟨A, -, hA⟩ := exists_norm_le_of_continuous fun _ : Unit => (hφ.contMDiff 0).continuous
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous fun _ : Unit =>
    ((isSmoothFunctionFamily_gradientNorm_sq (he := he) hdir ha hφ).contMDiff 0).continuous.sqrt
  refine ⟨max A B, fun y => (hA () y).trans (le_max_left _ _), fun t y => ?_⟩
  have h1 (i : Option (Fin 3)) : covariantPath he u (fun _ => x.1) i (fun _ => x.2) t y =
      covariantPath he u (fun _ => x.1) i (fun _ => x.2) 0 y := by
    cases i with
    | none => simp [covariantPath_none]
    | some i => rfl
  have h2 := (le_abs_self _).trans (hB () y)
  rw [Real.sqrt_sq (gradientNorm_nonneg _ _)] at h2
  simp only [gradientNorm, h1] at h2 ⊢
  exact h2.trans (le_max_right _ _)

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hM hv hv1 hb in
/-- **The bound of the curvature.** -/
theorem exists_abs_starCurvature_le : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ x,
    IsPath (he w) (u w) (v w) (b w) r (fun _ => x) → ∀ y k,
      |MonopoleFloer.starCurvature (he w) (u w) x.1 y k| ≤ κ * r := by
  obtain ⟨l, hl, h⟩ := exists_norm_sq_spinor_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨A, hA, hvA⟩ := exists_norm_le_of_isCompact hM (f := fun k w y => v w y k)
    (contMDiff_pi_space.1 hv)
  obtain ⟨B, hB, hbB⟩ := exists_norm_le_of_isCompact hM (f := fun k w y => b w y k)
    (contMDiff_pi_space.1 hb)
  refine ⟨2 + A + B + l, by positivity, fun w hw r hr x hx y k => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨C, hC, -⟩ := exists_slice_le (he := he w) (hdir w) hx
  have h1 := h w hw r hr0 _ C hx (fun _ y => hC y) 0 y
  have h2 : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  rw [(isPath_const_iff.1 hx).2.1 y k]
  have h3 : |spinorVector (direction (he w) (u w) y) (x.2 y) k - v w y k| ≤ 2 + A :=
    (abs_sub _ _).trans (add_le_add ((abs_spinorVector_le (hn w y) _ k).trans (by linarith))
      (hvA k w hw y))
  refine (abs_add_le _ _).trans ((add_le_add ?_ (hbB k w hw y)).trans
    (?_ : r * (2 + A) + B ≤ (2 + A + B + l) * r))
  · rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left h3 hr0.le
  · have h4 : B ≤ B * r := le_mul_of_one_le_right hB hr1
    have h5 : 0 ≤ l * r := by positivity
    linarith

include hE hdir hn hM hv hv1 hb in
/-- **The bounds of the derivatives of `α` and `β`**, with one constant for a smooth family of
structures. -/
theorem exists_gradientNorm_slice_le_family [T2Space Y] : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ x,
    IsPath (he w) (u w) (v w) (b w) r (fun _ => x) → ∀ t y,
      gradientNorm (he w) (u w) (fun _ => x.1) (alphaPath (he w) (u w) (v w) fun _ => x) t y ^ 2 ≤
        κ * r * (1 - ‖alphaPath (he w) (u w) (v w) (fun _ => x) t y‖ ^ 2 + κ / r) ∧
      gradientNorm (he w) (u w) (fun _ => x.1) (betaPath (he w) (u w) (v w) fun _ => x) t y ≤
        κ := by
  obtain ⟨l, hl, h⟩ := exists_norm_sq_spinor_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨L, hL, hF⟩ := exists_abs_starCurvature_le hE hdir hn hM hv hv1 hb
  obtain ⟨p, hp, hβ⟩ := exists_gradientNorm_betaPath_le hE hdir hn hM hv hv1 hb hL.le
  obtain ⟨q, hq, hφ⟩ := exists_gradientNorm_sq_spinor_le hE hdir hn hM hv hv1 hb hL.le
  obtain ⟨P, hP, hparts⟩ := exists_gradientNorm_parts_le hE hdir hn hM hv hv1
  refine ⟨2 * q + (2 * q ^ 2 + 4 * P ^ 2) + l + 1 + L + p + q, by positivity,
    fun w hw r hr x hx t y => ?_⟩
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hB, hGB⟩ := exists_slice_le (he := he w) (hdir w) hx
  have h1 := h w hw r hr0 _ B hx (fun _ y => hB y) t y
  have h2 : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hF' (t : ℝ) := hF w hw r (by linarith) x hx
  have h3 := hβ w hw r (by linarith) _ B hx (fun _ y => hB y) hGB hF' t y
  have h4 := hφ w hw r (by linarith) _ B hx (fun _ y => hB y) hGB hF' t y
  have h5 := hparts w hw _ hx.smooth t y
  constructor
  · have h6 : -(l / r) ≤ 1 - ‖alphaPath (he w) (u w) (v w) (fun _ => x) t y‖ ^ 2 := by
      linarith [norm_sq_spinor_eq (he := he w) (u := u w) (z := fun _ => x) (hn w) (hv1 w) t y,
        sq_nonneg ‖betaPath (he w) (u w) (v w) (fun _ => x) t y‖]
    have h7 := le_mul_add_div_of_le (k := 2 * q) (k' := 2 * q ^ 2 + 4 * P ^ 2)
      (X := gradientNorm (he w) (u w) (fun _ => x.1)
        (alphaPath (he w) (u w) (v w) fun _ => x) t y ^ 2 / r)
      (κ := 2 * q + (2 * q ^ 2 + 4 * P ^ 2) + l + 1 + L + p + q) hr0 (by positivity)
      (by positivity) hl.le h6 (by linarith) ?_
    · rw [div_le_iff₀ hr0] at h7
      exact h7.trans_eq (by ring)
    · have h8 : gradientNorm (he w) (u w) (fun _ => x.1)
          (alphaPath (he w) (u w) (v w) fun _ => x) t y ^ 2 ≤
          2 * gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) t y ^ 2 + 4 * P ^ 2 := by
        have h9 := pow_le_pow_left₀ (gradientNorm_nonneg _ _) h5.1 2
        have h10 : P ^ 2 * ‖x.2 y‖ ^ 2 ≤ P ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) hP2
        linarith [sq_nonneg (gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) t y -
          P * ‖x.2 y‖)]
      refine (div_le_div_of_nonneg_right h8 hr0.le).trans ?_
      have h9 : q * (q / r) = q ^ 2 / r := by ring
      rw [mul_add, h9] at h4
      simp only [add_div, mul_div_assoc]
      linarith
  · have h6 := gradientNorm_nonneg (he := he w) (u := u w) (a := fun _ => x.1)
      (f := betaPath (he w) (u w) (v w) fun _ => x) t y
    nlinarith

end Family

/-- **The bounds of the derivatives of `α` and `β`.** -/
theorem exists_gradientNorm_slice_le [T2Space Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ x,
    IsPath he u v b r (fun _ => x) → ∀ t y,
      gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) t y ^ 2 ≤
        κ * r * (1 - ‖alphaPath he u v (fun _ => x) t y‖ ^ 2 + κ / r) ∧
      gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) t y ≤ κ := by
  obtain ⟨κ, hκ, h⟩ := exists_gradientNorm_slice_le_family (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1) (isSmoothFunctionFamily_const hb)
  exact ⟨κ, hκ, h 0 rfl⟩

end SeibergWitten.LargeField
