/-
Boxes about the rays of the handles, in flat coordinates and in the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCutoff

/-!
# Boxes about rays

The flat coordinates along the ray of a handle are those of the handle, up to the scale. So boxes in
the flat coordinates are boxes in the handle.

## Main results

* `SeibergWitten.HeegaardPlug.closure_rayBox`: the closure of a box.
* `SeibergWitten.HeegaardPlug.IsRayChart.image_rayBox`: open boxes.
* `SeibergWitten.HeegaardPlug.IsRayChart.image_closure_rayBox`: closed boxes.
-/

open Complex Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {F : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u F}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ μ l δ r r' ε : ℝ}

/-- **The closure of a box** is given by the closed inequalities. -/
theorem closure_rayBox (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hr : r < r') (hε : 0 < ε) :
    closure (rayBox σ μ r r' ε) =
      {q | σ * q.1 ∈ Icc (μ * r) (μ * r') ∧ ‖q.2‖ ≤ μ * ε} := by
  refine closure_rayBox_subset.antisymm fun p hp => ?_
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : rayBox σ μ r r' ε = (Homeomorph.mulLeft₀ σ hσ0 ⁻¹' Ioo (μ * r) (μ * r')) ×ˢ
      ball (0 : ℂ) (μ * ε) := by
    ext q
    simp [rayBox]
  rw [h1, closure_prod_eq, ← Homeomorph.preimage_closure, closure_Ioo (by nlinarith),
    closure_ball _ (by positivity)]
  exact ⟨hp.1, by simpa using hp.2⟩

/-- The coordinates of the handle as functions of the flat coordinates. -/
private theorem exists_rayPoint (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) :
    ∃ G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3), G.Surjective ∧
      (∀ q, G q = spacePoint ((σ * q.1 + q.2.re * I) / μ, σ * q.2.im / μ)) ∧
      ∀ q, σ * q.1 = μ * G q 0 ∧ ‖q.2‖ ^ 2 = μ ^ 2 * (G q 1 ^ 2 + G q 2 ^ 2) := by
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 (q : ℝ × ℂ) : ((σ * q.1 + q.2.re * I) / μ : ℂ) = ⟨σ * q.1 / μ, q.2.re / μ⟩ := by
    apply Complex.ext <;> simp
  refine ⟨_, fun p => ⟨(σ * (μ * p 0), ⟨μ * p 1, σ * (μ * p 2)⟩), ?_⟩, fun q => rfl, fun q => ?_⟩
  · rw [h1]
    have h2 (x : ℝ) : σ * (σ * (μ * x)) / μ = x := by
      rw [← mul_assoc, hσ1, one_mul, mul_div_cancel_left₀ _ hμ.ne']
    ext i
    fin_cases i
    exacts [h2 _, mul_div_cancel_left₀ _ hμ.ne', h2 _]
  · rw [h1]
    refine ⟨(mul_div_cancel₀ (σ * q.1) hμ.ne').symm, ?_⟩
    change ‖q.2‖ ^ 2 = μ ^ 2 * ((q.2.re / μ) ^ 2 + (σ * q.2.im / μ) ^ 2)
    rw [Complex.sq_norm, Complex.normSq_apply, div_pow, div_pow, mul_pow, sq σ, hσ1]
    field_simp

/-- **Boxes in the flat coordinates** are boxes in the handle. -/
theorem IsRayChart.image_rayBox (h : IsRayChart Z φ k σ μ l δ) (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ)
    (hε : 0 ≤ ε) : Z.toFun '' rayBox σ μ r r' ε =
      φ '' {p | p 0 ∈ Ioo r r' ∧ p 1 ^ 2 + p 2 ^ 2 < ε ^ 2} := by
  obtain ⟨G, hG, h1, h2⟩ := exists_rayPoint hσ hμ
  have h3 : rayBox σ μ r r' ε = G ⁻¹' {p | p 0 ∈ Ioo r r' ∧ p 1 ^ 2 + p 2 ^ 2 < ε ^ 2} := by
    ext q
    change σ * q.1 ∈ Ioo (μ * r) (μ * r') ∧ ‖q.2‖ < μ * ε ↔ _ ∧ _
    rw [(h2 q).1, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), (h2 q).2, mul_pow,
      mul_lt_mul_iff_right₀ (by positivity)]
    exact and_congr_left fun _ => and_congr (mul_lt_mul_iff_right₀ hμ) (mul_lt_mul_iff_right₀ hμ)
  rw [h3, show Z.toFun = φ ∘ G from funext fun q => (h.toFun_eq q).trans (by rw [← h1]; rfl),
    image_comp, image_preimage_eq _ hG]

/-- **Closed boxes in the flat coordinates** are closed boxes in the handle. -/
theorem IsRayChart.image_closure_rayBox (h : IsRayChart Z φ k σ μ l δ) (hσ : σ = 1 ∨ σ = -1)
    (hμ : 0 < μ) (hr : r < r') (hε : 0 < ε) : Z.toFun '' closure (rayBox σ μ r r' ε) =
      φ '' {p | p 0 ∈ Icc r r' ∧ p 1 ^ 2 + p 2 ^ 2 ≤ ε ^ 2} := by
  obtain ⟨G, hG, h1, h2⟩ := exists_rayPoint hσ hμ
  have h3 : closure (rayBox σ μ r r' ε) =
      G ⁻¹' {p | p 0 ∈ Icc r r' ∧ p 1 ^ 2 + p 2 ^ 2 ≤ ε ^ 2} := by
    rw [closure_rayBox hσ hμ hr hε]
    ext q
    change σ * q.1 ∈ Icc (μ * r) (μ * r') ∧ ‖q.2‖ ≤ μ * ε ↔ _ ∧ _
    rw [(h2 q).1, ← sq_le_sq₀ (norm_nonneg _) (by positivity), (h2 q).2, mul_pow,
      mul_le_mul_iff_right₀ (by positivity)]
    exact and_congr_left fun _ => and_congr (mul_le_mul_iff_right₀ hμ) (mul_le_mul_iff_right₀ hμ)
  rw [h3, show Z.toFun = φ ∘ G from funext fun q => (h.toFun_eq q).trans (by rw [← h1]; rfl),
    image_comp, image_preimage_eq _ hG]

end SeibergWitten.HeegaardPlug
