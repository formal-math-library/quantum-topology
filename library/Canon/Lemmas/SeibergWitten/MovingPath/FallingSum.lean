/-
Sums of functions that fall along a field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SmallFunction

/-!
# Sums of functions that fall along a field

A function falls along a field, and its derivatives are small where it falls slowly. We add a small
multiple of another function, which may grow where the first one falls fast enough.

## Main result

* `SeibergWitten.MovingPath.exists_fall_add`
-/

open Manifold Set
open scoped ContDiff

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Sums of falling functions**: the function `f` falls along the field `v`, and its derivatives
and the values `a` of a one-form are small where it falls slowly. This remains true if a small
multiple of `f₂` is added to `f`, when a sum of multiples of `f` and `f₂` falls at least at the rate
`f₃`, a bound for `|f₂|`. -/
theorem exists_fall_add [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {V : Set Y}
    {v a : Y → Fin 3 → ℝ} {f f₂ f₃ : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂) (hf₃ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₃)
    (h₂₃ : ∀ y, |f₂ y| ≤ f₃ y) {C M₁ M₂ : ℝ} (hC : 0 < C) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h : ∀ y ∈ V, let g k := frameDeriv e k f y
      |f y| + ‖a y‖ ≤ C * (v y ⬝ᵥ v y) ∧
        g ⬝ᵥ g + a y ⬝ᵥ a y + |a y ⬝ᵥ v y| ≤ -(C * (g ⬝ᵥ v y)))
    (h₃ : ∀ y ∈ V, f₃ y ≤ -(M₁ * ((fun k => frameDeriv e k f₂ y) ⬝ᵥ v y)) -
      M₂ * ((fun k => frameDeriv e k f y) ⬝ᵥ v y)) :
    let f' y := f y + M₁ / (2 * M₂) * f₂ y
    (∀ y, (fun k => frameDeriv e k f' y) ⬝ᵥ v y = (fun k => frameDeriv e k f y) ⬝ᵥ v y +
      M₁ / (2 * M₂) * ((fun k => frameDeriv e k f₂ y) ⬝ᵥ v y)) ∧
    ∃ C' > 0, ∀ y ∈ V, let g k := frameDeriv e k f' y
      |f' y| + ‖a y‖ ≤ C' * (v y ⬝ᵥ v y) ∧
        g ⬝ᵥ g + a y ⬝ᵥ a y + |a y ⬝ᵥ v y| ≤ -(C' * (g ⬝ᵥ v y)) := by
  intro f'
  have h0 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 (u w : Fin 3 → ℝ) : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  obtain ⟨K, hK0, hK⟩ := exists_sq_frameDeriv_le he hf₂ hf₃ h₂₃
  set ε := M₁ / (2 * M₂) with hε
  have hε0 : 0 < ε := by positivity
  have hd (y : Y) : (fun k => frameDeriv e k f' y) =
      (fun k => frameDeriv e k f y) + ε • fun k => frameDeriv e k f₂ y := by
    funext k
    have h2 := frameDeriv_fun_add e k (hf.mdifferentiableAt (x := y) (by simp))
      ((contMDiff_const (c := ε)).mul hf₂ |>.mdifferentiableAt (x := y) (by simp))
    refine h2.trans (congrArg (frameDeriv e k f y + ·) ?_)
    exact (frameDeriv_clm_apply e k (ε • ContinuousLinearMap.id ℝ ℝ)
      (hf₂.mdifferentiableAt (x := y) (by simp))).trans (by simp)
  have hd' (y : Y) : (fun k => frameDeriv e k f' y) ⬝ᵥ v y =
      (fun k => frameDeriv e k f y) ⬝ᵥ v y + ε * ((fun k => frameDeriv e k f₂ y) ⬝ᵥ v y) := by
    rw [hd, add_dotProduct, smul_dotProduct, smul_eq_mul]
  refine ⟨hd', C + ε * (3 * M₁ ^ 2 * K + 2 * M₂ * C) + 4 * C + 12 * ε ^ 2 * K * M₂, by positivity,
    fun y hy => ?_⟩
  obtain ⟨h2, h3⟩ := h y hy
  have h4 := h₃ y hy
  have h5 := h₂₃ y
  have h6 := (abs_nonneg _).trans h5
  set u : Fin 3 → ℝ := fun k => frameDeriv e k f y
  set u₂ : Fin 3 → ℝ := fun k => frameDeriv e k f₂ y
  have hu₂ : u₂ ⬝ᵥ u₂ ≤ 3 * (K * f₃ y) := by
    have h7 := Finset.sum_le_card_nsmul Finset.univ (fun k => u₂ k * u₂ k) (K * f₃ y) fun k _ => by
      rw [← sq]
      exact hK y k
    simpa [dotProduct] using h7
  have h7 := h1 u (v y)
  have h8 := h1 u₂ (v y)
  have h9 := h0 u
  have h10 := h0 u₂
  have h11 := h0 (v y)
  have h12 := h0 (a y)
  have h13 := abs_nonneg (a y ⬝ᵥ v y)
  have hg : (u + ε • u₂) ⬝ᵥ (u + ε • u₂) ≤ 2 * (u ⬝ᵥ u) + 2 * ε ^ 2 * (u₂ ⬝ᵥ u₂) := by
    have h14 := h0 (u - ε • u₂)
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h14 ⊢
    linarith
  simp only [hd, add_dotProduct _ _ (v y), smul_dotProduct, smul_eq_mul]
  set W := v y ⬝ᵥ v y
  set m := u ⬝ᵥ v y
  set n := u₂ ⬝ᵥ v y
  have hm : 0 ≤ -m := by
    by_contra! hm
    nlinarith
  have hεM : ε * (2 * M₂) = M₁ := by
    rw [hε]
    field_simp
  have hA : -m / 2 + f₃ y / (2 * M₂) ≤ -(m + ε * n) := by
    have h14 : f₃ y / (2 * M₂) ≤ -(ε * n) - m / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linear_combination h4 + n * hεM
    linarith
  have hm' : -m ≤ C * W := by
    by_contra! hm'
    have h14 : u ⬝ᵥ u * W ≤ -(C * m) * W := mul_le_mul_of_nonneg_right (by linarith) h11
    nlinarith [mul_pos ((mul_nonneg hC.le h11).trans_lt hm') (sub_pos.2 hm')]
  have hf₃ : f₃ y ≤ (3 * M₁ ^ 2 * K + 2 * M₂ * C) * W := by
    have h14 : -(M₁ * n) ≤ (f₃ y + 3 * M₁ ^ 2 * K * W) / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h14 : M₁ ^ 2 * n ^ 2 ≤ M₁ ^ 2 * (3 * (K * f₃ y) * W) := by
        gcongr
        exact h8.trans (by gcongr)
      linarith [sq_nonneg (f₃ y - 3 * M₁ ^ 2 * K * W)]
    linarith [mul_le_mul_of_nonneg_left hm' hM₂.le]
  constructor
  · have h14 : |f' y| ≤ |f y| + ε * f₃ y := (abs_add_le _ _).trans (add_le_add_right (by
      rw [abs_mul, abs_of_pos hε0]
      gcongr) _)
    have h15 := mul_le_mul_of_nonneg_left hf₃ hε0.le
    have h16 : 0 ≤ (4 * C + 12 * ε ^ 2 * K * M₂) * W := by positivity
    linarith
  · have h14 : 0 ≤ -m / 2 + f₃ y / (2 * M₂) := by positivity
    have h15 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 4 * C + 12 * ε ^ 2 * K * M₂)
    have h16 : 0 ≤ (C + ε * (3 * M₁ ^ 2 * K + 2 * M₂ * C)) * -(m + ε * n) :=
      mul_nonneg (by positivity) (h14.trans hA)
    have h17 : 12 * ε ^ 2 * K * M₂ * (f₃ y / (2 * M₂)) = 6 * ε ^ 2 * K * f₃ y := by
      field_simp
      ring
    have h18 : 2 * ε ^ 2 * (u₂ ⬝ᵥ u₂) ≤ 2 * ε ^ 2 * (3 * (K * f₃ y)) := by gcongr
    have h19 : 0 ≤ 12 * ε ^ 2 * K * M₂ * (-m / 2) := by positivity
    have h20 : 0 ≤ 4 * C * (f₃ y / (2 * M₂)) := by positivity
    linarith

end SeibergWitten.MovingPath
