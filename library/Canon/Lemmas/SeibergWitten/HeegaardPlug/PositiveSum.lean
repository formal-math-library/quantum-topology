/-
Functions that grow along an exact field, and a one-form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveGrowth

/-!
# Positive growth and a one-form

The two-form `dt ∧ dh + K * v` stays positive on the planes that are complex for the field `v` if a
one-form is added that is small where the function `h` grows slowly.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_isPositiveAt_add`: a large multiple of `h`.
-/

open Filter Manifold Set Topology
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The inequality at one point. -/
private theorem isPositiveAt_add {w η β : Fin 3 → ℝ} {K C : ℝ} (hK : K ∈ Ioc 0 (1 / 4))
    (h : IsPositiveAt w η (K • w)) (hC : 0 ≤ C) (h1 : |β ⬝ᵥ w| ≤ C * (η ⬝ᵥ w))
    (h2 : β ⬝ᵥ β ≤ C * (η ⬝ᵥ w)) (h0 : 0 ≤ η ⬝ᵥ w) :
    IsPositiveAt w ((2 * C + 1) • η + β) ((2 * C + 1) • w) := by
  rw [isPositiveAt_smul_iff hK.1] at h
  rw [isPositiveAt_smul_iff (by positivity)]
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * C + 1 := ⟨_, rfl⟩
  have h4 : ((L • η - β) ⬝ᵥ w) ^ 2 ≤ ((L • η - β) ⬝ᵥ (L • η - β)) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (L • η - β) w
  rw [← hL]
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm β η] at h4 ⊢
  set p := η ⬝ᵥ w
  set q := β ⬝ᵥ w
  set W := w ⬝ᵥ w
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have h5 : 0 ≤ p * W := mul_nonneg h0 hw
  have h6 : (η ⬝ᵥ η) * W - p ^ 2 ≤ p * W := h.trans (by nlinarith [hK.2])
  have h7 : (β ⬝ᵥ β) * W ≤ C * (p * W) :=
    (mul_le_mul_of_nonneg_right h2 hw).trans_eq (mul_assoc _ _ _)
  have h8 : -(C * (p * W)) ≤ q * W := by
    have h9 := mul_le_mul_of_nonneg_right (abs_le.1 h1).1 hw
    linarith
  have h9 : 0 ≤ (C + 1) * (p * W) := by positivity
  have h10 := mul_le_mul_of_nonneg_left h6 (sq_nonneg L)
  have h11 := mul_le_mul_of_nonneg_left h8 hL0
  have h12 : L ^ 2 * (p * W) = 2 * L * (C * (p * W)) + L * (p * W) := by rw [hL]; ring
  have h13 : L * (p * W) = 2 * (C * (p * W)) + p * W := by rw [hL]; ring
  nlinarith [sq_nonneg q]

end SeibergWitten.HeegaardPlug

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Positivity is not lost if a one-form is added** that is small where the function grows
slowly. -/
theorem exists_isPositiveAt_add [CompactSpace M] (N : ExactField o) {h : M → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 3) α) {E : Set M} (hE : IsClosed E) {K : ℝ} (hK : K ∈ Ioc 0 (1 / 4))
    (h1 : ∀ x ∈ E, IsPositiveAt (N.field x) (N.gradient h x) (K • N.field x))
    (h2 : ∀ x ∈ E, N.gradient h x ⬝ᵥ N.field x = 0 → ∃ C : ℝ, ∀ᶠ y in 𝓝[E] x,
      |α y fun _ => N.vector (N.field y) y| ≤ C * (N.gradient h y ⬝ᵥ N.field y) ∧
        ∀ k, (α y fun _ => N.frame k y) ^ 2 ≤ C * (N.gradient h y ⬝ᵥ N.field y)) :
    ∃ C' : ℝ, ∀ x ∈ E, ∀ s ∈ ({-1, 1} : Set ℝ), IsPositiveAt (N.field x)
      (C' • N.gradient h x + s • fun k => α x fun _ => N.frame k x) (C' • N.field x) := by
  let β (x : M) (k : Fin 3) : ℝ := α x fun _ => N.frame k x
  have hβ : Continuous β := by
    refine continuous_pi fun k => ?_
    have h3 := (hα.contMDiff_apply_vectorField
      (contMDiffOn_univ.1 (N.isFrame.contMDiffOn k))).continuous
    refine h3.congr fun x => congrArg (α x) (funext fun i => ?_)
    fin_cases i
    rfl
  have hβw (x : M) : α x (fun _ => N.vector (N.field x) x) = β x ⬝ᵥ N.field x := by
    let A := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
      (α x)
    have hA (v : TangentSpace (𝓡 3) x) : A v = α x fun _ => v := rfl
    rw [← hA, vector, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    exact mul_comm _ _
  have hG : Continuous N.field := N.contMDiff.continuous
  have hη : Continuous (N.gradient h) := continuous_gradient hh
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  -- the function grows
  have hp {x : M} (hx : x ∈ E) : 0 ≤ N.gradient h x ⬝ᵥ N.field x := by
    by_contra! h3
    have h4 := (isPositiveAt_smul_iff hK.1).1 (h1 x hx)
    have h5 : 0 < N.field x ⬝ᵥ N.field x := (h0 _).lt_of_ne fun h => by
      rw [dotProduct_self_eq_zero.1 h.symm, dotProduct_zero] at h3
      exact h3.false
    have h6 : (N.gradient h x ⬝ᵥ N.field x) ^ 2 ≤
        (N.gradient h x ⬝ᵥ N.gradient h x) * (N.field x ⬝ᵥ N.field x) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N.gradient h x)
        (N.field x)
    nlinarith [mul_pos (mul_pos hK.1 h5) (neg_pos.2 h3)]
  obtain ⟨C, hC, hC'⟩ : ∃ C, 0 ≤ C ∧ ∀ x ∈ E ∩ E,
      |β x ⬝ᵥ N.field x| ≤ C * (N.gradient h x ⬝ᵥ N.field x) ∧
        β x ⬝ᵥ β x ≤ C * (N.gradient h x ⬝ᵥ N.field x) := by
    refine hE.isCompact.induction_on (p := fun s => ∃ C, 0 ≤ C ∧ ∀ x ∈ s ∩ E,
      |β x ⬝ᵥ N.field x| ≤ C * (N.gradient h x ⬝ᵥ N.field x) ∧
        β x ⬝ᵥ β x ≤ C * (N.gradient h x ⬝ᵥ N.field x)) ⟨0, le_rfl, by simp⟩
      (fun s t hst ⟨C, hC, h⟩ => ⟨C, hC, fun x hx => h x ⟨hst hx.1, hx.2⟩⟩)
      (fun s t ⟨C, hC, h⟩ ⟨D, hD, h'⟩ => ⟨C + D, add_nonneg hC hD, fun x hx => ?_⟩) fun x hx => ?_
    · have h3 := mul_nonneg hC (hp hx.2)
      have h4 := mul_nonneg hD (hp hx.2)
      rw [add_mul]
      rcases hx.1 with h5 | h5
      · have h6 := h x ⟨h5, hx.2⟩
        exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
      · have h6 := h' x ⟨h5, hx.2⟩
        exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
    · obtain h3 | h3 := (hp hx).eq_or_lt
      · obtain ⟨C, hC⟩ := h2 x hx h3.symm
        refine ⟨_, hC, 3 * |C|, by positivity, fun y hy => ?_⟩
        obtain ⟨h4, h5⟩ := hy.1
        have h6 := mul_le_mul_of_nonneg_right (le_abs_self C) (hp hy.2)
        rw [hβw] at h4
        refine ⟨by linarith [abs_nonneg (β y ⬝ᵥ N.field y)], ?_⟩
        have h7 : β y ⬝ᵥ β y = β y 0 ^ 2 + β y 1 ^ 2 + β y 2 ^ 2 := by
          simp only [dotProduct, Fin.sum_univ_three, sq]
        rw [h7]
        linarith [h5 0, h5 1, h5 2]
      · set D := (|β x ⬝ᵥ N.field x| + β x ⬝ᵥ β x + 1) / (N.gradient h x ⬝ᵥ N.field x) with hD
        have h4 : D * (N.gradient h x ⬝ᵥ N.field x) = |β x ⬝ᵥ N.field x| + β x ⬝ᵥ β x + 1 :=
          div_mul_cancel₀ _ h3.ne'
        have h5 : Continuous fun y => D * (N.gradient h y ⬝ᵥ N.field y) := by fun_prop
        have h6 : Continuous fun y => |β y ⬝ᵥ N.field y| := by fun_prop
        have h7 : Continuous fun y => β y ⬝ᵥ β y := by fun_prop
        refine ⟨_, mem_nhdsWithin_of_mem_nhds ((h6.continuousAt.eventually_lt h5.continuousAt
          (by rw [h4]; linarith [h0 (β x)])).and (h7.continuousAt.eventually_lt h5.continuousAt
          (by rw [h4]; linarith [abs_nonneg (β x ⬝ᵥ N.field x)]))), D, ?_,
            fun y hy => ⟨hy.1.1.le, hy.1.2.le⟩⟩
        have := h0 (β x)
        positivity
  refine ⟨2 * C + 1, fun x hx s hs => isPositiveAt_add hK (h1 x hx) hC ?_ ?_ (hp hx)⟩
  · have h3 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [smul_dotProduct, smul_eq_mul, abs_mul, h3, one_mul]
    exact (hC' x ⟨hx, hx⟩).1
  · have h3 : s * s = 1 := by rcases hs with rfl | rfl <;> simp
    rw [smul_dotProduct, dotProduct_smul, smul_smul, h3, one_smul]
    exact (hC' x ⟨hx, hx⟩).2

end SeibergWitten.HeegaardPlug.ExactField
