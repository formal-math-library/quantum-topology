/-
Functions that grow along an exact field, and change little across it.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Positive growth

The two-form `dt ∧ df + K * v` on the product of a line and a three-manifold is positive on the
planes that are complex for the field `v` if the function `f` grows along the field, and changes
little across it. This can always be achieved by a change of the metric that makes the field faster.

## Main results

* `SeibergWitten.MovingPath.isPositiveAt_smul_iff`: the inequality for the derivatives of `f`.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineMap.gradient_eq`: functions of the lines.
* `SeibergWitten.HeegaardPlug.ExactField.exists_isPositiveAt`: faster fields.
-/

open Complex Manifold Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- Positivity on complex planes, for the sum of `dt ∧ η` and a multiple of the two-form `* w`. -/
theorem isPositiveAt_smul_iff {w η : Fin 3 → ℝ} {K : ℝ} (hK : 0 < K) : IsPositiveAt w η (K • w) ↔
    (η ⬝ᵥ η) * (w ⬝ᵥ w) - (η ⬝ᵥ w) ^ 2 ≤ 4 * K * (η ⬝ᵥ w) * (w ⬝ᵥ w) := by
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : (η - K • w) ⬝ᵥ (η - K • w) = η ⬝ᵥ η - 2 * K * (η ⬝ᵥ w) + K ^ 2 * (w ⬝ᵥ w) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w η]
    ring
  have h2 : (η + K • w) ⬝ᵥ w = η ⬝ᵥ w + K * (w ⬝ᵥ w) := by
    simp [add_dotProduct, smul_dotProduct]
  have h3 : (η ⬝ᵥ w) ^ 2 ≤ (η ⬝ᵥ η) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ η w
  rw [IsPositiveAt, ← Real.sqrt_mul (h0 _), Real.sqrt_le_iff, h1, h2]
  refine ⟨fun h => by nlinarith [h.2], fun h => ⟨?_, by nlinarith⟩⟩
  obtain h4 | h4 := (h0 w).eq_or_lt
  · rw [← h4] at h3 ⊢
    nlinarith
  · have h5 : 0 ≤ η ⬝ᵥ w := by
      by_contra! h5
      nlinarith [mul_pos (mul_pos hK h4) (neg_pos.2 h5)]
    positivity

end SeibergWitten.MovingPath

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o} {f : M → ℝ} {x : M}

/-- The derivative in the direction of a vector with given components. -/
theorem dirDeriv_eq_dotProduct (v : Fin 3 → ℝ) : N.dirDeriv f x v = N.gradient f x ⬝ᵥ v := by
  rw [dirDeriv, vector, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact mul_comm _ _

/-- The derivatives of a function of the number of the line and the time on it. -/
theorem IsLineMap.gradient_eq {τ : ℝ} {ν : ℂ} {n : ℂ × ℝ → M} {p : ℂ × ℝ}
    (h : N.IsLineMap τ ν n p) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (n p)) {a b : ℝ}
    (hab : ∀ v : ℂ × ℝ, fderiv ℝ (f ∘ n) p v = a * v.1.im + b * v.2) (hτ : τ = 1 ∨ τ = -1) :
    N.gradient f (n p) ⬝ᵥ N.field (n p) = τ * b ∧
      N.gradient f (n p) ⬝ᵥ N.gradient f (n p) = b ^ 2 + ν.im * a ^ 2 := by
  have hν := h.im_pos
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨K, h1, h2⟩ := h.exists_coord_eq hν
  set η := N.gradient f (n p)
  set u := N.field (n p)
  have hu : u ⬝ᵥ u = 1 := h.dotProduct_self
  have h3 (v : ℂ × ℝ) : η ⬝ᵥ (K v.1 + (τ * v.2) • u) = a * v.1.im + b * v.2 := by
    have h4 : fderiv ℝ (f ∘ n) p v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) := by
      have h5 := hf.hasMFDerivAt.comp p (h.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [← mfderiv_eq_fderiv, h5.mfderiv]
      rfl
    rw [← hab, h4, ← h1, ← dirDeriv_eq_dotProduct, dirDeriv, N.vector_coord]
  have h4 : η ⬝ᵥ u = τ * b := by
    have h4 := h3 (0, 1)
    simp only [map_zero, zero_add, mul_one, dotProduct_smul, smul_eq_mul, zero_im, mul_zero] at h4
    linear_combination τ * h4 - η ⬝ᵥ u * hττ
  refine ⟨h4, ?_⟩
  have h5 (z : ℂ) : η ⬝ᵥ K z = a * z.im := by simpa using h3 (z, 0)
  have h6 : u ⨯₃ K 1 = K ν := by
    rw [(h2 1 0).2.1]
    simp [quarterTurn]
  have h7 : K 1 ⬝ᵥ K 1 = ν.im := by
    have h7 := congrArg (u ⬝ᵥ ·) (h2 1 ν).2.2
    simp only [← h6, cross_cross_eq_smul_sub_smul', (h2 1 0).1, dotProduct_smul, hu, zero_smul,
      sub_zero, smul_eq_mul, mul_one] at h7
    simpa using h7
  have h8 (η u w : Fin 3 → ℝ) : (η ⬝ᵥ (u ⨯₃ w)) ^ 2 = (η ⬝ᵥ η) * (u ⬝ᵥ u) * (w ⬝ᵥ w) +
      2 * (η ⬝ᵥ u) * (u ⬝ᵥ w) * (η ⬝ᵥ w) - (η ⬝ᵥ η) * (u ⬝ᵥ w) ^ 2 -
        (u ⬝ᵥ u) * (η ⬝ᵥ w) ^ 2 - (w ⬝ᵥ w) * (η ⬝ᵥ u) ^ 2 := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h9 := h8 η u (K 1)
  rw [h6, h5, h5, h7, hu, h4, (h2 1 0).1, one_im] at h9
  refine mul_left_cancel₀ hν.ne' ?_
  linear_combination -h9 + ν.im * b ^ 2 * hττ

/-- The components of the derivative are continuous. -/
theorem continuous_gradient (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : Continuous (N.gradient f) :=
  continuous_pi fun k =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (N.isFrame.contMDiffOn k)) hf).continuous

/-- **A function that grows along a field** changes little across it if the field is made fast
enough. -/
theorem exists_isPositiveAt [T2Space M] [CompactSpace M] (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {K : ℝ} (hK : 0 < K) {E D U : Set M} (hE : IsClosed E) (hD : IsClosed D) (hU : IsOpen U)
    (hDU : D ∩ E ⊆ U)
    (h1 : ∀ x ∈ E ∩ U, IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x))
    (h2 : ∀ x ∈ E \ U, 0 < N.gradient f x ⬝ᵥ N.field x) :
    ∃ Λ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Λ ∧ (∀ x, 1 ≤ Λ x) ∧ (∀ x ∈ D, Λ x = 1) ∧
      ∀ Λ' : M → ℝ, (∀ x, Λ x ≤ Λ' x) → ∀ N' : ExactField o, N'.field = N.field →
        (∀ k x, N'.frame k x =
          N.frame k x + ((Λ' x - 1) * N.field x k) • N.vector (N.field x) x) →
        ∀ x ∈ E, IsPositiveAt (N'.field x) (N'.gradient f x) (K • N'.field x) := by
  have hG : Continuous N.field := N.contMDiff.continuous
  have hη : Continuous (N.gradient f) := continuous_gradient hf
  have hEU : IsClosed (E \ U) := hE.sdiff hU
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hG0 {x : M} (hx : x ∈ E \ U) : 0 < N.field x ⬝ᵥ N.field x := (h0 _).lt_of_ne fun h => by
    have h3 := h2 x hx
    rw [dotProduct_self_eq_zero.1 h.symm, dotProduct_zero] at h3
    exact h3.false
  obtain ⟨C, hC⟩ := hEU.isCompact.exists_bound_of_continuousOn
    (f := fun x => (N.gradient f x ⬝ᵥ N.gradient f x) /
      (4 * K * (N.gradient f x ⬝ᵥ N.field x) * (N.field x ⬝ᵥ N.field x))) (by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have h3 := h2 x hx
    have h4 := hG0 hx
    positivity)
  obtain ⟨χ, hχD, hχE, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hD hEU
    (disjoint_left.2 fun x hx hx' => hx'.2 (hDU ⟨hx, hx'.1⟩))
  refine ⟨fun x => 1 + |C| * χ x, contMDiff_const.add (contMDiff_const.mul χ.contMDiff),
    fun x => le_add_of_nonneg_right (mul_nonneg (abs_nonneg C) (hχ x).1), fun x hx => ?_,
    fun Λ' hΛ' N' hN hN' x hx => ?_⟩
  · simp [hχD hx]
  set η := N.gradient f x with hηx
  set u := N.field x with hu
  set s := Λ' x - 1 with hs
  have hs1 : |C| * χ x ≤ s := by linarith [hΛ' x]
  have hs0 : 0 ≤ s := (mul_nonneg (abs_nonneg C) (hχ x).1).trans hs1
  have h3 : N'.gradient f x = η + (s * (η ⬝ᵥ u)) • u := by
    funext k
    have h3 := dirDeriv_eq_dotProduct (N := N) (f := f) (x := x) (N.field x)
    have h4 : N'.gradient f x k = η k + s * u k * N.dirDeriv f x u := by
      refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x) (hN' k x)).trans ?_
      rw [map_add, map_smul]
      rfl
    rw [h4, h3]
    change η k + s * u k * (η ⬝ᵥ u) = η k + s * (η ⬝ᵥ u) * u k
    ring
  have h4 : IsPositiveAt u (η + (s * (η ⬝ᵥ u)) • u) (K • u) := by
    rw [isPositiveAt_smul_iff hK]
    have h5 : (η + (s * (η ⬝ᵥ u)) • u) ⬝ᵥ u = η ⬝ᵥ u * (1 + s * (u ⬝ᵥ u)) := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    have h6 : (η + (s * (η ⬝ᵥ u)) • u) ⬝ᵥ (η + (s * (η ⬝ᵥ u)) • u) =
        η ⬝ᵥ η + 2 * s * (η ⬝ᵥ u) ^ 2 + (s * (η ⬝ᵥ u)) ^ 2 * (u ⬝ᵥ u) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm u η]
      ring
    rw [h5, h6]
    have h7 : (η ⬝ᵥ η) * (u ⬝ᵥ u) - (η ⬝ᵥ u) ^ 2 ≤
        4 * K * (η ⬝ᵥ u) * (1 + s * (u ⬝ᵥ u)) * (u ⬝ᵥ u) := by
      by_cases hxU : x ∈ U
      · have h7 := (isPositiveAt_smul_iff hK).1 (h1 x ⟨hx, hxU⟩)
        have h8 : (η ⬝ᵥ u) ^ 2 ≤ (η ⬝ᵥ η) * (u ⬝ᵥ u) := by
          simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ η u
        have h9 : 0 ≤ 4 * K * (η ⬝ᵥ u) * (u ⬝ᵥ u) := by linarith
        nlinarith [mul_nonneg (mul_nonneg hs0 (h0 u)) h9]
      · have h7 : 0 < η ⬝ᵥ u := h2 x ⟨hx, hxU⟩
        have h8 : 0 < u ⬝ᵥ u := hG0 ⟨hx, hxU⟩
        have h9 := (le_abs_self _).trans ((hC x ⟨hx, hxU⟩).trans (le_abs_self C))
        rw [div_le_iff₀ (by positivity)] at h9
        have h10 : |C| ≤ s := by simpa [hχE ⟨hx, hxU⟩] using hs1
        nlinarith [mul_le_mul_of_nonneg_right h9 h8.le, sq_nonneg (η ⬝ᵥ u),
          mul_pos (mul_pos hK h7) h8, mul_le_mul_of_nonneg_right h10
            (mul_pos (mul_pos (mul_pos hK h7) h8) h8).le]
    linarith
  rw [hN, h3]
  exact h4

end SeibergWitten.HeegaardPlug.ExactField
