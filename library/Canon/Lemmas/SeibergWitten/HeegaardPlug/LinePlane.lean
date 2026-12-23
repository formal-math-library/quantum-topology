/-
Lengths and complex lines in the coordinates that run along the lines of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Guide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle

/-!
# Lengths and planes along lines

Let coordinates run along the lines of an exact field `N`, and let `G` be another field in the same
frame. We compute the length of `G` in these coordinates, and the planes that are complex for it.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsLineMap.exists_coord_eq`: tangent vectors.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineMap.dotProduct_coord`: their lengths.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineMap.dotProduct_eq_turnSq`: lengths of fields.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineMap.exists_leftMul_eq`: surfaces that follow a curve
  are holomorphic.
-/

open Complex Manifold SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The plane orthogonal to a unit vector `u`: the quarter turn about `u`, and the area. -/
private theorem cross_apply_eq {K : ℂ →ₗ[ℝ] (Fin 3 → ℝ)} {u : Fin 3 → ℝ} {ν : ℂ} (hν : 0 < ν.im)
    (h0 : u ⬝ᵥ u = 1) (h1 : u ⬝ᵥ K 1 = 0) (h2 : u ⨯₃ K 1 = K ν) (h3 : u ⬝ᵥ (K 1 ⨯₃ K I) = 1)
    (a b : ℂ) : u ⬝ᵥ K a = 0 ∧ u ⨯₃ K a = K (quarterTurn ν a) ∧
      K a ⨯₃ K b = (conj a * b).im • u := by
  have h4 (a : ℂ) : K a = a.re • K 1 + a.im • K I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h5 : u ⬝ᵥ K I = 0 := by
    have h5 := dot_self_cross u (K 1)
    rw [h2, h4, dotProduct_add, dotProduct_smul, dotProduct_smul, h1, smul_zero, zero_add] at h5
    exact (smul_eq_zero.1 h5).resolve_left hν.ne'
  have h6 : K 1 ⨯₃ K I = u := by
    have h6 := cross_cross_eq_smul_sub_smul' u u (K 1 ⨯₃ K I)
    rw [cross_cross_eq_smul_sub_smul' u (K 1), h5, dotProduct_comm, h1, h3, h0] at h6
    simpa [eq_comm (a := (0 : Fin 3 → ℝ)), sub_eq_zero, eq_comm (a := u)] using h6
  have h7 : ν.im • (u ⨯₃ K I) = -(ν.re • K ν + K 1) := by
    have h7 := cross_cross_eq_smul_sub_smul' u u (K 1)
    rw [h2, h4 ν, h1, h0, map_add, map_smul, map_smul, h2, zero_smul, one_smul, zero_sub] at h7
    rw [neg_add, ← h7]
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [h4, dotProduct_add, dotProduct_smul, dotProduct_smul, h1, h5, smul_zero, smul_zero,
      add_zero]
  · have h8 : quarterTurn ν a = a.re • ν - (a.im / ν.im) • (ν.re • ν + 1) := by
      simp [quarterTurn, mul_add]
    rw [h8, map_sub, map_smul, map_smul, map_add, map_smul, h4 a, map_add, map_smul, map_smul, h2,
      sub_eq_add_neg, ← smul_neg, ← h7, smul_smul, div_mul_cancel₀ _ hν.ne']
  · rw [h4 a, h4 b]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
      ← cross_anticomm (K 1) (K I), h6, smul_neg, smul_zero, zero_add, add_zero, mul_im, conj_re,
      conj_im]
    module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N G : ExactField o} {τ : ℝ} {ν : ℂ}
  {n : ℂ × ℝ → M} {p : ℂ × ℝ}

namespace ExactField

/-- The derivative of coordinates that run along the lines. -/
private theorem IsLineMap.exists_coord (h : N.IsLineMap τ ν n p) :
    ∃ K : ℂ →ₗ[ℝ] (Fin 3 → ℝ), (∀ v : ℂ × ℝ, N.coord (n p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) = K v.1 + (τ * v.2) • N.field (n p)) ∧
      N.field (n p) ⬝ᵥ K 1 = 0 ∧ N.field (n p) ⨯₃ K 1 = K ν ∧
        N.field (n p) ⬝ᵥ (K 1 ⨯₃ K I) = 1 := by
  set u := N.field (n p)
  let L : ℂ × ℝ →ₗ[ℝ] (Fin 3 → ℝ) :=
    (N.coord (n p)).toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p).toLinearMap
  let K : ℂ →ₗ[ℝ] (Fin 3 → ℝ) := L ∘ₗ LinearMap.inl ℝ ℂ ℝ
  have h1 : leftMul N.isFrame N.field (n p) (0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((1 : ℂ), (0 : ℝ))) =
      (-(u ⬝ᵥ K 1), N.vector ((0 : ℝ) • u + u ⨯₃ K 1) (n p)) := N.leftMul_eq _ _
  have h2 := h1.symm.trans h.leftMul_apply
  have h3 : u ⨯₃ K 1 = K ν := by
    have h3 := congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => N.coord (n p) v.2) h2
    rw [← zero_add (u ⨯₃ K 1), ← zero_smul ℝ u]
    exact (N.coord_vector _ _).symm.trans h3
  have h4 : u ⬝ᵥ (K 1 ⨯₃ K I) = 1 := by
    rw [← h.extDeriv_apply, ← N.extDeriv_apply]
    exact congrArg₂ (fun v w => extDeriv (𝓡 3) N.form (n p) ![v, w]) (N.vector_coord _ _)
      (N.vector_coord _ _)
  refine ⟨K, fun v => ?_, neg_eq_zero.1 (congrArg Prod.fst h2), h3, h4⟩
  have h5 : L (0, 1) = τ • u := by
    refine (congrArg (N.coord (n p)) h.mfderiv_apply).trans ?_
    rw [map_smul, N.coord_vector]
  have h6 : v = LinearMap.inl ℝ ℂ ℝ v.1 + v.2 • ((0 : ℂ), (1 : ℝ)) := by simp
  change L v = L (LinearMap.inl ℝ ℂ ℝ v.1) + _
  rw [mul_comm, mul_smul, ← h5, ← map_smul, ← map_add, ← h6]

/-- The quarter turn takes the direction `1` to the positive side. -/
theorem IsLineMap.im_pos (h : N.IsLineMap τ ν n p) : 0 < ν.im := by
  obtain ⟨K, -, h1, h2, h3⟩ := h.exists_coord
  have h4 : K ν = ν.re • K 1 + ν.im • K I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h5 : ν.im = K 1 ⬝ᵥ K 1 := by
    have h5 := congrArg (N.field (n p) ⬝ᵥ K 1 ⨯₃ ·) h4
    simp only [← h2, map_add, map_smul, cross_self, smul_zero, zero_add, dotProduct_smul, h3, h1,
      cross_cross_eq_smul_sub_smul', zero_smul, sub_zero, h.dotProduct_self, smul_eq_mul,
      mul_one] at h5
    exact h5.symm
  refine h5 ▸ (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne fun h6 => ?_
  rw [dotProduct_self_eq_zero.1 h6.symm] at h3
  simp at h3

/-- **The tangent space in the coordinates that run along the lines.** -/
theorem IsLineMap.exists_coord_eq (h : N.IsLineMap τ ν n p) (hν : 0 < ν.im) :
    ∃ K : ℂ →ₗ[ℝ] (Fin 3 → ℝ), (∀ v : ℂ × ℝ, N.coord (n p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) = K v.1 + (τ * v.2) • N.field (n p)) ∧
      ∀ a b, N.field (n p) ⬝ᵥ K a = 0 ∧ N.field (n p) ⨯₃ K a = K (quarterTurn ν a) ∧
        K a ⨯₃ K b = (conj a * b).im • N.field (n p) := by
  obtain ⟨K, h1, h2, h3, h4⟩ := h.exists_coord
  exact ⟨K, h1, cross_apply_eq hν h.dotProduct_self h2 h3 h4⟩

/-- The length of a tangent vector in the coordinates of the lines. -/
theorem IsLineMap.dotProduct_coord (h : N.IsLineMap τ ν n p) (hτ : τ = 1 ∨ τ = -1)
    (hν : 0 < ν.im) (v : ℂ × ℝ) :
    let u := N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v)
    u ⬝ᵥ u = turnSq ν v := by
  obtain ⟨K, h1, h2⟩ := h.exists_coord_eq hν
  have h0 : N.field (n p) ⬝ᵥ N.field (n p) = 1 := h.dotProduct_self
  intro u
  have hττ : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have h4 := congrArg (N.field (n p) ⬝ᵥ ·) (h2 v.1 (quarterTurn ν v.1)).2.2
  simp only [← (h2 v.1 0).2.1, cross_cross_eq_smul_sub_smul', (h2 v.1 0).1, dotProduct_smul, h0,
    zero_smul, sub_zero, smul_eq_mul, mul_one] at h4
  rw [show u = K v.1 + (τ * v.2) • N.field (n p) from h1 v, turnSq, ← h4]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    (h2 v.1 0).1, dotProduct_comm (K v.1) (N.field (n p)), h0]
  linear_combination v.2 ^ 2 * hττ

/-- **Lengths in the coordinates of the lines.** -/
theorem IsLineMap.dotProduct_eq_turnSq (hG : G.frame = N.frame) (h : N.IsLineMap τ ν n p)
    (hτ : τ = 1 ∨ τ = -1) (hν : 0 < ν.im) {v : ℂ × ℝ}
    (hv : G.vector (G.field (n p)) (n p) = τ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) :
    G.field (n p) ⬝ᵥ G.field (n p) = turnSq ν v := by
  have h3 : G.field (n p) = τ • N.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) := by
    rw [← map_smul, ← hv, vector, hG]
    exact (N.coord_vector _ _).symm
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [h3, smul_dotProduct, dotProduct_smul, smul_smul, hττ, one_smul]
  exact h.dotProduct_coord hτ hν v

/-- **The surface of a guide is holomorphic.** -/
theorem IsLineMap.exists_leftMul_eq (hG : G.frame = N.frame) (h : N.IsLineMap τ ν n p)
    (hτ : τ = 1 ∨ τ = -1) (hν : 0 < ν.im) {v : ℂ × ℝ}
    (hv : G.vector (G.field (n p)) (n p) = τ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v)
    {a b : ℂ} {c : ℝ} (hc : 0 < c)
    (hcv : c • v = (b - τ * quarterTurn ν a, 1 + τ * (conj a * b).im)) :
    let D (u : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u
    ∃ x y : ℝ, leftMul G.isFrame G.field (n p) (0, D (b, 1)) =
      x • ((1, D (a, 0)) : ℝ × EuclideanSpace ℝ (Fin 3)) + y • (0, D (b, 1)) := by
  obtain ⟨K, h1, h2⟩ := h.exists_coord_eq hν
  intro D
  set u := N.field (n p)
  have h3 : G.field (n p) = τ • (K v.1 + (τ * v.2) • u) := by
    rw [← h1, ← map_smul, ← hv, vector, hG]
    exact (N.coord_vector _ _).symm
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  set B := K b + τ • u with hB
  have h4 : G.field (n p) = (τ / c) • (B + K a ⨯₃ B) := by
    have h4 : c • G.field (n p) = τ • (K (c • v).1 + (τ * (c • v).2) • u) := by
      rw [h3, smul_comm, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul c,
        smul_eq_mul, mul_left_comm]
    rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hc.ne', h4, hcv, hB, map_add, map_smul,
      (h2 a b).2.2, ← cross_anticomm, (h2 a b).2.1, ← real_smul, map_sub, map_smul, mul_add,
      ← mul_assoc, hττ]
    module
  have h5 (w : TangentSpace (𝓡 3) (n p)) : G.coord (n p) w = N.coord (n p) w := by
    rw [← G.vector_coord (n p) w, G.coord_vector, vector, hG]
    exact (N.coord_vector _ _).symm
  have h6 : N.coord (n p) (D (b, 1)) = B := (h1 (b, 1)).trans (by rw [hB, mul_one])
  have h7 : N.coord (n p) (D (a, 0)) = K a := (h1 (a, 0)).trans (by simp)
  clear_value B
  have h8 (v w : TangentSpace (𝓡 3) (n p)) (hv : N.coord (n p) v = K a)
      (hw : N.coord (n p) w = B) : G.vector ((0 : ℝ) • G.field (n p) +
        G.field (n p) ⨯₃ G.coord (n p) w) (n p) =
          -(τ / c * (B ⬝ᵥ B)) • v + (τ / c * (K a ⬝ᵥ B)) • w := by
    refine (N.coord (n p)).injective ?_
    rw [← h5, G.coord_vector, h5, map_add, map_smul, map_smul, hv, hw, h4, map_smul,
      LinearMap.smul_apply, map_add, LinearMap.add_apply, cross_self, cross_cross_eq_smul_sub_smul]
    module
  refine ⟨-(τ / c * (B ⬝ᵥ B)), τ / c * (K a ⬝ᵥ B),
    (G.leftMul_eq _ _).trans (Prod.ext ?_ (h8 _ _ h7 h6))⟩
  change -(G.field (n p) ⬝ᵥ G.coord (n p) (D (b, 1))) = _ * 1 + _ * 0
  rw [h5, h6, h4, smul_dotProduct, add_dotProduct, dotProduct_comm (K a ⨯₃ B), dot_cross_self]
  simp

end ExactField

end SeibergWitten.HeegaardPlug
