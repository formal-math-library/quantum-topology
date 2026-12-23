/-
The Ricci tensor of a nonnegative curvature operator.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBootstrap
import Canon.Lemmas.Riemannian.Surgery.Harnack.SectionalThree
import Canon.Lemmas.Riemannian.Surgery.Harnack.Trace
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FlowExhaustion

/-!
# The trace over the planes orthogonal to a vector

The trace of a nonnegative curvature operator over the planes orthogonal to a vector `v` is
`R - 2 Ric(v, v) / |v|²`.

* `Riemannian.Coord.two_mul_sum_ric_le`: so `2 Ric(v, v) ≤ R |v|²`.
* `Riemannian.Coord.gradInner_scal_le_of_trace_nonneg`: so the trace inequality
  `∂R + 2 ⟨dR, V⟩ + 2 Ric(V, V) ≥ 0` for all `V` gives `|dR|² ≤ R ∂R`.
-/

open scoped ContDiff Topology
open Set Function Finset TensorCalc

namespace TensorCalc

variable {κ : Type*} [Fintype κ]

/-- The trace of a nonnegative operator by a Gram matrix in both pairs is nonnegative. -/
theorem IsNonnegOperator.doubleTrace_nonneg {T : κ → κ → κ → κ → ℝ} (hT : IsNonnegOperator T)
    {H : κ → κ → ℝ} (hH : IsGram H) :
    0 ≤ ∑ a, ∑ a', H a a' * ∑ b, ∑ q, H b q * T a b q a' := by
  obtain ⟨B, hB⟩ := id hH
  have e : ∑ a, ∑ a', H a a' * ∑ b, ∑ q, H b q * T a b q a' =
      ∑ r, ∑ a, ∑ a', H a a' * ∑ b, ∑ q, T a b q a' * (B r b * B r q) := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    rw [← mul_sum]
    refine congrArg _ ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => by rw [← mul_sum, ← hB, mul_comm]
  rw [e]
  exact sum_nonneg fun r _ => hT.trace_nonneg hH (B r)

end TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ} {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- With a nonnegative curvature operator the Ricci curvature is at most half the scalar
curvature. -/
theorem two_mul_sum_ric_le (hm : IsMetricOn m U) (hy : y ∈ U)
    (hop : IsNonnegOperator fun i j k l => rmComp m ![i, j, k, l] y) (v : Space n) :
    2 * ∑ i, ∑ j, v i * v j * ric m i j y ≤ scal m y * m y v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hN : 0 < m y v v := hm.pos y hy v hv
  set c := (m y v v)⁻¹
  have hc : 0 < c := inv_pos.2 hN
  let H : Fin n → Fin n → ℝ := fun a b => ginv m a b y - c * (v a * v b)
  have hH : IsGram H := by
    refine isGram_of_posSemidef (G := H) (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_)
    · refine Matrix.ext fun a b => ?_
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, H, ginv_symm hm y b a]
      ring
    · have e : star x ⬝ᵥ (Matrix.of H).mulVec x =
          ∑ a, ∑ b, ginv m a b y * (x a * x b) - c * (∑ a, v a * x a) ^ 2 := by
        rw [sq, sum_mul_sum]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, H, mul_sum,
          ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      rw [e, sub_nonneg]
      have h := sq_sum_le hm hy (fun (I : Fin 1 → Fin n) _ => x (I 0)) fun _ => v
      have hs : ∀ F : (Fin 1 → Fin n) → ℝ, ∑ I, F I = ∑ a, F fun _ => a := fun F =>
        (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm F).symm.trans
          (sum_congr rfl fun a _ => congrArg F (funext fun i => rfl))
      simp only [compSq, compInner, hs, Fin.prod_univ_one] at h
      calc c * (∑ a, v a * x a) ^ 2 ≤ c * ((∑ a, ∑ b, ginv m a b y * (x a * x b)) * m y v v) :=
            mul_le_mul_of_nonneg_left h hc.le
        _ = _ := by simp only [c]; field_simp
  set T := fun i j k l => rmComp m ![i, j, k, l] y
  have hric : ∀ b q, ric m b q y = ∑ a, ∑ d, ginv m a d y * T a b q d := fun b q =>
    ric_eq_sum_ginv_rmComp hm hy b q
  have h1 : ∑ a, ∑ d, ginv m a d y * ∑ b, ∑ q, ginv m b q y * T a b q d = scal m y := by
    simp only [scal, hric, mul_sum]
    refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
    refine sum_congr rfl fun b _ => ?_
    refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
    exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun d _ => by ring
  have h2 : ∑ a, ∑ d, ginv m a d y * ∑ b, ∑ q, v b * v q * T a b q d =
      ∑ i, ∑ j, v i * v j * ric m i j y := by
    simp only [hric, mul_sum]
    refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
    refine sum_congr rfl fun b _ => ?_
    refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
    exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun d _ => by ring
  have h3 : ∑ a, ∑ d, v a * v d * ∑ b, ∑ q, ginv m b q y * T a b q d =
      ∑ i, ∑ j, v i * v j * ric m i j y := by
    simp only [hric, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
    exact sum_congr rfl fun b _ => sum_congr rfl fun q _ => by
      rw [hop.antisymm a b q d, hop.antisymm_right b a q d, neg_neg]
  have h4 : ∑ a, ∑ d, v a * v d * ∑ b, ∑ q, v b * v q * T a b q d = 0 := by
    have h : ∑ a, ∑ d, v a * v d * ∑ b, ∑ q, v b * v q * T a b q d =
        -∑ a, ∑ d, v a * v d * ∑ b, ∑ q, v b * v q * T a b q d := by
      simp only [mul_sum, ← sum_neg_distrib]
      calc _ = ∑ b, ∑ d, ∑ a, ∑ q, v a * v d * (v b * v q * T a b q d) := by
            refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
            exact sum_congr rfl fun b _ => sum_comm
        _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun d _ => sum_congr rfl fun b _ =>
            sum_congr rfl fun q _ => by rw [hop.antisymm b a q d]; ring
    linarith
  have h := hop.doubleTrace_nonneg hH
  have e : ∑ a, ∑ d, H a d * ∑ b, ∑ q, H b q * T a b q d =
      scal m y - c * (∑ i, ∑ j, v i * v j * ric m i j y) -
        c * (∑ i, ∑ j, v i * v j * ric m i j y) := by
    have hH' : ∀ a d, ∑ b, ∑ q, H b q * T a b q d =
        ∑ b, ∑ q, ginv m b q y * T a b q d - c * ∑ b, ∑ q, v b * v q * T a b q d := fun a d => by
      simp only [H, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => sum_congr rfl fun q _ => by ring
    have hsplit : ∀ F : Fin n → Fin n → ℝ, ∑ a, ∑ d, H a d * F a d =
        ∑ a, ∑ d, ginv m a d y * F a d - c * ∑ a, ∑ d, v a * v d * F a d := fun F => by
      simp only [H, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => sum_congr rfl fun q _ => by ring
    have hlin : ∀ (G F F' : Fin n → Fin n → ℝ), ∑ a, ∑ d, G a d * (F a d - c * F' a d) =
        ∑ a, ∑ d, G a d * F a d - c * ∑ a, ∑ d, G a d * F' a d := fun G F F' => by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => sum_congr rfl fun q _ => by ring
    rw [hsplit]
    simp only [hH']
    rw [hlin, hlin fun a d => v a * v d, h1, h2, h3, h4]
    ring
  rw [e] at h
  set S := ∑ i, ∑ j, v i * v j * ric m i j y
  have h5 := mul_nonneg hN.le h
  have hcN : c * m y v v = 1 := inv_mul_cancel₀ hN.ne'
  have e5 : m y v v * (scal m y - c * S - c * S) = scal m y * m y v v - 2 * S := by
    linear_combination (-2 * S) * hcN
  linarith

/-- **The gradient form of the trace inequality**: if `D + 2 dR(V) + 2 Ric(V, V) ≥ 0` for all `V`
and the curvature operator is nonnegative, then `|dR|² ≤ R D`. -/
theorem gradInner_scal_le_of_trace_nonneg (hm : IsMetricOn m U) (hy : y ∈ U)
    (hop : IsNonnegOperator fun i j k l => rmComp m ![i, j, k, l] y) {D : ℝ}
    (h : ∀ v : Fin n → ℝ, 0 ≤ D + 2 * ∑ i, v i * pd i (scal m) y +
      2 * ∑ i, ∑ j, v i * v j * ric m i j y) :
    gradInner m (scal m) (scal m) y ≤ scal m y * D := by
  obtain ⟨w, -, hww, hdw⟩ := exists_gradient hm hy (scal m)
  set R := scal m y
  set X := gradInner m (scal m) (scal m) y
  have hX : 0 ≤ X := gradInner_self_nonneg hm hy _
  have hD : 0 ≤ D := by simpa using h 0
  have hR : 0 ≤ R := by
    have h' := hop.doubleTrace_nonneg (isGram_ginv hm hy)
    refine h'.trans_eq ?_
    simp only [R, scal, ric_eq_sum_ginv_rmComp hm hy, mul_sum]
    refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
    refine sum_congr rfl fun b _ => ?_
    refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
    exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun d _ => by ring
  have hd : ∑ i, w i * pd i (scal m) y = X := by
    rw [← hdw, fderiv_apply_eq_sum]
  have key : ∀ s : ℝ, 0 ≤ D - 2 * s * X + s ^ 2 * (R * X) := fun s => by
    have h1 := h fun i => -s * w i
    have h2 := two_mul_sum_ric_le hm hy hop w
    rw [hww] at h2
    have e1 : ∑ i, -s * w i * pd i (scal m) y = -s * X := by
      rw [← hd, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ∑ j, -s * w i * (-s * w j) * ric m i j y =
        s ^ 2 * ∑ i, ∑ j, w i * w j * ric m i j y := by
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e1, e2] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]
  rcases hR.eq_or_lt with hR0 | hR0
  · rw [← hR0, zero_mul]
    by_contra hlt
    push Not at hlt
    have := key ((D + 1) / (2 * X))
    rw [← hR0, zero_mul, mul_zero, add_zero] at this
    field_simp at this
    nlinarith
  · have := key R⁻¹
    field_simp at this
    nlinarith

end Coord

end Riemannian
