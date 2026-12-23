/-
Right inverses of glued operators.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Right inverses of glued operators

An operator that is glued from finitely many pieces with right inverses has an approximate right
inverse, hence a right inverse whose bound does not depend on the glueing, and so a small zero
near an approximate one.

* `FarTopology.InstantonClosed.exists_rightInverse_of_approx`: an approximate right inverse gives
  a right inverse.
* `FarTopology.InstantonClosed.exists_rightInverse_of_pieces`: the right inverse of a glued
  operator.
* `FarTopology.InstantonClosed.existsUnique_zero_of_rightInverse`: the small zero in the range of
  the right inverse.
* `FarTopology.InstantonClosed.exists_gluedKernel`: the kernels of the pieces inject into the
  kernel of the glued operator.
-/

noncomputable section

namespace FarTopology.InstantonClosed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An approximate right inverse gives a right inverse with a bound. -/
theorem exists_rightInverse_of_approx [CompleteSpace F] (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hQ : ∀ w, ‖Q w‖ ≤ c * ‖w‖)
    (h : ∀ w, ‖D (Q w) - w‖ ≤ δ * ‖w‖) :
    ∃ R : F →L[ℝ] E, (∀ w, D (R w) = w) ∧ ∀ w, ‖R w‖ ≤ c / (1 - δ) * ‖w‖ := by
  have hlt : ‖ContinuousLinearMap.id ℝ F - D.comp Q‖ < 1 :=
    ((ContinuousLinearMap.opNorm_le_bound _ hδ fun w => by
      simpa [norm_sub_rev] using h w).trans_lt hδ1)
  set u : (F →L[ℝ] F)ˣ := Units.oneSub (1 - D.comp Q) hlt
  have hu : (u : F →L[ℝ] F) = D.comp Q := by simp [u]
  refine ⟨Q.comp (↑u⁻¹ : F →L[ℝ] F), fun w => ?_, fun w => ?_⟩
  · show D (Q ((↑u⁻¹ : F →L[ℝ] F) w)) = w
    rw [← ContinuousLinearMap.comp_apply D Q, ← hu, ← mul_apply_eq_comp,
      Units.mul_inv, one_apply_eq_self]
  · set v := (↑u⁻¹ : F →L[ℝ] F) w
    have hv : D (Q v) = w := by
      rw [← ContinuousLinearMap.comp_apply D Q, ← hu, ← mul_apply_eq_comp,
        Units.mul_inv, one_apply_eq_self]
    have h1 : ‖v‖ ≤ ‖w‖ + δ * ‖v‖ := by
      have := norm_le_insert (D (Q v)) v
      rw [hv] at this
      exact this.trans (add_le_add le_rfl ((le_of_eq (by rw [hv])).trans (h v)))
    show ‖Q v‖ ≤ _
    refine (hQ v).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hc

section Pieces

variable {ι : Type*} [Fintype ι] {Eᵢ Fᵢ : ι → Type*} [∀ i, NormedAddCommGroup (Eᵢ i)]
  [∀ i, NormedSpace ℝ (Eᵢ i)] [∀ i, NormedAddCommGroup (Fᵢ i)] [∀ i, NormedSpace ℝ (Fᵢ i)]

/-- Pieces with right inverses, with cut-offs that sum to one and small commutators, give the
glued operator a right inverse with a bound which depends only on those of the pieces. -/
theorem exists_rightInverse_of_pieces [CompleteSpace F] (D : E →L[ℝ] F)
    (Dᵢ : ∀ i, Eᵢ i →L[ℝ] Fᵢ i) (Qᵢ : ∀ i, Fᵢ i →L[ℝ] Eᵢ i) (cut : ∀ i, F →L[ℝ] Fᵢ i)
    (glue : ∀ i, Eᵢ i →L[ℝ] E) (back : ∀ i, Fᵢ i →L[ℝ] F) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hinv : ∀ i w, Dᵢ i (Qᵢ i w) = w) (hQ : ∀ i w, ‖Qᵢ i w‖ ≤ c * ‖w‖)
    (hcut : ∀ i w, ‖cut i w‖ ≤ ‖w‖) (hglue : ∀ i x, ‖glue i x‖ ≤ ‖x‖)
    (hsum : ∀ w, ∑ i, back i (cut i w) = w)
    (hcomm : ∀ i x, ‖D (glue i x) - back i (Dᵢ i x)‖ ≤ η * ‖x‖)
    (hsmall : 2 * (Fintype.card ι * (η * c)) ≤ 1) :
    ∃ R : F →L[ℝ] E, (∀ w, D (R w) = w) ∧
      ∀ w, ‖R w‖ ≤ 2 * (Fintype.card ι * c) * ‖w‖ := by
  set Q : F →L[ℝ] E := ∑ i, (glue i).comp ((Qᵢ i).comp (cut i))
  have hQw : ∀ w, Q w = ∑ i, glue i (Qᵢ i (cut i w)) := fun w => by simp [Q]
  have hQc : ∀ w i, ‖Qᵢ i (cut i w)‖ ≤ c * ‖w‖ := fun w i =>
    (hQ i _).trans (mul_le_mul_of_nonneg_left (hcut i w) hc)
  have hbound : ∀ w, ‖Q w‖ ≤ Fintype.card ι * c * ‖w‖ := fun w => by
    rw [hQw, mul_assoc]
    refine (norm_sum_le_of_le _ fun i _ => (hglue i _).trans (hQc w i)).trans_eq ?_
    simp
  have herr : ∀ w, ‖D (Q w) - w‖ ≤ Fintype.card ι * (η * c) * ‖w‖ := fun w => by
    conv_lhs => rw [hQw, map_sum]; arg 1; arg 2; rw [← hsum w]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun _ => η * c * ‖w‖) fun i _ => ?_).trans_eq
      (by simp [mul_assoc])
    have := hcomm i (Qᵢ i (cut i w))
    rw [hinv] at this
    exact this.trans ((mul_le_mul_of_nonneg_left (hQc w i) hη).trans_eq (by ring))
  obtain ⟨R, hR, hRb⟩ := exists_rightInverse_of_approx D Q (by positivity) (by positivity)
    (by linarith) hbound herr
  refine ⟨R, hR, fun w => (hRb w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))⟩
  rw [div_le_iff₀ (by linarith)]
  have : (0 : ℝ) ≤ Fintype.card ι * c := by positivity
  nlinarith

/-- The kernels of the pieces, glued and corrected by the right inverse, inject into the kernel
of the glued operator when glueing does not shrink them much. -/
theorem exists_gluedKernel (D : E →L[ℝ] F) (R : F →L[ℝ] E) (Dᵢ : ∀ i, Eᵢ i →L[ℝ] Fᵢ i)
    (glue : ∀ i, Eᵢ i →L[ℝ] E) (back : ∀ i, Fᵢ i →L[ℝ] F) {a c η : ℝ} (hc : 0 ≤ c)
    (hR : ∀ w, D (R w) = w) (hRb : ∀ w, ‖R w‖ ≤ c * ‖w‖)
    (hcomm : ∀ i x, ‖D (glue i x) - back i (Dᵢ i x)‖ ≤ η * ‖x‖)
    (hlow : ∀ k : ∀ i, Eᵢ i, (∀ i, Dᵢ i (k i) = 0) → a * ∑ i, ‖k i‖ ≤ ‖∑ i, glue i (k i)‖)
    (hsmall : c * η < a) :
    ∃ Φ : (∀ i, LinearMap.ker (Dᵢ i).toLinearMap) →ₗ[ℝ] LinearMap.ker D.toLinearMap,
      Function.Injective Φ ∧ ∀ k, ‖(Φ k : E) - ∑ i, glue i (k i : Eᵢ i)‖ ≤
        c * η * ∑ i, ‖(k i : Eᵢ i)‖ := by
  let G : (∀ i, LinearMap.ker (Dᵢ i).toLinearMap) →ₗ[ℝ] E :=
    ∑ i, (glue i).toLinearMap ∘ₗ (LinearMap.ker (Dᵢ i).toLinearMap).subtype ∘ₗ LinearMap.proj i
  have hG : ∀ k, G k = ∑ i, glue i (k i : Eᵢ i) := fun k => by simp [G]
  have hDG : ∀ k, ‖D (G k)‖ ≤ η * ∑ i, ‖(k i : Eᵢ i)‖ := fun k => by
    rw [hG, map_sum, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    have := hcomm i (k i)
    rwa [show Dᵢ i (k i : Eᵢ i) = 0 from (k i).2, map_zero, sub_zero] at this
  let Φ : (∀ i, LinearMap.ker (Dᵢ i).toLinearMap) →ₗ[ℝ] LinearMap.ker D.toLinearMap :=
    LinearMap.codRestrict _ (G - R.toLinearMap ∘ₗ D.toLinearMap ∘ₗ G) fun k => by simp [hR]
  have hΦ : ∀ k, (Φ k : E) = G k - R (D (G k)) := fun k => rfl
  have herr : ∀ k, ‖(Φ k : E) - G k‖ ≤ c * η * ∑ i, ‖(k i : Eᵢ i)‖ := fun k => by
    rw [hΦ, sub_sub_cancel_left, norm_neg, mul_assoc]
    exact (hRb _).trans (mul_le_mul_of_nonneg_left (hDG k) hc)
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun k hk => ?_, fun k => hG k ▸ herr k⟩
  have h1 := herr k
  rw [hk, Submodule.coe_zero, zero_sub, norm_neg, hG] at h1
  have h2 := hlow (fun i => (k i : Eᵢ i)) fun i => (k i).2
  have h3 : ∑ i, ‖(k i : Eᵢ i)‖ ≤ 0 := by
    have : 0 ≤ ∑ i, ‖(k i : Eᵢ i)‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    nlinarith
  refine funext fun i => Subtype.ext (norm_le_zero_iff.1 ?_)
  exact (Finset.single_le_sum (f := fun j => ‖(k j : Eᵢ j)‖) (fun j _ => norm_nonneg _)
    (Finset.mem_univ i)).trans h3

end Pieces

/-- A map that is linear with a right inverse, up to a quadratic remainder, has exactly one small
zero in the range of the right inverse near an approximate zero. -/
theorem existsUnique_zero_of_rightInverse [CompleteSpace F] (a : F) (D : E →L[ℝ] F)
    (R : F →L[ℝ] E) (N : E → F) {c b r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hR : ∀ w, D (R w) = w) (hRb : ∀ w, ‖R w‖ ≤ c * ‖w‖) (hN0 : N 0 = 0)
    (hN : ∀ x y, ‖x‖ ≤ c * r → ‖y‖ ≤ c * r → ‖N x - N y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * (c * c * b * r) ≤ 1) (ha : 2 * ‖a‖ ≤ r) :
    ∃ w, ‖w‖ ≤ 2 * ‖a‖ ∧ a + D (R w) + N (R w) = 0 ∧
      ∀ v, ‖v‖ ≤ r → a + D (R v) + N (R v) = 0 → v = w := by
  set T : F → F := fun w => -(a + N (R w)) with hT
  have hball : ∀ w, ‖w‖ ≤ r → ‖R w‖ ≤ c * r := fun w hw =>
    (hRb w).trans (mul_le_mul_of_nonneg_left hw hc)
  have hdiff : ∀ v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖T v - T w‖ ≤ 1 / 2 * ‖v - w‖ := fun v w hv hw => by
    have h1 : T v - T w = -(N (R v) - N (R w)) := by simp only [hT]; abel
    rw [h1, norm_neg]
    refine (hN _ _ (hball v hv) (hball w hw)).trans ?_
    have h2 : ‖R v - R w‖ ≤ c * ‖v - w‖ := by simpa using hRb (v - w)
    calc b * (‖R v‖ + ‖R w‖) * ‖R v - R w‖ ≤ b * (c * r + c * r) * (c * ‖v - w‖) := by
          gcongr
          · exact hball v hv
          · exact hball w hw
      _ = 2 * (c * c * b * r) * ‖v - w‖ := by ring
      _ ≤ 1 / 2 * ‖v - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hiff : ∀ w, a + D (R w) + N (R w) = 0 ↔ T w = w := fun w => by
    rw [hR, hT, add_right_comm, add_eq_zero_iff_neg_eq]
  have hmaps : Set.MapsTo T (Metric.closedBall 0 (2 * ‖a‖)) (Metric.closedBall 0 (2 * ‖a‖)) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    have h0 : ‖T 0‖ = ‖a‖ := by simp [hT, hN0]
    have h1 := hdiff w 0 (hw.trans ha) (by simpa using hr)
    rw [sub_zero] at h1
    linarith [norm_le_insert' (T w) (T 0)]
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using hdiff v w ((mem_closedBall_zero_iff.1 v.2).trans ha)
      ((mem_closedBall_zero_iff.1 w.2).trans ha)
  obtain ⟨w, hw, hfix, -⟩ := hcontr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  refine ⟨w, mem_closedBall_zero_iff.1 hw, (hiff w).2 hfix, fun v hv hv0 => ?_⟩
  have h := hdiff v w hv ((mem_closedBall_zero_iff.1 hw).trans ha)
  rw [(hiff v).1 hv0, hfix.eq] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (v - w)]))

end FarTopology.InstantonClosed

end
