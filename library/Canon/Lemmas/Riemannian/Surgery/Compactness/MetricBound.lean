/-
Comparison of the metrics of a flow at different times where the Ricci tensor is bounded.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.FlowBootstrap
import Canon.Lemmas.Riemannian.Surgery.Compactness.UniformBootstrap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The metrics of a flow with bounded Ricci tensor

* `Riemannian.Coord.tensorMap`: the bilinear form with given components, linear in the components.
* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_tensor`: the equation of the flow for the bilinear
  form itself.
* `Riemannian.Coord.IsFlowOn.apply_le_exp_mul`: where `|Ric|² ≤ C`, the metrics at times `s` and
  `t` differ at most by the factor `exp (2 √C |t - s|)`.
-/

open scoped ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The bilinear form with given components in the standard basis. -/
noncomputable def tensorMap (n : ℕ) :
    ((Fin 2 → Fin n) → ℝ) →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  (dirCLM (n := n) _).comp (ContinuousLinearMap.pi fun i =>
    (dirCLM (n := n) ℝ).comp (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ![i, j]))

/-- The value of the bilinear form with given components. -/
theorem tensorMap_apply (M : (Fin 2 → Fin n) → ℝ) (v w : Space n) :
    tensorMap n M v w = ∑ i, ∑ j, v i * w j * M ![i, j] := by
  simp [tensorMap, dirCLM_apply, Finset.mul_sum, mul_assoc]

/-- A metric is the bilinear form of its components. -/
theorem eq_tensorMap (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    g y = tensorMap n fun a => gram g y (a 0) (a 1) := by
  ext v w
  rw [tensorMap_apply, apply_eq_sum_vec g y v w]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← sum_smul_vec w, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [gram]; ring

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {U : Set (Space n)}
  {t : ℝ} {y : Space n}

/-- The equation of a flow for the bilinear form. -/
theorem IsFlowOn.hasDerivWithinAt_tensor (hG : IsFlowOn G I U) (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => G s y) ((-2 : ℝ) • tensorMap n (ricJetVal (G t) 0 y)) I t := by
  have h : HasDerivWithinAt (fun s => fun a : Fin 2 → Fin n => gram (G s) y (a 0) (a 1))
      ((-2 : ℝ) • ricJetVal (G t) 0 y) I t :=
    hasDerivWithinAt_pi.2 fun a => hG.hasDerivWithinAt t ht y hy (a 0) (a 1)
  rw [← map_smul]
  exact ((tensorMap n).hasFDerivAt.comp_hasDerivWithinAt t h).congr
    (fun s _ => eq_tensorMap (G s) y) (eq_tensorMap (G t) y)

/-- A vector changes its squared length at most at the rate of the size of the Ricci tensor. -/
theorem abs_tensorMap_ric_le {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} (hg : IsMetricOn g U)
    (hy : y ∈ U) {C : ℝ} (hC : compSq g (ricComp g) y ≤ C) (v : Space n) :
    |tensorMap n (ricJetVal g 0 y) v v| ≤ √C * g y v v := by
  have hpos : 0 ≤ g y v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hg.pos y hy v hv).le
  have h := sq_sum_le hg hy (ricComp g) fun _ : Fin 2 => v
  rw [Fin.prod_univ_two] at h
  have e : ∑ I : Fin 2 → Fin n, (∏ s, v (I s)) * ricComp g I y =
      tensorMap n (ricJetVal g 0 y) v v := by
    rw [tensorMap_apply, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin n) _ _ fun I => ?_
    have : ![I 0, I 1] = I := by funext s; fin_cases s <;> rfl
    simp only [piFinTwoEquiv_apply, Fin.prod_univ_two, this]
    rfl
  rw [e] at h
  have h' : tensorMap n (ricJetVal g 0 y) v v ^ 2 ≤ (√C * g y v v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ((compSq_nonneg hg hy _).trans hC), sq (g y v v)]
    exact h.trans (mul_le_mul_of_nonneg_right hC (mul_self_nonneg _))
  exact abs_le_of_sq_le_sq h' (by positivity)

/-- **Comparison of the metrics at two times.** Where `|Ric|² ≤ C`, they differ at most by the
factor `exp (2 √C |t - s|)`. -/
theorem IsFlowOn.apply_le_exp_mul (hG : IsFlowOn G I U) {b T : ℝ} (hsub : Icc b T ⊆ I)
    (hy : y ∈ U) {C : ℝ} (hC : ∀ r ∈ Icc b T, compSq (G r) (ricComp (G r)) y ≤ C) {s : ℝ}
    (hs : s ∈ Icc b T) (ht : t ∈ Icc b T) (v : Space n) :
    G t y v v ≤ Real.exp (2 * √C * |t - s|) * G s y v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne s t with rfl | hst
  · simp
  have hbT : b < T := by
    by_contra h
    exact hst (le_antisymm (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2]))
  have hpos : ∀ r, 0 < G r y v v := fun r => (hG.isMetricOn r).pos y hy v hv
  let L : (Space n →L[ℝ] Space n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) v)
  have hd : ∀ r ∈ Icc b T, HasDerivWithinAt (fun r => G r y v v)
      (-2 * tensorMap n (ricJetVal (G r) 0 y) v v) (Icc b T) r := fun r hr => by
    refine ((L.hasFDerivAt.comp_hasDerivWithinAt r
      ((hG.hasDerivWithinAt_tensor (hsub hr) hy).mono hsub))).congr_deriv ?_
    simp [L]
  have h := SmoothLimit.norm_sub_le_of_hasDerivAt_interior (f := fun r => Real.log (G r y v v))
    (f' := fun r => -2 * tensorMap n (ricJetVal (G r) 0 y) v v / G r y v v) (C := 2 * √C) hbT
    (fun r hr => ((hd r hr).continuousWithinAt).log (hpos r).ne')
    (fun r hr => ((hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).log
      (hpos r).ne')
    (fun r hr => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos r), div_le_iff₀ (hpos r), abs_mul,
        mul_assoc]
      simpa using mul_le_mul_of_nonneg_left
        (abs_tensorMap_ric_le (hG.isMetricOn r) hy (hC r (Ioo_subset_Icc_self hr)) v)
        (by norm_num : (0 : ℝ) ≤ 2)) hs ht
  rw [← Real.log_le_log_iff (hpos t) (mul_pos (Real.exp_pos _) (hpos s)),
    Real.log_mul (Real.exp_pos _).ne' (hpos s).ne', Real.log_exp]
  linarith [(abs_le.1 h).2]

end Coord

end Riemannian
