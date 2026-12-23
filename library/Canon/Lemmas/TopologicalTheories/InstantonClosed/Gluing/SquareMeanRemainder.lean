/-
The remainder of the gradient in square mean.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NonlinearMap

/-!
# The remainder of the gradient in square mean

Tested against a form, the gradient along a segment from `A` to `A + b` has as derivative the
derivative of the gradient, which depends Lipschitz continuously on the connection in square
mean.  So the remainder after the linearisation is, in square mean, at most the supremum of `b`
times its square mean.

* `FarTopology.InstantonClosed.exists_sqMean_gradientRemainder_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- The derivative of the gradient along a segment is continuous on the product. -/
theorem continuous_gradientDeriv_segment (π : P.Element) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (a : Fin 3) :
    Continuous fun p : ℝ × M => P.gradientDeriv π (A + p.1 • b) b a p.2 := by
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDeriv_sub_le P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  refine continuous_prod_of_continuous_lipschitzWith _ (⟨K * P.norm π * R * R, by positivity⟩)
    (fun s => (isConnection_gradientDeriv P π (hA.add (hb.smul s)) hb a).1.continuous)
    fun x => LipschitzWith.of_dist_le_mul fun s r => ?_
  rw [dist_eq_norm, Real.dist_eq]
  show _ ≤ K * P.norm π * R * R * |s - r|
  rcases eq_or_ne s r with rfl | hne
  · simp
  have h := hK π (A + r • b) ((s - r) • b) b (|s - r| * R) R (hA.add (hb.smul r))
    (hb.smul _) hb (mul_pos (abs_pos.2 (sub_ne_zero.2 hne)) hR) hR (fun i y => by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbR i y) (abs_nonneg _)) hbR a x
  rw [show A + r • b + (s - r) • b = A + s • b by rw [sub_smul]; abel] at h
  exact h.trans_eq (by ring)

variable [T2Space M]

/-- **The remainder of the gradient is of second order in square mean**: at most the supremum
times the square mean of the argument. -/
theorem exists_sqMean_gradientRemainder_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A b : Form M) (R : ℝ), IsConnection A → IsConnection b → 0 < R →
      (∀ a x, ‖b a x‖ ≤ R) →
        l2Inner e (gradientRemainder P π A b) (gradientRemainder P π A b) ≤
          (K * P.norm π * R) ^ 2 * l2Inner e b b := by
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_gradientDeriv_sub_le P
  refine ⟨K, hK0, fun π A b R hA hb hR hbR => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f ν := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : ∀ {B C : Form M}, IsConnection B → IsConnection C → IsConnection (B - C) :=
    fun hB hC => by simpa [sub_eq_add_neg] using hB.add (hC.smul (-1))
  set c := gradientRemainder P π A b
  have hc : IsConnection c := hsub (hsub (P.isConnection_gradient π (hA.add hb))
    (P.isConnection_gradient π hA)) (isConnection_gradientDeriv P π hA hb)
  have hline : ∀ s : ℝ, IsConnection (A + s • b) := fun s => hA.add (hb.smul s)
  set G : Form M := P.gradientDeriv π A b
  set f : ℝ → M → ℝ := fun s x =>
    ∑ a, ⟪P.gradient π (A + s • b) a x - s • G a x, c a x⟫
  set f' : ℝ → M → ℝ := fun s x =>
    ∑ a, ⟪P.gradientDeriv π (A + s • b) b a x - G a x, c a x⟫
  have hf : ∀ s, Continuous (f s) := fun s => continuous_finsetSum _ fun a _ =>
    ((P.isConnection_gradient π (hline s) a).1.continuous.sub
      ((isConnection_gradientDeriv P π hA hb a).1.continuous.const_smul s)).inner
        (hc a).1.continuous
  have hf' : Continuous fun p : ℝ × M => f' p.1 p.2 := continuous_finsetSum _ fun a _ =>
    ((continuous_gradientDeriv_segment P π hA hb a).sub
      ((isConnection_gradientDeriv P π hA hb a).1.continuous.comp continuous_snd)).inner
        ((hc a).1.continuous.comp continuous_snd)
  have hd : ∀ s x, HasDerivAt (fun r => f r x) (f' s x) s := fun s x => by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have hg : HasDerivAt (fun r : ℝ => P.gradient π (A + r • b) a x)
        (P.gradientDeriv π (A + s • b) b a x) s := by
      have h := (hasDerivAt_gradient_zero P π (hline s) hb a x)
      rw [← sub_self s] at h
      refine (h.comp_sub_const s s).congr_of_eventuallyEq (.of_eq (funext fun r => ?_))
      rw [sub_smul, add_assoc, add_sub_cancel]
    have hG : HasDerivAt (fun r : ℝ => r • G a x) (G a x) s := by
      simpa using (hasDerivAt_id s).smul_const (G a x)
    simpa using (hg.fun_sub hG).inner ℝ (hasDerivAt_const s (c a x))
  have hF : ∀ s, HasDerivAt (fun r => ∫ x, f r x ∂ν) (∫ x, f' s x ∂ν) s :=
    fun s => hasDerivAt_integral_family e (f' := f') hf hf' hd s
  obtain ⟨σ, hσI, hσ⟩ := exists_hasDerivAt_eq_slope (fun r => ∫ x, f r x ∂ν)
    (fun s => ∫ x, f' s x ∂ν) (show (0 : ℝ) < 1 by norm_num)
    (continuous_iff_continuousAt.2 fun s => (hF s).continuousAt).continuousOn fun s _ => hF s
  set u : Form M := P.gradientDeriv π (A + σ • b) b - G
  have hu : IsConnection u := hsub (isConnection_gradientDeriv P π (hline σ) hb)
    (isConnection_gradientDeriv P π hA hb)
  have hval : l2Inner e c c = l2Inner e u c := by
    rw [sub_zero, div_one, ← integral_sub (hint (hf 1)) (hint (hf 0))] at hσ
    refine Eq.trans ?_ hσ.symm
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [f, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [one_smul, zero_smul, add_zero, sub_zero, ← inner_sub_left]
    congr 1
    simp only [c, G, gradientRemainder, Pi.sub_apply]
    abel
  have hle : l2Inner e c c ≤ l2Inner e u u := by
    have h : l2Inner e u c ≤ (l2Inner e u u + l2Inner e c c) / 2 := by
      have hi : ∀ {p q : Form M}, IsConnection p → IsConnection q →
          Integrable (fun x => ∑ a, ⟪p a x, q a x⟫) ν := fun hp hq =>
        hint (continuous_finsetSum _ fun a _ => (hp a).1.continuous.inner (hq a).1.continuous)
      simp only [l2Inner]
      rw [← integral_add (hi hu hu) (hi hc hc), ← integral_div]
      refine integral_mono (hi hu hc) (((hi hu hu).add (hi hc hc)).div_const 2) fun x => ?_
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [real_inner_self_eq_norm_sq]
      nlinarith [real_inner_le_norm (u a x) (c a x), sq_nonneg (‖u a x‖ - ‖c a x‖)]
    linarith
  refine hle.trans ?_
  exact hK π A (σ • b) b R hA (hb.smul σ) hb hR fun i y => by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hσI.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσI.2.le).trans (hbR i y)

end FarTopology.InstantonClosed

end
