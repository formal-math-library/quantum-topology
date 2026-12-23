/-
The tangent of a curve of solutions on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.WeightedCurve

/-!
# The tangent of a curve of solutions

Solutions of an equation on the cylinder that are Lipschitz in the value of a functional move at
each parameter along the kernel vector of the linearisation there on which the functional is one,
when the linearised equation bordered by the functional is uniquely solvable there.

* `FarTopology.InstantonClosed.hasDerivAt_solutionCurve`: the tangent.
* `FarTopology.InstantonClosed.hasDerivAt_weightedCurve`: the tangent in a weighted space.
-/

open Set Filter Topology Asymptotics
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **The tangent of a curve of solutions** is the kernel vector on which the bordering functional
is one. -/
theorem hasDerivAt_solutionCurve {G : ℝ → H → H} {z : ℝ → ℝ →ᵇ H} {Q : (ℝ →ᵇ H) →L[ℝ] ℝ}
    {R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)} {B : ℝ →ᵇ (H →L[ℝ] H)} {s₀ C K r : ℝ} (hK : 0 ≤ K)
    (hGd : ∀ t, Differentiable ℝ (G t)) (hGc : Continuous (Function.uncurry G))
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ‖z s₀‖ < r) (hB : ∀ t, B t = fderiv ℝ (G t) (z s₀ t))
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w)
    (hz : ∀ᶠ s in 𝓝 s₀, IsWeakPath i A 0 (fun t => -G t (z s t)) (z s) ∧
      Q (z s) - Q (z s₀) = s - s₀ ∧ ‖z s - z s₀‖ ≤ C * |s - s₀|) :
    HasDerivAt z (R (0, 1)) s₀ := by
  obtain ⟨hz₀, -, -⟩ := hz.self_of_nhds
  have h0 : Tendsto (fun s => |s - s₀|) (𝓝 s₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).abs.tendsto' s₀ 0 (by simp)
  refine hasDerivAt_iff_isLittleO.2 (isLittleO_iff.2 fun ε hε => ?_)
  filter_upwards [hz,
    (h0.const_mul |C|).eventually
      (eventually_le_nhds (show |C| * 0 < r - ‖z s₀‖ by simpa using hr)),
    (h0.const_mul (‖R‖ * K * C ^ 2)).eventually (eventually_le_nhds (by simpa using hε))]
    with s ⟨hs, hQ, hlip⟩ hC hsmall
  set d := z s - z s₀ with hd
  have hdC : ‖d‖ ≤ |C| * |s - s₀| :=
    hlip.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  have hzd : ∀ t, z s t = z s₀ t + d t := fun t => by simp [hd]
  set f : ℝ → H := fun t => -(G t (z s₀ t + d t) - G t (z s₀ t) - fderiv ℝ (G t) (z s₀ t) (d t))
  have hf : ∀ t, ‖f t‖ ≤ K * ‖d‖ ^ 2 := fun t => by
    have h := norm_taylorTerm_sub_le (Φ := G t) (z := z s₀ t) (v := d t) (w := 0) (hGd t) hK
      (ρ := ‖d‖) (fun x hx => hGK t x _ ?_ ?_) (d.norm_coe_le_norm t) (by simp)
    · simp only [sub_zero, norm_zero, map_zero, add_zero, sub_self] at h
      rw [norm_neg]
      refine h.trans ?_
      rw [max_eq_left (norm_nonneg _), mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _)
        (d.norm_coe_le_norm t)) hK
    · linarith [norm_le_insert' x (z s₀ t), (z s₀).norm_coe_le_norm t, hdC.trans hC]
    · linarith [(z s₀).norm_coe_le_norm t]
  have hfc : Continuous f :=
    (((hGc.comp (continuous_id.prodMk ((z s₀).continuous.add d.continuous))).sub
      (hGc.comp (continuous_id.prodMk (z s₀).continuous))).sub
        ((B.continuous.clm_apply d.continuous).congr fun t => by rw [hB])).neg
  set F : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup f hfc _ hf
  have hFd : IsWeakPath i A B F d := by
    convert (hs.sub hz₀).change (⇑B) using 1
    funext t
    simp only [F, f, hB, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.sub_apply,
      Pi.zero_apply, sub_zero, hzd]
    simp only [add_sub_cancel_left]
    abel
    · rfl
  have hdR : d = R (F, 0) + (s - s₀) • R (0, 1) := by
    rw [← map_smul, ← map_add]
    simpa using (hR (F, s - s₀) d).1 ⟨hFd, by rw [hd, map_sub, hQ]⟩
  have hF : ‖F‖ ≤ K * ‖d‖ ^ 2 :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
  rw [show z s - z s₀ - (s - s₀) • R (0, 1) = R (F, 0) by rw [← hd, hdR]; simp, Real.norm_eq_abs]
  refine (R.le_opNorm _).trans ?_
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  calc ‖R‖ * ‖F‖ ≤ ‖R‖ * (K * (|C| * |s - s₀|) ^ 2) := mul_le_mul_of_nonneg_left
        (hF.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdC 2) hK))
        R.opNorm_nonneg
    _ = ‖R‖ * K * C ^ 2 * |s - s₀| * |s - s₀| := by rw [mul_pow, sq_abs C]; ring
    _ ≤ ε * |s - s₀| := mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)

/-- **The tangent of a curve of weighted corrections** is the kernel vector of the weighted
linearisation there on which the bordering functional is one. -/
theorem hasDerivAt_weightedCurve (p : ℝ →ᵇ H) {G : ℝ → H → H} {g : ℝ → H} {E : ℝ → H →L[ℝ] H}
    (hE : Continuous E) {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hφ0 : ∀ t, 0 ≤ φ t)
    (hd : Continuous d) (hwp : IsWeakPath i A 0 (fun t => g t - G t (p t)) p) {K r : ℝ}
    (hK : 0 ≤ K) (hGd : ∀ t, Differentiable ℝ (G t)) (hGc : Continuous (Function.uncurry G))
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ‖p‖ + 1 ≤ r) {w : ℝ → ℝ →ᵇ H} {Q : (ℝ →ᵇ H) →L[ℝ] ℝ}
    {R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)} {B : ℝ →ᵇ (H →L[ℝ] H)} {s₀ C : ℝ} (hs₀ : ‖w s₀‖ < 1)
    (hB : ∀ t, B t = fderiv ℝ (G t) (p t + Real.exp (-φ t) • w s₀ t) + E t -
      d t • ContinuousLinearMap.id ℝ H)
    (hR : ∀ f (v : ℝ →ᵇ H), (IsWeakPath i A B f.1 v ∧ Q v = f.2) ↔ v = R f)
    (hw : ∀ᶠ s in 𝓝 s₀, IsWeakPath i A 0
        (fun t => g t - G t (p t + Real.exp (-φ t) • w s t) - E t (Real.exp (-φ t) • w s t))
        (fun t => p t + Real.exp (-φ t) • w s t) ∧
      Q (w s) - Q (w s₀) = s - s₀ ∧ ‖w s - w s₀‖ ≤ C * |s - s₀|) :
    HasDerivAt w (R (0, 1)) s₀ := by
  set G' : ℝ → H → H := fun t x =>
    Real.exp (φ t) • (G t (p t + Real.exp (-φ t) • x) - G t (p t)) + E t x - d t • x with hG'
  have hd' : ∀ t x, HasFDerivAt (G' t)
      (fderiv ℝ (G t) (p t + Real.exp (-φ t) • x) + E t - d t • ContinuousLinearMap.id ℝ H) x :=
    fun t x => hasFDerivAt_weightedField (hGd t) x
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  refine hasDerivAt_solutionCurve (G := G') (C := C) (r := 1) hK
    (fun t x => (hd' t x).differentiableAt) ?_ (fun t x y hx hy => ?_) hs₀
    (fun t => by rw [(hd' t _).fderiv, hB]) hR (hw.mono fun s ⟨h, h'⟩ =>
      ⟨(isWeakPath_weight_iff hφ hwp).1 h, h'⟩)
  · exact (((hφc.comp continuous_fst).rexp).smul ((hGc.comp (continuous_fst.prodMk
      ((p.continuous.comp continuous_fst).add
        (((hφc.neg.comp continuous_fst).rexp).smul continuous_snd)))).sub
      (hGc.comp (continuous_fst.prodMk (p.continuous.comp continuous_fst))))).add
        ((hE.comp continuous_fst).clm_apply continuous_snd) |>.sub
          ((hd.comp continuous_fst).smul continuous_snd)
  · rw [(hd' t x).fderiv, (hd' t y).fderiv, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
    exact norm_fderiv_weighted_sub_le p hφ0 hK hGK hr t hx hy

end FarTopology.InstantonClosed

end
