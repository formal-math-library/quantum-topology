/-
The gluing map: small zeros that depend continuously on the gluing parameter.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RightInverse

/-!
# The gluing map

Along a family of approximate solutions, such as broken trajectories glued with a long neck, the
small correction in the range of a family of right inverses is unique, so it depends continuously
on the parameter as soon as the data do, and the kernel of the linearisation parametrises all
zeros near an approximate one.

* `FarTopology.InstantonClosed.exists_rightInverse_family`: a family of approximate right
  inverses gives a strongly continuous family of right inverses.
* `FarTopology.InstantonClosed.exists_gluingMap`: the corrected family of approximate solutions,
  which is unique and continuous.
* `FarTopology.InstantonClosed.exists_zeroChart`: the zeros near an approximate one are a copy of
  a ball in the kernel.
-/

open Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniformly bounded family of operators that is continuous at every vector is continuous
along a continuous family of vectors. -/
theorem continuous_apply_of_bound {A : X → E →L[ℝ] F} {c : ℝ} {v : X → E}
    (hA : ∀ x u, ‖A x u‖ ≤ c * ‖u‖) (hAc : ∀ u, Continuous fun x => A x u) (hv : Continuous v) :
    Continuous fun x => A x (v x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun x => ‖v x - v x₀‖) (𝓝 x₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hv.tendsto x₀)
  have h2 : Filter.Tendsto (fun x => ‖A x (v x₀) - A x₀ (v x₀)‖) (𝓝 x₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((hAc (v x₀)).tendsto x₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
    (show Filter.Tendsto (fun x => c * ‖v x - v x₀‖ + ‖A x (v x₀) - A x₀ (v x₀)‖) (𝓝 x₀) (𝓝 0)
      by simpa using (h1.const_mul c).add h2)
  calc ‖A x (v x) - A x₀ (v x₀)‖
      = ‖A x (v x - v x₀) + (A x (v x₀) - A x₀ (v x₀))‖ := by rw [map_sub]; abel_nf
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact hA x _)

/-- A strongly continuous family of approximate right inverses with uniform bounds gives a
strongly continuous family of right inverses with a uniform bound. -/
theorem exists_rightInverse_family [CompleteSpace F] (D : X → E →L[ℝ] F) (Q : X → F →L[ℝ] E)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hQ : ∀ x w, ‖Q x w‖ ≤ c * ‖w‖)
    (h : ∀ x w, ‖D x (Q x w) - w‖ ≤ δ * ‖w‖) (hQc : ∀ w, Continuous fun x => Q x w)
    (hDQc : ∀ w, Continuous fun x => D x (Q x w)) :
    ∃ R : X → F →L[ℝ] E, (∀ x w, D x (R x w) = w) ∧ (∀ x w, ‖R x w‖ ≤ c / (1 - δ) * ‖w‖) ∧
      ∀ w, Continuous fun x => R x w := by
  -- the inverse of the error, as a family
  have hinv : ∀ x, ∃ V : F →L[ℝ] F, (∀ w, D x (Q x (V w)) = w) ∧
      ∀ w, ‖V w‖ ≤ 1 / (1 - δ) * ‖w‖ := fun x =>
    exists_rightInverse_of_approx ((D x).comp (Q x)) (ContinuousLinearMap.id ℝ F) zero_le_one hδ
      hδ1 (fun w => by simp) (fun w => by simpa using h x w)
  choose V hV hVb using hinv
  have hpos : 0 < 1 - δ := by linarith
  have hVc : ∀ w, Continuous fun x => V x w := by
    intro w
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Filter.Tendsto
        (fun x => ‖D x (Q x (V x₀ w)) - D x₀ (Q x₀ (V x₀ w))‖) (𝓝 x₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 ((hDQc _).tendsto x₀)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
      (by simpa only [mul_zero] using h2.const_mul (1 / (1 - δ)))
    set u := V x₀ w - V x w with hu
    have hw : D x (Q x u) = D x (Q x (V x₀ w)) - D x₀ (Q x₀ (V x₀ w)) := by
      rw [hu, map_sub, map_sub, hV, hV]
    have h1 : ‖u‖ * (1 - δ) ≤ ‖D x (Q x u)‖ := by
      have := norm_le_insert (D x (Q x u)) u
      linarith [h x u]
    rw [norm_sub_rev, ← hu, ← hw, div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
    exact h1
  refine ⟨fun x => (Q x).comp (V x), fun x w => hV x w, fun x w => ?_,
    fun w => continuous_apply_of_bound (A := Q) (v := fun x => V x w) hQ hQc (hVc w)⟩
  calc ‖Q x (V x w)‖ ≤ c * (1 / (1 - δ) * ‖w‖) :=
        (hQ x _).trans (mul_le_mul_of_nonneg_left (hVb x w) hc)
    _ = c / (1 - δ) * ‖w‖ := by ring

/-- The gluing map: near the approximate solutions `k x` there is exactly one small correction in
the range of `R x` with `a x + w + N x (k x + R x w) = 0`, and it is continuous in `x`. -/
theorem exists_gluingMap [CompleteSpace F] (a : X → F) (k : X → E) (R : X → F →L[ℝ] E)
    (N : X → E → F) {c L ρ r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hRb : ∀ x w, ‖R x w‖ ≤ c * ‖w‖)
    (hN : ∀ x y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N x y - N x z‖ ≤ L * ‖y - z‖)
    (hsmall : 2 * (c * L) ≤ 1) (hk : ∀ x, ‖k x‖ + c * r ≤ ρ)
    (hinit : ∀ x, 2 * ‖a x + N x (k x)‖ ≤ r) (hac : Continuous a) (hkc : Continuous k)
    (hRc : ∀ w, Continuous fun x => R x w)
    (hNc : ∀ y, ‖y‖ ≤ ρ → Continuous fun x => N x y) :
    ∃ w : X → F, Continuous w ∧ Continuous (fun x => k x + R x (w x)) ∧ ∀ x,
      ‖w x‖ ≤ 2 * ‖a x + N x (k x)‖ ∧ a x + w x + N x (k x + R x (w x)) = 0 ∧
        ∀ v, ‖v‖ ≤ r → a x + v + N x (k x + R x v) = 0 → v = w x := by
  set T : X → F → F := fun x w => -(a x + N x (k x + R x w)) with hT
  have hball : ∀ x w, ‖w‖ ≤ r → ‖k x + R x w‖ ≤ ρ := fun x w hw =>
    (norm_add_le _ _).trans (le_trans (add_le_add le_rfl
      ((hRb x w).trans (mul_le_mul_of_nonneg_left hw hc))) (hk x))
  have hdiff : ∀ x v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖T x v - T x w‖ ≤ 1 / 2 * ‖v - w‖ := by
    intro x v w hv hw
    have h1 : T x v - T x w = -(N x (k x + R x v) - N x (k x + R x w)) := by
      simp only [hT]; abel
    rw [h1, norm_neg]
    refine (hN x _ _ (hball x v hv) (hball x w hw)).trans ?_
    rw [add_sub_add_left_eq_sub, ← map_sub]
    calc L * ‖R x (v - w)‖ ≤ L * (c * ‖v - w‖) := mul_le_mul_of_nonneg_left (hRb x _) hL
      _ = c * L * ‖v - w‖ := by ring
      _ ≤ 1 / 2 * ‖v - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hiff : ∀ x w, a x + w + N x (k x + R x w) = 0 ↔ T x w = w := fun x w => by
    rw [hT, add_right_comm, add_eq_zero_iff_neg_eq]
  have hex : ∀ x, ∃ w, ‖w‖ ≤ 2 * ‖a x + N x (k x)‖ ∧ T x w = w := by
    intro x
    set s := 2 * ‖a x + N x (k x)‖ with hs
    have hmaps : Set.MapsTo (T x) (Metric.closedBall 0 s) (Metric.closedBall 0 s) := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw ⊢
      have h0 : ‖T x 0‖ = ‖a x + N x (k x)‖ := by simp only [hT, map_zero, add_zero, norm_neg]
      have h1 := hdiff x w 0 (hw.trans (hinit x)) (by simpa using hr)
      rw [sub_zero] at h1
      linarith [norm_le_insert' (T x w) (T x 0)]
    have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict (T x) _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa using hdiff x v w ((mem_closedBall_zero_iff.1 v.2).trans (hinit x))
        ((mem_closedBall_zero_iff.1 w.2).trans (hinit x))
    obtain ⟨w, hw, hfix, -⟩ := hcontr.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hmaps
      (Metric.mem_closedBall_self (by positivity)) (edist_ne_top _ _)
    exact ⟨w, mem_closedBall_zero_iff.1 hw, hfix⟩
  choose w hwn hwfix using hex
  have huniq : ∀ x v, ‖v‖ ≤ r → T x v = v → v = w x := fun x v hv hv0 => by
    have h := hdiff x v (w x) hv ((hwn x).trans (hinit x))
    rw [hv0, hwfix x] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (v - w x)]))
  -- the fixed point moves with the right side at a fixed vector
  have hwc : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have h0 : ‖w x₀‖ ≤ r := (hwn x₀).trans (hinit x₀)
    have hy : Continuous fun x => k x + R x (w x₀) := hkc.add (hRc _)
    have hNy : ContinuousAt (fun x => N x (k x + R x (w x₀))) x₀ := by
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      set y₀ := k x₀ + R x₀ (w x₀)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (show Filter.Tendsto (fun x =>
        L * ‖k x + R x (w x₀) - y₀‖ + ‖N x y₀ - N x₀ y₀‖) (𝓝 x₀) (𝓝 0) from by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hy.tendsto x₀)).const_mul L).add
            (tendsto_iff_norm_sub_tendsto_zero.1 ((hNc y₀ (hball x₀ _ h0)).tendsto x₀)))
      exact (norm_sub_le_norm_sub_add_norm_sub _ (N x y₀) _).trans
        (add_le_add (hN x _ _ (hball x _ h0) (hball x₀ _ h0)) le_rfl)
    have hTc : ContinuousAt (fun x => T x (w x₀)) x₀ := (hac.continuousAt.add hNy).neg
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hTc).const_mul 2)
    have h := hdiff x (w x) (w x₀) ((hwn x).trans (hinit x)) h0
    rw [hwfix x] at h
    rw [hwfix x₀]
    linarith [norm_sub_le_norm_sub_add_norm_sub (w x) (T x (w x₀)) (w x₀)]
  exact ⟨w, hwc, hkc.add (continuous_apply_of_bound hRb hRc hwc),
    fun x => ⟨hwn x, (hiff x _).2 (hwfix x), fun v hv hv0 => huniq x v hv ((hiff x v).1 hv0)⟩⟩

/-- A map that is linear with a right inverse, up to a remainder with a small Lipschitz constant,
has as zeros near an approximate one a copy of a ball in the kernel of the linear part. -/
theorem exists_zeroChart [CompleteSpace F] (a : F) (D : E →L[ℝ] F) (R : F →L[ℝ] E) (N : E → F)
    {c L ρ r s ε : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hL : 0 ≤ L) (hR : ∀ w, D (R w) = w)
    (hRb : ∀ w, ‖R w‖ ≤ c * ‖w‖) (hN0 : N 0 = 0)
    (hN : ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N y - N z‖ ≤ L * ‖y - z‖) (hsmall : 2 * (c * L) ≤ 1)
    (hρ : s + c * r ≤ ρ) (hinit : 2 * (‖a‖ + L * s) ≤ r) (hεr : ‖a‖ + L * ε ≤ r)
    (hεs : ε + c * (‖a‖ + L * ε) ≤ s) :
    ∃ Φ : {k : E // D k = 0 ∧ ‖k‖ ≤ s} → E, IsEmbedding Φ ∧
      (∀ k, Φ k - R (D (Φ k)) = k ∧ ‖Φ k - k‖ ≤ c * (2 * (‖a‖ + L * s)) ∧
        a + D (Φ k) + N (Φ k) = 0) ∧
      ∀ u, ‖u‖ ≤ ε → a + D u + N u = 0 → ∃ k, Φ k = u := by
  rcases lt_or_ge s 0 with hs | hs
  · have hK : IsEmpty {k : E // D k = 0 ∧ ‖k‖ ≤ s} :=
      ⟨fun k => absurd ((norm_nonneg _).trans k.2.2) (not_le.2 hs)⟩
    refine ⟨fun k => (hK.false k).elim, ⟨⟨Subsingleton.elim _ _⟩, fun k => (hK.false k).elim⟩,
      fun k => (hK.false k).elim, fun u hu _ => ?_⟩
    have : 0 ≤ ε := (norm_nonneg u).trans hu
    have : 0 ≤ c * (‖a‖ + L * ε) := by positivity
    linarith
  have hsρ : s ≤ ρ := le_trans (le_add_of_nonneg_right (mul_nonneg hc hr)) hρ
  have hNk : ∀ y, ‖y‖ ≤ s → ‖N y‖ ≤ L * s := fun y hy => by
    have := hN y 0 (hy.trans hsρ) (by simpa using hs.trans hsρ)
    rw [hN0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hy hL)
  obtain ⟨w, hwc, hΦc, hw⟩ := exists_gluingMap (X := {k : E // D k = 0 ∧ ‖k‖ ≤ s})
    (fun _ => a) Subtype.val (fun _ => R) (fun _ => N) hc hr hL (fun _ => hRb) (fun _ => hN)
    hsmall (fun k => le_trans (add_le_add k.2.2 le_rfl) hρ)
    (fun k => le_trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl (hNk _ k.2.2))) zero_le_two) hinit)
    continuous_const continuous_subtype_val (fun _ => continuous_const)
    (fun _ _ => continuous_const)
  have hD : ∀ k : {k : E // D k = 0 ∧ ‖k‖ ≤ s}, D ((k : E) + R (w k)) = w k := fun k => by
    rw [map_add, k.2.1, zero_add, hR]
  have hproj : ∀ k : {k : E // D k = 0 ∧ ‖k‖ ≤ s},
      (k : E) + R (w k) - R (D ((k : E) + R (w k))) = k := fun k => by rw [hD, add_sub_cancel_right]
  refine ⟨fun k => k + R (w k), IsEmbedding.of_comp hΦc (g := fun u => u - R (D u))
    (continuous_id.sub (R.continuous.comp D.continuous)) ?_, fun k => ⟨hproj k, ?_, ?_⟩,
    fun u hu hu0 => ?_⟩
  · simpa only [Function.comp_def, id_eq, hproj] using
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : {k : E // D k = 0 ∧ ‖k‖ ≤ s} → E))
  · rw [add_sub_cancel_left]
    exact (hRb _).trans (mul_le_mul_of_nonneg_left ((hw k).1.trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl (hNk _ k.2.2))) zero_le_two)) hc)
  · rw [hD]
    exact (hw k).2.1
  · have hε : 0 ≤ ε := (norm_nonneg u).trans hu
    have hca : 0 ≤ c * (‖a‖ + L * ε) := by positivity
    have hDu : ‖D u‖ ≤ ‖a‖ + L * ε := by
      have h1 : D u = -(a + N u) := eq_neg_of_add_eq_zero_left
        (by rw [← hu0]; abel)
      have h2 := hN u 0 ((hu.trans (by linarith)).trans hsρ) (by simpa using hs.trans hsρ)
      rw [hN0, sub_zero, sub_zero] at h2
      rw [h1, norm_neg]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (h2.trans (mul_le_mul_of_nonneg_left hu hL)))
    have hk : D (u - R (D u)) = 0 ∧ ‖u - R (D u)‖ ≤ s := by
      refine ⟨by rw [map_sub, hR, sub_self], (norm_sub_le _ _).trans (le_trans ?_ hεs)⟩
      exact add_le_add hu ((hRb _).trans (mul_le_mul_of_nonneg_left hDu hc))
    refine ⟨⟨_, hk⟩, ?_⟩
    have h3 : D u = w ⟨_, hk⟩ := (hw ⟨_, hk⟩).2.2 (D u) (hDu.trans hεr)
      (by simpa [sub_add_cancel] using hu0)
    show u - R (D u) + R (w ⟨_, hk⟩) = u
    rw [← h3, sub_add_cancel]

end FarTopology.InstantonClosed

end
