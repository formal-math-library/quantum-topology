/-
Solutions along a contraction of index at most zero decay about at most two centres.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionDecay
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.TwoCentreDecay

/-!
# Two centres along a contraction

Let solutions along a contraction have index at most zero, moving trajectories at least one and
solutions along the contraction at least minus one.  Then besides the window only one sequence of
times can carry a moving trajectory, so along a subsequence all derivatives of the velocities decay
exponentially, uniformly in the parameter, about the time zero or about it and that sequence.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_decay_of_contraction`: decay about the centres.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o}

/-- **Solutions of index at most zero along a contraction decay about at most two centres**, along
a subsequence and uniformly in the parameter, when moving trajectories have index at least one,
solutions along the contraction at least minus one, subsequences have limits with bubbles and all
derivatives are bounded near each time in some gauge. -/
theorem exists_subseq_decay_of_contraction [Finite (CriticalClass P π)] (hT : 0 ≤ T)
    (hF : ∀ r t, T + 1 ≤ |t| → F r t = e) (hc : ∀ r t, T + 1 ≤ |t| → c r t = 0)
    (hFs : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ * ∫ x,
        pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    {f : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e (F r) (contractionGradient H K T c r) p q w →
        -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    {a b : Form M} (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P π) {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
    {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) a
      (gaugeTransform e (g n) b) (A n))
    (hindex : ∀ n, f a - f b + 8 * (perturbedChernSimons P π a -
      perturbedChernSimons P π (gaugeTransform e (g n) b)) ≤ 0)
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Iic (-(T + 1)))
    (hafter : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Ici (T + 1))
    (hmid : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (r₀ : ℝ) (p q : Form M) (w : ℝ → Form M)
      (hw : IsPathSolution e (F r₀) (contractionGradient H K T c r₀) p q w) (R L : ℝ),
      StrictMono χ ∧ r₀ ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ L ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
      IsOuterLimit P π P π (fun k => A (φ (χ k))) (fun _ => (hA _).1) w hw.1 R L)
    {B : ℕ → List (Fin 3) → ℝ}
    (hjets : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun q => gaugeTransform e h (fixedComponents e (F (r n)) (A n) q)) s i)
        x‖ ≤ B k u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) := by
  have hbc : ∀ n, IsConnection (gaugeTransform e (g n) b) := fun n =>
    isConnection_gaugeTransform e (hg n) hb.1
  have hend := fun n => isEndedSolution_of_isPathSolution H K hT hF hc (hA n)
  -- the window uses at most one of the two units
  obtain ⟨φ, m, hφ, hm, hslow⟩ := exists_subseq_slow_outside (f := f) (f' := fun X => f X - 1)
    hinv (fun u hu X hX => by rw [hinv u hu X hX]) hone
    (fun p hp q hq w hw hlt => by linarith [hone p hp q hq w hw hlt]) (N := 1) hend hbefore hafter
    (fun _ => ha.1) hbc ha hb (fun _ => rfl)
    (fun n => GaugeSpace.point_gaugeTransform hb.1 (hg n))
    (fun n => by linarith [hindex n]) one_lt_two fun ψ hψ => by
      obtain ⟨χ, r₀, p, q, w, hw, R, L, hχ, hr₀, hL, hp, hq, hl⟩ := hmid ψ hψ
      exact ⟨χ, p, q, w, isEndedSolution_of_isPathSolution H K hT hF hc hw, R, L, hχ, hL, hp, hq,
        by linarith [hleast r₀ hr₀ p hp q hq w hw], hl⟩
  have hFl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t < -(T + 1), F r t = e := fun r _ t ht =>
    hF r t (le_abs.2 (Or.inr (by linarith)))
  have hFr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t > T + 1, F r t = e := fun r _ t ht =>
    hF r t (le_abs.2 (Or.inl ht.le))
  have hFp : ∀ r, IsSmoothFramePath e (F r) := fun r => isSmoothFramePath_of_smooth fun a b =>
    isSmoothFamily_member (F := fun q s y => e.transition (F q s) y a b) (hFs a b) r
  obtain ⟨δ, hδ, ε, hε, hK⟩ := exists_velocity_le_of_slow_outside_frames (P := P) (π := π)
    (e' := e) (P' := P) (π' := π) hgap hgap (T + 1) B
  obtain ⟨T₀, hT₀⟩ := hslow ε hε
  obtain ⟨K₀, hK₀⟩ := hK T₀
  obtain ⟨C, hC⟩ := exists_jets_decay_of_frameFamily (e' := e) hFs isCompact_Icc hFl hFr ha.1 B
    hδ K₀
  have hev : ∀ᶠ n in atTop, ∀ j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * (Real.exp (-(δ / 12) * |t - m n|) + Real.exp (-(δ / 12) * |t|)) := by
    refine hT₀.mono fun n hn => ?_
    have hv := fun t i x => hK₀ _ (hFp _) (hFl _ (hr (φ n))) (hFr _ (hr (φ n))) (A (φ n)) _ _
      (hend (φ n)) (hjets (φ n)) (m n) hn.1 hn.2 t i x
    have hC' := hC _ (hr (φ n)) (A (φ n)) (hA _).2.1 (hA _).1 (hA _).2.2.2.1 (hjets (φ n))
    rcases le_total (m n) 0 with h0 | h0
    · simpa only [sub_zero] using hC' (m n) 0 h0 (Or.inr rfl) (by simpa only [sub_zero] using hv)
    · intro j w t i x
      rw [add_comm (Real.exp (-(δ / 12) * |t - m n|))]
      simpa only [sub_zero] using hC' 0 (m n) h0 (Or.inl rfl)
        (fun t i x => (hv t i x).trans_eq (by rw [sub_zero, add_comm])) j w t i x
  have hδ' : 0 < δ / 12 := by positivity
  rcases hm with hm | hm | hm
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨fun n => φ (N + n), hφ.comp fun _ _ h => Nat.add_lt_add_left h N, δ / 12, hδ',
      fun j w => C j w * 2, Or.inl fun n j w t i x =>
        (hN _ (Nat.le_add_right N n) j w t i x).trans_eq ?_⟩
    rw [hm, sub_zero]
    ring
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (hm.eventually (eventually_le_atBot 0)))
    refine ⟨fun n => φ (N + n), hφ.comp fun _ _ h => Nat.add_lt_add_left h N, δ / 12, hδ', C,
      Or.inr ⟨fun n => -m (N + n), fun n => neg_nonneg.2 (hN _ (Nat.le_add_right N n)).2,
        tendsto_neg_atBot_atTop.comp (hm.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N)
          tendsto_id)), Or.inl fun n j w t i x => ?_⟩⟩
    simpa only [← sub_eq_add_neg] using (hN _ (Nat.le_add_right N n)).1 j w t i x
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (hm.eventually (eventually_ge_atTop 0)))
    refine ⟨fun n => φ (N + n), hφ.comp fun _ _ h => Nat.add_lt_add_left h N, δ / 12, hδ', C,
      Or.inr ⟨fun n => m (N + n), fun n => (hN _ (Nat.le_add_right N n)).2,
        hm.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id),
        Or.inr fun n j w t i x => ?_⟩⟩
    rw [add_comm (Real.exp (-(δ / 12) * |t|))]
    exact (hN _ (Nat.le_add_right N n)).1 j w t i x

end FarTopology.InstantonClosed

end
