/-
Limits of composite solutions whose two halves move apart.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBrokenLimit

/-!
# Long composite solutions are near pairs

Solutions at the start of contractions of growing length from one connection, with velocities
decaying with all derivatives away from the times of the two interpolations, have a subsequence
near, with all derivatives, the splice of a solution of the first data and one of the reversed
data with a common middle end.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_composite_of_decay`: the two solutions and the
  closeness to their splice.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

variable [T2Space M] [ConnectedSpace M] (H : Homotopy P π P' π') (K : Homotopy P' π' P π)

/-- **Long composite solutions are near pairs.**  Solutions at the start of contractions of lengths
tending to infinity, from one connection, with velocities decaying with all derivatives away from
the two interpolations, have a subsequence uniformly near, with all derivatives, the splice of a
solution of the first data and one of the reversed data with one middle end, and their ends
converge uniformly to that of the second. -/
theorem exists_subseq_composite_of_decay {T : ℕ → ℝ} (hT : ∀ n, 1 ≤ T n)
    (hTtop : Tendsto T atTop atTop) {F : ℕ → ℝ → ℝ → OrientedFrame o}
    {c : ℕ → ℝ → ℝ → ℕ → ℝ} (hFl : ∀ n, ∀ t ≤ 0, F n 0 t = H.frame (t + T n))
    (hFr : ∀ n t, 0 ≤ t → F n 0 t = K.frame (t - T n)) (hc : ∀ n, c n 0 = 0) {α : Form M}
    (hα : IsConnection α) {β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F n 0) (contractionGradient H K (T n) (c n) 0) α (β n) (A n))
    {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * (Real.exp (-δ * |t + T n|) + Real.exp (-δ * |t - T n|))) :
    ∃ (φ : ℕ → ℕ) (L L' : ℝ → Form M) (η γ : Form M), StrictMono φ ∧ IsConnection η ∧
      IsConnection γ ∧ H.IsFlowLine α η L ∧ K.IsFlowLine η γ L' ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x -
          e.iteratedDeriv w (formVelocity^[j]
            (fun s => preglue η L L' (T (φ n)) s) t i) x‖ ≤ ε := by
  have hsol := fun n =>
    (isPathSolution_contraction_zero_iff H K (hT n) (hFl n) (hFr n) (hc n) _ _ (A n)).1 (hA n)
  obtain ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hLc, hL'c, hLα, hLη, hL'η, hL'γ, hl, hr, hnear⟩ :=
    exists_subseq_broken_of_decay (e := e) (p := fun n => -T n) (q := T) hα
      (fun n => (hA n).2.1) (fun n => (hA n).1) (fun n => (hA n).2.2.2.1)
      (fun n => by linarith [hT n]) (tendsto_atTop_mono (fun n => by linarith [hT n]) hTtop) hδ
      fun n j w t i x => by rw [sub_neg_eq_add]; exact hdec n j w t i x
  have hTφ := hTtop.comp hφ.tendsto_atTop
  -- the equation of the first piece
  have hHflow : ∀ t, formVelocity L t = matForm (H.frameVelocity t) (L t) +
      starCurvature (H.frame t) (L t) + H.gradient t (L t) := fun t => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hTφ.eventually (eventually_ge_atTop t))
    have hN' : ∀ n, t - T (φ (n + N)) ≤ 0 := fun n => sub_nonpos.2 (hN _ (Nat.le_add_left N n))
    have hv : ∀ n, formVelocity (fun s => A (φ (n + N)) (s + -T (φ (n + N)))) t =
        formVelocity (A (φ (n + N))) (t + -T (φ (n + N))) := fun n =>
      congrFun (iterate_formVelocity_comp_add (A (φ (n + N))) (-T (φ (n + N))) 1) t
    have hlim := fun j w i => (hl j w i t).seq_tendstoUniformlyOn (fun n => n + N) (tendsto_add_atTop_nat N)
    refine formVelocity_eq_of_limit H (A := fun n s => A (φ (n + N)) (s + -T (φ (n + N))))
      (fun n => (hA _).1 _) (hLc t) (fun n => ?_)
      (fun i => tendstoUniformlyOn_univ.1
        (((hlim 0 [] i).comp fun x => (t, x)).mono fun x _ => ⟨self_mem_Iic, trivial⟩))
      (fun i a x => tendsto_deriv_frame (e := e) (H.frame t)
        (fun k => (hlim 0 [k] a).tendsto_at (x := (t, x)) ⟨self_mem_Iic, trivial⟩) i)
      (fun a x => ?_)
    · rw [hv, ← sub_eq_add_neg]
      funext a x
      have h := (hsol (φ (n + N))).2.2.1 _ (hN' n) a x
      rw [sub_add_cancel] at h
      exact h
    · simp only [hv]
      exact (hlim 1 [] a).tendsto_at (x := (t, x)) ⟨self_mem_Iic, trivial⟩
  -- the equation of the second piece
  have hKflow : ∀ t, formVelocity L' t = matForm (K.frameVelocity t) (L' t) +
      starCurvature (K.frame t) (L' t) + K.gradient t (L' t) := fun t => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hTφ.eventually (eventually_ge_atTop (-t)))
    have hN' : ∀ n, 0 ≤ t + T (φ (n + N)) := fun n => by
      linarith [show -t ≤ T (φ (n + N)) from hN _ (Nat.le_add_left N n)]
    have hv : ∀ n, formVelocity (fun s => A (φ (n + N)) (s + T (φ (n + N)))) t =
        formVelocity (A (φ (n + N))) (t + T (φ (n + N))) := fun n =>
      congrFun (iterate_formVelocity_comp_add (A (φ (n + N))) (T (φ (n + N))) 1) t
    have hlim := fun j w i => (hr j w i t).seq_tendstoUniformlyOn (fun n => n + N) (tendsto_add_atTop_nat N)
    refine formVelocity_eq_of_limit K (A := fun n s => A (φ (n + N)) (s + T (φ (n + N))))
      (fun n => (hA _).1 _) (hL'c t) (fun n => ?_)
      (fun i => tendstoUniformlyOn_univ.1
        (((hlim 0 [] i).comp fun x => (t, x)).mono fun x _ => ⟨self_mem_Ici, trivial⟩))
      (fun i a x => tendsto_deriv_frame (e := e) (K.frame t)
        (fun k => (hlim 0 [k] a).tendsto_at (x := (t, x)) ⟨self_mem_Ici, trivial⟩) i)
      (fun a x => ?_)
    · rw [hv]
      funext a x
      have h := (hsol (φ (n + N))).2.2.2.1 _ (hN' n) a x
      rw [add_sub_cancel_right] at h
      exact h
    · simp only [hv]
      exact (hlim 1 [] a).tendsto_at (x := (t, x)) ⟨self_mem_Ici, trivial⟩
  refine ⟨φ, L, L', η, γ, hφ, hη, hγ,
    ⟨hLc, hL, fun t a x => congrFun (congrFun (hHflow t) a) x, hLα, hLη⟩,
    ⟨hL'c, hL', fun t a x => congrFun (congrFun (hKflow t) a) x,
      isExpSmall_frame e' hL' hη hL'η, isExpSmall_frame e' hL' hγ hL'γ⟩,
    fun i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_, fun j w ε hε => ?_⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hr 0 [] i 0) (ε / 2) (half_pos hε)] with n hn x
    refine lt_of_le_of_lt (le_of_tendsto
      ((tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hL'γ i x).dist
        ((tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          (hA (φ n)).2.2.2.2 i x).comp (tendsto_atTop_add_const_right _ (T (φ n)) tendsto_id))) ?_)
      (half_lt_self hε)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hn (t, x) ⟨ht, trivial⟩).le
  · filter_upwards [hnear j w ε hε] with n hn t i x
    have h := hn t i x
    rw [show (T (φ n) - -T (φ n)) / 2 = T (φ n) by ring,
      show (-T (φ n) + T (φ n)) / 2 = 0 by ring, add_zero] at h
    exact h

end FarTopology.InstantonClosed

end
