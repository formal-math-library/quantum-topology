/-
Solutions of interpolating data whose velocity decays away from the time zero and a distant time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BrokenLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyLimit

/-!
# Solutions breaking into a trajectory and a solution

Let solutions of interpolating data from one connection have velocities that decay, with all
derivatives, away from the time `0` and a second time which goes to infinity.  A subsequence
breaks into a trajectory of the constant data and a solution with a common critical end, on the
side to which the second time goes, and is uniformly near the two spliced, in the time of the
solution, with all derivatives; the ends converge uniformly.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_leftBroken_of_decay`: trajectory, then solution.
* `FarTopology.InstantonClosed.exists_subseq_rightBroken_of_decay`: solution, then trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- Exponential approach to a connection does not depend on the frame of the derivatives. -/
theorem isExpSmall_frame (e' : OrientedFrame o) {A : ℝ → Form M} (hA : IsSmoothPath A)
    {η : Form M} (hη : IsConnection η) {S : Set ℝ}
    (h : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - η)) :
    IsExpSmall e' S fun t => ((0 : M → ℍ[ℝ]), A t - η) := by
  have h' := isExpSmall_turnPair (e' := e') (T := fun _ => 1) (fun _ _ => contMDiff_const)
    (isSmoothPairPath_sub hA hη) h
  simpa [turnPair, matForm_one] using h'

omit [T2Space M] [ConnectedSpace M] in
/-- A connection which a solution of the flow equation approaches exponentially is critical. -/
theorem mem_criticalSet_of_isExpSmall {P : PerturbationFamily e} {π : P.Element}
    {A : ℝ → Form M} (hA' : ∀ t, IsConnection (A t)) {β : Form M} (hβ : IsConnection β)
    {S : Set ℝ} {s : ℕ → ℝ} (hs : ∀ n, s n ∈ S) (habs : Tendsto (fun n => |s n|) atTop atTop)
    (hflow : ∀ n, formVelocity A (s n) = vectorField P π (A (s n)))
    (h : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - β)) : β ∈ criticalSet P π := by
  have hlim := tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hA' t i).1) hβ
    (Eventually.of_forall hs) habs h
  obtain ⟨δ, hδ, hb⟩ := h
  have h0 : ∀ D : ℝ, Tendsto (fun n => D * Real.exp (-δ * |s n|)) atTop (𝓝 0) := fun D => by
    simpa using (Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul D
  obtain ⟨D, hD⟩ := hb 0 []
  obtain ⟨D', hD'⟩ := hb 1 []
  rw [timeDeriv_iterate_sub] at hD'
  exact mem_criticalSet_of_tendsto hA' hβ hflow hlim
    (fun ε hε => ((h0 D).eventually (ge_mem_nhds hε)).mono fun n hn i x =>
      ((hD _ (hs n) x).2 i).trans hn)
    fun i x => squeeze_zero_norm (fun n => (hD' _ (hs n) x).2 i) (h0 D')

omit [T2Space M] [ConnectedSpace M] in
/-- A limit of translates of paths solving the flow equation at the translated time solves it. -/
theorem formVelocity_eq_vectorField_of_limit {P : PerturbationFamily e} {π : P.Element}
    {A : ℕ → ℝ → Form M} {L : ℝ → Form M} {c : ℕ → ℝ} {t : ℝ}
    (hA : ∀ n, IsConnection (A n (t + c n))) (hL : IsConnection (L t))
    (hflow : ∀ᶠ n in atTop, formVelocity (A n) (t + c n) = vectorField P π (A n (t + c n)))
    (h0 : ∀ a, TendstoUniformly (fun n => A n (t + c n) a) (L t a) atTop)
    (h1 : ∀ i a x, Tendsto (fun n => e.deriv i (A n (t + c n) a) x) atTop
      (𝓝 (e.deriv i (L t a) x)))
    (hv : ∀ a x, Tendsto (fun n => formVelocity (A n) (t + c n) a x) atTop
      (𝓝 (formVelocity L t a x))) :
    formVelocity L t = vectorField P π (L t) := by
  funext a x
  refine tendsto_nhds_unique (hv a x) ((tendsto_vectorField hA hL x (fun i j => h1 i j x)
    (fun ε hε => ?_) a).congr' (hflow.mono fun n hn => (congrFun (congrFun hn a) x).symm))
  filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (h0 i) ε hε]
    with n hn i y
  rw [← dist_eq_norm, dist_comm]
  exact (hn i y).le

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  {α : Form M} {β : ℕ → Form M} {A : ℕ → ℝ → Form M} {S : ℕ → ℝ} {δ : ℝ}
  {C : ℕ → List (Fin 3) → ℝ}

/-- **A trajectory, then a solution.**  Solutions from one connection whose velocities decay away
from `0` and from times going to `-∞` have a subsequence breaking into a trajectory of the first
data and a solution. -/
theorem exists_subseq_leftBroken_of_decay (hα : IsConnection α)
    (hA : ∀ n, H.IsFlowLine α (β n) (A n)) (hS : ∀ n, 0 ≤ S n) (hS' : Tendsto S atTop atTop)
    (hδ : 0 < δ) (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) :
    ∃ (φ : ℕ → ℕ) (L L' : ℝ → Form M) (η γ : Form M), StrictMono φ ∧ η ∈ criticalSet P π ∧
      IsConnection γ ∧ InstantonFloer.Closed.IsFlowLine P π α η L ∧ H.IsFlowLine η γ L' ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x - e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S (φ n) / 2) (s + S (φ n) / 2)) t i) x‖ ≤ ε := by
  obtain ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hLc, hL'c, hLα, hLη, hL'η, hL'γ, hU, hU', hclose⟩ :=
    exists_subseq_broken_of_decay (p := fun n => -S n) (q := fun _ => 0) hα (fun n => (hA n).2.1)
      (fun n => (hA n).1) (fun n => (hA n).2.2.2.1) (fun n => neg_nonpos.2 (hS n))
      (by simpa using hS') hδ (fun n j w t i x => by simpa using hdec n j w t i x)
  have hflow : ∀ t, formVelocity L t = vectorField P π (L t) := fun t =>
    formVelocity_eq_vectorField_of_limit (A := fun n => A (φ n)) (c := fun n => -S (φ n))
      (fun n => (hA _).1 _) (hLc t)
      ((tendsto_atTop.1 (hS'.comp hφ.tendsto_atTop) (t + 1)).mono fun n hn => by
        rw [Function.comp_apply] at hn
        rw [← flowField_of_neg H (show t + -S (φ n) < 0 by linarith)]
        exact funext fun a => funext fun x => (hA (φ n)).2.2.1 _ a x)
      (fun a => Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformlyOn_iff.1
        (hU 0 [] a t) ε hε).mono fun n hn x => hn (t, x) ⟨mem_Iic.2 le_rfl, mem_univ _⟩)
      (fun i a x => (hU 0 [i] a t).tendsto_at (x := (t, x)) ⟨mem_Iic.2 le_rfl, mem_univ _⟩)
      fun a x => (hU 1 [] a t).tendsto_at (x := (t, x)) ⟨mem_Iic.2 le_rfl, mem_univ _⟩
  have hflow' : ∀ t, formVelocity L' t = matForm (H.frameVelocity t) (L' t) +
      starCurvature (H.frame t) (L' t) + H.gradient t (L' t) := fun t => by
    have hpt : ∀ j w a x, Tendsto (fun n => e.iteratedDeriv w
        (formVelocity^[j] (A (φ n)) t a) x) atTop
        (𝓝 (e.iteratedDeriv w (formVelocity^[j] L' t a) x)) := fun j w a x => by
      simpa using (hU' j w a t).tendsto_at (x := (t, x)) ⟨mem_Ici.2 le_rfl, mem_univ _⟩
    exact formVelocity_eq_of_limit H (fun n => (hA (φ n)).1 t) (hL'c t)
      (fun n => funext fun a => funext fun x => (hA (φ n)).2.2.1 t a x)
      (fun a => Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformlyOn_iff.1
        (hU' 0 [] a t) ε hε).mono fun n hn x => by
          have h := hn (t, x) ⟨mem_Ici.2 le_rfl, mem_univ _⟩
          simp only [add_zero] at h
          exact h)
      (fun i a x => tendsto_deriv_frame (e := e) (H.frame t) (fun k => hpt 0 [k] a x) i)
      fun a x => hpt 1 [] a x
  refine ⟨φ, L, L', η, γ, hφ, mem_criticalSet_of_isExpSmall (s := fun n : ℕ => (n : ℝ)) hLc hη
    (fun n => mem_Ici.2 n.cast_nonneg) (by simpa using tendsto_natCast_atTop_atTop)
    (fun n => hflow _) hLη, hγ,
    ⟨hLc, hL, fun t a x => congrFun (congrFun (hflow t) a) x, hLα, hLη⟩,
    ⟨hL'c, hL', fun t a x => congrFun (congrFun (hflow' t) a) x, hL'η, hL'γ⟩,
    tendstoUniformly_end (s := fun m : ℕ => (m : ℝ)) (fun m => mem_Ici.2 m.cast_nonneg)
      (by simpa using tendsto_natCast_atTop_atTop) (fun n => (hA (φ n)).2.2.2.2) hL'γ
      (fun ε hε => (eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1
        (hU' 0 [] i 0) ε hε).mono fun n hn m i x => by
          have h := hn i ((m : ℝ), x) ⟨mem_Ici.2 m.cast_nonneg, mem_univ _⟩
          rw [dist_comm] at h
          simp only [add_zero] at h
          exact h),
    fun j w ε hε => (hclose j w ε hε).mono fun n hn t i x => ?_⟩
  have h := hn (t + S (φ n) / 2) i x
  rw [iterate_formVelocity_comp_add]
  rwa [show t + S (φ n) / 2 + (-S (φ n) + 0) / 2 = t by ring,
    show (0 - -S (φ n)) / 2 = S (φ n) / 2 by ring] at h

/-- **A solution, then a trajectory.**  Solutions from one connection whose velocities decay away
from `0` and from times going to `+∞` have a subsequence breaking into a solution and a trajectory
of the second data. -/
theorem exists_subseq_rightBroken_of_decay (hα : IsConnection α) (hβ : ∀ n, IsConnection (β n))
    (hA : ∀ n, H.IsFlowLine α (β n) (A n)) (hS : ∀ n, 0 ≤ S n) (hS' : Tendsto S atTop atTop)
    (hδ : 0 < δ) (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) :
    ∃ (φ : ℕ → ℕ) (L L' : ℝ → Form M) (η γ : Form M), StrictMono φ ∧ η ∈ criticalSet P' π' ∧
      IsConnection γ ∧ H.IsFlowLine α η L ∧ InstantonFloer.Closed.IsFlowLine P' π' η γ L' ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x - e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S (φ n) / 2) (s - S (φ n) / 2)) t i) x‖ ≤ ε := by
  obtain ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hLc, hL'c, hLα, hLη, hL'η, hL'γ, hU, hU', hclose⟩ :=
    exists_subseq_broken_of_decay (p := fun _ => 0) (q := S) hα (fun n => (hA n).2.1)
      (fun n => (hA n).1) (fun n => (hA n).2.2.2.1) hS
      (by simpa using hS') hδ (fun n j w t i x => by simpa using hdec n j w t i x)
  have hflow : ∀ t, formVelocity L t = matForm (H.frameVelocity t) (L t) +
      starCurvature (H.frame t) (L t) + H.gradient t (L t) := fun t => by
    have hpt : ∀ j w a x, Tendsto (fun n => e.iteratedDeriv w
        (formVelocity^[j] (A (φ n)) t a) x) atTop
        (𝓝 (e.iteratedDeriv w (formVelocity^[j] L t a) x)) := fun j w a x => by
      simpa using (hU j w a t).tendsto_at (x := (t, x)) ⟨mem_Iic.2 le_rfl, mem_univ _⟩
    exact formVelocity_eq_of_limit H (fun n => (hA (φ n)).1 t) (hLc t)
      (fun n => funext fun a => funext fun x => (hA (φ n)).2.2.1 t a x)
      (fun a => Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformlyOn_iff.1
        (hU 0 [] a t) ε hε).mono fun n hn x => by
          have h := hn (t, x) ⟨mem_Iic.2 le_rfl, mem_univ _⟩
          simp only [add_zero] at h
          exact h)
      (fun i a x => tendsto_deriv_frame (e := e) (H.frame t) (fun k => hpt 0 [k] a x) i)
      fun a x => hpt 1 [] a x
  have hflow' : ∀ t, formVelocity L' t = vectorField P' π' (L' t) := fun t =>
    formVelocity_eq_vectorField_of_limit (A := fun n => A (φ n)) (c := fun n => S (φ n))
      (fun n => (hA _).1 _) (hL'c t)
      ((tendsto_atTop.1 (hS'.comp hφ.tendsto_atTop) (2 - t)).mono fun n hn => by
        rw [Function.comp_apply] at hn
        rw [← flowField_of_one_lt H (show 1 < t + S (φ n) by linarith)]
        exact funext fun a => funext fun x => (hA (φ n)).2.2.1 _ a x)
      (fun a => Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformlyOn_iff.1
        (hU' 0 [] a t) ε hε).mono fun n hn x => hn (t, x) ⟨mem_Ici.2 le_rfl, mem_univ _⟩)
      (fun i a x => tendsto_deriv_frame (e := e) e' (fun k =>
        (hU' 0 [k] a t).tendsto_at (x := (t, x)) ⟨mem_Ici.2 le_rfl, mem_univ _⟩) i)
      fun a x => (hU' 1 [] a t).tendsto_at (x := (t, x)) ⟨mem_Ici.2 le_rfl, mem_univ _⟩
  refine ⟨φ, L, L', η, γ, hφ, mem_criticalSet_of_isExpSmall (s := fun n : ℕ => -(n : ℝ)) hL'c hη
    (fun n => mem_Iic.2 (neg_nonpos.2 n.cast_nonneg)) (by simpa using tendsto_natCast_atTop_atTop)
    (fun n => hflow' _) (isExpSmall_frame e' hL' hη hL'η), hγ,
    ⟨hLc, hL, fun t a x => congrFun (congrFun (hflow t) a) x, hLα, hLη⟩,
    ⟨hL'c, hL', fun t a x => congrFun (congrFun (hflow' t) a) x,
      isExpSmall_frame e' hL' hη hL'η, isExpSmall_frame e' hL' hγ hL'γ⟩, ?_,
    fun j w ε hε => (hclose j w ε hε).mono fun n hn t i x => ?_⟩
  · -- the ends: the translates converge uniformly on the half line
    refine fun i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hU' 0 [] i 0) (ε / 2) (half_pos hε)]
      with n hn x
    refine lt_of_le_of_lt (le_of_tendsto ((tendsto_iteratedDeriv_of_isExpSmall
      (fun t i => (hL'c t i).1) hγ
      (S := Ici 0) (s := id) (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hL'γ [] i x).dist
        (tendsto_iteratedDeriv_of_isExpSmall (fun t i => ((hA (φ n)).1 t i).1) (hβ (φ n))
          (S := Ici 0) (l := atTop)
          (s := fun t => t + S (φ n)) ?_ ?_ (hA (φ n)).2.2.2.2 [] i x)) ?_) (half_lt_self hε)
    · exact (eventually_ge_atTop (-S (φ n))).mono fun m hm => mem_Ici.2 (by linarith)
    · exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    · exact (eventually_ge_atTop 0).mono fun m hm => (hn (m, x) ⟨hm, mem_univ _⟩).le
  · have h := hn (t + -(S (φ n) / 2)) i x
    simp only [sub_eq_add_neg _ (S (φ n) / 2), iterate_formVelocity_comp_add]
    rwa [show t + -(S (φ n) / 2) + (0 + S (φ n)) / 2 = t by ring, sub_zero] at h

end FarTopology.InstantonClosed

end
