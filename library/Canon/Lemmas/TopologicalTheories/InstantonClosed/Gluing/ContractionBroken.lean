/-
Solutions along a contraction whose velocity decays away from the time zero and a distant time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionTails
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBrokenLimit

/-!
# Solutions along a contraction breaking against a trajectory

Let solutions along a contraction at converging parameters, from one connection, have velocities
that decay, with all derivatives, away from the time `0` and a second time going to infinity.
Outside the window the equation is that of the trajectories, so a subsequence breaks into a
trajectory and a solution at the limit parameter with a common critical end, on the side to which
the second time goes, uniformly near the two spliced with all derivatives.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_contraction_leftBroken_of_decay`: trajectory, then
  solution.
* `FarTopology.InstantonClosed.exists_subseq_contraction_rightBroken_of_decay`: solution, then
  trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o} {ρ : ℝ × ℝ → P.Element}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hT : 0 ≤ T)
  (hFT : ∀ r t, T + 1 ≤ |t| → F r t = e) (hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0)
  {r : ℕ → ℝ} {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) {α : Form M} (hα : IsConnection α)
  {β : ℕ → Form M} {A : ℕ → ℝ → Form M}
  (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) α (β n) (A n))
  {S : ℕ → ℝ} (hS : ∀ n, 0 ≤ S n) (hS' : Tendsto S atTop atTop) {δ : ℝ} (hδ : 0 < δ)
  {C : ℕ → List (Fin 3) → ℝ}

omit [T2Space M] [ConnectedSpace M] in
include hT hFT hcT hA in
/-- At times leaving the window the limit of moved solutions is a trajectory. -/
theorem formVelocity_eq_vectorField_of_moved_limit {φ : ℕ → ℕ} {u : ℕ → ℝ} {L : ℝ → Form M} {t : ℝ}
    (hu : ∀ᶠ n in atTop, T + 1 < |t + u n|) (hL : IsConnection (L t))
    (h0 : ∀ a, TendstoUniformly (fun n => A (φ n) (t + u n) a) (L t a) atTop)
    (h1 : ∀ i a x, Tendsto (fun n => e.deriv i (A (φ n) (t + u n) a) x) atTop
      (𝓝 (e.deriv i (L t a) x)))
    (hv : ∀ a x, Tendsto (fun n => formVelocity (A (φ n)) (t + u n) a x) atTop
      (𝓝 (formVelocity L t a x))) :
    formVelocity L t = vectorField P π (L t) :=
  formVelocity_eq_vectorField_of_limit (A := fun n => A (φ n)) (c := u) (fun _ => (hA _).1 _) hL
    (hu.mono fun n hn => funext fun a => funext fun x =>
      deriv_eq_vectorField_of_lt H K hT hFT hcT (hA (φ n)) hn a x) h0 h1 hv

include hF hρ hc hT hFT hcT hr hα hA hS hS' hδ in
/-- **A trajectory, then a solution.**  Solutions along the contraction whose velocities decay
away from `0` and from times going to `-∞` have a subsequence breaking into a trajectory and a
solution at the limit parameter. -/
theorem exists_subseq_contraction_leftBroken_of_decay
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) :
    ∃ (φ : ℕ → ℕ) (L L' : ℝ → Form M) (η γ : Form M), StrictMono φ ∧ η ∈ criticalSet P π ∧
      IsConnection γ ∧ IsFlowLine P π α η L ∧
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) η γ L' ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x - e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S (φ n) / 2) (s + S (φ n) / 2)) t i) x‖ ≤ ε := by
  obtain ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hLc, hL'c, hLα, hLη, hL'η, hL'γ, hU, hU', hclose⟩ :=
    exists_subseq_broken_of_decay (p := fun n => -S n) (q := fun _ => 0) hα (fun n => (hA n).2.1)
      (fun n => (hA n).1) (fun n => (hA n).2.2.2.1) (fun n => neg_nonpos.2 (hS n))
      (by simpa using hS') hδ (fun n j w t i x => by simpa using hdec n j w t i x)
  have hflow : ∀ t, formVelocity L t = vectorField P π (L t) := fun t =>
    formVelocity_eq_vectorField_of_moved_limit H K hT hFT hcT hA (φ := φ)
      (u := fun n => -S (φ n))
      ((tendsto_atTop.1 (hS'.comp hφ.tendsto_atTop) (t + T + 2)).mono fun n hn => by
        rw [Function.comp_apply] at hn
        exact lt_abs.2 (Or.inr (by linarith)))
      (hLc t)
      (fun a => tendstoUniformlyOn_univ.1
        (((hU 0 [] a t).comp fun x => (t, x)).mono fun x _ => ⟨self_mem_Iic, trivial⟩))
      (fun i a x => (hU 0 [i] a t).tendsto_at (x := (t, x)) ⟨self_mem_Iic, trivial⟩)
      fun a x => (hU 1 [] a t).tendsto_at (x := (t, x)) ⟨self_mem_Iic, trivial⟩
  have hflow' : ∀ t, formVelocity L' t =
      pathField e (F r₀) (contractionGradient H K T c r₀) t (L' t) := fun t => by
    simp only [add_zero] at hU'
    exact formVelocity_eq_pathField_of_limit H K hF hρ hc (hr.comp hφ.tendsto_atTop)
      (fun n => (hA (φ n)).1 t) (hL'c t)
      (fun n => funext fun a => funext fun x => (hA (φ n)).2.2.1 t a x)
      (fun a => tendstoUniformlyOn_univ.1
        (((hU' 0 [] a t).comp fun x => (t, x)).mono fun x _ => ⟨self_mem_Ici, trivial⟩))
      (fun k a x => (hU' 0 [k] a t).tendsto_at (x := (t, x)) ⟨self_mem_Ici, trivial⟩)
      fun a x => (hU' 1 [] a t).tendsto_at (x := (t, x)) ⟨self_mem_Ici, trivial⟩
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

include hF hρ hc hT hFT hcT hr hα hA hS hS' hδ in
/-- **A solution, then a trajectory.**  Solutions along the contraction whose velocities decay
away from `0` and from times going to `+∞` have a subsequence breaking into a solution at the
limit parameter and a trajectory. -/
theorem exists_subseq_contraction_rightBroken_of_decay (hβ : ∀ n, IsConnection (β n))
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) :
    ∃ (φ : ℕ → ℕ) (L L' : ℝ → Form M) (η γ : Form M), StrictMono φ ∧ η ∈ criticalSet P π ∧
      IsConnection γ ∧ IsPathSolution e (F r₀) (contractionGradient H K T c r₀) α η L ∧
      IsFlowLine P π η γ L' ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (A (φ n)) t i) x - e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S (φ n) / 2) (s - S (φ n) / 2)) t i) x‖ ≤ ε := by
  obtain ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hLc, hL'c, hLα, hLη, hL'η, hL'γ, hU, hU', hclose⟩ :=
    exists_subseq_broken_of_decay (p := fun _ => 0) (q := S) hα (fun n => (hA n).2.1)
      (fun n => (hA n).1) (fun n => (hA n).2.2.2.1) hS
      (by simpa using hS') hδ (fun n j w t i x => by simpa using hdec n j w t i x)
  have hflow : ∀ t, formVelocity L t =
      pathField e (F r₀) (contractionGradient H K T c r₀) t (L t) := fun t => by
    simp only [add_zero] at hU
    exact formVelocity_eq_pathField_of_limit H K hF hρ hc (hr.comp hφ.tendsto_atTop)
      (fun n => (hA (φ n)).1 t) (hLc t)
      (fun n => funext fun a => funext fun x => (hA (φ n)).2.2.1 t a x)
      (fun a => tendstoUniformlyOn_univ.1
        (((hU 0 [] a t).comp fun x => (t, x)).mono fun x _ => ⟨self_mem_Iic, trivial⟩))
      (fun k a x => (hU 0 [k] a t).tendsto_at (x := (t, x)) ⟨self_mem_Iic, trivial⟩)
      fun a x => (hU 1 [] a t).tendsto_at (x := (t, x)) ⟨self_mem_Iic, trivial⟩
  have hflow' : ∀ t, formVelocity L' t = vectorField P π (L' t) := fun t =>
    formVelocity_eq_vectorField_of_moved_limit H K hT hFT hcT hA (φ := φ)
      (u := fun n => S (φ n))
      ((tendsto_atTop.1 (hS'.comp hφ.tendsto_atTop) (T + 2 - t)).mono fun n hn => by
        rw [Function.comp_apply] at hn
        exact lt_abs.2 (Or.inl (by linarith)))
      (hL'c t)
      (fun a => tendstoUniformlyOn_univ.1
        (((hU' 0 [] a t).comp fun x => (t, x)).mono fun x _ => ⟨self_mem_Ici, trivial⟩))
      (fun i a x => (hU' 0 [i] a t).tendsto_at (x := (t, x)) ⟨self_mem_Ici, trivial⟩)
      fun a x => (hU' 1 [] a t).tendsto_at (x := (t, x)) ⟨self_mem_Ici, trivial⟩
  refine ⟨φ, L, L', η, γ, hφ, mem_criticalSet_of_isExpSmall (s := fun n : ℕ => -(n : ℝ)) hL'c hη
    (fun n => mem_Iic.2 (neg_nonpos.2 n.cast_nonneg)) (by simpa using tendsto_natCast_atTop_atTop)
    (fun n => hflow' _) hL'η, hγ,
    ⟨hLc, hL, fun t a x => congrFun (congrFun (hflow t) a) x, hLα, hLη⟩,
    ⟨hL'c, hL', fun t a x => congrFun (congrFun (hflow' t) a) x, hL'η, hL'γ⟩, ?_,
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
