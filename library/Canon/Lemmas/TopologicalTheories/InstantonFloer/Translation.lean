/-
Translations in time of trajectories.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy

/-!
# Translations in time

A translate of a trajectory is a trajectory with the same ends: between the two origins only a
compact interval of time is added to a half line, where all derivatives are bounded.  A
trajectory with distinct ends is no translate of itself, so the translations act freely.

## Main results

* `FarTopology.InstantonClosed.isFlowLine_translate`: translates of trajectories.
* `FarTopology.InstantonClosed.eq_zero_of_translate_eq`: the action is free.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Time derivatives of all orders commute with translations. -/
theorem iterate_timeDeriv_translate (c : ℝ) (u : PairPath M) (j : ℕ) :
    timeDeriv^[j] (fun t => u (t + c)) = fun t => timeDeriv^[j] u (t + c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · exact deriv_comp_add_const (fun s => (timeDeriv^[j] u s).1 x) c t
    · exact deriv_comp_add_const (fun s => (timeDeriv^[j] u s).2 a x) c t

/-- A path of pairs is smooth in time and point together. -/
abbrev IsSmoothPairPath (u : PairPath M) : Prop :=
  (IsSmoothFamily fun t => (u t).1) ∧ IsSmoothPath fun t => (u t).2

/-- All time derivatives of a smooth path of pairs are smooth. -/
theorem isSmoothPairPath_iterate_timeDeriv {u : PairPath M} (hu : IsSmoothPairPath u) (j : ℕ) :
    IsSmoothPairPath (timeDeriv^[j] u) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨contMDiff_timeDeriv ih.1, fun a => contMDiff_timeDeriv (ih.2 a)⟩

/-- All derivatives along the frame of a smooth family are smooth families. -/
theorem isSmoothFamily_iteratedDeriv (e : OrientedFrame o) {F : ℝ → M → ℍ[ℝ]}
    (hF : IsSmoothFamily F) (w : List (Fin 3)) :
    IsSmoothFamily fun t => e.iteratedDeriv w (F t) := by
  induction w with
  | nil => exact hF
  | cons i v ih => exact contMDiff_deriv_family e ih i

/-- On a compact interval of time all derivatives of a smooth path of pairs are bounded. -/
theorem exists_bound_timeDeriv [CompactSpace M] (e : OrientedFrame o) {u : PairPath M}
    (hu : IsSmoothPairPath u) (j : ℕ) (w : List (Fin 3)) {S : Set ℝ} (hS : IsCompact S) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ x, ‖e.iteratedDeriv w (timeDeriv^[j] u t).1 x‖ ≤ C ∧
      ∀ a, ‖e.iteratedDeriv w ((timeDeriv^[j] u t).2 a) x‖ ≤ C := by
  have h := isSmoothPairPath_iterate_timeDeriv hu j
  obtain ⟨C, hC⟩ := (hS.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (isSmoothFamily_iteratedDeriv e h.1 w).continuous.continuousOn
  have hb : ∀ a, ∃ D, ∀ p ∈ S ×ˢ (univ : Set M),
      ‖e.iteratedDeriv w ((timeDeriv^[j] u p.1).2 a) p.2‖ ≤ D := fun a =>
    (hS.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (isSmoothFamily_iteratedDeriv e (h.2 a) w).continuous.continuousOn
  choose D hD using hb
  refine ⟨|C| + ∑ a, |D a|, fun t ht x => ⟨(hC (t, x) ⟨ht, trivial⟩).trans ((le_abs_self C).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => abs_nonneg _))), fun a => ?_⟩⟩
  exact (hD a (t, x) ⟨ht, trivial⟩).trans (((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |D a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))).trans
      (le_add_of_nonneg_left (abs_nonneg _)))

/-- A smooth path that is exponentially small on `S` is so on a translate of `S` enlarged by a
compact interval. -/
theorem isExpSmall_translate [CompactSpace M] {e : OrientedFrame o} {u : PairPath M}
    (hu : IsSmoothPairPath u) {S S' : Set ℝ} {K : Set ℝ} (hK : IsCompact K) {c : ℝ}
    (hS : ∀ t ∈ S', t + c ∈ S ∪ K) (h : IsExpSmall e S u) :
    IsExpSmall e S' fun t => u (t + c) := by
  obtain ⟨δ, hδ, hC⟩ := h
  refine ⟨δ, hδ, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := hC j w
  obtain ⟨D, hD⟩ := exists_bound_timeDeriv e hu j w hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨max |C| (|D| * Real.exp (δ * R)) * Real.exp (δ * |c|), fun t ht x => ?_⟩
  rw [iterate_timeDeriv_translate]
  have hadd : |t| ≤ |t + c| + |c| := by simpa using abs_sub (t + c) c
  have key : ∀ n : ℝ, (t + c ∈ S → n ≤ C * Real.exp (-δ * |t + c|)) → (t + c ∈ K → n ≤ D) →
      n ≤ max |C| (|D| * Real.exp (δ * R)) * Real.exp (δ * |c|) * Real.exp (-δ * |t|) := by
    intro n hn hn'
    rw [mul_assoc, ← Real.exp_add]
    rcases hS t ht with h' | h'
    · refine (hn h').trans (mul_le_mul ((le_abs_self C).trans (le_max_left _ _)) ?_
        (Real.exp_pos _).le (le_max_of_le_left (abs_nonneg C)))
      exact Real.exp_le_exp.2 (by nlinarith)
    · refine (hn' h').trans ((le_abs_self D).trans ?_)
      calc |D| = |D| * Real.exp (δ * R) * Real.exp (-(δ * R)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (by
            nlinarith [hR _ h', Real.norm_eq_abs (t + c)])) (Real.exp_pos _).le
            (le_max_of_le_left (abs_nonneg C))
  exact ⟨key _ (fun h' => (hC _ h' x).1) (fun h' => (hD _ h' x).1),
    fun a => key _ (fun h' => (hC _ h' x).2 a) (fun h' => (hD _ h' x).2 a)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The difference of a smooth path and a connection is a smooth path of pairs. -/
theorem isSmoothPairPath_sub {A : ℝ → Form M} (hA : IsSmoothPath A) {γ : Form M}
    (hγ : IsConnection γ) :
    IsSmoothPairPath fun t => ((0 : M → ℍ[ℝ]), A t - γ) :=
  ⟨contMDiff_const, fun a => (hA a).sub ((hγ a).1.comp contMDiff_snd)⟩

variable [MeasurableSpace M] [BorelSpace M] {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β : Form M} {A : ℝ → Form M}

/-- **A translate of a trajectory is a trajectory with the same ends.** -/
theorem isFlowLine_translate [CompactSpace M] (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (c : ℝ) : IsFlowLine P π α β fun t => A (t + c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun t => h1 _, fun a =>
    (h2 a).comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd), fun t a x => ?_, ?_,
    ?_⟩
  · rw [deriv_comp_add_const (fun s => A s a x) c t]
    exact h3 (t + c) a x
  · refine isExpSmall_translate (isSmoothPairPath_sub h2 hα) (isCompact_Icc (a := 0) (b := |c|))
      (fun t ht => ?_) h4
    rcases le_or_gt (t + c) 0 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.le, by linarith [mem_Iic.1 ht, le_abs_self c]⟩
  · refine isExpSmall_translate (isSmoothPairPath_sub h2 hβ) (isCompact_Icc (a := -|c|) (b := 0))
      (fun t ht => ?_) h5
    rcases le_or_gt 0 (t + c) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨by linarith [mem_Ici.1 ht, neg_abs_le c], h'.le⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path that is exponentially close to a connection tends to it at every point. -/
theorem tendsto_of_isExpSmall {S : Set ℝ} {l : Filter ℝ} (hl : S ∈ l)
    (habs : Tendsto (fun t : ℝ => |t|) l atTop) {γ : Form M}
    (h : IsExpSmall e S fun t => (0, A t - γ)) (a : Fin 3) (x : M) :
    Tendsto (fun t => A t a x) l (𝓝 (γ a x)) := by
  obtain ⟨δ, hδ, C, -, hC⟩ := exists_hasCBound_one_of_isExpSmall h
  have hb : Tendsto (fun t => C * Real.exp (-δ * |t|)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun t => norm_nonneg _)
    (mem_of_superset hl fun t ht => norm_le_of_hasCBound (hC t ht) a x) hb)

/-- The ends of a trajectory are its limits at every point. -/
theorem tendsto_ends_of_isFlowLine (h : IsFlowLine P π α β A) (a : Fin 3) (x : M) :
    Tendsto (fun t => A t a x) atBot (𝓝 (α a x)) ∧
      Tendsto (fun t => A t a x) atTop (𝓝 (β a x)) :=
  ⟨tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h.2.2.2.1 a x,
    tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h.2.2.2.2 a x⟩

/-- The ends of a trajectory are determined by the trajectory. -/
theorem ends_eq_of_isFlowLine {α' β' : Form M} (h : IsFlowLine P π α β A)
    (h' : IsFlowLine P π α' β' A) : α = α' ∧ β = β' :=
  ⟨funext fun a => funext fun x =>
    tendsto_nhds_unique (tendsto_ends_of_isFlowLine h a x).1 (tendsto_ends_of_isFlowLine h' a x).1,
  funext fun a => funext fun x =>
    tendsto_nhds_unique (tendsto_ends_of_isFlowLine h a x).2 (tendsto_ends_of_isFlowLine h' a x).2⟩

/-- **Translations act freely on the trajectories with distinct ends.** -/
theorem eq_zero_of_translate_eq (h : IsFlowLine P π α β A) (hne : α ≠ β) {c : ℝ}
    (hc : (fun t => A (t + c)) = A) : c = 0 := by
  by_contra hc0
  have hp : ∀ t, Function.Periodic (fun s => A s) c → ∀ a x, A t a x = α a x ∧ A t a x = β a x := by
    intro t hper a x
    have hper' : Function.Periodic (fun s => A s a x) |c| := by
      have h1 : Function.Periodic (fun s => A s a x) c := fun s => by
        show A (s + c) a x = A s a x
        rw [congrFun hc s]
      rcases le_or_gt 0 c with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_neg h0]; exact h1.neg
    have hsub : ∀ n : ℕ, A (t - n * |c|) a x = A t a x := fun n => hper'.sub_nat_mul_eq n
    have hadd : ∀ n : ℕ, A (t + n * |c|) a x = A t a x := fun n => hper'.nat_mul n t
    have hn : Tendsto (fun n : ℕ => (n : ℝ) * |c|) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hc0)
    constructor
    · refine tendsto_nhds_unique tendsto_const_nhds (Tendsto.congr hsub
        ((tendsto_ends_of_isFlowLine h a x).1.comp
          (tendsto_atBot_add_const_left atTop t (tendsto_neg_atTop_atBot.comp hn))))
    · exact tendsto_nhds_unique tendsto_const_nhds (Tendsto.congr hadd
        ((tendsto_ends_of_isFlowLine h a x).2.comp (tendsto_atTop_add_const_left atTop t hn)))
  refine hne (funext fun a => funext fun x => ?_)
  have := hp 0 (fun s => congrFun hc s) a x
  exact this.1.symm.trans this.2

end FarTopology.InstantonClosed
