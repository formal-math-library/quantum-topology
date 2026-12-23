/-
The time at which trajectories of a family have lost a fixed amount of the functional.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndsSeparate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.LevelTime
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SectionShift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Breaking

/-!
# Normalised times along families of trajectories

A trajectory with a drop above `η` has one time at which it has lost `η` of the functional.  The
functional is Lipschitz for the supremum where the vector field is bounded, so along a family of
trajectories with moving ends, continuous for uniform convergence on bounded times and with
bounded vector field, that time is continuous and the moved family is continuous too.  It tends to
zero where the family tends to a trajectory normalised at zero, and it moves at most a multiple of
the distance of the trajectories at that time where their velocities are near a non-zero one.

## Main results

* `FarTopology.InstantonClosed.isIndexTwoTrajectory_translate`: translates keep the index two.
* `FarTopology.InstantonClosed.existsUnique_time_lostDrop`: the time.
* `FarTopology.InstantonClosed.exists_continuousOn_time_lostDrop`: it is continuous, and so is
  the moved family.
* `FarTopology.InstantonClosed.exists_normalised_halfLine`: a half-line in the moduli space.
* `FarTopology.InstantonClosed.tendsto_time_lostDrop`: its limit.
* `FarTopology.InstantonClosed.exists_abs_time_lostDrop_sub_le`: it moves slowly.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed MeasureTheory FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The connection at a time of a translated path. -/
theorem pathForm_timeTranslate (c : ℝ) (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) (t : ℝ) :
    pathForm (timeTranslate c F) t = pathForm F (t + c) :=
  rfl

/-- Translations keep the decaying sections. -/
theorem shift_mem_sections [CompactSpace M] (c : ℝ) {u : PairPath M} (hu : u ∈ sections e) :
    shift c u ∈ sections e := by
  rw [← coe_sectionsSubmodule] at hu ⊢
  obtain ⟨⟨hs, hre⟩, hexp⟩ := hu
  have hsub : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → IsSmoothFamily fun t => F (t - c) :=
    fun hF => hF.comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)
  refine ⟨⟨⟨hsub hs.1, fun a => hsub (hs.2 a)⟩, fun t x => hre _ x⟩, ?_⟩
  rw [show shift c u = fun t => u (t + -c) from funext fun t => by simp [shift, sub_eq_add_neg]]
  exact isExpSmall_translate hs (isCompact_empty) (fun t _ => .inl (mem_univ _)) hexp

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {α β : Form M}

/-- **Translates of trajectories of index two** have index two. -/
theorem isIndexTwoTrajectory_translate [CompactSpace M] {B : ℝ → Form M}
    (h : IsIndexTwoTrajectory P π α β B) (hα : IsConnection α) (hβ : IsConnection β) (c : ℝ) :
    IsIndexTwoTrajectory P π α β fun t => B (t + c) := by
  obtain ⟨hB, v, w, hv, hw, hli, hv0, hw0, hspan⟩ := h
  have hL : ∀ u, linearizedOperator P π (fun t => B (t + c)) (shift (-c) u) =
      shift (-c) (linearizedOperator P π B u) := fun u => by
    funext t
    simp [linearizedOperator, timeDeriv_shift, shift, sub_neg_eq_add]
  have h0 : shift (-c) (0 : PairPath M) = 0 := rfl
  refine ⟨isFlowLine_translate hB hα hβ c, shift (-c) v, shift (-c) w, shift_mem_sections _ hv,
    shift_mem_sections _ hw, ?_, by rw [hL, hv0, h0], by rw [hL, hw0, h0], fun u hu hu0 => ?_⟩
  · refine LinearIndependent.pair_iff.2 fun r s hrs => LinearIndependent.pair_iff.1 hli r s ?_
    exact (shiftEquiv M (-c)).injective hrs
  · have hu' : u = shift (-c) (shift c u) := by simp [shift_shift]
    rw [hu', hL] at hu0
    obtain ⟨r, s, hrs⟩ := hspan (shift c u) (shift_mem_sections _ hu) (by
      rw [← h0] at hu0
      exact (shiftEquiv M (-c)).injective hu0)
    exact ⟨r, s, hu'.trans (by rw [hrs]; rfl)⟩

variable [CompactSpace M] [T2Space M]

/-- **The time at which `η` is lost**: a trajectory with a drop above `η` has exactly one. -/
theorem existsUnique_time_lostDrop {B : ℝ → Form M}
    (hB : InstantonFloer.Closed.IsFlowLine P π α β B) (hα : IsConnection α) (hβ : IsConnection β)
    {η : ℝ} (hη : 0 < η) (hdrop : η < perturbedChernSimons P π α - perturbedChernSimons P π β) :
    ∃! t, perturbedChernSimons P π α - perturbedChernSimons P π (B t) = η := by
  have hne : α ≠ β := by
    rintro rfl
    linarith
  obtain ⟨t, ht⟩ := exists_levelTime (continuous_perturbedChernSimons hB)
    (tendsto_perturbedChernSimons_atBot hB hα) (tendsto_perturbedChernSimons_atTop hB hβ)
    (show perturbedChernSimons P π α - η ∈ Ioo (perturbedChernSimons P π β)
      (perturbedChernSimons P π α) from ⟨by linarith, by linarith⟩)
  refine ⟨t, by simp only [ht, sub_sub_cancel], fun r hr => ?_⟩
  exact (strictAnti_perturbedChernSimons hB hne).injective
    (show perturbedChernSimons P π (B r) = perturbedChernSimons P π (B t) by linarith)

variable {X : Type*} {Z : X → C(ℝ × M, Fin 3 → ℍ[ℝ])} {l : Filter X}

/-- **The functional at a time tends to the limit's** where the connections tend to it uniformly
and the vector fields are bounded. -/
theorem tendsto_perturbedChernSimons_pathForm {t : ℝ} {A : Form M} (hA : IsConnection A)
    (hZ : ∀ᶠ x in l, IsConnection (pathForm (Z x) t))
    (hbound : ∃ V : ℝ, ∀ᶠ x in l, ∀ a y, ‖vectorField P π (pathForm (Z x) t) a y‖ ≤ V)
    (hlim : ∀ ε > 0, ∀ᶠ x in l, ∀ a y, ‖pathForm (Z x) t a y - A a y‖ ≤ ε) :
    Tendsto (fun x => perturbedChernSimons P π (pathForm (Z x) t)) l
      (𝓝 (perturbedChernSimons P π A)) := by
  obtain ⟨V, hV⟩ := hbound
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField P π
  choose S hS using fun a => isCompact_univ.exists_bound_of_continuousOn
    ((isConnection_vectorField P π hA) a).1.continuous.continuousOn
  set W := max |V| (∑ a, |S a|)
  have hW : 0 ≤ W := le_max_of_le_left (abs_nonneg V)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set r := min 1 (ε / (K * (2 + W) + 1))
  have hr : 0 < r := lt_min one_pos (by positivity)
  filter_upwards [hZ, hV, hlim r hr] with x hx hVx hd
  rw [Real.dist_eq]
  refine (hK A (pathForm (Z x) t) W r hA hx hW hr.le (fun a y => ?_)
    (fun a y => ((hVx a y).trans (le_abs_self V)).trans (le_max_left _ _)) hd).trans_lt ?_
  · exact ((hS a y (mem_univ y)).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun a => |S a|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ a)).trans (le_max_right _ _))
  · have h1 : r ≤ 1 := min_le_left _ _
    have h2 : r * (K * (2 + W) + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hr.le h1) hK0,
      mul_nonneg hK0 hr.le]

variable [TopologicalSpace X]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] in
/-- Along a family continuous for compact convergence the connections at one time tend uniformly
to the one at the point. -/
theorem eventually_norm_pathForm_sub_le {s : Set X} (hZ : ContinuousOn Z s) {x₀ : X}
    (hx₀ : x₀ ∈ s) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[s] x₀, ∀ a y, ‖pathForm (Z x) t a y - pathForm (Z x₀) t a y‖ ≤ ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hZ x₀ hx₀) ({t} ×ˢ univ)
      (isCompact_singleton.prod isCompact_univ)) ε hε] with x hx a y
  have h := (hx (t, y) ⟨rfl, mem_univ y⟩).le
  rw [dist_comm, dist_eq_norm] at h
  exact (norm_le_pi_norm (Z x (t, y) - Z x₀ (t, y)) a).trans h

/-- **The time is continuous, and so is the moved family.**  The trajectories of the family may
have moving ends `β x`; their vector fields are locally bounded at each time. -/
theorem exists_continuousOn_time_lostDrop {s : Set X} {β : X → Form M} {η : ℝ} (hη : 0 < η)
    (hZ : ContinuousOn Z s) (hα : IsConnection α) (hβ : ∀ x ∈ s, IsConnection (β x))
    (hflow : ∀ x ∈ s, InstantonFloer.Closed.IsFlowLine P π α (β x) (pathForm (Z x)))
    (hdrop : ∀ x ∈ s, η < perturbedChernSimons P π α - perturbedChernSimons P π (β x))
    (hbound : ∀ x₀ ∈ s, ∀ t, ∃ V : ℝ, ∀ᶠ x in 𝓝[s] x₀, ∀ a y,
      ‖vectorField P π (pathForm (Z x) t) a y‖ ≤ V) :
    ∃ τ : X → ℝ, ContinuousOn τ s ∧ ContinuousOn (fun x => timeTranslate (τ x) (Z x)) s ∧
      ∀ x ∈ s, ∀ t,
        perturbedChernSimons P π α - perturbedChernSimons P π (pathForm (Z x) t) = η ↔ t = τ x := by
  classical
  have hu := fun x hx => existsUnique_time_lostDrop (hflow x hx) hα (hβ x hx) hη (hdrop x hx)
  choose! τ hτ huniq using hu
  have hτc : ContinuousOn τ s := by
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun x₀ =>
      continuousAt_levelTime (f := fun (x : s) t => perturbedChernSimons P π (pathForm (Z x) t))
        (ℓ := perturbedChernSimons P π α - η) (.of_forall fun x => ⟨?_, ?_⟩) fun t => ?_)
    · refine strictAnti_perturbedChernSimons (hflow _ x.2) fun heq => ?_
      have h := hdrop _ x.2
      rw [← heq, sub_self] at h
      linarith
    · have h := hτ _ x.2
      simp only [Set.domRestrict_apply] at h ⊢
      linarith
    · refine ((tendsto_nhdsWithin_iff_subtype x₀.2
        (fun x => perturbedChernSimons P π (pathForm (Z x) t)) _).1 ?_)
      exact tendsto_perturbedChernSimons_pathForm ((hflow _ x₀.2).1 t)
        (eventually_of_mem self_mem_nhdsWithin fun x hx => (hflow x hx).1 t) (hbound _ x₀.2 t)
        fun ε hε => eventually_norm_pathForm_sub_le hZ x₀.2 t hε
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  refine ⟨τ, hτc, continuous_timeTranslate.comp_continuousOn (hτc.prodMk hZ), fun x hx t =>
    ⟨fun h => huniq x hx t h, fun h => h ▸ hτ x hx⟩⟩

/-- **A normalised half-line**: trajectories of index two from the representative of `a` to the
class of `c`, moved to have lost `η` at the time zero, are a continuous path in the moduli
space. -/
theorem exists_normalised_halfLine (d : OrientationData P π) {a c : IrreducibleCriticalClass P π}
    {η : ℝ} (hη : 0 < η) {T₁ : ℝ} {Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} (hZ : ContinuousOn Z (Ici T₁))
    {g : ℝ → M → ℍ[ℝ]} (hg : ∀ T, T₁ ≤ T → g T ∈ gaugeGroup M)
    (hindex : ∀ T, T₁ ≤ T →
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g T) (d.rep c)) (pathForm (Z T)))
    (hdrop : ∀ T, T₁ ≤ T → η < perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e (g T) (d.rep c)))
    (hbound : ∀ T₀ ∈ Ici T₁, ∀ t, ∃ V : ℝ, ∀ᶠ T in 𝓝[Ici T₁] T₀, ∀ i y,
      ‖vectorField P π (pathForm (Z T) t) i y‖ ≤ V) :
    ∃ (E : ℝ → trajectoryModuli d η a c) (τ : ℝ → ℝ), ContinuousOn E (Ici T₁) ∧
      ContinuousOn τ (Ici T₁) ∧
      ∀ T, T₁ ≤ T → (E T).1 = timeTranslate (τ T) (Z T) ∧ ∀ t,
        perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (pathForm (Z T) t) = η ↔
          t = τ T := by
  have hc : ∀ T, T₁ ≤ T → IsConnection (gaugeTransform e (g T) (d.rep c)) := fun T hT =>
    isConnection_gaugeTransform e (hg T hT) (isConnection_rep d c)
  obtain ⟨τ, hτ, hmoved, hiff⟩ := exists_continuousOn_time_lostDrop hη hZ
    (isConnection_rep d a) (fun T hT => hc T hT) (fun T hT => (hindex T hT).1) hdrop hbound
  have hmem : ∀ T, T₁ ≤ T → timeTranslate (τ T) (Z T) ∈ trajectoryModuli d η a c := fun T hT =>
    ⟨fun t => pathForm (Z T) (t + τ T), g T, hg T hT,
      isIndexTwoTrajectory_translate (hindex T hT) (isConnection_rep d a) (hc T hT) _,
      by simpa using (hiff T hT (τ T)).2 rfl, fun _ _ _ => rfl⟩
  refine ⟨fun T => ⟨_, hmem (max T₁ T) (le_max_left _ _)⟩, τ, ?_, hτ, fun T hT =>
    ⟨by simp only [max_eq_right hT], hiff T hT⟩⟩
  exact continuousOn_iff_continuous_domRestrict.2 ((continuousOn_iff_continuous_domRestrict.1
    hmoved).congr (fun T => by simp [Set.domRestrict_apply, max_eq_right (mem_Ici.1 T.2)])
      |>.subtype_mk _)

omit [TopologicalSpace X]

omit [T2Space M] in
/-- The squares of two nearby forms are near. -/
private theorem abs_l2Inner_self_sub_le {b w : Form M} (hb : IsConnection b) (hw : IsConnection w)
    {ε W : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hW : ∀ a y, ‖w a y‖ ≤ W)
    (hd : ∀ a y, ‖b a y - w a y‖ ≤ ε) :
    |l2Inner e b b - 1 * l2Inner e w w| ≤
      3 * ((2 * W + 1) * ε) * (Manifold.frameVolume e.toFun).real univ := by
  refine abs_l2Inner_sub_mul_le (fun a => (hb a).1.continuous) (fun a => (hw a).1.continuous)
    (fun a => (hb a).1.continuous) fun a q => ?_
  have hbq : ‖b a q‖ ≤ W + 1 := (norm_le_norm_add_norm_sub' _ (w a q)).trans
    (add_le_add (hW a q) ((hd a q).trans hε1))
  have hexp : ⟪b a q, b a q⟫ - 1 * ⟪w a q, w a q⟫ =
      ⟪b a q - w a q, b a q⟫ + ⟪w a q, b a q - w a q⟫ := by
    simp only [one_mul, inner_sub_left, inner_sub_right]
    ring
  rw [hexp]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  nlinarith [mul_le_mul (hd a q) hbq (norm_nonneg _) hε,
    mul_le_mul (hW a q) (hd a q) (norm_nonneg _) ((norm_nonneg _).trans (hW a q))]

/-- **The time tends to zero** where the family tends to a trajectory normalised at zero. -/
theorem tendsto_time_lostDrop {β' : Form M} {A : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π α β' A) (hne : α ≠ β')
    {η : ℝ} (hA0 : perturbedChernSimons P π α - perturbedChernSimons P π (A 0) = η) {τ : X → ℝ}
    (hflow : ∀ᶠ x in l, ∃ γ, γ ≠ α ∧ InstantonFloer.Closed.IsFlowLine P π α γ (pathForm (Z x)))
    (hτ : ∀ᶠ x in l,
      perturbedChernSimons P π α - perturbedChernSimons P π (pathForm (Z x) (τ x)) = η)
    (hbound : ∀ t, ∃ V : ℝ, ∀ᶠ x in l, ∀ a y, ‖vectorField P π (pathForm (Z x) t) a y‖ ≤ V)
    (hlim : ∀ t, ∀ ε > 0, ∀ᶠ x in l, ∀ a y, ‖pathForm (Z x) t a y - A t a y‖ ≤ ε) :
    Tendsto τ l (𝓝 0) := by
  have hs := strictAnti_perturbedChernSimons hA hne
  have hf : ∀ t, Tendsto (fun x => perturbedChernSimons P π (pathForm (Z x) t)) l
      (𝓝 (perturbedChernSimons P π (A t))) := fun t =>
    tendsto_perturbedChernSimons_pathForm (hA.1 t) (hflow.mono fun x ⟨_, _, h⟩ => h.1 t)
      (hbound t) (hlim t)
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hτ, hflow, (hf b).eventually (lt_mem_nhds (hs hb))] with x hx ⟨γ, hγ, h⟩ hxb
    by_contra hle
    linarith [(strictAnti_perturbedChernSimons h hγ.symm).antitone (not_lt.1 hle)]
  · filter_upwards [hτ, hflow, (hf b).eventually (gt_mem_nhds (hs hb))] with x hx ⟨γ, hγ, h⟩ hxb
    by_contra hle
    linarith [(strictAnti_perturbedChernSimons h hγ.symm).antitone (not_lt.1 hle)]

/-- **The time moves slowly**: where the times are near zero and the vector fields there near that
of a trajectory which moves at zero, two times differ by at most a multiple of the supremum of
the difference of the trajectories at the first time. -/
theorem exists_abs_time_lostDrop_sub_le {β' : Form M} {A : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π α β' A) (hne : α ≠ β') {η : ℝ} {τ : X → ℝ}
    (hτ : ∀ᶠ x in l,
      perturbedChernSimons P π α - perturbedChernSimons P π (pathForm (Z x) (τ x)) = η)
    (hflow : ∀ᶠ x in l, ∃ γ, InstantonFloer.Closed.IsFlowLine P π α γ (pathForm (Z x)))
    (h0 : Tendsto τ l (𝓝 0))
    (hvel : ∀ ε > 0, ∀ᶠ x in l, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a y,
      ‖vectorField P π (pathForm (Z x) t) a y - vectorField P π (A t) a y‖ ≤ ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in l ×ˢ l, ∀ r ∈ Icc (0 : ℝ) 1,
      (∀ a y, ‖pathForm (Z p.1) (τ p.1) a y - pathForm (Z p.2) (τ p.1) a y‖ ≤ r) →
        |τ p.1 - τ p.2| ≤ K * r := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set v := fun t => vectorField P π (A t)
  have hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2 :=
    continuous_vectorField_path P π hA.2.1 hA.1
  have hv0 : 0 < l2Inner e (v 0) (v 0) := (l2Inner_self_nonneg _).lt_of_ne fun h =>
    formVelocity_ne_zero_of_isFlowLine hA hne 0 <| by
      rw [formVelocity_of_isFlowLine hA]
      exact eq_zero_of_l2Inner_self_eq_zero (e := e) (b := v 0)
        (fun a => continuous_form_slice hv 0 a) h.symm
  set m := l2Inner e (v 0) (v 0) with hm
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (((continuous_l2Inner_family (f := e) hv hv).tendsto 0).eventually
      (lt_mem_nhds (half_lt_self hv0)))
  choose S hS using fun a => ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv a).continuousOn
  set W := ∑ a, |S a| with hWdef
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hvW : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a y, ‖v t a y‖ ≤ W := fun t ht a y =>
    ((hS a (t, y) ⟨ht, mem_univ y⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |S a|) (fun i _ => abs_nonneg _) (Finset.mem_univ a))
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  set ε := min 1 (m / (4 * (3 * (2 * W + 1) * vol + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField P π
  set k := 1 / (2 * Real.pi ^ 2) * (m / 4) with hk
  have hk0 : 0 < k := by positivity
  set δ' := min δ 1
  have hev : ∀ᶠ x in l, |τ x| < δ' ∧
      perturbedChernSimons P π α - perturbedChernSimons P π (pathForm (Z x) (τ x)) = η ∧
      (∃ γ, InstantonFloer.Closed.IsFlowLine P π α γ (pathForm (Z x))) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a y, ‖vectorField P π (pathForm (Z x) t) a y - v t a y‖ ≤ ε := by
    filter_upwards [(h0.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < δ' by simp [δ', hδ])),
      hτ, hflow, hvel ε hε] with x a b c d using ⟨a, b, c, d⟩
  refine ⟨K * (2 + (W + 1)) / k, by positivity, ?_⟩
  filter_upwards [hev.prod_mk hev] with ⟨x, y⟩ ⟨⟨hx, hηx, ⟨γx, hfx⟩, hvx⟩,
    hy, hηy, ⟨γy, hfy⟩, hvy⟩ r hr hdist
  dsimp only at hx hηx hfx hvx hy hηy hfy hvy hdist ⊢
  have hδ1 : δ' ≤ 1 := min_le_right _ _
  have hin : ∀ {t : ℝ}, |t| < δ' → t ∈ Icc (-1 : ℝ) 1 := fun {t} ht =>
    abs_le.1 (ht.le.trans hδ1)
  have hvfW : ∀ {z : X}, (∀ t ∈ Icc (-1 : ℝ) 1, ∀ a q,
      ‖vectorField P π (pathForm (Z z) t) a q - v t a q‖ ≤ ε) →
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a q, ‖vectorField P π (pathForm (Z z) t) a q‖ ≤ W + 1 :=
    fun hz t ht a q => (norm_le_norm_add_norm_sub' _ (v t a q)).trans
      (add_le_add (hvW t ht a q) ((hz t ht a q).trans (min_le_left _ _)))
  set f := fun t => perturbedChernSimons P π (pathForm (Z y) t)
  -- the second functional falls at least at the rate `k` near zero
  have hfd := fun t => hasDerivAt_perturbedChernSimons_of_flow hfy t
  have hrate : ∀ t ∈ Ioo (-δ') δ', k ≤ -(deriv f t) := fun t ht => by
    have ht' : |t| < δ' := abs_lt.2 ⟨ht.1, ht.2⟩
    have hlt := hnear (y := t)
      (by rw [Real.dist_eq, sub_zero]; exact ht'.trans_le (min_le_left _ _))
    have hclose := abs_l2Inner_self_sub_le (e := e)
      (isConnection_vectorField P π (hfy.1 t)) (isConnection_vectorField P π (hA.1 t)) hε.le
      (min_le_left _ _) (hvW t (hin ht')) (hvy t (hin ht'))
    have hεm : 3 * ((2 * W + 1) * ε) * vol ≤ m / 4 := by
      have h : ε * (4 * (3 * (2 * W + 1) * vol + 1)) ≤ m :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    rw [(hfd t).deriv, formVelocity_of_isFlowLine hfy, neg_mul, neg_neg, hk]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [(abs_le.1 hclose).1]
  have hcs := hK (pathForm (Z y) (τ x)) (pathForm (Z x) (τ x)) (W + 1) r (hfy.1 _) (hfx.1 _)
    (by linarith) hr.1 (hvfW hvy _ (hin hx)) (hvfW hvx _ (hin hx)) hdist
  have hgap : k * |τ x - τ y| ≤ |f (τ x) - f (τ y)| := by
    have hd : Differentiable ℝ f := fun t => (hfd t).differentiableAt
    have hle : ∀ a ∈ Ioo (-δ') δ', ∀ b ∈ Ioo (-δ') δ', a ≤ b → f b - f a ≤ -k * (b - a) :=
      fun a ha b hb hab => (convex_Ioo (-δ') δ').image_sub_le_mul_sub_of_deriv_le
        hd.continuous.continuousOn hd.differentiableOn
        (fun t ht => by linarith [hrate t (interior_subset ht)]) a ha b hb hab
    rcases le_total (τ x) (τ y) with hxy | hxy
    · have h := hle _ (abs_lt.1 hx) _ (abs_lt.1 hy) hxy
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by nlinarith)]
      linarith
    · have h := hle _ (abs_lt.1 hy) _ (abs_lt.1 hx) hxy
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by nlinarith)]
      linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hk0, mul_comm]
  refine hgap.trans ?_
  rw [show f (τ x) - f (τ y) = -(perturbedChernSimons P π (pathForm (Z x) (τ x)) -
    perturbedChernSimons P π (pathForm (Z y) (τ x))) by simp only [f]; linarith, abs_neg]
  refine hcs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK0) hr.1)
  nlinarith [pow_le_one₀ (n := 2) hr.1 hr.2]

end FarTopology.InstantonClosed

end
