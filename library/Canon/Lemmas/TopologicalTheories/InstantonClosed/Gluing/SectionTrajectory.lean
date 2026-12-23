/-
A decaying solution of the equation near a path gives a trajectory.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NonlinearMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance

/-!
# Trajectories from small sections

A decaying section `(γ, b)` over a path `A` from `α` to `β` that solves the equation near the path
(defect, linearised operator and remainder cancel) gives a trajectory from `α` to a gauge
transform of `β`, which at each time is `A + b` up to gauge.

* `FarTopology.InstantonClosed.exists_isFlowLine_of_section`: the trajectory.
* `FarTopology.InstantonClosed.exists_point_eq_of_section`: its points up to gauge, from which the
  continuity of glued trajectories in their parameters follows.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- **A decaying section that solves the equation near a path gives a trajectory** from the end
of the path at `-∞` to a gauge transform of its end at `+∞`. -/
theorem exists_isFlowLine_of_section [T2Space M] {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (hAs : IsSmoothPath A)
    (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hAβ : IsExpSmall e (Ici 0) fun t => (0, A t - β)) {v : PairPath M} (hv : v ∈ sections e)
    (heq : ∀ t a x, deriv (fun s => A s a x) t - vectorField P π (A t) a x +
      (linearizedOperator P π A v t).2 a x - (cylinderRemainder P π (A t) (v t)).2 a x = 0) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      g ∈ gaugeGroup M ∧ (∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      IsFlowLine P π α (gaugeTransform e g β)
        fun t => gaugeTransform e (u t) (A t + (v t).2) := by
  have hc : ∀ {γ : Form M}, IsConnection γ → ∀ a, IsSmoothFamily fun (_ : ℝ) x => γ a x :=
    fun hγ a => (hγ a).1.comp contMDiff_snd
  have hγs : IsSmoothFamily fun t => (v t).1 := hv.1
  have hbs : ∀ a, IsSmoothFamily fun t => (v t).2 a := hv.2.1
  have hb : ∀ t, IsConnection (v t).2 := fun t a =>
    ⟨contMDiff_slice (F := fun s => (v s).2 a) (hbs a) t, fun x => (hv.2.2.1 t x).2 a⟩
  have hpair : ∀ t, IsSmoothPair (v t) := fun t =>
    ⟨contMDiff_slice (F := fun s => (v s).1) hγs t, fun x => (hv.2.2.1 t x).1, hb t⟩
  have h0 : IsSmoothFamily fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ]) := contMDiff_const
  obtain ⟨δ, hδ, hvb⟩ := (isExpSmall_iff_isFamilyBounded hγs hbs).1 hv.2.2.2
  have hexp : ∀ t : ℝ, 0 ≤ Real.exp (-δ * |t|) := fun t => (Real.exp_pos _).le
  -- the ends of the sum
  have hend : ∀ {S : Set ℝ} {γ : Form M}, IsConnection γ →
      IsExpSmall e S (fun t => (0, A t - γ)) →
      IsExpSmall e S fun t => (0, A t + (v t).2 - γ) := by
    intro S γ hγ h
    obtain ⟨δ', hδ', hA'⟩ :=
      (isExpSmall_iff_isFamilyBounded h0 fun a => (hAs a).sub (hc hγ a)).1 h
    refine (isExpSmall_iff_isFamilyBounded h0 fun a => ((hAs a).add (hbs a)).sub (hc hγ a)).2
      ⟨min δ δ', lt_min hδ hδ', fun n => ⟨isFamilyBounded_zero _ _ n, fun a => ?_⟩⟩
    have hmono : ∀ {q : ℝ}, min δ δ' ≤ q → ∀ t ∈ S,
        Real.exp (-q * |t|) ≤ Real.exp (-min δ δ' * |t|) := fun hq t _ =>
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
    refine ((((hA' n).2 a).mono subset_rfl (hmono (min_le_right _ _))).add
      ((hAs a).sub (hc hγ a)) (hbs a)
      (((hvb n).2 a).mono (subset_univ S) (hmono (min_le_left _ _)))).congr fun t x => ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  refine exists_isFlowLine_of_gaugedFlow (γ := fun t => (v t).1) (B := fun t => A t + (v t).2)
    hα hβ (fun t => (hA t).add (hb t)) (fun a => (hAs a).add (hbs a)) hγs
    (fun t x => (hv.2.2.1 t x).1) ?_ (fun t a x => ?_) (hend hα hAα) (hend hβ hAβ)
  · exact (isExpSmall_iff_isFamilyBounded (u := fun t => ((v t).1, (0 : Form M))) hγs fun _ => h0).2
      ⟨δ, hδ, fun n => ⟨(hvb n).1, fun _ => isFamilyBounded_zero _ _ n⟩⟩
  · exact (deriv_add_eq_iff P π (hA t) (hpair t)
      ((contDiff_time (hAs a) x).differentiable (by simp) t)
      ((contDiff_time (hbs a) x).differentiable (by simp) t)).2 (heq t a x)

/-- The trajectory of a section is at each time the sum of path and section up to gauge. -/
theorem exists_point_eq_of_section [T2Space M] {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (hAs : IsSmoothPath A)
    (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hAβ : IsExpSmall e (Ici 0) fun t => (0, A t - β)) {v : PairPath M} (hv : v ∈ sections e)
    (heq : ∀ t a x, deriv (fun s => A s a x) t - vectorField P π (A t) a x +
      (linearizedOperator P π A v t).2 a x - (cylinderRemainder P π (A t) (v t)).2 a x = 0) :
    ∃ (g : M → ℍ[ℝ]) (B : ℝ → Form M) (hB : ∀ t, IsConnection (B t)),
      g ∈ gaugeGroup M ∧ IsFlowLine P π α (gaugeTransform e g β) B ∧
      ∀ t (h : IsConnection (A t + (v t).2)),
        GaugeSpace.point (e := e) (B t) (hB t) = GaugeSpace.point (A t + (v t).2) h := by
  obtain ⟨u, g, -, hu, hg, -, -, hflow⟩ := exists_isFlowLine_of_section hα hβ hA hAs hAα hAβ hv heq
  exact ⟨g, _, hflow.1, hg, hflow, fun t h => GaugeSpace.point_gaugeTransform h (hu t)⟩

end FarTopology.InstantonClosed

end
