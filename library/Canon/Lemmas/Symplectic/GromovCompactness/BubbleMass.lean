/-
The masses of the limit of a rescaled concentrating sequence of measures.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Rescaling

/-!
# The mass identity of a bubble

Let measures converge on compact sets off finitely many points of limit mass to a measure.  Large
balls then eventually carry the mass of the limit and of the points together.  For the rescaled
measures of a concentration of `m` without loss this gives the identity `m = ν(E) + ∑ m_z` of a
bubble, the points lie in the closed unit ball if their masses exceed `m - t`, and a limit without
mass has either two of them or one that is no admissible point.

## Main definition

* `Symplectic.GromovCompactness.IsPuncturedMeasureLimit ν ν' B mass`: the convergence.

## Main results

* `Symplectic.GromovCompactness.IsPuncturedMeasureLimit.tendsto_real_closedBall`: large balls.
* `Symplectic.GromovCompactness.IsConcentrationScale.eq_real_univ_add_sum`: the identity.
* `Symplectic.GromovCompactness.IsConcentrationScale.two_le_card_or`: stability.
-/

open Filter Set Metric MeasureTheory
open scoped Topology

namespace Symplectic.GromovCompactness

/-- The measures `ν n` have the limit masses `mass` at the points of `B`, and on each compact set
without such a point their masses converge to that of `ν'`; none has mass on spheres. -/
structure IsPuncturedMeasureLimit {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (ν : ℕ → Measure X) (ν' : Measure X) (B : Finset X) (mass : X → ℝ) : Prop where
  /-- The masses at the points. -/
  hasLimitMass : ∀ z ∈ B, HasLimitMass ν z (mass z)
  /-- Convergence off the points. -/
  tendsto : ∀ K : Set X, IsCompact K → Disjoint K ↑B →
    Tendsto (fun n => (ν n).real K) atTop (𝓝 (ν'.real K))
  /-- The limit has no mass on spheres. -/
  sphere_null : ∀ (x : X) (r : ℝ), ν' (sphere x r) = 0
  /-- The measures have none either. -/
  sphere_null_seq : ∀ n (x : X) (r : ℝ), ν n (sphere x r) = 0

section Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The part of a ball outside finitely many open balls and the closed balls share its mass. -/
theorem real_eq_real_sdiff_add_sum (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ (x : X) (r : ℝ), μ (sphere x r) = 0) {A : Set X} {B : Finset X} {r : ℝ}
    (hsub : ∀ z ∈ B, closedBall z r ⊆ A)
    (hdisj : (B : Set X).PairwiseDisjoint fun z => closedBall z r) :
    μ.real A = μ.real (A \ ⋃ z ∈ B, ball z r) + ∑ z ∈ B, μ.real (closedBall z r) := by
  have hU : (⋃ z ∈ B, ball z r) ⊆ A :=
    iUnion₂_subset fun z hz => ball_subset_closedBall.trans (hsub z hz)
  have hm : MeasurableSet (⋃ z ∈ B, ball z r) :=
    (isOpen_biUnion fun z _ => isOpen_ball).measurableSet
  have hball : ∀ z, μ.real (ball z r) = μ.real (closedBall z r) := fun z => by
    rw [measureReal_def, measureReal_def, ← ball_union_sphere,
      measure_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (hμ z r)))]
  rw [measureReal_sdiff hU hm, measureReal_biUnion_finset (hdisj.mono fun z => ball_subset_closedBall)
    fun z _ => measurableSet_ball, Finset.sum_congr rfl fun z _ => hball z]
  ring

variable {ν : ℕ → Measure X} [∀ n, IsFiniteMeasure (ν n)] {ν' : Measure X} [IsFiniteMeasure ν']
  {B : Finset X} {mass : X → ℝ}

/-- **Large balls** eventually carry the mass of the limit and the masses of the points. -/
theorem IsPuncturedMeasureLimit.tendsto_real_closedBall [ProperSpace X]
    (h : IsPuncturedMeasureLimit ν ν' B mass) {c : X} {R : ℝ} (hB : ∀ z ∈ B, z ∈ ball c R) :
    Tendsto (fun n => (ν n).real (closedBall c R)) atTop
      (𝓝 (ν'.real (closedBall c R) + ∑ z ∈ B, mass z)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set k : ℝ := B.card + 2 with hk
  have hk0 : 0 < k := by positivity
  have hηk : 0 < η / (3 * k) := by positivity
  -- all small radii are good
  have hgood : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ z ∈ B, closedBall z r ⊆ closedBall c R) ∧
      ((B : Set X).PairwiseDisjoint fun z => closedBall z r) ∧
      (∀ z ∈ B, ν'.real (closedBall z r) < η / (3 * k)) ∧
      ∀ z ∈ B, ∀ᶠ n in atTop, |(ν n).real (closedBall z r) - mass z| < η / (3 * k) := by
    refine (((eventually_all_finset B).2 fun z hz => ?_).and <| Eventually.and ?_
      (((eventually_all_finset B).2 fun z _ => ?_).and
        ((eventually_all_finset B).2 fun z hz => ?_)))
    · have h0 : 0 < R - dist z c := sub_pos.2 (hB z hz)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h0)] with r hr
      exact closedBall_subset_closedBall' (by linarith [mem_Iio.1 hr])
    · have hpairs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ (B : Set X) ×ˢ (B : Set X),
          x.1 = x.2 ∨ 2 * r < dist x.1 x.2 :=
        ((B.finite_toSet.prod B.finite_toSet).eventually_all).2 fun x _ => by
          rcases eq_or_ne x.1 x.2 with hx | hx
          · exact Eventually.of_forall fun r => Or.inl hx
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (dist_pos.2 hx)))]
              with r hr
            exact Or.inr (by linarith [mem_Iio.1 hr])
      filter_upwards [hpairs] with r hr z hz z' hz' hne
      refine closedBall_disjoint_closedBall ?_
      linarith [(hr (z, z') ⟨hz, hz'⟩).resolve_left hne]
    · have hlim := ((continuousOn_real_closedBall ν' h.sphere_null).comp
        (Continuous.prodMk_right z)).tendsto 0
      have h0 : ν'.real (closedBall z 0) = 0 := by
        simp [measureReal_def, closedBall_zero, ← sphere_zero, h.sphere_null]
      simp only [Function.comp_def] at hlim
      rw [h0] at hlim
      exact (hlim.eventually_lt_const hηk).filter_mono nhdsWithin_le_nhds
    · obtain ⟨ε₀, hε₀, hm⟩ := h.hasLimitMass z hz _ hηk
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε₀), self_mem_nhdsWithin] with r hr hr0
      exact hm r ⟨hr0, le_of_lt hr⟩
  obtain ⟨r, ⟨hsub, hdisj, hν', hν⟩, hr0⟩ := (hgood.and self_mem_nhdsWithin).exists
  set K := closedBall c R \ ⋃ z ∈ B, ball z r with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall c R).diff (isOpen_biUnion fun z _ => isOpen_ball)
  have hKB : Disjoint K ↑B := disjoint_left.2 fun x hx hxB =>
    hx.2 (mem_biUnion hxB (mem_ball_self hr0))
  filter_upwards [Metric.tendsto_nhds.1 (h.tendsto K hKc hKB) _ hηk,
    (eventually_all_finset B).2 hν] with n hn hmass
  rw [Real.dist_eq] at hn ⊢
  rw [real_eq_real_sdiff_add_sum (ν n) (h.sphere_null_seq n) hsub hdisj,
    real_eq_real_sdiff_add_sum ν' h.sphere_null hsub hdisj]
  have h1 : |(∑ z ∈ B, (ν n).real (closedBall z r)) - ∑ z ∈ B, mass z| ≤
      B.card * (η / (3 * k)) := by
    rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => (hmass z hz).le)
  have h2 : ∑ z ∈ B, ν'.real (closedBall z r) ≤ B.card * (η / (3 * k)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz => (hν' z hz).le
  have h3 : 0 ≤ ∑ z ∈ B, ν'.real (closedBall z r) :=
    Finset.sum_nonneg fun z _ => measureReal_nonneg
  have h4 : (2 * (B.card : ℝ) + 1) * (η / (3 * k)) < η := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [abs_lt] at hn ⊢
  rw [abs_le] at h1
  constructor <;> linarith [hn.1, hn.2, h1.1, h1.2]

end Metric

section Bubble

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace E] {μ : ℕ → Measure E} [∀ n, IsFiniteMeasure (μ n)] {C : Set E} {z₀ : E} {m t : ℝ}
  {p : ℕ → E} {δ : ℕ → ℝ} {ν' : Measure E} [IsFiniteMeasure ν'] {B : Finset E} {mass : E → ℝ}

/-- **The mass identity.**  Without loss the limit and its points carry exactly `m`. -/
theorem IsConcentrationScale.eq_real_univ_add_sum (h : IsConcentrationScale μ C z₀ m t p δ)
    (hlim : IsPuncturedMeasureLimit (fun n => rescale (p n) (δ n) (μ n)) ν' B mass)
    (hloss : ∀ η > 0, ∃ R : ℝ, ∀ R' ≥ R, ∀ᶠ n in atTop,
      m - η ≤ (rescale (p n) (δ n) (μ n)).real (closedBall 0 R')) :
    m = ν'.real univ + ∑ z ∈ B, mass z := by
  have hballs : Tendsto (fun R : ℝ => ν'.real (closedBall (0 : E) R)) atTop
      (𝓝 (ν'.real univ)) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top ν' _)).comp ?_
    have hu : ⋃ R : ℝ, closedBall (0 : E) R = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 ⟨‖x‖, by simp⟩
    rw [← hu]
    exact tendsto_measure_iUnion_atTop fun a b hab => closedBall_subset_closedBall hab
  have hin : ∀ᶠ R : ℝ in atTop, ∀ z ∈ B, z ∈ ball (0 : E) R :=
    (eventually_all_finset B).2 fun z _ =>
      (eventually_gt_atTop ‖z‖).mono fun R hR => by simpa using hR
  refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_)
    (le_of_forall_pos_le_add fun η hη => ?_)
  · obtain ⟨R₀, hR₀⟩ := hloss η hη
    obtain ⟨R, hR, hzR⟩ := ((eventually_ge_atTop R₀).and hin).exists
    have hle : m - η ≤ ν'.real (closedBall 0 R) + ∑ z ∈ B, mass z :=
      ge_of_tendsto (hlim.tendsto_real_closedBall hzR) (hR₀ R hR)
    linarith [measureReal_mono (μ := ν') (subset_univ (closedBall (0 : E) R))]
  · suffices hlt : ν'.real univ ≤ m + η - ∑ z ∈ B, mass z by linarith
    refine le_of_tendsto hballs (hin.mono fun R hR => ?_)
    have := le_of_tendsto (hlim.tendsto_real_closedBall hR)
      (h.eventually_real_rescale_closedBall_le 0 R hη)
    linarith

omit [ProperSpace E] [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν'] in
/-- **Stability.**  A limit without mass has two points, or one that is no admissible point. -/
theorem IsConcentrationScale.two_le_card_or (h : IsConcentrationScale μ C z₀ m t p δ)
    (hlim : IsPuncturedMeasureLimit (fun n => rescale (p n) (δ n) (μ n)) ν' B mass)
    (hid : m = ν'.real univ + ∑ z ∈ B, mass z) (h0 : ν'.real univ = 0) (hm : 0 < m) :
    2 ≤ B.card ∨ ∃ a ∈ B, ∃ n, p n + δ n • a ∉ C := by
  rcases Nat.lt_or_ge B.card 2 with hc | hc
  swap
  · exact Or.inl hc
  obtain ⟨a, rfl⟩ : ∃ a, B = {a} := by
    refine Finset.card_eq_one.1 ?_
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty] at hid
      linarith
    · have := hne.card_pos
      omega
  refine Or.inr ⟨a, Finset.mem_singleton_self a, ?_⟩
  by_contra! hadm
  have := h.limitMass_le (hlim.hasLimitMass a (Finset.mem_singleton_self a)) hadm
  rw [Finset.sum_singleton] at hid
  linarith [h.lt]

end Bubble

end Symplectic.GromovCompactness
