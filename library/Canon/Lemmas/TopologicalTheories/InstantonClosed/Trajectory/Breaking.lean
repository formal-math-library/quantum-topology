/-
Breaking of trajectories into chains.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.FloerAnalysis.CPT.Breaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance

/-!
# Trajectories break into chains

Let trajectories between critical points have bounded vector field and bounded drop of the
functional, and let every sequence of their translates have a subsequence that converges to a
trajectory up to gauge, locally uniformly.  As there are finitely many critical classes, the
positive drops of trajectories have a positive minimum.  Hence a subsequence breaks into a chain
of moving trajectories through critical classes, near which it stays in between, and no drop of
the functional is lost.

## Main results

* `FarTopology.InstantonClosed.exists_quantum_drop_add`: the least positive drop, up to periods.
* `FarTopology.InstantonClosed.exists_quantum_drop`: the least positive drop.
* `FarTopology.InstantonClosed.exists_breaking`: breaking into a chain.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element}

variable (P π) in
/-- The critical classes as points of the gauge distance. -/
def criticalPoints : Set (SeparationQuotient (GaugeSpace e)) :=
  range fun A : {A : Form M // A ∈ criticalSet P π} => GaugeSpace.point A.1 A.2.1

omit [T2Space M] in
/-- Finitely many critical classes give finitely many points. -/
theorem finite_criticalPoints [Finite (CriticalClass P π)] : (criticalPoints P π).Finite := by
  let f : CriticalClass P π → SeparationQuotient (GaugeSpace e) :=
    Quot.lift (fun A => GaugeSpace.point A.1 A.2.1) fun A B ⟨g, hg, h⟩ => by
      have hB : ∀ (X : Form M) (hX : IsConnection X), X = gaugeTransform e g A.1 →
          GaugeSpace.point (e := e) A.1 A.2.1 = GaugeSpace.point X hX := by
        rintro X hX rfl
        exact (GaugeSpace.point_gaugeTransform A.2.1 hg).symm
      exact hB B.1 B.2.1 h
  exact (finite_range f).subset (by rintro _ ⟨A, rfl⟩; exact ⟨Quot.mk _ A, rfl⟩)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The vector field vanishes at a critical point. -/
theorem norm_vectorField_le_of_mem_criticalSet [MeasurableSpace M] [BorelSpace M]
    {P : PerturbationFamily e} {π : P.Element} {A : Form M} (hA : A ∈ criticalSet P π) {V : ℝ}
    (hV : 0 ≤ V) (a : Fin 3) (x : M) : ‖vectorField P π A a x‖ ≤ V := by
  rw [hA.2]
  simpa using hV

/-- Critical connections at the same point have values differing by an integer. -/
theorem exists_int_of_point_eq {A B : Form M} (hA : A ∈ criticalSet P π) (hB : B ∈ criticalSet P π)
    (h : GaugeSpace.point (e := e) A hA.1 = GaugeSpace.point B hB.1) :
    ∃ k : ℤ, perturbedChernSimons P π B = perturbedChernSimons P π A + k := by
  set f := perturbedChernSimons P π B - perturbedChernSimons P π A
  refine ⟨round f, eq_add_of_sub_eq' ?_⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨r, hr, hn⟩ := exists_radius_perturbedChernSimons_near P π le_rfl hε
  obtain ⟨k, hk⟩ := hn A B hA.1 hB.1 (norm_vectorField_le_of_mem_criticalSet hA le_rfl)
    (norm_vectorField_le_of_mem_criticalSet hB le_rfl) (by rw [h, dist_self]; exact hr.le)
  exact (round_le f k).trans hk

/-- **The least positive drop up to periods.**  With finitely many critical classes the positive
differences of the values of the functional at critical points, moved by integers, are bounded
below. -/
theorem exists_quantum_drop_add [Finite (CriticalClass P π)] : ∃ ħ > 0,
    ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ n : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + n →
        ħ ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + n := by
  classical
  have hfin := finite_criticalPoints (P := P) (π := π)
  rcases isEmpty_or_nonempty {A : Form M // A ∈ criticalSet P π} with hempty | hne
  · exact ⟨1, one_pos, fun p hp => (hempty.false ⟨p, hp⟩).elim⟩
  let rep := Function.invFun fun A : {A : Form M // A ∈ criticalSet P π} =>
    GaugeSpace.point (e := e) A.1 A.2.1
  let CS := fun g => perturbedChernSimons P π (rep g).1
  let least : ℝ → ℝ := fun c => if Int.fract c = 0 then 1 else Int.fract c
  have hleast : ∀ c, 0 < least c := fun c => by
    simp only [least]
    split_ifs with h
    exacts [one_pos, lt_of_le_of_ne (Int.fract_nonneg c) (Ne.symm h)]
  let S := insert (1 : ℝ) ((hfin.toFinset ×ˢ hfin.toFinset).image fun g =>
    least (CS g.1 - CS g.2))
  refine ⟨S.min' (Finset.insert_nonempty _ _), ?_, fun p hp q hq n hlt => ?_⟩
  · refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact hleast _
  let gp := GaugeSpace.point (e := e) p hp.1
  let gq := GaugeSpace.point (e := e) q hq.1
  have hgp : gp ∈ criticalPoints P π := ⟨⟨p, hp⟩, rfl⟩
  have hgq : gq ∈ criticalPoints P π := ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨k, hk⟩ := exists_int_of_point_eq (rep gp).2 hp (Function.invFun_eq hgp)
  obtain ⟨l, hl⟩ := exists_int_of_point_eq (rep gq).2 hq (Function.invFun_eq hgq)
  refine (S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(gp, gq), Finset.mk_mem_product (hfin.mem_toFinset.2 hgp) (hfin.mem_toFinset.2 hgq),
      rfl⟩))).trans ?_
  set x := perturbedChernSimons P π p - perturbedChernSimons P π q + n with hxdef
  have hx : CS gp - CS gq = x + ((l - k - n : ℤ) : ℝ) := by
    simp only [CS, hxdef, hk, hl]
    push_cast
    ring
  simp only [least, hx, Int.fract_add_intCast]
  have hx0 : 0 < x := hlt
  have hfl : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 hx0.le
  split_ifs with h
  · have he : (⌊x⌋ : ℝ) = x := by linarith [Int.fract_add_floor x]
    have : 1 ≤ ⌊x⌋ := by
      have : (0 : ℝ) < (⌊x⌋ : ℝ) := by rw [he]; exact hx0
      exact_mod_cast this
    rw [← he]
    exact_mod_cast this
  · have : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hfl
    linarith [Int.fract_add_floor x]

/-- **The least positive drop.**  With finitely many critical classes the positive differences of
the values of the functional at critical points are bounded below. -/
theorem exists_quantum_drop [Finite (CriticalClass P π)] : ∃ ħ > 0,
    ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π,
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        ħ ≤ perturbedChernSimons P π p - perturbedChernSimons P π q := by
  obtain ⟨ħ, hħ, h⟩ := exists_quantum_drop_add (P := P) (π := π)
  exact ⟨ħ, hħ, fun p hp q hq hlt => by simpa using h p hp q hq 0 (by simpa using hlt)⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A path that approaches a connection exponentially tends to its point. -/
theorem tendsto_point_of_isExpSmall {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {γ : Form M}
    (hγ : IsConnection γ) {S : Set ℝ} {l : Filter ℝ} (hS : S ∈ l)
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) (h : IsExpSmall e S fun t => (0, A t - γ)) :
    Tendsto (fun t => GaugeSpace.point (e := e) (A t) (hA t)) l (𝓝 (GaugeSpace.point γ hγ)) := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_hasCBound_one_of_isExpSmall h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun t => dist_nonneg)
    (mem_of_superset hS fun t ht => GaugeSpace.dist_point_le (hA t) hγ (by positivity)
      (norm_le_of_hasCBound (hC t ht))) ?_)
  simpa using ((Real.tendsto_exp_atBot.comp
    (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)

section Flow

variable {α β : Form M} {A : ℝ → Form M}

/-- The functional is continuous along a trajectory. -/
theorem continuous_perturbedChernSimons (h : IsFlowLine P π α β A) :
    Continuous fun t => perturbedChernSimons P π (A t) :=
  continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_perturbedChernSimons_of_flow h t).continuousAt

omit [T2Space M] in
/-- A trajectory is a continuous path for the gauge distance. -/
theorem continuous_point_flow (h : IsFlowLine P π α β A) :
    Continuous fun t => GaugeSpace.point (e := e) (A t) (h.1 t) :=
  GaugeSpace.continuous_point h.1 fun a => (h.2.1 a).continuous

/-- The values along a trajectory lie between those at its ends. -/
theorem perturbedChernSimons_mem_Icc (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (t : ℝ) : perturbedChernSimons P π (A t) ∈
      Icc (perturbedChernSimons P π β) (perturbedChernSimons P π α) :=
  ⟨le_of_tendsto (tendsto_perturbedChernSimons_atTop h hβ)
      (eventually_atTop.2 ⟨t, fun _ hr => antitone_perturbedChernSimons h hr⟩),
    ge_of_tendsto (tendsto_perturbedChernSimons_atBot h hα)
      (eventually_atBot.2 ⟨t, fun _ hr => antitone_perturbedChernSimons h hr⟩)⟩

/-- A trajectory without drop stays at its ends. -/
theorem eq_left_of_perturbedChernSimons_eq (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (heq : perturbedChernSimons P π α = perturbedChernSimons P π β) (t : ℝ) :
    A t = α := by
  have hc : ∀ a x s, A s a x = A t a x := fun a x s =>
    is_const_of_deriv_eq_zero
      (fun r => (hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine h) r a x).differentiableAt)
      (fun r => congrFun (congrFun (eq_of_perturbedChernSimons_eq h hα hβ heq r) a) x) s t
  funext a x
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_hasCBound_one_of_isExpSmall h.2.2.2.1
  have hlim : Tendsto (fun s : ℝ => ‖A s a x - α a x‖) atBot (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (mem_of_superset (Iic_mem_atBot 0) fun s hs => norm_le_of_hasCBound (hC s hs) a x)
      (by simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C))
  simp only [hc a x] at hlim
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hlim))

end Flow

/-- **Trajectories break into chains.**  The sequence `A n` of trajectories with bounded vector
field and drop has a subsequence that breaks, up to gauge, into moving trajectories `v i` from
`γ i` to `γ' i` through critical classes `g i`; away from the translations it stays near the
classes, and the drops of the functional add up. -/
theorem exists_breaking [Finite (CriticalClass P π)] {V E : ℝ} (hV : 0 ≤ V)
    {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hα : ∀ n, α n ∈ criticalSet P π) (hβ : ∀ n, β n ∈ criticalSet P π)
    (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n))
    (hAV : ∀ n t a x, ‖vectorField P π (A n t) a x‖ ≤ V)
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E)
    (hcompact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : IsFlowLine P π p q w),
        StrictMono ψ ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
          (∀ t a x, ‖vectorField P π (w t) a x‖ ≤ V) ∧
          TendstoLocallyUniformly
            (fun k t => GaugeSpace.point (A (φ (ψ k)) (τ (ψ k) + t)) ((hA _).1 _))
            (fun t => GaugeSpace.point (e := e) (w t) (h.1 t)) atTop) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (g : ℕ → SeparationQuotient (GaugeSpace e)) (γ γ' : ℕ → Form M)
      (τ : ℕ → ℕ → ℝ) (v : ℕ → ℝ → Form M),
      StrictMono φ ∧ (∀ i ≤ m, g i ∈ criticalPoints P π) ∧
      (∀ i < m, ∃ (hγ : γ i ∈ criticalSet P π) (hγ' : γ' i ∈ criticalSet P π)
        (h : IsFlowLine P π (γ i) (γ' i) (v i)),
        GaugeSpace.point (γ i) hγ.1 = g i ∧ GaugeSpace.point (γ' i) hγ'.1 = g (i + 1) ∧
        perturbedChernSimons P π (γ' i) < perturbedChernSimons P π (γ i) ∧
        TendstoLocallyUniformly
          (fun n t => GaugeSpace.point (A (φ n) (τ i n + t)) ((hA _).1 _))
          (fun t => GaugeSpace.point (e := e) (v i t) (h.1 t)) atTop) ∧
      (∀ i, i + 1 < m → Tendsto (fun n => τ (i + 1) n - τ i n) atTop atTop) ∧
      (∀ᶠ n in atTop, GaugeSpace.point (α (φ n)) (hα _).1 = g 0 ∧
        GaugeSpace.point (β (φ n)) (hβ _).1 = g m) ∧
      (∀ j < m, ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, ∀ t, (∀ i < j, τ i n + R ≤ t) →
        t ≤ τ j n - R → dist (GaugeSpace.point (A (φ n) t) ((hA _).1 _)) (g j) ≤ ε) ∧
      (∀ ε > 0, ∃ R, ∀ᶠ n in atTop, ∀ t, (∀ i < m, τ i n + R ≤ t) →
        dist (GaugeSpace.point (A (φ n) t) ((hA _).1 _)) (g m) ≤ ε) ∧
      Tendsto
        (fun n => perturbedChernSimons P π (α (φ n)) - perturbedChernSimons P π (β (φ n))) atTop
        (𝓝 (∑ i ∈ Finset.range m,
          (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i)))) := by
  classical
  let CS := perturbedChernSimons P π
  let γn : ℕ → ℝ → SeparationQuotient (GaugeSpace e) := fun n t =>
    GaugeSpace.point (A n t) ((hA n).1 t)
  let Lift : (ℝ → SeparationQuotient (GaugeSpace e)) → (ℝ → Form M) → Prop := fun u w =>
    ∃ p q, ∃ h : IsFlowLine P π p q w, p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
      (∀ t a x, ‖vectorField P π (w t) a x‖ ≤ V) ∧ ∀ t, u t = GaugeSpace.point (w t) (h.1 t)
  let N : Set (ℝ → SeparationQuotient (GaugeSpace e)) := {u | ∃ w, Lift u w}
  let lift : (ℝ → SeparationQuotient (GaugeSpace e)) → ℝ → Form M := fun u =>
    if h : u ∈ N then Classical.choose h else 0
  have hlift : ∀ u ∈ N, Lift u (lift u) := fun u hu => by
    simp only [lift, dif_pos hu]
    exact Classical.choose_spec hu
  let F : (ℝ → SeparationQuotient (GaugeSpace e)) → ℝ → ℝ → ℝ := fun u a b =>
    CS (lift u a) - CS (lift u b)
  let En : ℕ → ℝ → ℝ → ℝ := fun n a b => CS (A n a) - CS (A n b)
  obtain ⟨ħ, hħ, hquantum⟩ := exists_quantum_drop (P := P) (π := π)
  obtain ⟨r₁, hr₁, hdrop₁⟩ := exists_radius_abs_drop_sub_le P π hV (half_pos hħ)
  have hGfin := finite_criticalPoints (P := P) (π := π)
  obtain ⟨ρ₀, hρ₀, -, hsep⟩ := FloerAnalysis.exists_separation hGfin one_pos
  set ρ := min ρ₀ r₁
  have hρ : 0 < ρ := lt_min hρ₀ hr₁
  have hsep' : ∀ g ∈ criticalPoints P π, ∀ g' ∈ criticalPoints P π, dist g g' ≤ 2 * ρ → g = g' :=
    fun g hg g' hg' hd => hsep g hg g' hg' (hd.trans (by gcongr; exact min_le_left _ _))
  -- a stationary comparison path
  have hstay : ∀ ε > 0, ∃ r > 0, ∀ (S : Set ℝ) (n : ℕ) (g : SeparationQuotient (GaugeSpace e)),
      g ∈ criticalPoints P π → IsPreconnected S → (∀ t ∈ S, dist (γn n t) g ≤ r) →
        ∀ t ∈ S, ∀ t' ∈ S, |CS (A n t) - CS (A n t')| ≤ ε := by
    intro ε hε
    obtain ⟨r, hr, hd⟩ := exists_radius_abs_drop_sub_le P π hV hε
    refine ⟨r, hr, fun S n g hg hS hnear t ht t' ht' => ?_⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := hg
    have := hd S (A n) (fun _ => c) (hA n).1 (fun _ => hc.1) hS
      (continuous_perturbedChernSimons (hA n)).continuousOn continuousOn_const
      (fun s _ => hAV n s) (fun _ _ => norm_vectorField_le_of_mem_criticalSet hc hV) hnear
      t ht t' ht'
    simpa [CS] using this
  -- uniform comparison on a window
  have hwindow : ∀ (ι : ℕ → ℕ) (s : ℕ → ℝ) (u : ℝ → SeparationQuotient (GaugeSpace e)), u ∈ N →
      TendstoLocallyUniformly (fun k t => γn (ι k) (s k + t)) u atTop →
      ∀ a b, a ≤ b → ∀ ε > 0, ∀ᶠ k in atTop,
        |En (ι k) (s k + a) (s k + b) - F u a b| ≤ ε := by
    intro ι s u hu hconv a b hab ε hε
    obtain ⟨p, q, hw, -, -, hwV, hue⟩ := hlift u hu
    obtain ⟨r, hr, hd⟩ := exists_radius_abs_drop_sub_le P π hV hε
    have := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
      (hconv.tendstoLocallyUniformlyOn (s := Icc a b))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 this r hr] with k hk
    refine hd (Icc a b) (fun t => A (ι k) (s k + t)) (lift u) (fun t => (hA _).1 _) hw.1
      isPreconnected_Icc ((continuous_perturbedChernSimons (hA _)).comp
        (continuous_const.add continuous_id)).continuousOn
      (continuous_perturbedChernSimons hw).continuousOn (fun t _ => hAV _ _)
      (fun t _ => hwV t) (fun t ht => ?_) a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab)
    rw [← hue t, dist_comm]
    exact (hk t ht).le
  have hfam : FloerAnalysis.LimitFamily γn En N F (criticalPoints P π) E ρ :=
    { radius_pos := hρ
      finite := hGfin
      separated := hsep'
      continuous := fun n => continuous_point_flow (hA n)
      tendsto_atBot := fun n => ⟨_, ⟨⟨α n, hα n⟩, rfl⟩, tendsto_point_of_isExpSmall (hA n).1
        (hα n).1 (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (hA n).2.2.2.1⟩
      energy_nonneg := fun n a b hab => sub_nonneg.2 (antitone_perturbedChernSimons (hA n) hab)
      energy_add := fun n a b c _ _ => by simp only [En]; ring
      energy_le := fun n a b _ => by
        have h₁ := (perturbedChernSimons_mem_Icc (hA n) (hα n).1 (hβ n).1 a).2
        have h₂ := (perturbedChernSimons_mem_Icc (hA n) (hα n).1 (hβ n).1 b).1
        have := hE n
        simp only [En, CS]
        linarith
      compact := fun φ τ hφ => by
        obtain ⟨ψ, p, q, w, h, hψ, hp, hq, hwV, hconv⟩ := hcompact φ τ hφ
        have hu : (fun t => GaugeSpace.point (e := e) (w t) (h.1 t)) ∈ N :=
          ⟨w, p, q, h, hp, hq, hwV, fun _ => rfl⟩
        refine ⟨ψ, _, hψ, hu, hconv, fun a b c hab hc => ?_⟩
        filter_upwards [hwindow (φ ∘ ψ) (τ ∘ ψ) _ hu hconv a b hab _
          (half_pos (sub_pos.2 hc))] with k hk
        have := abs_le.1 hk
        simp only [Function.comp_apply] at this
        linarith
      ends := fun u hu => by
        obtain ⟨p, q, hw, hp, hq, -, hue⟩ := hlift u hu
        rw [funext hue]
        exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, _, ⟨⟨q, hq⟩, rfl⟩,
          tendsto_point_of_isExpSmall hw.1 hp.1 (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
            hw.2.2.2.1,
          tendsto_point_of_isExpSmall hw.1 hq.1 (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
            hw.2.2.2.2⟩
      trapped := fun u hu g hg hnear t => by
        obtain ⟨p, q, hw, hp, hq, hwV, hue⟩ := hlift u hu
        obtain ⟨⟨c, hc⟩, rfl⟩ := hg
        have hsmall : ∀ a b, CS (lift u a) - CS (lift u b) ≤ ħ / 2 := fun a b => by
          have := hdrop₁ univ (lift u) (fun _ => c) hw.1 (fun _ => hc.1) isPreconnected_univ
            (continuous_perturbedChernSimons hw).continuousOn continuousOn_const
            (fun s _ => hwV s) (fun _ _ => norm_vectorField_le_of_mem_criticalSet hc hV)
            (fun s _ => by rw [← hue s]; exact (hnear s).trans (min_le_right _ _))
            a trivial b trivial
          simpa [CS] using (abs_le.1 this).2
        have hpq : CS p - CS q ≤ ħ / 2 := le_of_tendsto
          ((tendsto_perturbedChernSimons_atBot hw hp.1).sub
            ((tendsto_perturbedChernSimons_atTop hw hq.1).comp tendsto_neg_atBot_atTop))
          (.of_forall fun a => hsmall a (-a))
        have heq : CS p = CS q := by
          refine le_antisymm (le_of_not_gt fun hlt => ?_)
            (perturbedChernSimons_le_of_isFlowLine hw hp.1 hq.1)
          linarith [hquantum p hp q hq hlt]
        have hconst : ∀ s, u s = GaugeSpace.point p hp.1 := fun s => by
          have key : ∀ (X : Form M) (hX : IsConnection X), X = p →
              GaugeSpace.point (e := e) X hX = GaugeSpace.point p hp.1 := by
            rintro X hX rfl; rfl
          rw [hue s]
          exact key _ _ (eq_left_of_perturbedChernSimons_eq hw hp.1 hq.1 heq s)
        rw [hconst t]
        exact hsep' _ ⟨⟨p, hp⟩, rfl⟩ _ ⟨⟨c, hc⟩, rfl⟩
          (by have h := hnear t; rw [hconst t] at h; exact h.trans (by linarith)) }
  obtain ⟨φ, m, g, τ, v, hφ, hchain, -, hgG, hbot, hlast⟩ := hfam.exists_chain (half_pos hħ) <| by
    intro u hu g₀ hne hbot
    obtain ⟨p, q, hw, hp, hq, -, hue⟩ := hlift u hu
    have hlt : CS q < CS p := by
      refine lt_of_le_of_ne (perturbedChernSimons_le_of_isFlowLine hw hp.1 hq.1) fun heq => ?_
      have key : ∀ (X : Form M) (hX : IsConnection X), X = p →
          GaugeSpace.point (e := e) X hX = GaugeSpace.point p hp.1 := by
        rintro X hX rfl; rfl
      have hconst : ∀ s, u s = GaugeSpace.point p hp.1 := fun s =>
        (hue s).trans (key _ _ (eq_left_of_perturbedChernSimons_eq hw hp.1 hq.1 heq.symm s))
      obtain ⟨t, ht⟩ := hne
      rw [funext hconst] at hbot
      exact ht ((hconst t).trans (tendsto_nhds_unique tendsto_const_nhds hbot))
    have ht : Tendsto (fun R => CS (lift u (-R)) - CS (lift u R)) atTop (𝓝 (CS p - CS q)) :=
      ((tendsto_perturbedChernSimons_atBot hw hp.1).comp tendsto_neg_atTop_atBot).sub
        (tendsto_perturbedChernSimons_atTop hw hq.1)
    obtain ⟨R, hR, hR0⟩ := ((ht.eventually (eventually_gt_nhds
      (show ħ / 2 < CS p - CS q by linarith [hquantum p hp q hq hlt]))).and
        (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨-R, R, by linarith, hR⟩
  let data : ℕ → Form M × Form M := fun i =>
    if h : v i ∈ N then ⟨(hlift _ h).choose, (hlift _ h).choose_spec.choose⟩ else 0
  have hdata : ∀ i, i < m → ∃ h : IsFlowLine P π (data i).1 (data i).2 (lift (v i)),
      (data i).1 ∈ criticalSet P π ∧ (data i).2 ∈ criticalSet P π ∧
        (∀ t a x, ‖vectorField P π (lift (v i) t) a x‖ ≤ V) ∧
        ∀ t, v i t = GaugeSpace.point (lift (v i) t) (h.1 t) := fun i hi => by
    simp only [data, dif_pos (hchain.mem i hi)]
    exact (hlift _ (hchain.mem i hi)).choose_spec.choose_spec
  have hmoving : ∀ i, i < m → CS (data i).2 < CS (data i).1 := fun i hi => by
    obtain ⟨h, hp, hq, -, hue⟩ := hdata i hi
    refine lt_of_le_of_ne (perturbedChernSimons_le_of_isFlowLine h hp.1 hq.1) fun heq => ?_
    have key : ∀ (X : Form M) (hX : IsConnection X), X = (data i).1 →
        GaugeSpace.point (e := e) X hX = GaugeSpace.point (data i).1 hp.1 := by
      rintro X hX rfl; rfl
    have hconst : ∀ s, v i s = GaugeSpace.point (data i).1 hp.1 := fun s =>
      (hue s).trans (key _ _ (eq_left_of_perturbedChernSimons_eq h hp.1 hq.1 heq.symm s))
    obtain ⟨t, ht⟩ := hchain.ne_const i hi
    refine ht ((hconst t).trans ?_)
    have := hchain.tendsto_atBot i hi
    rw [funext hconst] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  have hends : ∀ i (hi : i < m),
      GaugeSpace.point (data i).1 (hdata i hi).snd.1.1 = g i ∧
        GaugeSpace.point (data i).2 (hdata i hi).snd.2.1.1 = g (i + 1) := fun i hi => by
    obtain ⟨h, hp, hq, -, hue⟩ := hdata i hi
    have hb := hchain.tendsto_atBot i hi
    have ht := hchain.tendsto_atTop i hi
    rw [funext hue] at hb ht
    exact ⟨tendsto_nhds_unique (tendsto_point_of_isExpSmall h.1 hp.1 (Iic_mem_atBot 0)
        tendsto_abs_atBot_atTop h.2.2.2.1) hb,
      tendsto_nhds_unique (tendsto_point_of_isExpSmall h.1 hq.1 (Ici_mem_atTop 0)
        tendsto_abs_atTop_atTop h.2.2.2.2) ht⟩
  -- the drop before a translation
  let D : ℕ → ℝ := fun i => CS (data i).1 - CS (data i).2
  let S : ℕ → ℝ → ℝ := fun n t => CS (α (φ n)) - CS (A (φ n) t)
  have hafter : ∀ j, j < m →
      (∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ n in atTop,
        |S n (τ j n - R) - ∑ i ∈ Finset.range j, D i| ≤ ε) →
      ∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ n in atTop,
        |S n (τ j n + R) - ∑ i ∈ Finset.range (j + 1), D i| ≤ ε := by
    intro j hj hbefore ε hε
    obtain ⟨R₁, hR₁⟩ := hbefore (ε / 3) (by positivity)
    obtain ⟨h, hp, hq, -⟩ := hdata j hj
    have ht : Tendsto (fun R => CS (lift (v j) (-R)) - CS (lift (v j) R)) atTop (𝓝 (D j)) :=
      ((tendsto_perturbedChernSimons_atBot h hp.1).comp tendsto_neg_atTop_atBot).sub
        (tendsto_perturbedChernSimons_atTop h hq.1)
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 ht (ε / 3) (by positivity))
    refine ⟨max (max R₁ R₂) 0, fun R hR => ?_⟩
    simp only [max_le_iff, ge_iff_le] at hR
    filter_upwards [hR₁ R hR.1.1, hwindow φ (τ j) (v j) (hchain.mem j hj) (hchain.tendsto j hj)
      (-R) R (by linarith) (ε / 3) (by positivity)] with n hn hn'
    have h2 := hR₂ R hR.1.2
    rw [Real.dist_eq, abs_lt] at h2
    rw [abs_le] at hn hn' ⊢
    rw [Finset.sum_range_succ]
    simp only [En, F, S, ← sub_eq_add_neg] at hn hn' ⊢
    constructor <;> linarith
  have hbefore : ∀ j, j < m → ∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ n in atTop,
      |S n (τ j n - R) - ∑ i ∈ Finset.range j, D i| ≤ ε := by
    intro j
    induction j with
    | zero =>
      intro hj ε hε
      obtain ⟨r, hr, hd⟩ := hstay ε hε
      obtain ⟨R₀, hR₀⟩ := hchain.near 0 hj r hr
      refine ⟨R₀, fun R hR => ?_⟩
      filter_upwards [hR₀] with n hn
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      refine le_of_tendsto (((tendsto_perturbedChernSimons_atBot (hA _) (hα _).1).sub_const
        _).abs) (eventually_atBot.2 ⟨τ 0 n - R, fun t ht => ?_⟩)
      exact hd (Iic (τ 0 n - R)) (φ n) (g 0) (hgG 0 (Nat.zero_le _)) isPreconnected_Iic
        (fun s hs => hn s (fun i hi => absurd hi (Nat.not_lt_zero i))
          (by linarith [show s ≤ τ 0 n - R from hs]))
        t ht _ self_mem_Iic
    | succ j ih =>
      intro hj ε hε
      obtain ⟨R₁, hR₁⟩ := hafter j (by omega) (ih (by omega)) (ε / 2) (half_pos hε)
      obtain ⟨r, hr, hd⟩ := hstay (ε / 2) (half_pos hε)
      obtain ⟨R₂, hR₂⟩ := hchain.near (j + 1) hj r hr
      refine ⟨max R₁ R₂, fun R hR => ?_⟩
      simp only [max_le_iff, ge_iff_le] at hR
      have hord : ∀ᶠ n in atTop, ∀ i ∈ Iio j, τ i n ≤ τ j n :=
        (Set.finite_Iio j).eventually_all.2 fun i hi => by
          simpa using hchain.eventually_add_le hi (by omega) 0
      filter_upwards [hR₁ R hR.1, hR₂, hord,
        hchain.eventually_add_le (Nat.lt_succ_self j) hj (2 * R)] with n hn hn' hno hno'
      have hmem : τ j n + R ∈ Icc (τ j n + R) (τ (j + 1) n - R) := ⟨le_rfl, by linarith⟩
      have hmem' : τ (j + 1) n - R ∈ Icc (τ j n + R) (τ (j + 1) n - R) := ⟨by linarith, le_rfl⟩
      have h3 := hd _ (φ n) (g (j + 1)) (hgG _ hj.le) isPreconnected_Icc
        (fun s hs => hn' s (fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
          · linarith [hno i hi', hs.1]
          · linarith [hs.1]) (by linarith [hs.2]))
        _ hmem _ hmem'
      rw [abs_le] at hn h3 ⊢
      simp only [S] at hn ⊢
      constructor <;> linarith
  have htotal : Tendsto (fun n => CS (α (φ n)) - CS (β (φ n))) atTop
      (𝓝 (∑ i ∈ Finset.range m, D i)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨r, hr, hd⟩ := hstay (ε / 4) (by positivity)
    obtain ⟨R₁, hR₁⟩ := hlast r hr
    have htail : ∀ n t₀, (∀ t ≥ t₀, dist (γn (φ n) t) (g m) ≤ r) →
        |CS (A (φ n) t₀) - CS (β (φ n))| ≤ ε / 4 := fun n t₀ hn =>
      le_of_tendsto ((tendsto_const_nhds.sub
        (tendsto_perturbedChernSimons_atTop (hA (φ n)) (hβ _).1)).abs)
        (eventually_atTop.2 ⟨t₀, fun t ht => hd (Ici t₀) (φ n) (g m) (hgG m le_rfl)
          isPreconnected_Ici hn t₀ self_mem_Ici t ht⟩)
    simp only [Real.dist_eq]
    cases m with
    | zero =>
      filter_upwards [hR₁] with n hn
      have h1 : |CS (α (φ n)) - CS (β (φ n))| ≤ ε / 4 :=
        le_of_tendsto (((tendsto_perturbedChernSimons_atBot (hA (φ n)) (hα _).1).sub_const
          _).abs) (.of_forall fun t => htail n t fun s _ => hn s fun i hi => absurd hi (by omega))
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      linarith
    | succ l =>
      obtain ⟨R₀, hR₀⟩ := hafter l l.lt_succ_self (hbefore l l.lt_succ_self) (ε / 4) (by positivity)
      have hord : ∀ᶠ n in atTop, ∀ i ∈ Iio l, τ i n ≤ τ l n :=
        (Set.finite_Iio l).eventually_all.2 fun i hi => by
          simpa using hchain.eventually_add_le hi l.lt_succ_self 0
      filter_upwards [hR₀ (max R₀ R₁) (le_max_left _ _), hR₁, hord] with n hn hn' hno
      have h3 := htail n (τ l n + max R₀ R₁) fun s hs => hn' s fun i hi => by
        have := le_max_right R₀ R₁
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · linarith [hno i hi']
        · linarith
      rw [abs_le] at hn h3
      rw [abs_lt]
      simp only [S] at hn
      constructor <;> linarith
  refine ⟨φ, m, g, fun i => (data i).1, fun i => (data i).2, τ, fun i => lift (v i), hφ, hgG,
    fun i hi => ?_, hchain.gap, ?_, hchain.near, hlast, htotal⟩
  · obtain ⟨h, hp, hq, -, hue⟩ := hdata i hi
    refine ⟨hp, hq, h, (hends i hi).1, (hends i hi).2, hmoving i hi, ?_⟩
    rw [← funext hue]
    exact hchain.tendsto i hi
  · obtain ⟨R, hR⟩ := hlast ρ hρ
    filter_upwards [hR] with n hn
    refine ⟨tendsto_nhds_unique (tendsto_point_of_isExpSmall (hA _).1 (hα _).1 (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop (hA _).2.2.2.1) (hbot n), ?_⟩
    refine hsep' _ ⟨⟨_, hβ _⟩, rfl⟩ _ (hgG m le_rfl) ?_
    have hev : ∀ᶠ t in atTop, ∀ i ∈ Iio m, τ i n + R ≤ t :=
      (Set.finite_Iio m).eventually_all.2 fun i _ => eventually_ge_atTop _
    have : dist (GaugeSpace.point (e := e) (β (φ n)) (hβ _).1) (g m) ≤ ρ :=
      le_of_tendsto ((tendsto_point_of_isExpSmall (hA _).1 (hβ _).1 (Ici_mem_atTop 0)
        tendsto_abs_atTop_atTop (hA _).2.2.2.2).dist tendsto_const_nhds)
        (hev.mono fun t ht => hn t ht)
    linarith

end FarTopology.InstantonClosed

end
