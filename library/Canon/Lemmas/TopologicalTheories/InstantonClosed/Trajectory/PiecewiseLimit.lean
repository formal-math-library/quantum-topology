/-
Limits, up to gauge, of solutions of the flow equation off finitely many bad times.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.LostEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SingularTimeGauge

/-!
# Limits off the bad times

Let the flows of fields `X n` be downwards for a perturbed Chern-Simons functional up to common
constants, as are the vector field of the functional and the field of interpolating data, and let
`X` be a flow field.  Let paths that eventually solve the equations of the `X n` on each interval
of times have bounded energy, velocity bounded on compact sets of times off finitely many bad
times, and energy `ε` concentrating at each bad time.  Assume that off the bad times they
subconverge in time independent gauges to solutions for `X`, and that such a limit continues
across a bad time up to gauge.  Then one solution is the limit in a gauge on each interval free of
bad times, and the drop of the functional tends to that of the limit plus a positive integer for
each bad time in between.

## Main results

* `FarTopology.InstantonClosed.IsDescentFamily`: the fields `X n`; that of a perturbation is
  one.
* `FarTopology.InstantonClosed.IsFieldSolutionOn`, `FarTopology.InstantonClosed.IsSolutionOn`:
  solutions on a set of times.
* `FarTopology.InstantonClosed.ConvergesInGauge`: convergence in time independent gauges.
* `FarTopology.InstantonClosed.HasFieldJetBounds`,
  `FarTopology.InstantonClosed.HasUniformJetBounds`: jet bounds from a bound of the velocity,
  for one field and uniformly for a family.
* `FarTopology.InstantonClosed.HasLocalLimits`,
  `FarTopology.InstantonClosed.HasContinuationsAlong`: limits on intervals of bounded velocity,
  and across a bad time.
* `FarTopology.InstantonClosed.exists_piecewise_limit`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℕ → ℝ → Form M} {w v : ℝ → Form M} {g : ℕ → M → ℍ[ℝ]} {U V : Set ℝ}

variable (e) in
/-- The paths `A n`, transformed by time independent gauge transformations `g n`, converge to `w`
on `U` with all derivatives, uniformly on compact sets of times. -/
def ConvergesInGauge (A : ℕ → ℝ → Form M) (g : ℕ → M → ℍ[ℝ]) (w : ℝ → Form M) (U : Set ℝ) :
    Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ k l i, TendstoUniformlyOn
    (fun n (p : ℝ × M) => e.iteratedDeriv l
      (formVelocity^[k] (fun t => gaugeTransform e (g n) (A n t)) p.1 i) p.2)
    (fun p => e.iteratedDeriv l (formVelocity^[k] w p.1 i) p.2) atTop (K ×ˢ univ)

theorem ConvergesInGauge.mono (h : ConvergesInGauge e A g w U) (hV : V ⊆ U) :
    ConvergesInGauge e A g w V := fun K hK => h K (hK.trans hV)

theorem ConvergesInGauge.comp (h : ConvergesInGauge e A g w U) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergesInGauge e (fun n => A (φ n)) (fun n => g (φ n)) w U :=
  fun K hK hc k l i u hu => hφ.tendsto_atTop.eventually (h K hK hc k l i u hu)

theorem ConvergesInGauge.tendstoUniformly (h : ConvergesInGauge e A g w U) {t : ℝ} (ht : t ∈ U)
    (i : Fin 3) :
    TendstoUniformly (fun n => gaugeTransform e (g n) (A n t) i) (w t i) atTop := fun u hu => by
  filter_upwards [h {t} (singleton_subset_iff.2 ht) isCompact_singleton 0 [] i u hu] with n hn x
  exact hn (t, x) ⟨mem_singleton t, mem_univ x⟩

theorem ConvergesInGauge.congr_limit (h : ConvergesInGauge e A g w U) (hV : IsOpen V)
    (hUV : U ⊆ V)
    (heq : EqOn v w V) : ConvergesInGauge e A g v U := fun K hK hc k l i => by
  refine (h K hK hc k l i).congr_right fun p hp => ?_
  have : ∀ᶠ s in 𝓝 p.1, v s = w s := mem_of_superset (hV.mem_nhds (hUV (hK hp.1))) heq
  simp only [(eventually_formVelocity_iterate_eq this k).self_of_nhds]

variable [MeasurableSpace M] [BorelSpace M]

section Notions

/-- A smooth solution of the flow equation of a field on a set of times. -/
structure IsFieldSolutionOn (X : ℝ → Form M → Form M) (w : ℝ → Form M) (U : Set ℝ) : Prop where
  /-- The path is smooth in time and point. -/
  smooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun p : ℝ × M => w p.1 i p.2) (U ×ˢ univ)
  /-- Its values are connections. -/
  isConnection : ∀ t ∈ U, IsConnection (w t)
  /-- It solves the flow equation. -/
  flow : ∀ t ∈ U, formVelocity w t = X t (w t)

variable (P : PerturbationFamily e) (π : P.Element)

/-- A smooth solution of the flow equation of a perturbation on a set of times. -/
abbrev IsSolutionOn (w : ℝ → Form M) (U : Set ℝ) : Prop :=
  IsFieldSolutionOn (fun _ => vectorField P π) w U

/-- Fields which are, up to common constants, downwards for the perturbed functional: a bound of
one bounds the vector field of the functional, and along its solutions the drop and the energy
bound each other up to a multiple of the length of time. -/
structure IsDescentFamily {ι : Type*} (X : ι → ℝ → Form M → Form M) : Prop where
  /-- A bound of a field bounds the vector field of the functional. -/
  bound : ∀ V : ℝ, ∃ V' : ℝ, ∀ n t B, IsConnection B → (∀ i x, ‖X n t B i x‖ ≤ V) →
    ∀ i x, ‖vectorField P π B i x‖ ≤ V'
  /-- The drop along a solution and its energy bound each other. -/
  energy : ∃ κ > 0, ∃ C ≥ (0 : ℝ), ∀ n (A : ℝ → Form M), IsSmoothPath A →
    (∀ t, IsConnection (A t)) →
    ∀ a b, a ≤ b → (∀ t ∈ Icc a b, formVelocity A t = X n t (A t)) →
      κ * (∫ t in Icc a b, l2Inner e (formVelocity A t) (formVelocity A t)) ≤
          perturbedChernSimons P π (A a) - perturbedChernSimons P π (A b) + C * (b - a) ∧
        perturbedChernSimons P π (A a) - perturbedChernSimons P π (A b) ≤
          C * ((∫ t in Icc a b, l2Inner e (formVelocity A t) (formVelocity A t)) + (b - a))

end Notions

variable {P : PerturbationFamily e} {π : P.Element} {X : ℝ → Form M → Form M}
  {Xs : ℕ → ℝ → Form M → Form M}

/-- Members of a family of descent fields are one. -/
theorem IsDescentFamily.comp {ι κ : Type*} {Y : ι → ℝ → Form M → Form M}
    (h : IsDescentFamily P π Y) (φ : κ → ι) : IsDescentFamily P π fun n => Y (φ n) where
  bound V := (h.bound V).imp fun _ hV n => hV (φ n)
  energy := by
    obtain ⟨κ, hκ, C, hC, he⟩ := h.energy
    exact ⟨κ, hκ, C, hC, fun n => he (φ n)⟩

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem IsFieldSolutionOn.mono (hw : IsFieldSolutionOn X w U) (h : V ⊆ U) :
    IsFieldSolutionOn X w V :=
  ⟨fun i => (hw.smooth i).mono (prod_mono_left h), fun t ht => hw.isConnection t (h ht),
    fun t ht => hw.flow t (h ht)⟩

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- A path which near each time of an open set agrees with a solution is a solution there. -/
theorem isSolutionOn_of_locally (h : ∀ t ∈ U, ∃ (O : Set ℝ) (v : ℝ → Form M),
    IsOpen O ∧ t ∈ O ∧ IsFieldSolutionOn X v O ∧ EqOn w v O) : IsFieldSolutionOn X w U := by
  refine ⟨fun i p hp => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨O, v, hO, htO, hv, heq⟩ := h p.1 hp.1
    refine ((((hv.smooth i).contMDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨htO, hp.2⟩))
      |>.congr_of_eventuallyEq ?_)).contMDiffWithinAt
    filter_upwards [(hO.prod isOpen_univ).mem_nhds ⟨htO, hp.2⟩] with q hq
    rw [heq hq.1]
  · obtain ⟨O, v, hO, htO, hv, heq⟩ := h t ht
    rw [heq htO]
    exact hv.isConnection t htO
  · obtain ⟨O, v, hO, htO, hv, heq⟩ := h t ht
    rw [heq htO, ← hv.flow t htO]
    exact funext fun i => funext fun x => Filter.EventuallyEq.deriv_eq
      (mem_of_superset (hO.mem_nhds htO) fun s hs => by simp only [mem_ofPred_eq, heq hs])

omit [MeasurableSpace M] [BorelSpace M] in
/-- A time independent gauge transformation carries solutions to solutions. -/
theorem IsFieldSolutionOn.gauge (hX : IsFlowField e X) (hw : IsFieldSolutionOn X w U)
    (hU : IsOpen U) {c : M → ℍ[ℝ]} (hc : c ∈ gaugeGroup M) :
    IsFieldSolutionOn X (fun t => InstantonFloer.Closed.gaugeTransform e c (w t)) U :=
  ⟨contMDiffOn_gaugeTransform e hw.smooth hc,
    fun t ht => isConnection_gaugeTransform e hc (hw.isConnection t ht),
    fun _ ht => formVelocity_gaugeTransform_eq_field hX hU hw.smooth hw.isConnection hw.flow hc ht⟩

theorem IsSolutionOn.gaugeTransform [CompactSpace M] [T2Space M] (hw : IsSolutionOn P π w U)
    (hU : IsOpen U) {c : M → ℍ[ℝ]} (hc : c ∈ gaugeGroup M) :
    IsSolutionOn P π (fun t => InstantonFloer.Closed.gaugeTransform e c (w t)) U :=
  hw.gauge (isFlowField_vectorField P π) hU hc

variable [CompactSpace M] [T2Space M]

variable (P π) in
/-- The vector field of the perturbed functional is downwards for it. -/
theorem isDescentFamily_vectorField {ι : Type*} :
    IsDescentFamily P π fun (_ : ι) (_ : ℝ) => vectorField P π where
  bound V := ⟨V, fun _ _ _ _ h => h⟩
  energy := by
    have hπ : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
    refine ⟨1 / (2 * Real.pi ^ 2), by positivity, 1 / (2 * Real.pi ^ 2), by positivity,
      fun _ A hA hA' a b hab hflow => ?_⟩
    rw [integral_Icc_energy hA hA' hab hflow, ← mul_assoc, one_div_mul_cancel hπ.ne', one_mul,
      mul_add, ← mul_assoc, one_div_mul_cancel hπ.ne', one_mul]
    have : 0 ≤ 1 / (2 * Real.pi ^ 2) * (b - a) := mul_nonneg (by positivity) (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- **The drop between two times in the gaps.**  If solutions converge at two times in gauges,
their drop plus the difference of the degrees tends to the drop of the limit. -/
theorem tendsto_drop_add_gaugeDegree (hX : IsDescentFamily P π Xs) {B B' : Form M} {a b : ℝ}
    {h : ℕ → M → ℍ[ℝ]}
    (hA' : ∀ n t, IsConnection (A n t))
    (hflow : ∀ a b, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (A n) t = Xs n t (A n t))
    (hV : ∀ t ∈ ({a, b} : Set ℝ), ∃ C, ∀ᶠ n in atTop, ∀ i x, ‖formVelocity (A n) t i x‖ ≤ C)
    (hB : IsConnection B) (hB' : IsConnection B')
    (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    (ha : ∀ i, TendstoUniformly (fun n => gaugeTransform e (g n) (A n a) i) (B i) atTop)
    (hb : ∀ i, TendstoUniformly (fun n => gaugeTransform e (h n) (A n b) i) (B' i) atTop) :
    Tendsto (fun n => perturbedChernSimons P π (A n a) - perturbedChernSimons P π (A n b) +
        (gaugeDegree e (g n) - gaugeDegree e (h n))) atTop
      (𝓝 (perturbedChernSimons P π B - perturbedChernSimons P π B')) := by
  obtain ⟨C, hC⟩ := hV a (Or.inl rfl)
  obtain ⟨C', hC'⟩ := hV b (Or.inr rfl)
  obtain ⟨W, hW⟩ := hX.bound C
  obtain ⟨W', hW'⟩ := hX.bound C'
  refine ((tendsto_perturbedChernSimons_add_gaugeDegree P π (fun n => hA' n a) hB hg
    (V := W) (by
      filter_upwards [hC, hflow a a] with n hn hf using
        hW n a _ (hA' n a) (by rwa [← hf a ⟨le_rfl, le_rfl⟩])) ha).sub
    (tendsto_perturbedChernSimons_add_gaugeDegree P π (fun n => hA' n b) hB' hh
    (V := W') (by
      filter_upwards [hC', hflow b b] with n hn hf using
        hW' n b _ (hA' n b) (by rwa [← hf b ⟨le_rfl, le_rfl⟩]))
      hb)).congr fun n => ?_
  ring

/-- The value of the functional is continuous along a solution on an interval. -/
theorem IsFieldSolutionOn.tendsto_drop_zero {a b m : ℝ} {B : ℝ → Form M}
    (hB : IsFieldSolutionOn X B (Ioo a b)) (hm : m ∈ Ioo a b) :
    ∃ s : ℝ → ℝ, (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < s r ∧ m - s r ∈ Ioo a b ∧ m + s r ∈ Ioo a b) ∧
      Tendsto s (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r => perturbedChernSimons P π (B (m - s r)) -
        perturbedChernSimons P π (B (m + s r))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η, hη, hηab⟩ : ∃ η > 0, ∀ x : ℝ, |x| ≤ η → m + x ∈ Ioo a b := by
    refine ⟨min (m - a) (b - m) / 2, ?_, fun x hx => ?_⟩
    · have := lt_min (sub_pos.2 hm.1) (sub_pos.2 hm.2); positivity
    · have := lt_min (sub_pos.2 hm.1) (sub_pos.2 hm.2)
      constructor <;> linarith [abs_le.1 hx, min_le_left (m - a) (b - m),
        min_le_right (m - a) (b - m)]
  set ρ : ℝ → ℝ := fun r => m + η * Real.sin (r / η) with hρ
  have hρI : ∀ r, ρ r ∈ Ioo a b := fun r => hηab _ (by
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (Real.abs_sin_le_one _))
  have hρd : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _)))
  have hp : IsSmoothPath fun r => B (ρ r) := fun i =>
    (hB.smooth i).comp_contMDiff ((hρd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      fun q => ⟨hρI q.1, mem_univ _⟩
  have hc : Continuous fun r => perturbedChernSimons P π (B (ρ r)) :=
    continuous_iff_continuousAt.2 fun r => (hasDerivAt_perturbedChernSimons (P := P) (π := π) hp
      (fun t => hB.isConnection _ (hρI t)) r).continuousAt
  refine ⟨fun r => η * Real.sin (r / η), ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (mul_pos hη Real.pi_pos)] with r hr
    refine ⟨mul_pos hη (Real.sin_pos_of_pos_of_lt_pi (div_pos hr.1 hη) ?_), ?_, hρI r⟩
    · rw [div_lt_iff₀ hη, mul_comm]; exact hr.2
    · have h := hρI (-r)
      simpa [hρ, neg_div, ← sub_eq_add_neg] using h
  · have h : Continuous fun r : ℝ => η * Real.sin (r / η) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h := ((hc.comp continuous_neg).sub hc).continuousWithinAt (s := Ioi 0) (x := 0)
    simpa [ContinuousWithinAt, hρ, Function.comp_def, Pi.sub_def, neg_div, ← sub_eq_add_neg]
      using h

/-- **Across a bad time a positive integer is lost.**  Let solutions of bounded energy converge on
either side of `m` in gauges to gauge transforms of one solution, and let energy concentrate at
`m`.  Along a subsequence their drop across `m` tends to that of the solution plus a positive
integer. -/
theorem exists_lost_drop (hX : IsDescentFamily P π Xs) {a b m E ε : ℝ} {B : ℝ → Form M}
    {h : ℕ → M → ℍ[ℝ]}
    {c d : M → ℍ[ℝ]} (hA : ∀ n, IsSmoothPath (A n)) (hA' : ∀ n t, IsConnection (A n t))
    (hflow : ∀ a b, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (A n) t = Xs n t (A n t))
    (hE : ∀ a b, a ≤ b → ∀ᶠ n in atTop,
      ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    (hm : m ∈ Ioo a b) (hB : IsFieldSolutionOn X B (Ioo a b))
    (hV : ∀ t ∈ Ioo a b, t ≠ m → ∃ C, ∀ᶠ n in atTop, ∀ i x, ‖formVelocity (A n) t i x‖ ≤ C)
    (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M) (hc : c ∈ gaugeGroup M)
    (hd : d ∈ gaugeGroup M)
    (hl : ∀ t ∈ Ioo a m, ∀ i, TendstoUniformly (fun n => gaugeTransform e (g n) (A n t) i)
      (gaugeTransform e c (B t) i) atTop)
    (hr : ∀ t ∈ Ioo m b, ∀ i, TendstoUniformly (fun n => gaugeTransform e (h n) (A n t) i)
      (gaugeTransform e d (B t) i) atTop)
    (hε : 0 < ε) (hconc : ∀ δ > 0, ∀ᶠ n in atTop,
      ε ≤ ∫ t in Icc (m - δ) (m + δ), l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ p ∈ Ioo a m, ∀ q ∈ Ioo m b,
      Tendsto (fun n => perturbedChernSimons P π (A (φ n) p) -
          perturbedChernSimons P π (A (φ n) q)) atTop
        (𝓝 (perturbedChernSimons P π (B p) - perturbedChernSimons P π (B q) + k)) := by
  set D : ℕ → ℝ → ℝ → ℝ := fun n p q =>
    perturbedChernSimons P π (A n p) - perturbedChernSimons P π (A n q) with hD
  obtain ⟨κ, hκ, C₀, hC₀, hκC⟩ := hX.energy
  have henergy : ∀ p q, p ≤ q → ∀ᶠ n in atTop,
      κ * (∫ t in Icc p q, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) ≤
          D n p q + C₀ * (q - p) ∧
        D n p q ≤ C₀ * ((∫ t in Icc p q, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) +
          (q - p)) := fun p q hpq =>
    (hflow p q).mono fun n hn => hκC n (A n) (hA n) (hA' n) p q hpq hn
  choose i hi using fun n => exists_int_gaugeDegree_eq e (hg n)
  choose j hj using fun n => exists_int_gaugeDegree_eq e (hh n)
  obtain ⟨ic, hic⟩ := exists_int_gaugeDegree_eq e hc
  obtain ⟨id', hid⟩ := exists_int_gaugeDegree_eq e hd
  have hgap : ∀ p ∈ Ioo a m, ∀ q ∈ Ioo m b, Tendsto (fun n => D n p q + ((i n : ℝ) - j n)) atTop
      (𝓝 (perturbedChernSimons P π (B p) - perturbedChernSimons P π (B q) +
        ((ic : ℝ) - id'))) := fun p hp q hq => by
    have hpI : p ∈ Ioo a b := ⟨hp.1, hp.2.trans hm.2⟩
    have hqI : q ∈ Ioo a b := ⟨hm.1.trans hq.1, hq.2⟩
    have hBp := hB.isConnection p hpI
    have hBq := hB.isConnection q hqI
    have ht := tendsto_drop_add_gaugeDegree hX hA' hflow
      (fun t ht => by
        rcases ht with rfl | rfl
        exacts [hV _ hpI hp.2.ne, hV _ hqI hq.1.ne'])
      (isConnection_gaugeTransform e hc hBp) (isConnection_gaugeTransform e hd hBq) hg hh
      (hl p hp) (hr q hq)
    rw [perturbedChernSimons_gaugeTransform P π hBp hc,
      perturbedChernSimons_gaugeTransform P π hBq hd, hic, hid] at ht
    simp only [hi, hj] at ht
    convert ht using 2; ring
  obtain ⟨p₀, hp₀⟩ := exists_between hm.1
  obtain ⟨q₀, hq₀⟩ := exists_between hm.2
  have hpq : p₀ ≤ q₀ := hp₀.2.le.trans hq₀.1.le
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    (isCompact_Icc (a := -(C₀ * (q₀ - p₀))) (b := C₀ * (E + (q₀ - p₀)))).tendsto_subseq'
    (x := fun n => D n p₀ q₀) (Eventually.frequently (by
      filter_upwards [hE p₀ q₀ hpq, henergy p₀ q₀ hpq] with n h1 hn
      have h0 : 0 ≤ ∫ t in Icc p₀ q₀, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) :=
        setIntegral_nonneg measurableSet_Icc fun t _ => l2Inner_self_nonneg _
      exact ⟨by linarith [hn.1, mul_nonneg hκ.le h0],
        hn.2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)⟩))
  have hdeg := ((hgap p₀ hp₀ q₀ hq₀).comp hφ.tendsto_atTop).sub hL
  simp only [Function.comp_def, add_sub_cancel_left] at hdeg
  obtain ⟨J, hJ⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hdeg
    (.of_forall fun n => ⟨i (φ n) - j (φ n), by push_cast; rfl⟩)
  have hlim : ∀ p ∈ Ioo a m, ∀ q ∈ Ioo m b, Tendsto (fun n => D (φ n) p q) atTop
      (𝓝 (perturbedChernSimons P π (B p) - perturbedChernSimons P π (B q) +
        ((ic - id' - J : ℤ) : ℝ))) := fun p hp q hq => by
    have h := ((hgap p hp q hq).comp hφ.tendsto_atTop).sub hdeg
    simp only [Function.comp_def, add_sub_cancel_right, ← hJ] at h
    push_cast
    convert h using 2; ring
  -- energy concentrates, so the integer is positive
  have hpos : (0 : ℝ) < ((ic - id' - J : ℤ) : ℝ) := by
    obtain ⟨s, hs, hs', hs0⟩ := hB.tendsto_drop_zero (P := P) (π := π) hm
    have hle := ge_of_tendsto ((hs0.add_const ((ic - id' - J : ℤ) : ℝ)).add
      (hs'.const_mul (2 * C₀))) (b := κ * ε) (by
        filter_upwards [hs] with r hr
        refine ge_of_tendsto ((hlim (m - s r) ⟨hr.2.1.1, by linarith [hr.1]⟩ (m + s r)
          ⟨by linarith [hr.1], hr.2.2.2⟩).add_const (2 * C₀ * s r)) ?_
        filter_upwards [hφ.tendsto_atTop.eventually (hconc (s r) hr.1), hφ.tendsto_atTop.eventually
          (henergy (m - s r) (m + s r) (by linarith [hr.1]))] with n hn hen
        linarith [hen.1, mul_le_mul_of_nonneg_left hn hκ.le])
    rw [zero_add, mul_zero, add_zero] at hle
    exact lt_of_lt_of_le (mul_pos hκ hε) hle
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (le_of_lt (by exact_mod_cast hpos : (0 : ℤ) < ic - id' - J))
  have hk' : (k : ℝ) = ((ic - id' - J : ℤ) : ℝ) := by exact_mod_cast hk.symm
  refine ⟨φ, hφ, k, ?_, fun p hp q hq => by rw [hk']; exact hlim p hp q hq⟩
  rw [← hk', Nat.cast_pos] at hpos
  exact hpos

variable (e) in
/-- For the fields of a family solutions of bounded velocity have, on windows shrunk by a margin,
all derivatives bounded in one time independent gauge, by bounds which serve the whole family. -/
def HasUniformJetBounds {ι : Type*} (Y : ι → ℝ → Form M → Form M) : Prop :=
  ∀ V L, ∀ δ > 0, ∃ B : ℕ → List (Fin 3) → ℝ, ∀ (n : ι) (A : ℝ → Form M), IsSmoothPath A →
    (∀ t, IsConnection (A t)) → ∀ a b, b - a ≤ L →
    (∀ t ∈ Icc a b, formVelocity A t = Y n t (A t)) →
    (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity A t i x‖ ≤ V) →
    ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ j w i x, ‖e.iteratedDeriv w
      (formVelocity^[j] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ B j w

variable (e) (X) in
/-- On windows shrunk by a margin, solutions of bounded velocity have all derivatives bounded in
one time independent gauge, by bounds that depend on the velocity, the length and the margin. -/
def HasFieldJetBounds : Prop :=
  ∀ V L, ∀ δ > 0, ∃ B : ℕ → List (Fin 3) → ℝ, ∀ A : ℝ → Form M, IsSmoothPath A →
    (∀ t, IsConnection (A t)) → ∀ a b, b - a ≤ L →
    (∀ t ∈ Icc a b, formVelocity A t = X t (A t)) →
    (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity A t i x‖ ≤ V) →
    ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ j w i x, ‖e.iteratedDeriv w
      (formVelocity^[j] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ B j w

variable (P π) in
/-- The jet bounds of solutions of the flow equation of a perturbation. -/
abbrev HasJetBounds : Prop :=
  HasFieldJetBounds e fun _ => vectorField P π

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Jet bounds of one field serve the constant family. -/
theorem HasFieldJetBounds.uniform {ι : Type*} (h : HasFieldJetBounds e X) :
    HasUniformJetBounds e fun _ : ι => X :=
  fun V L δ hδ => (h V L δ hδ).imp fun _ hB _ => hB

variable (e) in
/-- Paths that eventually solve the equations of the fields `Xs n` on intervals, with velocity
eventually bounded on compact subsets of an open interval of times, subconverge there in time
independent gauges to solutions for `X`. -/
def HasLocalLimits (Xs : ℕ → ℝ → Form M → Form M) (X : ℝ → Form M → Form M) : Prop :=
  ∀ A : ℕ → ℝ → Form M, (∀ n, IsSmoothPath (A n)) →
    (∀ n t, IsConnection (A n t)) →
    (∀ a b, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (A n) t = Xs n t (A n t)) →
    ∀ U : Set ℝ, IsOpen U → U.OrdConnected → U.Nonempty →
    (∀ K ⊆ U, IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖formVelocity (A n) t i x‖ ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧
      ∃ w, IsFieldSolutionOn X w U ∧ ConvergesInGauge e (fun n => A (φ n)) g w U

variable (e) in
/-- Limits for `X` in gauges on either side of a time, of solutions of the fields `Xs n` of
bounded energy, continue across the time as one solution up to gauge. -/
def HasContinuationsAlong (Xs : ℕ → ℝ → Form M → Form M) (X : ℝ → Form M → Form M) :
    Prop :=
  ∀ A : ℕ → ℝ → Form M, (∀ n, IsSmoothPath (A n)) → (∀ n t, IsConnection (A n t)) →
    ∀ (a m b E : ℝ), a < m → m < b →
    (∀ n, ∀ t ∈ Icc a b, formVelocity (A n) t = Xs n t (A n t)) →
    (∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E) →
    (∀ K ⊆ Ioo a b \ {m}, IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖formVelocity (A n) t i x‖ ≤ C) →
    ∀ g h : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) → (∀ n, h n ∈ gaugeGroup M) →
    ∀ wl wr, IsFieldSolutionOn X wl (Ioo a m) → IsFieldSolutionOn X wr (Ioo m b) →
    ConvergesInGauge e A g wl (Ioo a m) → ConvergesInGauge e A h wr (Ioo m b) →
    ∃ u ∈ gaugeGroup M, ∃ B, IsFieldSolutionOn X B (Ioo a b) ∧ (∀ t ∈ Ioo a m, B t = wl t) ∧
      ∀ t ∈ Ioo m b, gaugeTransform e u (B t) = wr t

variable (e) (X) in
/-- Limits in gauges on either side of a time, of solutions of bounded energy, continue across the
time as one solution up to gauge. -/
def HasFieldContinuations : Prop :=
  HasContinuationsAlong e (fun _ => X) X

variable (P π) in
/-- Continuations of solutions of the flow equation of a perturbation. -/
abbrev HasContinuations : Prop :=
  HasFieldContinuations e fun _ => vectorField P π

/-- The solution `w` is a limit of the paths in the gauges `g a` on each interval `[a, b]` free of
the bad times `S`, after the transformation `u a`, and `l` is the drop lost at the bad times. -/
structure IsPiecewiseLimit (P : PerturbationFamily e) (π : P.Element)
    (X : ℝ → Form M → Form M) (A : ℕ → ℝ → Form M)
    (w : ℝ → Form M) (g : ℝ → ℕ → M → ℍ[ℝ]) (u : ℝ → M → ℍ[ℝ]) (l : ℝ → ℕ) (S : Finset ℝ)
    (U : Set ℝ) : Prop where
  /-- The limit is a solution, also at the bad times. -/
  isSolutionOn : IsFieldSolutionOn X w U
  /-- The gauges are gauge transformations. -/
  mem_gaugeGroup : ∀ a n, g a n ∈ gaugeGroup M
  /-- The transformations of the limit are gauge transformations. -/
  mem_gaugeGroup_limit : ∀ a, u a ∈ gaugeGroup M
  /-- The paths converge on intervals free of bad times. -/
  converges : ∀ a b, a ≤ b → Icc a b ⊆ U \ (S : Set ℝ) → ConvergesInGauge e A (g a)
    (fun t => gaugeTransform e (u a) (w t)) (Icc a b)
  /-- At each bad time something is lost. -/
  one_le : ∀ m ∈ S, 1 ≤ l m
  /-- The drop tends to that of the limit plus what is lost in between. -/
  tendsto_drop : ∀ a ∈ U \ (S : Set ℝ), ∀ b ∈ U \ (S : Set ℝ), a < b →
    Tendsto (fun n => perturbedChernSimons P π (A n a) - perturbedChernSimons P π (A n b)) atTop
      (𝓝 (perturbedChernSimons P π (w a) - perturbedChernSimons P π (w b) +
        ((S.filter (· ∈ Ioo a b)).sum l : ℕ)))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Solutions on the two sides of a time `m` and one across it, which agree up to gauge, make one
solution. -/
theorem exists_glued_solution (hX : IsFlowField e X) {p m q : ℝ} {w' w'' B : ℝ → Form M}
    {c₁ u : M → ℍ[ℝ]}
    (hU : IsOpen U) (hpm : p < m) (hmq : m < q) (hw' : IsFieldSolutionOn X w' (U ∩ Iio m))
    (hw'' : IsFieldSolutionOn X w'' (U ∩ Ioi m)) (hc₁ : c₁ ∈ gaugeGroup M) (hu : u ∈ gaugeGroup M)
    (hB : IsFieldSolutionOn X B (Ioo p q))
    (hBl : ∀ t ∈ Ioo p m, B t = gaugeTransform e c₁ (w' t))
    (hBr : ∀ t ∈ Ioo m q, gaugeTransform e u (B t) = w'' t) :
    ∃ w, ∃ c : M → ℍ[ℝ], c ∈ gaugeGroup M ∧ IsFieldSolutionOn X w U ∧ EqOn w w' (Iio m) ∧
      EqOn (fun t => gaugeTransform e c (w t)) w'' (Ioi m) := by
  set c : M → ℍ[ℝ] := fun x => c₁ x * u x with hc
  have hcm : c ∈ gaugeGroup M := mul_mem_gaugeGroup hc₁ hu
  have hstar : ∀ {f : M → ℍ[ℝ]} (X : Form M), f ∈ gaugeGroup M →
      gaugeTransform e f (gaugeTransform e (fun x => star (f x)) X) = X := fun {f} X hf => by
    simpa using gaugeTransform_star_cancel e (star_mem_gaugeGroup hf) X
  set w : ℝ → Form M := fun t =>
    if t < m then w' t
    else if t < q then gaugeTransform e (fun x => star (c₁ x)) (B t)
    else gaugeTransform e (fun x => star (c x)) (w'' t) with hw
  have hwl : EqOn w w' (Iio m) := fun t ht => if_pos (show t < m from ht)
  have hwm : EqOn w (fun t => gaugeTransform e (fun x => star (c₁ x)) (B t)) (Ioo p q) := by
    intro t ht
    by_cases htm : t < m
    · simp only [hwl htm, hBl t ⟨ht.1, htm⟩]
      exact (gaugeTransform_star_cancel e hc₁ _).symm
    · exact (if_neg htm).trans (if_pos ht.2)
  have hwr : EqOn w (fun t => gaugeTransform e (fun x => star (c x)) (w'' t)) (Ioi m) := by
    intro t ht
    by_cases htq : t < q
    · have hB' : gaugeTransform e c (gaugeTransform e (fun x => star (c₁ x)) (B t)) = w'' t := by
        rw [hc, gaugeTransform_mul e hc₁ hu, hstar _ hc₁, hBr t ⟨ht, htq⟩]
      rw [hwm ⟨hpm.trans ht, htq⟩]
      simp only [← hB', gaugeTransform_star_cancel e hcm]
    · exact (if_neg (not_lt.2 (le_of_lt (show m < t from ht)))).trans (if_neg htq)
  refine ⟨w, c, hcm, isSolutionOn_of_locally fun t ht => ?_, hwl, fun t ht => by
    simp only [hwr ht, hstar _ hcm]⟩
  rcases lt_trichotomy t m with htm | htm | htm
  · exact ⟨U ∩ Iio m, w', hU.inter isOpen_Iio, ⟨ht, htm⟩, hw', hwl.mono inter_subset_right⟩
  · exact ⟨Ioo p q, _, isOpen_Ioo, htm ▸ ⟨hpm, hmq⟩,
      hB.gauge hX isOpen_Ioo (star_mem_gaugeGroup hc₁), hwm⟩
  · exact ⟨U ∩ Ioi m, _, hU.inter isOpen_Ioi, ⟨ht, htm⟩,
      hw''.gauge hX (hU.inter isOpen_Ioi) (star_mem_gaugeGroup hcm),
      hwr.mono inter_subset_right⟩

variable (P π)

/-- **The limit off finitely many bad times.**  Solutions with bounded energy, locally bounded
velocity off the bad times `S` and energy concentrating at each of them have, along a subsequence,
a piecewise limit, given local limits (`hlocal`) and continuation across a bad time (`hcross`). -/
theorem exists_piecewise_limit (hX₀ : IsFlowField e X) (hX : IsDescentFamily P π Xs)
    (hlocal : ∀ φ : ℕ → ℕ, StrictMono φ → HasLocalLimits e (fun n => Xs (φ n)) X)
    (hcross : ∀ φ : ℕ → ℕ, StrictMono φ → HasContinuationsAlong e (fun n => Xs (φ n)) X)
    (hA : ∀ n, IsSmoothPath (A n)) (hA' : ∀ n t, IsConnection (A n t))
    (hflow : ∀ a b, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (A n) t = Xs n t (A n t))
    {E ε : ℝ} (hε : 0 < ε)
    (hE : ∀ a b, a ≤ b → ∀ᶠ n in atTop,
      ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    (S : Finset ℝ) (hU : IsOpen U) (hUc : U.OrdConnected) (hUne : U.Nonempty)
    (hSU : (S : Set ℝ) ⊆ U)
    (hV : ∀ K ⊆ U \ (S : Set ℝ), IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖formVelocity (A n) t i x‖ ≤ C)
    (hconc : ∀ m ∈ S, ∀ δ > 0, ∀ᶠ n in atTop,
      ε ≤ ∫ t in Icc (m - δ) (m + δ), l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w g u l,
      IsPiecewiseLimit P π X (fun n => A (φ n)) w g u l S U := by
  induction S using Finset.induction_on_max generalizing U A Xs with
  | empty =>
    simp only [Finset.coe_empty, sdiff_empty] at hV
    obtain ⟨φ, hφ, g, hg, w, hw, hconv⟩ := hlocal id strictMono_id A hA hA' hflow U hU hUc hUne hV
    have hone : (fun t => gaugeTransform e (fun _ => (1 : ℍ[ℝ])) (w t)) = w :=
      funext fun t => gaugeTransform_const_one _
    refine ⟨φ, hφ, w, fun _ => g, fun _ _ => 1, fun _ => 0, hw, fun _ => hg,
      fun _ => (gaugeGroup M).one_mem, fun a b _ hab => ?_, by simp, fun a ha b hb hab => ?_⟩
    · rw [hone]
      exact hconv.mono (hab.trans sdiff_subset)
    · have h := tendsto_drop_add_gaugeDegree (hX.comp φ) (fun n => hA' (φ n))
        (fun a b => hφ.tendsto_atTop.eventually (hflow a b))
        (a := a) (b := b) (fun t ht => by
          have htU : t ∈ U := by rcases ht with rfl | rfl; exacts [ha.1, hb.1]
          obtain ⟨C, hC⟩ := hV {t} (singleton_subset_iff.2 htU) isCompact_singleton
          exact ⟨C, (hφ.tendsto_atTop.eventually hC).mono fun n hn => hn t rfl⟩)
        (hw.isConnection a ha.1) (hw.isConnection b hb.1) hg hg
        (hconv.tendstoUniformly ha.1) (hconv.tendstoUniformly hb.1)
      simpa using h
  | insert m S' hlt ih =>
    have hmS : m ∉ S' := fun h => lt_irrefl m (hlt m h)
    have hmU : m ∈ U := hSU (Finset.mem_insert_self m S')
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (hU.sdiff S'.finite_toSet.isClosed) m ⟨hmU, hmS⟩
    have hnear : ∀ t, |t - m| < δ → t ∈ U \ (S' : Set ℝ) := fun t ht =>
      hball (by rwa [Metric.mem_ball, Real.dist_eq])
    set p₀ := m - δ / 2 with hp₀
    set q₀ := m + δ / 2 with hq₀
    have hlt₀ : ∀ s ∈ S', s < p₀ := fun s hs => not_le.1 fun h =>
      (hnear s (by rw [abs_lt]; constructor <;> linarith [hlt s hs])).2 hs
    -- the limit on the left
    obtain ⟨φ₁, hφ₁, w', g', u', l', H⟩ := ih hX hlocal hcross hA hA' hflow hE (hU.inter isOpen_Iio)
      (hUc.inter ordConnected_Iio)
      ⟨p₀, (hnear p₀ (by rw [abs_lt]; constructor <;> linarith)).1, show p₀ < m by linarith⟩
      (fun s hs => ⟨hSU (Finset.mem_insert_of_mem hs), hlt s hs⟩)
      (fun K hK => hV K (hK.trans fun t ht => ⟨ht.1.1, by
        simpa [ne_of_lt (show t < m from ht.1.2)] using ht.2⟩))
      (fun s hs => hconc s (Finset.mem_insert_of_mem hs))
    -- the limit on the right
    have hVr : ∀ K ⊆ U ∩ Ioi m, IsCompact K →
        ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖formVelocity (A n) t i x‖ ≤ C := fun K hK =>
      hV K (hK.trans fun t ht => ⟨ht.1, by
        simpa [ne_of_gt (show m < t from ht.2)] using
          fun hs : t ∈ S' => lt_asymm (show m < t from ht.2) (hlt t hs)⟩)
    obtain ⟨φ₂, hφ₂, h, hh, w'', hw'', hconv⟩ := hlocal φ₁ hφ₁ (fun n => A (φ₁ n)) (fun n => hA _)
      (fun n => hA' _) (fun a b => hφ₁.tendsto_atTop.eventually (hflow a b)) (U ∩ Ioi m)
      (hU.inter isOpen_Ioi)
      (hUc.inter ordConnected_Ioi)
      ⟨q₀, (hnear q₀ (by rw [abs_lt]; constructor <;> linarith)).1, show m < q₀ by linarith⟩
      fun K hK hKc => (hVr K hK hKc).imp fun C hC => hφ₁.tendsto_atTop.eventually hC
    set ψ := φ₁ ∘ φ₂ with hψdef
    have hψ : StrictMono ψ := hφ₁.comp hφ₂
    set c₁ := u' p₀
    have hc₁ : c₁ ∈ gaugeGroup M := H.mem_gaugeGroup_limit p₀
    have hgl : ∀ n, g' p₀ (φ₂ n) ∈ gaugeGroup M := fun n => H.mem_gaugeGroup _ _
    have hIl : Ioo p₀ m ⊆ U ∩ Iio m := fun t ht =>
      ⟨(hnear t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).1, ht.2⟩
    have hIr : Ioo m q₀ ⊆ U ∩ Ioi m := fun t ht =>
      ⟨(hnear t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).1, ht.1⟩
    have hconvl : ConvergesInGauge e (fun n => A (ψ n)) (fun n => g' p₀ (φ₂ n))
        (fun t => gaugeTransform e c₁ (w' t)) (Ioo p₀ m) := fun K hK hKc => by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact fun k l i v hv => .of_forall fun n p hp => absurd hp.1 (notMem_empty _)
      have hb := hK (hKc.sSup_mem hne)
      refine (((H.converges p₀ (sSup K) hb.1.le fun t ht => ?_).comp hφ₂) K
        (fun t ht => ⟨(hK ht).1.le, le_csSup hKc.bddAbove ht⟩) hKc)
      have ht' := hnear t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hb.2])
      exact ⟨⟨ht'.1, show t < m from ht.2.trans_lt hb.2⟩, ht'.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hψ.tendsto_atTop.eventually (hflow p₀ q₀)).and
        (hψ.tendsto_atTop.eventually (hE p₀ q₀ (by linarith))))
    have hshift : StrictMono (· + N) := fun i j hij => Nat.add_lt_add_right hij N
    obtain ⟨u, hu, B, hB, hBl, hBr⟩ := hcross _ (hψ.comp hshift) (fun n => A (ψ (n + N)))
      (fun n => hA _)
      (fun n => hA' _) p₀ m q₀ E (by linarith) (by linarith)
      (fun n => (hN _ (Nat.le_add_left N n)).1) (fun n => (hN _ (Nat.le_add_left N n)).2)
      (fun K hK hKc => (hV K (hK.trans fun t ht => by
        have ht' := hnear t (by rw [abs_lt]; constructor <;> linarith [ht.1.1, ht.1.2])
        exact ⟨ht'.1, by simpa [show t ≠ m from ht.2] using ht'.2⟩) hKc).imp
          fun C hC => (hψ.comp hshift).tendsto_atTop.eventually hC)
      (fun n => g' p₀ (φ₂ (n + N))) (fun n => h (n + N)) (fun n => hgl _) (fun n => hh _) _ w''
      (((H.isSolutionOn.gauge hX₀ (hU.inter isOpen_Iio) hc₁)).mono hIl)
      (hw''.mono hIr) (hconvl.comp hshift) ((hconv.mono hIr).comp hshift)
    -- the glued solution
    obtain ⟨w, c, hcm, hsol, hwl, hwc⟩ := exists_glued_solution hX₀ hU
      (show p₀ < m by linarith) (show m < q₀ by linarith) H.isSolutionOn hw'' hc₁ hu hB hBl hBr
    have hVp : ∀ t ∈ Ioo p₀ q₀, t ≠ m →
        ∃ C, ∀ᶠ n in atTop, ∀ i x, ‖formVelocity (A (ψ n)) t i x‖ ≤ C := fun t ht hne => by
      have ht' := hnear t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      obtain ⟨C, hC⟩ := hV {t} (singleton_subset_iff.2 ⟨ht'.1, by simpa [hne] using ht'.2⟩)
        isCompact_singleton
      exact ⟨C, (hψ.tendsto_atTop.eventually hC).mono fun n hn => hn t rfl⟩
    -- what is lost at the last bad time
    obtain ⟨φ₃, hφ₃, k, hk, hkdrop⟩ := exists_lost_drop (hX.comp ψ) (fun n => hA (ψ n))
      (fun n => hA' (ψ n))
      (fun a b => hψ.tendsto_atTop.eventually (hflow a b))
      (fun a b hab => hψ.tendsto_atTop.eventually (hE a b hab)) (m := m)
      (⟨by linarith, by linarith⟩)
      (hsol.mono fun t ht => (hnear t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).1)
      hVp hgl hh hc₁ hcm
      (fun t ht i => by rw [hwl ht.2]; exact hconvl.tendstoUniformly ht i)
      (fun t ht i => by
        rw [show gaugeTransform e c (w t) = w'' t from hwc ht.1]
        exact (hconv.mono hIr).tendstoUniformly ht i)
      hε (fun δ' hδ' => hψ.tendsto_atTop.eventually (hconc m (Finset.mem_insert_self m S') δ' hδ'))
    refine ⟨ψ ∘ φ₃, hψ.comp hφ₃, w,
      fun a n => if a < m then g' a (φ₂ (φ₃ n)) else h (φ₃ n),
      fun a => if a < m then u' a else c, Function.update l' m k, hsol, fun a n => ?_, fun a => ?_,
      fun a b hab hsub => ?_, fun s hs => ?_, fun a ha b hb hab => ?_⟩
    · split_ifs; exacts [H.mem_gaugeGroup _ _, hh _]
    · split_ifs; exacts [H.mem_gaugeGroup_limit _, hcm]
    · rcases lt_or_ge a m with ham | ham
      · have hbm : b < m := not_le.1 fun hmb =>
          (hsub ⟨ham.le, hmb⟩).2 (Finset.mem_insert_self m S')
        have hsub' : Icc a b ⊆ (U ∩ Iio m) \ (S' : Set ℝ) := fun t ht =>
          ⟨⟨(hsub ht).1, show t < m from ht.2.trans_lt hbm⟩,
            fun hs => (hsub ht).2 (Finset.mem_insert_of_mem hs)⟩
        simp only [if_pos ham]
        exact (((H.converges a b hab hsub').comp (hφ₂.comp hφ₃))).congr_limit isOpen_Iio
          (fun t ht => show t < m from ht.2.trans_lt hbm) fun t ht => by simp only [hwl ht]
      · have ham' : m < a := lt_of_le_of_ne ham fun h =>
          (hsub ⟨le_rfl, hab⟩).2 (h ▸ Finset.mem_insert_self m S')
        simp only [if_neg ham.not_gt]
        exact ((hconv.comp hφ₃).mono fun t ht =>
          (⟨(hsub ht).1, ham'.trans_le ht.1⟩ : t ∈ U ∩ Ioi m)).congr_limit isOpen_Ioi
            (fun t ht => show m < t from ham'.trans_le ht.1) hwc
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · simpa using hk
      · rw [Function.update_of_ne (hlt s hs).ne]; exact H.one_le s hs
    · have hsum : ∀ a b, (((insert m S').filter (· ∈ Ioo a b)).sum (Function.update l' m k)) =
          (S'.filter (· ∈ Ioo a b)).sum l' + if m ∈ Ioo a b then k else 0 := fun a b => by
        rw [Finset.filter_insert]
        have hl : (S'.filter (· ∈ Ioo a b)).sum (Function.update l' m k) =
            (S'.filter (· ∈ Ioo a b)).sum l' := Finset.sum_congr rfl fun s hs =>
          Function.update_of_ne (hlt s (Finset.mem_filter.1 hs).1).ne _ _
        split_ifs
        · rw [Finset.sum_insert (fun h => hmS (Finset.mem_filter.1 h).1), hl, add_comm]; simp
        · rw [hl, add_zero]
      have hleft : ∀ p ∈ U \ ((insert m S' : Finset ℝ) : Set ℝ), p < m →
          ∀ q ∈ U \ ((insert m S' : Finset ℝ) : Set ℝ), q < m → p < q → Tendsto (fun n =>
            perturbedChernSimons P π (A (ψ (φ₃ n)) p) - perturbedChernSimons P π (A (ψ (φ₃ n)) q))
            atTop (𝓝 (perturbedChernSimons P π (w p) - perturbedChernSimons P π (w q) +
              ((S'.filter (· ∈ Ioo p q)).sum l' : ℕ))) := fun p hp hpm q hq hqm hpq => by
        have h' := (H.tendsto_drop p ⟨⟨hp.1, hpm⟩, fun hs => hp.2 (Finset.mem_insert_of_mem hs)⟩
          q ⟨⟨hq.1, hqm⟩, fun hs => hq.2 (Finset.mem_insert_of_mem hs)⟩ hpq).comp
          (hφ₂.comp hφ₃).tendsto_atTop
        rw [hwl hpm, hwl hqm]
        exact h'
      have hright : ∀ p ∈ U, m < p → ∀ q ∈ U, m < q → Tendsto (fun n =>
            perturbedChernSimons P π (A (ψ (φ₃ n)) p) - perturbedChernSimons P π (A (ψ (φ₃ n)) q))
            atTop (𝓝 (perturbedChernSimons P π (w p) - perturbedChernSimons P π (w q))) :=
          fun p hp hpm q hq hqm => by
        have hd := tendsto_drop_add_gaugeDegree (hX.comp ψ) (fun n => hA' (ψ n))
          (fun a b => hψ.tendsto_atTop.eventually (hflow a b))
          (a := p) (b := q) (fun t ht => by
            have htU : t ∈ U ∩ Ioi m := by rcases ht with rfl | rfl; exacts [⟨hp, hpm⟩, ⟨hq, hqm⟩]
            obtain ⟨C, hC⟩ := hVr {t} (singleton_subset_iff.2 htU) isCompact_singleton
            exact ⟨C, (hψ.tendsto_atTop.eventually hC).mono fun n hn => hn t rfl⟩)
          (hw''.isConnection p ⟨hp, hpm⟩) (hw''.isConnection q ⟨hq, hqm⟩) hh hh
          (hconv.tendstoUniformly ⟨hp, hpm⟩) (hconv.tendstoUniformly ⟨hq, hqm⟩)
        rw [← show gaugeTransform e c (w p) = w'' p from hwc hpm,
          ← show gaugeTransform e c (w q) = w'' q from hwc hqm,
          perturbedChernSimons_gaugeTransform P π (hsol.isConnection p hp) hcm,
          perturbedChernSimons_gaugeTransform P π (hsol.isConnection q hq) hcm] at hd
        simpa [Function.comp_def] using hd.comp hφ₃.tendsto_atTop
      have hane : a ≠ m := fun h => ha.2 (h ▸ Finset.mem_insert_self m S')
      have hbne : b ≠ m := fun h => hb.2 (h ▸ Finset.mem_insert_self m S')
      rw [hsum]
      rcases lt_or_gt_of_ne hbne with hbm | hbm
      · rw [if_neg fun h => lt_asymm hbm h.2, add_zero]
        exact hleft a ha (hab.trans hbm) b hb hbm hab
      rcases lt_or_gt_of_ne hane with ham | ham
      · rw [if_pos ⟨ham, hbm⟩]
        -- split at times next to `m`
        obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt ham (show p₀ < m by linarith))
        obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min hbm (show m < q₀ by linarith))
        obtain ⟨hap, hp₀p⟩ := max_lt_iff.1 hp1
        obtain ⟨hqb, hqq₀⟩ := lt_min_iff.1 hq2
        have hpU : p ∈ U \ ((insert m S' : Finset ℝ) : Set ℝ) := by
          have h := hnear p (by rw [abs_lt]; constructor <;> linarith)
          exact ⟨h.1, by simpa [hp2.ne] using h.2⟩
        have hqU : q ∈ U := (hnear q (by rw [abs_lt]; constructor <;> linarith)).1
        have h := ((hleft a ha ham p hpU hp2 hap).add
          (hkdrop p ⟨hp₀p, hp2⟩ q ⟨hq1, hqq₀⟩)).add (hright q hqU hq1 b hb.1 hbm)
        have hfil : S'.filter (· ∈ Ioo a p) = S'.filter (· ∈ Ioo a b) :=
          Finset.filter_congr fun s hs => ⟨fun h => ⟨h.1, by linarith [hlt s hs]⟩,
            fun h => ⟨h.1, (hlt₀ s hs).trans hp₀p⟩⟩
        rw [hfil] at h
        convert h using 2 with n
        · simp only [Function.comp_apply]; ring
        · push_cast; ring
      · rw [if_neg fun h => lt_asymm ham h.1, add_zero,
          Finset.filter_false_of_mem fun s hs h => by linarith [h.1, hlt s hs],
          Finset.sum_empty, Nat.cast_zero, add_zero]
        exact hright a ha.1 ham b hb.1 hbm

end FarTopology.InstantonClosed
