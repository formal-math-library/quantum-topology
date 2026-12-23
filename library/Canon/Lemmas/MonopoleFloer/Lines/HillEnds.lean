/-
The ends of four-manifolds between data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Limits.StationaryValues
import Canon.Lemmas.MonopoleFloer.Lines.EndRates
import Canon.Lemmas.MonopoleFloer.Lines.HillData
import Canon.Lemmas.MonopoleFloer.Push.HalfLineEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceLimits

/-!
# The ends between data with hills

A monopole on a four-manifold between two data with hills may start at an allowed pair.  Then its
spinor is not zero far out on the incoming end, and its rate and the values of the functional are
bounded there.  If its rate is bounded far out on the outgoing end as well, then it ends at an
allowed pair.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_abs_perturbedValue_le`: values and rates of
  stationary pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.exists_isFlowOn`: the trajectory far
  out on an outgoing end.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_keeps_of_hasRate`: **monopoles with bounded
  rates have allowed limits.**
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum.Push

variable {D : SliceDatum}

/-- **Values and rates of stationary pairs** for perturbations with hills: the values are bounded,
and the rate without the perturbation is hardly greater than that for the perturbation without the
hill. -/
theorem exists_abs_perturbedValue_le (hf : HasFlatConnection D.isLocalFrameOn D.field) : ∃ C,
    ∀ {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {K K' : ℝ} (P : D.Push p σ k),
      IsHillProfile k K K' → ∀ᶠ n in atTop, ∀ x,
        IsStationary D.isLocalFrameOn D.field (P.datum n).perturbation x →
        |perturbedValue D.isLocalFrameOn D.field (P.datum n).perturbation x| ≤ C ∧
          (x.2 ≠ 0 → rate D.isLocalFrameOn D.field 0 (blowUp D.frame x) ≤
            rate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x) + C) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have h0 : IsTame D.isLocalFrameOn D.field fun _ => ((0 : D.Slice → Fin 3 → ℝ), 0) :=
    isTame_zero_of_frame hu hu0
  obtain ⟨C, hC⟩ := MonopoleFloer.exists_abs_perturbedValue_le hu hu0 D.isTame h0 hf
  obtain ⟨M, hM⟩ := exists_rate_le_of_isFlowOn hu hu0 D.isTame (lp (fun _ : ℕ => ℝ) 1) 0
  refine ⟨max C M, fun {p σ k K K'} P hk => ?_⟩
  have hP := P.tendsToPerturbation hk
  filter_upwards [hP.tendsto_nearHills.eventually hC, hM _ _ _ _ _ hP] with n h1 h2 x hx
  have h3 : (fun _ => ((0 : D.Slice → Fin 3 → ℝ), 0)) + (P.datum n).perturbation =
    (P.datum n).perturbation := zero_add _
  rw [h3] at h1
  refine ⟨(h1 x hx).trans (le_max_left _ _), fun hx2 => ?_⟩
  refine (h2 (fun _ => x) 0 ⟨isSmoothFamily_const hx.smooth, fun t _ => ?_⟩ (fun _ _ => hx2) ?_ 0
    (.inl rfl) _ (.inr (.inl rfl))).trans (by gcongr; exact le_max_right _ _)
  · rw [hx.gradient_eq_zero, neg_zero, timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
  · simp [hx.gradient_eq_zero, fieldNorm_zero_sq]

end SliceDatum.Push

/-- **The trajectory far out on an outgoing end.** -/
theorem SpincBundle.End.IsAsymptotic.exists_isFlowOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {S : SpincBundle T}
    {v : M → PairSpace} {e : S.End} {x : MonopoleFloer.Field e.datum.Slice} {r δ a : ℝ}
    (h : e.IsAsymptotic v x r δ) (hδ : 0 < δ) (hv : S.pairs.IsSmooth v) (hx : IsSmoothField x)
    (he : e.sign = 1)
    (heq : ∀ t y, a < t → S.equation v (e.map (t, y)) + e.term 1 v (e.map (t, y)) = 0) :
    ∃ (b : ℝ) (z : ℝ → MonopoleFloer.Field e.datum.Slice),
      IsFlowOn e.datum.isLocalFrameOn e.datum.field (fun _ => e.datum.perturbation) (Ici b) z ∧
        (∀ t ≥ b, z t = e.slice v (e.sign * t)) ∧ TendsToField e.datum.frame atTop z x := by
  obtain ⟨z, hz, h1, h2⟩ := h.exists_tendsToField hδ hv hx one_pos
  have hs (t : ℝ) : e.sign * t = t := by rw [he, one_mul]
  refine ⟨max (max a r) 1 + 1, z, ⟨hz, fun t ht => ?_⟩, fun t ht => h1 t
    ((le_max_right _ _).trans ((lt_add_one _).le.trans ht)), h2⟩
  obtain ⟨⟨hta, htr⟩, ht1⟩ : (a < t ∧ r < t) ∧ 1 < t := by
    simpa only [max_lt_iff] using (lt_add_one _).trans_le (mem_Ici.1 ht)
  have ht' : t ∈ e.times := (e.mem_times t).2 ((hs t).symm ▸ one_pos.trans ht1)
  have h3 := e.timeDeriv_add_gradient_add (c := 0) (q := e.datum.perturbation) hv ht'
    (fun y => e.term_one_map v ht' y ▸ heq t y hta)
    (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2)) (by
      filter_upwards [lt_mem_nhds htr, lt_mem_nhds ht1] with s hsr hs1
      exact ⟨(h.time_eq_zero s ((hs s).symm ▸ hsr)).symm, (h1 s hs1.le).trans (by rw [hs])⟩)
  rwa [Pi.zero_apply, orbitDirection_zero, add_zero, ← eq_neg_iff_add_eq_zero] at h3

/-- The energy of a half line is small from some time on. -/
private theorem SliceDatum.eventually_integral_le {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} {a : ℝ} (hx : IsSmoothField x)
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Ici a) z)
    (h : TendsToField D.frame atTop z x) : ∀ᶠ b in atTop, ∀ c ≥ b, ∫ t in b..c, fieldNorm D.frame 0
      (gradient D.isLocalFrameOn D.field D.perturbation (z t)) ^ 2 ≤ 1 := by
  have hs := isSmoothField_slice hz.1
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (D.tendsto_functional hs hx
    ((tendsToField_iff D.isLocalFrameOn hs hx).1 h)) (1 / 8) (by norm_num)).and
      (eventually_ge_atTop a))
  filter_upwards [eventually_ge_atTop b] with c hc d hd
  have h1 := integral_fieldNorm_sq_le hd ⟨hz.1, fun t ht => hz.2 t ((hb c hc).2.trans ht.1)⟩
  have h2 := abs_lt.1 (hb c hc).1
  have h3 := abs_lt.1 (hb d (hc.trans hd)).1
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans_le (h1.trans (by linarith))
  rw [uIcc_of_le hd] at ht
  rw [hz.2 t ((hb c hc).2.trans ht.1), fieldNorm_neg]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {D D' : SliceDatum}

/-- **Monopoles with bounded rates have allowed limits.**  The equation `Q` keeps the allowed pairs
if for its monopoles a bound for the rate passes from the incoming to the outgoing end. -/
theorem SliceDatum.Push.exists_keeps_of_hasRate (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hf' : HasFlatConnection D'.isLocalFrameOn D'.field) : ∃ C, ∀ L', ∃ R, ∀ {k : ℝ → ℝ} {K K' : ℝ},
      IsHillProfile k K K' → R ≤ K → ∀ {p σ p' σ'} (P : D.Push p σ k) (P' : D'.Push p' σ' k),
        ∀ᶠ n in atTop, ∀ {R₀ L L₁ : ℝ} {A : Set (P.datum n).BlownUpClass}
          {A' : Set (P'.datum n).BlownUpClass} (h : P.IsClosedRange R₀ L A)
          (h' : P'.IsClosedRange R L₁ A') (d : (P.datum n).OrientationData)
          (d' : (P'.datum n).OrientationData) {T : MetricFrame I M 4} {S : SpincBundle T}
          (W : S.Cobordism (fun _ : Unit => (P.change n A).datum)
            fun _ : Unit => (P'.change n A').datum) {Q : Equation T} {a : ℝ},
          let e := SpincBundle.Ends.toEnd W (.inl ())
          let e' := SpincBundle.Ends.toEnd W (.inr ())
          (∀ x, a < W.time x → Q.metric.toFun x = 1) →
          (∀ v t y, a < t → Q.term v (e'.map (t, y)) = e'.term 1 v (e'.map (t, y))) →
          (∀ v, S.pairs.IsSmooth v → (S.problem Q).IsSolution ((), v) →
            (∀ᶠ t in atTop, e.HasRate v t (L + C) ∧ e.value v t ≤ C ∧ -C ≤ e'.value v t) →
            ∀ᶠ t in atTop, e'.HasRate v t L') →
          SpincBundle.Continuation.Keeps (N := h.counted d) (N' := h'.counted d') W univ Q := by
  obtain ⟨C, hC⟩ := exists_abs_perturbedValue_le hf
  obtain ⟨C', hC'⟩ := exists_abs_perturbedValue_le hf'
  refine ⟨max C C' + 1, fun L' => ?_⟩
  obtain ⟨R, hR⟩ := exists_le_radius_of_rate_le (D := D') 1 L'
  refine ⟨R, fun {k K K'} hk hRK p σ p' σ' P P' => ?_⟩
  filter_upwards [hC P hk, hC' P' hk, hR hk hRK P'] with n h1 h2 h3 R₀ L L₁ A A' h h' d d' T S W Q a
  intro e e' hQ hQt hr
  refine ⟨fun {v x} hv hx hs h0 => ?_, fun _ _ _ => mem_univ _⟩
  obtain ⟨r, δ, hδ, hxr⟩ := hx.2 (.inl ())
  obtain ⟨r', δ', hδ', hxr'⟩ := hx.2 (.inr ())
  have hx0 : (x (.inl ())).2 ≠ 0 := (h.counted d).isRegular.spinor_ne_zero h0 (hs (.inl ()))
  obtain ⟨b, hb, hbx⟩ := h0
  have h4 := (h1 _ (hs (.inl ()))).2 hx0
  have h5 := h.rate_le hb hbx
  have h6 := hr v hx.1 hv (by
    have h7 := hxr.tendsto_rate hδ hx.1 (hs (.inl ())).smooth (q := 0)
      (isTame_zero_of_frame D.contMDiff_field D.field_ne_zero) hx0
    have h8 := hxr.tendsto_perturbedValue hδ hx.1 (hs (.inl ())).smooth (P.datum n).isTame
    have h9 := hxr'.tendsto_perturbedValue hδ' hx.1 (hs (.inr ())).smooth (P'.datum n).isTame
    have h10 := abs_le.1 (h1 _ (hs (.inl ()))).1
    have h11 := abs_le.1 (h2 _ (hs (.inr ()))).1
    have h12 := le_max_left C C'
    have h13 := le_max_right C C'
    filter_upwards [h7.1, h7.2.eventually_le_const (u := L + (max C C' + 1))
        ((h4.trans (add_le_add h5 le_rfl)).trans_lt (by linarith)),
      h8.eventually_le_const (u := max C C' + 1) (h10.2.trans_lt (by linarith)),
      h9.eventually_const_le (u := -(max C C' + 1)) (lt_of_lt_of_le (by linarith) h11.1)]
      with t ht1 ht2 ht3 ht4
    exact ⟨⟨ht1, ht2⟩, ht3, ht4⟩)
  obtain ⟨b', z, hz, hzt, hzx⟩ := hxr'.exists_isFlowOn (a := max a 0) hδ' hx.1
    (hs (.inr ())).smooth rfl fun t y ht => by
      obtain ⟨hta, ht0⟩ := max_lt_iff.1 ht
      have h7 : W.time (W.map (.inr ()) (t, y)) = t :=
        (W.isEndSystem.apply_map (.inr ()) (t, y) ((W.mem_source_map (.inr ()) (t, y)).2
          (show 0 < 1 * t by linarith))).trans (one_mul t)
      have h8 := congrFun hv.equation_eq_zero (W.map (.inr ()) (t, y))
      have h9 : ∀ᶠ x in 𝓝 (W.map (.inr ()) (t, y)), Q.metric.toFun x = 1 := by
        filter_upwards [W.isEndSystem.contMDiff.continuous.continuousAt.eventually_const_lt
          (h7.symm ▸ hta)] with x hx using hQ x hx
      exact (congrArg₂ (· + ·) (S.theory_equation_eq hx.1 h9).symm (hQt v t y hta).symm).trans h8
  obtain ⟨c, hc⟩ := eventually_atTop.1
    (h6.and ((eventually_integral_le (hs (.inr ())).smooth hz hzx).and (eventually_ge_atTop b')))
  obtain ⟨h7, h8, h9⟩ := h3 z c (x (.inr ())) (hz.mono (Ici_subset_Ici.2 (hc c le_rfl).2.2))
    (hc c le_rfl).2.1 (fun t ht => by
      rw [hzt t ((hc c le_rfl).2.2.trans ht)]
      exact (hc t ht).1) hzx
  have h10 : IsMonopole D'.isLocalFrameOn D'.field (P'.datum n).perturbation (x (.inr ())) :=
    ⟨hs (.inr ()), h7⟩
  exact ⟨_, (h'.isRange _).1 ⟨_, ⟨h10.isCriticalPoint, rfl⟩, h8, h9⟩, h10.isCriticalPoint, rfl⟩

end FurtherProofs.MonopoleKnot
