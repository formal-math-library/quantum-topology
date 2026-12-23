/-
A limit of velocities of a family is bounded next to a bad time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MoserBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.OffPointBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PointRemoval

/-!
# The bound next to a bad time

Let squared velocities and errors of a family with bounded energy converge at every point of the
times next to `m`, with bounded squares away from finitely many points, with errors bounded on
compact sets of times other than `m` and, up to a multiple of the squared velocities plus one, of
little mass on short intervals about `m`.  If the powers of the error of the limit are bounded by
those of the velocity on each slice, the limit is bounded next to `m`.

## Main results

* `FarTopology.InstantonClosed.IsFrameBochnerFamily.exists_bound_next`: the bound.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The inequalities hold on fewer times. -/
theorem IsFrameBochnerFamily.mono {Φ : ℝ → OrientedFrame o} {R C : ℝ} {S T : Set ℝ}
    {u p N W : ℝ → M → ℝ} {q : Fin 3 → ℝ → M → ℝ}
    (hd : IsFrameBochnerFamily e Φ R C S u p N W q) (h : T ⊆ S) :
    IsFrameBochnerFamily e Φ R C T u p N W q :=
  ⟨⟨hd.frame.smooth, hd.frame.one_le, fun t ht => hd.frame.frameRatio_le t (h ht),
      fun t ht => hd.frame.abs_frameMatrix_le t (h ht), fun t ht => hd.frame.sum_sq_le t (h ht)⟩,
    hd.regular, hd.nonneg, fun t ht => hd.sq_deriv_le t (h ht),
    fun t ht => hd.sq_flux_le t (h ht), fun t ht => hd.kato t (h ht),
    fun t ht => hd.bochner t (h ht)⟩

variable [CompactSpace M] [T2Space M]

/-- **The limit is bounded next to the bad time.** -/
theorem IsFrameBochnerFamily.exists_bound_next {R C E L K : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hK : 0 ≤ K) {Φ : ℕ → ℝ → OrientedFrame o} {u p N W : ℕ → ℝ → M → ℝ}
    {q : ℕ → Fin 3 → ℝ → M → ℝ} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hd : ∀ n, IsFrameBochnerFamily e (Φ n) R C (Icc a b) (u n) (p n) (N n) (W n) (q n))
    (hEu : ∀ n, ∫ t in Icc a b, ∫ x, u n t x ∂Manifold.frameVolume e.toFun ≤ E)
    (hEW : ∀ n, ∫ t in Icc a b, ∫ x, W n t x ∂Manifold.frameVolume e.toFun ≤ E)
    {F : Finset (ℝ × M)}
    (hsq : ∀ s : Set (ℝ × M), IsCompact s → s ⊆ Ioo a b ×ˢ univ → (∀ z ∈ F, z ∉ s) → ∃ Q : ℝ,
      ∀ᶠ n in atTop,
        ∫ z in s, u n z.1 z.2 ^ 2 ∂volume.prod (Manifold.frameVolume e.toFun) ≤ Q)
    {u₀ W₀ : ℝ → M → ℝ} (h0 : ∀ t x, 0 ≤ u₀ t x ∧ 0 ≤ W₀ t x)
    (hlim : ∀ t ∈ Ioo a b \ {m}, ∀ x, Tendsto (fun n => u n t x) atTop (𝓝 (u₀ t x)) ∧
      Tendsto (fun n => W n t x) atTop (𝓝 (W₀ t x)))
    (hcont : ∀ t ∈ Ioo a b \ {m}, ∀ x, ContinuousAt (fun z : ℝ × M => u₀ z.1 z.2) (t, x))
    (hbdd : ∀ T ⊆ Ioo a b \ {m}, IsCompact T →
      ∃ B : ℝ, ∀ᶠ n in atTop, ∀ t ∈ T, ∀ x, W n t x ≤ B)
    (hwin : ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∫ t in Icc (m - δ) (m + δ),
      ∫ x, max (W n t x - L * (u n t x + 1)) 0 ∂Manifold.frameVolume e.toFun ≤ η)
    (hslice : ∀ t ∈ Ioo a b \ {m}, ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (W₀ t x ^ (k + 1)) ∂Manifold.frameVolume e.toFun ≤
        ENNReal.ofReal (K ^ (k + 1)) *
          ∫⁻ x, ENNReal.ofReal (max (u₀ t x) 1 ^ (k + 1)) ∂Manifold.frameVolume e.toFun) :
    ∃ d > 0, ∃ V : ℝ, ∀ t ∈ Ioo (m - d) (m + d), t ≠ m → ∀ x, u₀ t x ≤ V := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun with hν
  have : IsFiniteMeasure ν := CompactSpace.isFiniteMeasure
  obtain ⟨a₀, haa₀, ha₀m⟩ := exists_between ham
  obtain ⟨a₁, ha₀₁, ha₁m⟩ := exists_between ha₀m
  obtain ⟨a₂, ha₁₂, ha₂m⟩ := exists_between ha₁m
  obtain ⟨b₀, hmb₀, hb₀b⟩ := exists_between hmb
  obtain ⟨b₁, hmb₁, hb₁₀⟩ := exists_between hmb₀
  obtain ⟨b₂, hmb₂, hb₂₁⟩ := exists_between hmb₁
  have hI₀ : Icc a₀ b₀ ⊆ Ioo a b := Icc_subset_Ioo haa₀ hb₀b
  have hI₁ : Icc a₁ b₁ ⊆ Ioo a b := (Icc_subset_Icc ha₀₁.le hb₁₀.le).trans hI₀
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n =>
    (hd n).regular.1.continuous
  have hWc : ∀ n, Continuous fun z : ℝ × M => W n z.1 z.2 := fun n => (hd n).regular.2.2.2.2
  have hn0 : ∀ n t x, 0 ≤ u n t x ∧ 0 ≤ W n t x := fun n t x =>
    ⟨((hd n).nonneg t x).1, ((hd n).nonneg t x).2.2⟩
  have hsl : ∀ {f : ℝ → M → ℝ}, (Continuous fun z : ℝ × M => f z.1 z.2) →
      Continuous fun t => ∫ x, f t x ∂ν := fun {f} hf => by
    simpa using continuous_parametric_integral_of_continuous (μ := ν) (f := f) hf
      (isCompact_univ (X := M))
  have hsub : ∀ {f : ℕ → ℝ → M → ℝ}, (∀ n, Continuous fun z : ℝ × M => f n z.1 z.2) →
      (∀ n t x, 0 ≤ f n t x) → (∀ n, ∫ t in Icc a b, ∫ x, f n t x ∂ν ≤ E) →
      ∀ n, ∫ t in Icc a₀ b₀, ∫ x, f n t x ∂ν ≤ E := fun hf hf0 hfE n =>
    (setIntegral_mono_set (hsl (hf n)).continuousOn.integrableOn_Icc
      (ae_of_all _ fun t => integral_nonneg (hf0 n t))
      (Icc_subset_Icc haa₀.le hb₀b.le).eventuallyLE).trans (hfE n)
  have hae : ∀ s t : ℝ, Icc s t ⊆ Ioo a b → ∀ᵐ z : ℝ × M ∂(volume.restrict (Icc s t)).prod ν,
      z.1 ∈ Ioo a b \ {m} := fun s t hst => by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (Measure.ae_ne volume m))]
      with z hz hz'
    exact ⟨hst hz, hz'⟩
  -- the slab
  set μ := slabMeasure e a₁ b₁ with hμdef
  have := isFiniteMeasure_slabMeasure e a₁ b₁
  have hμ : μ = (volume.restrict (Icc a₁ b₁)).prod ν := by
    rw [hμdef, slabMeasure, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hμP : μ = (volume.prod ν).restrict (Ioo a₁ b₁ ×ˢ univ) := by
    rw [hμdef, slabMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
  have hμle : μ ≤ volume.prod ν := hμP ▸ Measure.restrict_le_self
  have hlimμ : ∀ᵐ z ∂μ, z.1 ∈ Ioo a b \ {m} := hμ ▸ hae a₁ b₁ hI₁
  have hsq₂ : Integrable (fun z => u₀ z.1 z.2 ^ 2) μ := by
    have h := IsFrameBochnerFamily.integrableOn_sq_of_tendsto (e := e) hR hC (a₀ := a₀) (b₀ := b₀)
      (a := a₁) (b := b₁) (E := E) (F := F) (g := fun z => u₀ z.1 z.2)
      (fun n => (hd n).mono (hI₀.trans Ioo_subset_Icc_self)) ha₀₁ hb₁₀
      (Eventually.of_forall (hsub huc (fun n t x => (hn0 n t x).1) hEu))
      (Eventually.of_forall (hsub hWc (fun n t x => (hn0 n t x).2) hEW))
      ((hae a₀ b₀ hI₀).mono fun z hz => (hlim z.1 hz z.2).1)
      (fun K' hK' hKI hKF => hsq K' hK' (hKI.trans (prod_mono_left hI₀)) hKF)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, ← hμ] at h
  have hum : AEStronglyMeasurable (fun z : ℝ × M => u₀ z.1 z.2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (huc n).aestronglyMeasurable)
      (hlimμ.mono fun z hz => (hlim z.1 hz z.2).1)
  have hWm : AEStronglyMeasurable (fun z : ℝ × M => W₀ z.1 z.2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hWc n).aestronglyMeasurable)
      (hlimμ.mono fun z hz => (hlim z.1 hz z.2).2)
  have hmax : Integrable (fun z : ℝ × M => max (u₀ z.1 z.2) 1) μ :=
    (hsq₂.add (integrable_const 1)).mono' (hum.sup aestronglyMeasurable_const)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (le_max_of_le_right zero_le_one), Pi.add_apply]
        refine max_le ?_ (by nlinarith [sq_nonneg (u₀ z.1 z.2)])
        nlinarith [sq_nonneg (u₀ z.1 z.2 - 1), (h0 z.1 z.2).1])
  have hWi : Integrable (fun z : ℝ × M => W₀ z.1 z.2) μ := by
    refine ⟨hWm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z : ℝ × M => (h0 z.1 z.2).2)).2 ?_⟩
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (a := ENNReal.ofReal (K ^ (0 + 1)))
      ENNReal.ofReal_lt_top ((hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun z : ℝ × M => le_max_of_le_right zero_le_one)).1 hmax.2))
    rw [hμdef, slabMeasure] at hWm hmax ⊢
    rw [lintegral_prod _ hWm.aemeasurable.ennreal_ofReal,
      lintegral_prod _ hmax.1.aemeasurable.ennreal_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ne volume m)] with t ht hne
    simpa using hslice t ⟨hI₁ (Ioo_subset_Icc_self ht), hne⟩ 0
  -- convergence in mean off the points
  have htend : ∀ s : Set (ℝ × M), IsCompact s → s ⊆ Ioo a₁ b₁ ×ˢ univ → (∀ z ∈ F, z ∉ s) →
      Tendsto (fun n => ∫ z in s, |W n z.1 z.2 - W₀ z.1 z.2| ∂μ) atTop (𝓝 0) := by
    intro s hs hsI hsF
    obtain ⟨Q, hQ⟩ := hsq s hs
      (hsI.trans (prod_mono_left (Ioo_subset_Icc_self.trans hI₁))) hsF
    have hμs : μ.restrict s = (volume.prod ν).restrict s := by
      rw [hμP, Measure.restrict_restrict hs.measurableSet, inter_eq_left.2 hsI]
    set J : ℝ → Set (ℝ × M) := fun δ => Icc (m - δ) (m + δ) ×ˢ univ
    have hJm : ∀ δ, MeasurableSet (J δ) := fun δ => measurableSet_Icc.prod MeasurableSet.univ
    have hJle : ∀ δ, μ (J δ) ≤ ENNReal.ofReal (2 * δ) * ν univ := fun δ => by
      refine (hμle (J δ)).trans_eq ?_
      rw [Measure.prod_prod, Real.volume_Icc]
      ring_nf
    have hJ0 : Tendsto (fun δ => μ (J δ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds ?_) (fun δ => zero_le) hJle
      have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
        ((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)))
        (Or.inr (measure_ne_top ν univ))
      simpa using h
    have hW0 : Tendsto (fun δ => ∫ z in J δ, W₀ z.1 z.2 ∂μ) (𝓝[>] 0) (𝓝 0) :=
      hWi.tendsto_setIntegral_nhds_zero hJ0
    have hJr : Tendsto (fun δ => μ.real (J δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hJ0
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set τ := ε / (6 * (L + 1) * (|Q| + 1))
    have hτ : 0 < τ := by positivity
    obtain ⟨δ₀, hδ₀, hev⟩ := hwin (ε / 6) (by positivity)
    have h₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), L * (1 + 1 / (4 * τ)) * μ.real (J δ) < ε / 6 :=
      (hJr.const_mul _).eventually_lt_const (by rw [mul_zero]; positivity)
    have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ z in J δ, W₀ z.1 z.2 ∂μ < ε / 6 :=
      hW0.eventually_lt_const (by positivity)
    obtain ⟨δ, hδ1, hδ2, hδle, hδpos⟩ :=
      (h₁.and (h₂.and (Ioo_mem_nhdsGT hδ₀ |> Filter.eventually_of_mem <| fun δ hδ =>
        show δ < δ₀ ∧ 0 < δ from ⟨hδ.2, hδ.1⟩))).exists
    set T := Icc a₁ b₁ \ Ioo (m - δ) (m + δ)
    have hTc : IsCompact T := isCompact_Icc.diff isOpen_Ioo
    have hTU : T ⊆ Ioo a b \ {m} := fun t ht =>
      ⟨hI₁ ht.1, fun h => ht.2 (by rw [mem_singleton_iff.1 h]; constructor <;> linarith)⟩
    obtain ⟨B, hB⟩ := hbdd T hTU hTc
    have hsT : ∀ z ∈ s \ J δ, z.1 ∈ T := fun z hz => ⟨Ioo_subset_Icc_self (hsI hz.1).1,
      fun h => hz.2 ⟨Ioo_subset_Icc_self h, mem_univ _⟩⟩
    have hout : Tendsto (fun n => ∫ z in s \ J δ, |W n z.1 z.2 - W₀ z.1 z.2| ∂μ) atTop (𝓝 0) := by
      have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict (s \ J δ))
        (F := fun n (z : ℝ × M) => |W n z.1 z.2 - W₀ z.1 z.2|) (f := fun _ => (0 : ℝ))
        (fun _ => B + B)
        (Eventually.of_forall fun n => ((hWc n).aestronglyMeasurable.sub hWm).norm.restrict)
        (hB.mono fun n hn => (ae_restrict_iff' (hs.measurableSet.diff (hJm δ))).2
          (ae_of_all _ fun z hz => by
            rw [Real.norm_eq_abs, abs_abs, abs_le]
            have hb := le_of_tendsto (hlim z.1 (hTU (hsT z hz)) z.2).2
              (hB.mono fun k hk => hk z.1 (hsT z hz) z.2)
            have := hn z.1 (hsT z hz) z.2
            constructor <;> linarith [(hn0 n z.1 z.2).2, (h0 z.1 z.2).2]))
        (integrable_const _)
        ((ae_restrict_iff' (hs.measurableSet.diff (hJm δ))).2 (ae_of_all _ fun z hz => by
          simpa using ((hlim z.1 (hTU (hsT z hz)) z.2).2.sub_const (W₀ z.1 z.2)).abs))
      simpa using h
    filter_upwards [hQ, hev, hout.eventually_lt_const (by positivity : 0 < ε / 6)] with n hn hwn hon
    have hint : IntegrableOn (fun z => |W n z.1 z.2 - W₀ z.1 z.2|) s μ :=
      (((hWc n).continuousOn.integrableOn_compact hs).sub hWi.integrableOn).abs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => abs_nonneg _),
      ← integral_inter_add_sdiff (hJm δ) hint]
    set g := fun z : ℝ × M => max (W n z.1 z.2 - L * (u n z.1 z.2 + 1)) 0
    have hgc : Continuous g :=
      ((hWc n).sub (((huc n).add continuous_const).const_mul L)).max continuous_const
    have hu2 : IntegrableOn (fun z => u n z.1 z.2 ^ 2) s μ :=
      ((huc n).pow 2).continuousOn.integrableOn_compact hs
    have hgi : IntegrableOn g s μ := hgc.continuousOn.integrableOn_compact hs
    have hc1 : IntegrableOn (fun _ : ℝ × M => L * (1 + 1 / (4 * τ))) (s ∩ J δ) μ :=
      integrableOn_const (measure_ne_top _ _)
    have hin : ∫ z in s ∩ J δ, |W n z.1 z.2 - W₀ z.1 z.2| ∂μ ≤
        ∫ z in s ∩ J δ, g z ∂μ + L * τ * ∫ z in s ∩ J δ, u n z.1 z.2 ^ 2 ∂μ +
          L * (1 + 1 / (4 * τ)) * μ.real (s ∩ J δ) + ∫ z in s ∩ J δ, W₀ z.1 z.2 ∂μ := by
      have i1 := hgi.mono_set (inter_subset_left (t := J δ))
      have i2 := (hu2.mono_set (inter_subset_left (t := J δ))).const_mul (L * τ)
      have i4 := hWi.integrableOn (s := s ∩ J δ)
      refine (setIntegral_mono (hint.mono_set inter_subset_left) (((i1.fun_add i2).fun_add
        hc1).fun_add i4) fun z => ?_).trans_eq ?_
      · have h1 : W n z.1 z.2 - L * (u n z.1 z.2 + 1) ≤ g z := le_max_left _ _
        have h2 : u n z.1 z.2 ≤ τ * u n z.1 z.2 ^ 2 + 1 / (4 * τ) := by
          have h := mul_nonneg (inv_nonneg.2 hτ.le) (sq_nonneg (τ * u n z.1 z.2 - 1 / 2))
          have h' : τ⁻¹ * (τ * u n z.1 z.2 - 1 / 2) ^ 2 =
              τ * u n z.1 z.2 ^ 2 + 1 / (4 * τ) - u n z.1 z.2 := by field_simp; ring
          linarith
        rw [abs_le]
        have := (hn0 n z.1 z.2).2
        have := (h0 z.1 z.2).2
        have := mul_le_mul_of_nonneg_left h2 hL
        have : 0 ≤ g z := le_max_right _ _
        constructor <;> nlinarith
      · rw [integral_add ((i1.fun_add i2).fun_add hc1) i4, integral_add (i1.fun_add i2) hc1,
          integral_add i1 i2, integral_const_mul, setIntegral_const, smul_eq_mul]
        ring
    have e1 : ∫ z in s ∩ J δ, g z ∂μ ≤ ε / 6 := by
      have hgI : IntegrableOn g (Icc (m - δ₀) (m + δ₀) ×ˢ univ) (volume.prod ν) :=
        hgc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
      refine le_trans ?_ ((setIntegral_prod g hgI).trans_le (by simpa using hwn))
      refine (setIntegral_mono_set ((hgI.mono_set ?_).mono_measure hμle)
        (ae_of_all _ fun z => le_max_right _ _) inter_subset_right.eventuallyLE).trans
          ((setIntegral_mono_set (hgI.mono_measure hμle) (ae_of_all _ fun z => le_max_right _ _)
            ?_).trans (integral_mono_measure (Measure.restrict_mono le_rfl hμle)
              (ae_of_all _ fun z => le_max_right _ _) hgI))
      · exact prod_mono_left (Icc_subset_Icc (by linarith) (by linarith))
      · exact (prod_mono_left (Icc_subset_Icc (by linarith) (by linarith))).eventuallyLE
    have e2 : L * τ * ∫ z in s ∩ J δ, u n z.1 z.2 ^ 2 ∂μ ≤ ε / 6 := by
      refine (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hu2
        (ae_of_all _ fun z => sq_nonneg _) inter_subset_left.eventuallyLE).trans
          ((by rw [hμs]; exact hn : ∫ z in s, u n z.1 z.2 ^ 2 ∂μ ≤ Q).trans (le_abs_self Q)))
        (by positivity)).trans ?_
      have : L * τ * |Q| = ε / 6 * (L / (L + 1) * (|Q| / (|Q| + 1))) := by
        simp only [τ]; field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (mul_le_one₀
        (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)))
    have e3 : L * (1 + 1 / (4 * τ)) * μ.real (s ∩ J δ) ≤ ε / 6 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by positivity)).trans hδ1.le
    have e4 : ∫ z in s ∩ J δ, W₀ z.1 z.2 ∂μ ≤ ε / 6 :=
      (setIntegral_mono_set hWi.integrableOn (ae_of_all _ fun z => (h0 z.1 z.2).2)
        inter_subset_right.eventuallyLE).trans hδ2.le
    linarith
  have hlimit : IsVelocityLimit e (96 * R ^ 5 * (C + 1)) 2 a₁ b₁ K F u W u₀ W₀ :=
    { nonneg_const := ⟨by positivity, hK⟩
      continuous_seq := fun n => ⟨huc n, hWc n⟩
      nonneg := fun t x => ⟨fun n => hn0 n t x, h0 t x⟩
      tendsto_seq := hlimμ.mono fun z hz => (hlim z.1 hz z.2).1
      integrable_sq := hsq₂
      bounded_sq := fun s hs hsI hsF => by
        obtain ⟨Q, hQ⟩ := hsq s hs
          (hsI.trans (prod_mono_left (Ioo_subset_Icc_self.trans hI₁))) hsF
        refine ⟨Q, hQ.mono fun n hn => ?_⟩
        rwa [← hμdef, hμP, Measure.restrict_restrict hs.measurableSet, inter_eq_left.2 hsI]
      integrable_error := hWi
      tendsto_error := htend
      slice_error := fun k => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (Measure.ae_ne volume m)] with t ht hne
        exact hslice t ⟨hI₁ (Ioo_subset_Icc_self ht), hne⟩ k
      subsolution := fun n k l hl χ hχ α β hα hβ hχ0 =>
        (hd n).exists_isCutoffSubsolution hC
          ((Ioo_subset_Icc_self.trans hI₁).trans Ioo_subset_Icc_self) k hl hχ hα hβ hχ0 }
  obtain ⟨V, hV⟩ := hlimit.exists_forall_le ha₁₂ hb₂₁
  refine ⟨min (m - a₂) (b₂ - m), lt_min (by linarith) (by linarith), V, fun t ht hne x => ?_⟩
  have h1 : t ∈ Ioo a₂ b₂ := ⟨by linarith [ht.1, min_le_left (m - a₂) (b₂ - m)],
    by linarith [ht.2, min_le_right (m - a₂) (b₂ - m)]⟩
  exact hV t h1 x (hcont t ⟨hI₁ ⟨by linarith [h1.1], by linarith [h1.2]⟩, hne⟩ x)

end FarTopology.InstantonClosed
