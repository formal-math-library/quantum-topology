/-
Motions of a constant path from tuples acting on the functions of a curve.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Critical
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.OfFunction
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearIntegral
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence

/-!
# Regular tuples

A tuple of Laurent series at the points of a curve which, as a derivation, takes the expansions of
the functions holomorphic off the points to such expansions is the tuple of a motion of the
constant path.  On a function with poles at the points and simple critical points it gives a
function which vanishes at the critical points, and the field is read from the two.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_isMotion_const_of_forall_mem`: the motion.
-/

noncomputable section

open Set Filter Metric Asymptotics HahnSeries CFT CFT.InsertionData StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The expansion of the derivative is the derivative of the expansion. -/
theorem isExpansionAtZero_deriv {c : LaurentSeries ℂ} {F : ℂ → ℂ} (h : c.IsExpansionAtZero F) :
    LaurentSeries.IsExpansionAtZero (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ c)
      (deriv F) := by
  refine ((LaurentSeries.isExpansionAtZero_monomial (-1) 1).mul_series
    h.eulerDerivation).of_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  simp only [Pi.mul_apply, one_mul, zpow_neg_one]
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Fintype ι]

omit [CompactSpace X] in
/-- If functions `φ, ψ` have at the points the expansions of `v g'` and `v f'` for one tuple `v`,
then `φ` times `f'` is `ψ` times `g'`. -/
theorem mul_chartDeriv_eq (P : InsertionData X ι)
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y) {f g φ ψ : X → ℂ}
    (hf : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hg : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y)
    (hφ : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hψ : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ y)
    {a b v : ι → LaurentSeries ℂ} (ha : ∀ i, (a i).IsExpansionAtZero (f ∘ (P.coord i).symm))
    (hb : ∀ i, (b i).IsExpansionAtZero (g ∘ (P.coord i).symm))
    (hφe : ∀ i, (v i * (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (b i))
      ).IsExpansionAtZero (φ ∘ (P.coord i).symm))
    (hψe : ∀ i, (v i * (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (a i))
      ).IsExpansionAtZero (ψ ∘ (P.coord i).symm))
    {y : X} (hy : y ∉ range P.point) : φ y * chartDeriv f y = ψ y * chartDeriv g y := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  set Z : X → ℂ := fun y => φ y * chartDeriv f y - ψ y * chartDeriv g y
  have hopen : IsOpen (range P.point)ᶜ := (finite_range _).isClosed.isOpen_compl
  -- the difference read in any chart
  have hchange : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∀ y ∈ e.source, y ∉ range P.point →
      (φ y * deriv (f ∘ e.symm) (e y) - ψ y * deriv (g ∘ e.symm) (e y) = 0 ↔ Z y = 0) := by
    intro e he y hye hy
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y
    have hyc := mem_chart_source ℂ y
    constructor <;> intro h
    · show φ y * deriv _ _ - ψ y * deriv _ _ = 0
      rw [deriv_comp_symm_eq he hc hye hyc (hf y hy), deriv_comp_symm_eq he hc hye hyc (hg y hy),
        ← mul_assoc, ← mul_assoc, ← sub_mul, h, zero_mul]
    · rw [deriv_comp_symm_eq hc he hyc hye (hf y hy), deriv_comp_symm_eq hc he hyc hye (hg y hy),
        ← mul_assoc, ← mul_assoc, ← sub_mul]
      exact mul_eq_zero_of_left h _
  -- it vanishes next to the points
  have hpt : ∀ i, ∀ᶠ y in 𝓝[≠] (P.point i), Z y = 0 := fun i => by
    obtain ⟨hφm, hsrc, hzero⟩ := P.2 i
    have h := ((hφe i).mul_series (isExpansionAtZero_deriv (ha i))).add_series
      (((hψe i).mul_series (isExpansionAtZero_deriv (hb i))).smul_series (-1))
    have h0 : v i * (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (b i)) *
          (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (a i)) +
        (-1 : ℂ) • (v i * (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (a i)) *
          (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (b i))) = 0 := by
      rw [mul_right_comm]
      ext n
      simp
    rw [h0] at h
    have ht : Tendsto (P.coord i) (𝓝[≠] (P.point i)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [hzero] using ((P.coord i).continuousAt hsrc).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds ((P.coord i).open_source.mem_nhds hsrc)] with y' hne hs h'
        exact hne ((P.coord i).injOn hs hsrc (h'.trans hzero.symm))
    filter_upwards [ht.eventually (show ∀ᶠ s in 𝓝[≠] (0 : ℂ), _ from h),
      eventually_notMem_of_finite (finite_range P.point) _,
      mem_nhdsWithin_of_mem_nhds ((P.coord i).open_source.mem_nhds hsrc)] with y' hsum hy' hs
    refine (hchange _ hφm y' hs hy').1 ?_
    have hz : HasSum (fun n : ℤ => (0 : LaurentSeries ℂ).coeff n * (P.coord i y') ^ n) (0 : ℂ) := by
      simp
    have he := hsum.unique hz
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      (P.coord i).left_inv hs] at he
    linear_combination he
  -- no point is isolated
  have hne : ∀ y : X, (𝓝[≠] y).NeBot := fun y => by
    have hys := mem_chart_source ℂ y
    refine Tendsto.neBot (f := (chartAt ℂ y).symm) (x := 𝓝[≠] (chartAt ℂ y y))
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa [(chartAt ℂ y).left_inv hys] using ((chartAt ℂ y).continuousAt_symm
        ((chartAt ℂ y).map_source hys)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source hys))] with v hne hv h
      exact hne (show v = chartAt ℂ y y by rw [← (chartAt ℂ y).right_inv hv, h])
  -- on each component it vanishes everywhere
  set G : Set X := {y | ∀ᶠ y' in 𝓝[≠] y, Z y' = 0}
  have hdich : ∀ y ∉ range P.point, (∀ᶠ y' in 𝓝 y, Z y' = 0) ∨ ∀ᶠ y' in 𝓝[≠] y, Z y' ≠ 0 := by
    intro y hy
    set e := chartAt ℂ y
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y
    have hys := mem_chart_source ℂ y
    have hev : ∀ᶠ y' in 𝓝 y, y' ∈ e.source ∧ y' ∉ range P.point :=
      (e.open_source.eventually_mem hys).and (hopen.eventually_mem hy)
    have han : ∀ {u : X → ℂ}, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y) →
        AnalyticAt ℂ (u ∘ e.symm) (e y) := fun {u} hu =>
      analyticAt_comp_symm ⟨e, chart_mem_atlas ℂ y⟩ (e.map_source hys) (by
        rw [e.left_inv hys]
        filter_upwards [hopen.eventually_mem hy] with y' h using hu y' h)
    have hQ : AnalyticAt ℂ ((φ ∘ e.symm) * deriv (f ∘ e.symm) - (ψ ∘ e.symm) * deriv (g ∘ e.symm))
        (e y) :=
      ((han hφ).mul (han hf).deriv).sub ((han hψ).mul (han hg).deriv)
    rcases hQ.eventually_eq_zero_or_eventually_ne_zero with h | h
    · left
      filter_upwards [hev, (e.continuousAt hys).eventually h] with y' hy' h'
      refine (hchange e he y' hy'.1 hy'.2).1 ?_
      simpa [e.left_inv hy'.1] using h'
    · right
      have ht : Tendsto e (𝓝[≠] y) (𝓝[≠] (e y)) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(e.continuousAt hys).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (e.open_source.mem_nhds hys)] with y' hne hs h0
        exact hne (e.injOn hs hys h0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev, ht.eventually h] with y' hy' h' h0
      have hQ0 := (hchange e he y' hy'.1 hy'.2).2 h0
      exact h' (by simpa [e.left_inv hy'.1] using hQ0)
  have hGo : IsOpen G := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 hy)] with z hz
    rcases eq_or_ne z y with rfl | hzy
    · exact hy
    · refine nhdsWithin_le_nhds ?_
      have h := hz hzy
      rwa [isOpen_compl_singleton.nhdsWithin_eq hzy] at h
  have hGc : IsClosed G := ⟨isOpen_iff_mem_nhds.2 fun y hy => by
    have hnz : ∀ᶠ y' in 𝓝[≠] y, Z y' ≠ 0 :=
      (hdich y fun ⟨i, hi⟩ => hy (hi ▸ hpt i)).resolve_left fun h =>
        hy (mem_nhdsWithin_of_mem_nhds h)
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 hnz)]
      with z hz
    rcases eq_or_ne z y with rfl | hzy
    · exact hy
    · intro hzG
      have h := hz hzy
      rw [isOpen_compl_singleton.nhdsWithin_eq hzy] at h
      have := hne z
      obtain ⟨w, hw, hw'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hzG).exists
      exact hw hw'⟩
  obtain ⟨i, hi⟩ := hx y
  have hyG : y ∈ G := IsClopen.connectedComponent_subset ⟨hGc, hGo⟩ (hpt i)
    (connectedComponent_eq hi ▸ mem_connectedComponent)
  rcases hdich y hy with h | h
  · exact sub_eq_zero.1 h.self_of_nhds
  · have := hne y
    obtain ⟨w, hw, hw'⟩ := (h.and hyG).exists
    exact absurd hw' hw

namespace PointedCurve

open BordismB

variable {S : MarkedSurface} {m : ℕ}

/-- **Tuples which act on the functions are motions of the constant path.** -/
theorem exists_isMotion_const_of_forall_mem (c : PointedCurve S m)
    {X : PointIndex S m → LaurentSeries ℂ}
    (hX : ∀ f ∈ c.insertion.expansions, (fun i => X i *
      (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (f i))) ∈
        c.insertion.expansions) :
    ∃ V, IsMotion (fun _ => c) 0 V X := by
  classical
  set C := c.complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  let P : InsertionData C.Curve (PointIndex S m) := c.insertion
  have hx : ∀ y : C.Curve, ∃ i, P.point i ∈ connectedComponent y := c.exists_point_mem
  obtain ⟨g, hg, hgp, -, hgs⟩ := exists_function_simpleCritical P hx 1
  have hgp0 : ∀ i, meromorphicOrderAt (g ∘ (P.coord i).symm) 0 < 0 := fun i =>
    (hgp i).trans (WithTop.coe_lt_coe.2 (by norm_num))
  choose b hb using fun i => LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (hgp0 i).ne)
  obtain ⟨φ, hφ, hφe⟩ := hX b ⟨g, hg, hb⟩
  have hΩ : IsOpen (range c.point)ᶜ := (finite_range _).isClosed.isOpen_compl
  have hchart : ∀ e ∈ atlas ℂ S.surface.carrier,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target :=
    fun e he => ⟨C.contMDiffOn_chart e he, C.contMDiffOn_symm ⟨e, he⟩⟩
  have hsmooth : ContMDiffOn (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) ∞ g (range c.point)ᶜ :=
    fun y hy => by
    set χ := chartAt ℂ (M := S.surface.carrier) y
    have hys : y ∈ χ.source := mem_chart_source ℂ y
    have han : AnalyticAt ℂ (g ∘ χ.symm) (χ y) :=
      analyticAt_comp_symm ⟨χ, chart_mem_atlas ℂ y⟩ (χ.map_source hys) (by
        rw [χ.left_inv hys]
        filter_upwards [hΩ.mem_nhds hy] with y' h using hg y' h)
    refine (((han.contDiffAt.restrict_scalars ℝ).contMDiffAt).comp y
      (((hchart χ (chart_mem_atlas ℂ y)).1.contMDiffAt (χ.open_source.mem_nhds hys))
        )).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
    filter_upwards [χ.open_source.mem_nhds hys] with y' h
    exact congrArg g (χ.left_inv h).symm
  refine ⟨_, (exists_isMotion_of_function (c := fun _ : ℝ => c) (isSmoothPath_const c) (t := 0)
    (g := fun _ => g) (O := univ ×ˢ (range c.point)ᶜ) (isOpen_univ.prod hΩ)
    (fun y hy => ⟨trivial, hy⟩) (hsmooth.comp contMDiff_snd.contMDiffOn fun q hq => hq.2)
    (fun τ y hy => hg y hy.2) (φ := φ) (fun y hy => hφ y hy) (fun y hy hb' => ?_)
    (ℓ := X) fun i => ?_).choose_spec⟩
  · have h0 : chartDeriv (X := C.Curve) g y = 0 :=
      by_contra fun h => hb' ((C.bijective_iff_chartDeriv (hg y hy)).2 h)
    refine ⟨?_, chartAt ℂ y, mem_chart_source ℂ y, (hchart _ (chart_mem_atlas ℂ y)).1,
      (hchart _ (chart_mem_atlas ℂ y)).2, ?_⟩
    · obtain ⟨f, hf, hfm, hfo, -⟩ := exists_function_order P hx (z := y) hy
        (T := ∅) (Finset.notMem_empty _) 1
      choose a ha using fun i => LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt (hfm i)
      obtain ⟨ψ, hψ, hψe⟩ := hX a ⟨f, hf, ha⟩
      have h := mul_chartDeriv_eq P hx hf hg hφ hψ ha hb hφe hψe hy
      rw [h0, mul_zero] at h
      rw [deriv_const]
      exact (mul_eq_zero.1 h).resolve_right ((apply_ne_zero_of_order_eq
        ((((finite_range P.point).isClosed.isOpen_compl).eventually_mem hy).mono hf) le_rfl
          hfo).2 rfl)
    · set χ := chartAt ℂ (M := S.surface.carrier) y
      have han : AnalyticAt ℂ (g ∘ χ.symm) (χ y) :=
        analyticAt_comp_symm ⟨χ, chart_mem_atlas ℂ y⟩ (χ.map_source (mem_chart_source ℂ y)) (by
          rw [χ.left_inv (mem_chart_source ℂ y)]
          filter_upwards [hΩ.mem_nhds hy] with y' h using hg y' h)
      have hd : deriv (g ∘ χ.symm) (χ y) = 0 := h0
      have hO := ((han.deriv.differentiableAt.hasDerivAt).isTheta_sub (hgs y hy h0)
        ).isBigO_symm.comp_tendsto (tendsto_id.prodMk (tendsto_const_pure (b := χ y)))
      refine hO.congr' (.of_forall fun v => rfl) ?_
      filter_upwards [han.eventually_analyticAt] with v hv
      show deriv (g ∘ χ.symm) v - deriv (g ∘ χ.symm) (χ y) = _
      rw [hd, sub_zero]
      exact ((DFunLike.congr_fun hv.differentiableAt.hasDerivAt.complexToReal_fderiv.fderiv
        (1 : ℂ)).trans (mul_one _)).symm
  · -- at a point
    set F : ℂ → ℂ := g ∘ (P.coord i).symm
    have hDb := isExpansionAtZero_deriv (hb i)
    have hne := eventually_deriv_ne_zero_of_order_neg (hgp0 i)
    obtain ⟨x, hxe⟩ := LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt
      ((hφe i).meromorphicAt.div hDb.meromorphicAt)
    have hD0 : single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (b i) ≠ 0 := fun h => by
      rw [h] at hDb
      obtain ⟨s, hs, hs'⟩ := (hne.and hDb).exists
      exact hs (hs'.unique (by simp))
    have hxX : x = X i := by
      refine mul_right_cancel₀ hD0 (((hxe.mul_series hDb).of_eventuallyEq ?_).eq_series (hφe i))
      filter_upwards [hne] with s hs
      simp only [Pi.mul_apply, Pi.div_apply]
      exact div_mul_cancel₀ _ hs
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hne.and
      ((((tendsto_symm_nhdsNE (P.coord i) (zero_mem_coord_target P i)).eventually
          (eventually_notMem_of_finite (finite_range P.point) _))).and
        (mem_nhdsWithin_of_mem_nhds ((P.coord i).open_target.mem_nhds
          (zero_mem_coord_target P i)))))
    have hFd : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → DifferentiableAt ℂ F s := fun s hs hs0 =>
      mdifferentiableAt_iff_differentiableAt.1 ((hg _ (hball ⟨hs, hs0⟩).2.1).comp (I' := 𝓘(ℂ)) s
        (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 i).1).contMDiffAt
          ((P.coord i).open_target.mem_nhds (hball ⟨hs, hs0⟩).2.2)).mdifferentiableAt (by simp)))
    refine ⟨r, hr, univ, univ_mem, fun q => F q.2, fun s hs hs0 => ⟨?_, hFd s hs hs0,
      (hball ⟨hs, hs0⟩).1, (hball ⟨hs, hs0⟩).2.1⟩, fun τ _ s _ _ => rfl, hxX ▸ ?_⟩
    · exact DifferentiableAt.comp ((0 : ℝ), s) (g := F) ((hFd s hs hs0).restrictScalars ℝ)
        differentiableAt_snd
    · refine hxe.of_eventuallyEq ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
        with s hs (hs0 : s ≠ 0)
      have h := (((hFd s hs hs0).restrictScalars ℝ).hasFDerivAt.comp ((0 : ℝ), s)
        (f := Prod.snd) hasFDerivAt_snd).fderiv
      rw [show (fun q : ℝ × ℂ => F q.2) = F ∘ Prod.snd from rfl, h]
      simp [F, coordInv, P, Function.comp_def]

end PointedCurve

end FarTopology.ConformalBlocks

end
