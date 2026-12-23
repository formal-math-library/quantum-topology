/-
All edge charts of an orientation run along an edge in the same direction.
-/
import Canon.Lemmas.Skein.Stated.EdgeChartPositive
import Canon.Lemmas.Topology.ConvexFrontierGraph
import Canon.Skein.Stated.Diagram

/-!
# The direction of the edge charts at an edge

Near a boundary point a positive coordinate followed by a similarity shows the surface as the
region on and above the graph of a continuous function.  A positive square standing on an edge
runs to the right in this coordinate along its bottom side, so the direction in which positive
squares pass along an edge is locally constant in the edge parameter, hence constant.  Edge
charts are positive squares, so all of them run the same way, and no two points of an edge are
each before the other.

## Main results

* `SkeinFrame.edgeChart_direction`: the edge parameters increase along the bottom sides of all
  edge charts at an edge, or decrease along all of them.
* `SkeinFrame.not_edgeLT_and_edgeLT`: the order of the points of an edge is asymmetric.
* `SkeinFrame.edgeLT_iff_lt`: on an edge along a chart it is the order of the parameters.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff unitInterval

namespace SkeinFrame

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝₀ : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [FiniteDimensional ℝ E] [IsManifold 𝓝₀ ∞ F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

/-- The positive coordinate at `x₀`, centred there and turned by `α`. -/
def localCoord (x₀ : F) (α : ℂ) (x : F) : ℂ := α * (coord o x₀ x - coord o x₀ x₀)

/-- The point of the chart at `x₀` with a given centred and turned coordinate. -/
def localPoint (x₀ : F) (α : ℂ) (w : ℂ) : F :=
  (extChartAt 𝓝₀ x₀).symm ((frame o x₀).symm (coord o x₀ x₀ + w / α))

/-- The centred and turned coordinate describes the surface near a boundary point `x₀` as the
region on and above the graph of `f`. -/
def IsGraphModel (x₀ : F) (α : ℂ) (f : ℝ → ℝ) (W : Set F) : Prop :=
  α ≠ 0 ∧ Continuous f ∧ IsOpen W ∧ x₀ ∈ W ∧ W ⊆ (chartAt H x₀).source ∧
    (∀ x ∈ W, 0 < (change o x₀ x).det) ∧
    (∀ x ∈ W, f (localCoord o x₀ α x).re ≤ (localCoord o x₀ α x).im ∧
      (x ∈ 𝓝₀.interior F ↔ f (localCoord o x₀ α x).re < (localCoord o x₀ α x).im)) ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), f w.re ≤ w.im →
      localPoint o x₀ α w ∈ W ∧ localCoord o x₀ α (localPoint o x₀ α w) = w ∧
        (frame o x₀).symm (coord o x₀ x₀ + w / α) ∈ (extChartAt 𝓝₀ x₀).target

/-- **Graph models exist at the boundary points.** -/
theorem exists_isGraphModel {x₀ : F} (h₀ : x₀ ∈ 𝓝₀.boundary F) :
    ∃ α f W, IsGraphModel o x₀ α f W := by
  let φ := extChartAt 𝓝₀ x₀
  let C := frame o x₀
  let K : Set ℂ := C.symm ⁻¹' range 𝓝₀
  have hKi : interior K = C.symm ⁻¹' interior (range 𝓝₀) :=
    (C.symm.toHomeomorph.preimage_interior _).symm
  have hpφ : C.symm (coord o x₀ x₀) = φ x₀ := by simp [coord, φ, C]
  have hp : coord o x₀ x₀ ∈ K := by
    rw [mem_preimage, hpφ]
    exact extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  have hpi : coord o x₀ x₀ ∉ interior K := by
    rw [hKi, mem_preimage, hpφ]
    exact fun h => (𝓝₀.isInteriorPoint_iff_not_isBoundaryPoint x₀).1 h h₀
  have hne : (interior K).Nonempty := by
    obtain ⟨v, hv⟩ := 𝓝₀.nonempty_interior
    exact ⟨C v, by rw [hKi, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]; exact hv⟩
  obtain ⟨α, δ, f, hα, hδ, hf, -, hfK⟩ := Convex.exists_frontier_graph
    (𝓝₀.convex_range.linear_preimage C.symm.toLinearEquiv.toLinearMap)
    (𝓝₀.isClosed_range.preimage C.symm.continuous) hne hp hpi
  have hfK' : ∀ w : ℂ, |w.re| < δ → |w.im| < δ →
      (C.symm (coord o x₀ x₀ + w / α) ∈ range 𝓝₀ ↔ f w.re ≤ w.im) ∧
        (C.symm (coord o x₀ x₀ + w / α) ∈ interior (range 𝓝₀) ↔ f w.re < w.im) := fun w h1 h2 =>
    ⟨(hfK w h1 h2).1, Iff.trans (Set.ext_iff.1 hKi _).symm (hfK w h1 h2).2⟩
  have hk : ContinuousOn (localCoord o x₀ α) (chartAt H x₀).source :=
    continuousOn_const.mul ((continuousOn_coord o x₀).sub continuousOn_const)
  obtain ⟨V, hVdet, hVo, hV0⟩ := _root_.eventually_nhds_iff.1 (eventually_det_change_pos o x₀)
  let B : Set ℂ := {w | |w.re| < δ ∧ |w.im| < δ}
  have hB : IsOpen B :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  let W : Set F := ((chartAt H x₀).source ∩ localCoord o x₀ α ⁻¹' B) ∩ V
  have hWo : IsOpen W := (hk.isOpen_inter_preimage (chartAt H x₀).open_source hB).inter hVo
  have hx₀ : x₀ ∈ W := ⟨⟨mem_chart_source H x₀, by simp [B, localCoord, hδ]⟩, hV0⟩
  have hback : ∀ x, C.symm (coord o x₀ x₀ + localCoord o x₀ α x / α) = φ x := fun x => by
    rw [localCoord, mul_div_cancel_left₀ _ hα, add_sub_cancel]
    simp [coord, φ, C]
  refine ⟨α, f, W, hα, hf, hWo, hx₀, fun x hx => hx.1.1, fun x hx => hVdet x hx.2,
    fun x hx => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hfK' _ hx.1.2.1 hx.1.2.2
    rw [hback x] at h1 h2
    have hxs : x ∈ φ.source := by rw [extChartAt_source]; exact hx.1.1
    refine ⟨h1.1 (extChartAt_target_subset_range x₀ (φ.map_source hxs)), Iff.trans ?_ h2⟩
    rw [show x ∈ 𝓝₀.interior F ↔ 𝓝₀.IsInteriorPoint x from Iff.rfl,
      𝓝₀.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hx.1.1]
    exact ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h,
      fun h => (chartAt H x₀).mem_interior_extend_target ((chartAt H x₀).map_source hx.1.1) h⟩
  · have himg : φ '' W ∈ 𝓝[range 𝓝₀] φ x₀ := by
      rw [← map_extChartAt_nhds x₀]
      exact Filter.image_mem_map (hWo.mem_nhds hx₀)
    obtain ⟨O, hO, hxO, hOW⟩ := mem_nhdsWithin.1 himg
    let e : ℂ → E := fun w => C.symm (coord o x₀ x₀ + w / α)
    have he : Continuous e := by fun_prop
    have he0 : e 0 = φ x₀ := by simp [e, hpφ]
    filter_upwards [(hO.preimage he).mem_nhds (by rwa [mem_preimage, he0]),
      hB.mem_nhds (show (0 : ℂ) ∈ B by simp [B, hδ])] with w hwO hwB hw
    obtain ⟨x, hxW, hxe⟩ := hOW ⟨hwO, (hfK' w hwB.1 hwB.2).1.2 hw⟩
    have hxs : x ∈ φ.source := by rw [extChartAt_source]; exact hxW.1.1
    have hpt : localPoint o x₀ α w = x := by
      show φ.symm (e w) = x
      rw [← hxe, φ.left_inv hxs]
    refine ⟨hpt ▸ hxW, ?_, (congrArg (· ∈ φ.target) hxe).mp (φ.map_source hxs)⟩
    rw [hpt, localCoord, show coord o x₀ x = C (φ x) from rfl, hxe,
      ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_left, mul_div_cancel₀ _ hα]

/-- An affine map of the plane preserves orientation. -/
theorem isOrientationPreservingAt_affine {a : ℂ} (ha : a ≠ 0) (d w : ℂ) :
    IsOrientationPreservingAt (fun z => a * z + d) w := by
  refine isOrientationPreservingAt_of_hasFDerivAt (L := ContinuousLinearMap.mul ℝ ℂ a)
    (((ContinuousLinearMap.mul ℝ ℂ a).hasFDerivAt (x := w)).add_const d)
    (Filter.Eventually.of_forall fun z => by fun_prop) ?_
  show 0 < LinearMap.det (ContinuousLinearMap.mul ℝ ℂ a : ℂ →ₗ[ℝ] ℂ)
  rw [show (ContinuousLinearMap.mul ℝ ℂ a : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ a from rfl,
    ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 ha

/-- Positivity read in the coordinate of a graph model. -/
theorem IsGraphModel.isPositiveAt_iff {x₀ : F} {α : ℂ} {f : ℝ → ℝ} {W : Set F}
    (hM : IsGraphModel o x₀ α f W) {ψ : ℂ → F} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn ψ U) (hm : MapsTo ψ U (𝓝₀.interior F)) {c : ℂ} (hcU : c ∈ U)
    (hcW : ψ c ∈ W) :
    IsOrientationPreservingAt (fun z => localCoord o x₀ α (ψ z)) c ↔ IsPositiveAt o ψ c := by
  obtain ⟨hα, -, -, -, hsrc, hdet, -⟩ := hM
  rw [← isPositiveAt_iff_coord o hU hc hm hcU (hsrc hcW) (hdet _ hcW)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ((isOrientationPreservingAt_affine (inv_ne_zero hα) (coord o x₀ x₀) _).comp h).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp [localCoord, Function.comp, hα]
  · refine ((isOrientationPreservingAt_affine hα (-(α * coord o x₀ x₀)) _).comp h).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [localCoord, Function.comp_apply]
    ring

variable [SecondCountableTopology F] (S : ArcMarkedSurface 𝓝₀ F) (b : S.Edge)

/-- A positive square standing on the part `J` of the edge. -/
def IsEdgeSquare (J : Set I) (ψ : ℂ → F) (c : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ ContinuousOn ψ (BottomDirection.box c R) ∧ InjOn ψ (BottomDirection.box c R) ∧
    (∀ z ∈ BottomDirection.box c R, z.im = c.im - R → ψ z ∈ S.edge b '' J) ∧
    (∀ z ∈ BottomDirection.box c R, c.im - R < z.im → ψ z ∈ 𝓝₀.interior F) ∧
    IsPositiveAt o ψ c

/-- The positive squares on the part `J` of the edge run in the direction `ε`. -/
def Runs (J : Set I) (ε : Bool) : Prop :=
  ∀ ψ c R, IsEdgeSquare o S b J ψ c R → ∀ x x' : ℝ, c.re - R ≤ x → x < x' → x' ≤ c.re + R →
    ∀ u v : I, ψ ⟨x, c.im - R⟩ = S.edge b u → ψ ⟨x', c.im - R⟩ = S.edge b v →
      cond ε (u < v) (v < u)

omit [IsManifold 𝓝₀ ∞ F] [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [SecondCountableTopology F] in
/-- An edge is injective. -/
theorem injective_edge : Function.Injective (S.edge b) := fun u v h =>
  congrArg Prod.snd (S.injective (a₁ := (b, u)) (a₂ := (b, v)) h)

/-- The membership in a square, in coordinates. -/
theorem mem_box {c z : ℂ} {R : ℝ} : z ∈ BottomDirection.box c R ↔
    (c.re - R ≤ z.re ∧ z.re ≤ c.re + R) ∧ c.im - R ≤ z.im ∧ z.im ≤ c.im + R :=
  Iff.rfl

/-- The open square is open, connected and contained in the closed square. -/
theorem isOpen_openBox (c : ℂ) (R : ℝ) :
    IsOpen (Ioo (c.re - R) (c.re + R) ×ℂ Ioo (c.im - R) (c.im + R)) ∧
      IsPreconnected (Ioo (c.re - R) (c.re + R) ×ℂ Ioo (c.im - R) (c.im + R)) ∧
      Ioo (c.re - R) (c.re + R) ×ℂ Ioo (c.im - R) (c.im + R) ⊆ BottomDirection.box c R :=
  ⟨(isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im),
    (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected,
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩⟩

omit [SecondCountableTopology F] in
/-- **A positive square runs to the right in a graph model that holds its bottom side.** -/
theorem re_localCoord_lt {x₀ : F} {α : ℂ} {f : ℝ → ℝ} {W : Set F}
    (hM : IsGraphModel o x₀ α f W) {J : Set I} (hJ : S.edge b '' J ⊆ W) {ψ : ℂ → F} {c : ℂ}
    {R : ℝ} (hψ : IsEdgeSquare o S b J ψ c R) {x x' : ℝ} (hx : c.re - R ≤ x) (hxx : x < x')
    (hx' : x' ≤ c.re + R) :
    (localCoord o x₀ α (ψ ⟨x, c.im - R⟩)).re < (localCoord o x₀ α (ψ ⟨x', c.im - R⟩)).re := by
  obtain ⟨hR, hc, hi, hbot, habove, hpos⟩ := hψ
  have hM' := hM
  obtain ⟨hα, hf, hWo, -, hsrc, -, hgraph, -⟩ := hM
  have hk : ContinuousOn (localCoord o x₀ α) W :=
    continuousOn_const.mul (((continuousOn_coord o x₀).mono hsrc).sub continuousOn_const)
  have hki : InjOn (localCoord o x₀ α) W := fun y hy y' hy' h => by
    refine injOn_coord o x₀ (hsrc hy) (hsrc hy') ?_
    simpa [localCoord, hα] using h
  let β : ℝ → ℂ := fun s => ⟨s, c.im - R⟩
  have hβ : Continuous β :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hβb : ∀ s ∈ Icc (c.re - R) (c.re + R), β s ∈ BottomDirection.box c R := fun s hs =>
    mem_box.2 ⟨hs, le_refl (c.im - R), by simp only [β]; linarith⟩
  have hβW : ∀ s ∈ Icc (c.re - R) (c.re + R), ψ (β s) ∈ W := fun s hs =>
    hJ (hbot _ (hβb s hs) rfl)
  have hline : ∀ y ∈ W, y ∈ range (S.edge b) →
      (localCoord o x₀ α y).im = f (localCoord o x₀ α y).re := by
    rintro y hy ⟨u, rfl⟩
    refine le_antisymm (not_lt.1 fun h => ?_) (hgraph _ hy).1
    exact (𝓝₀.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hgraph _ hy).2.2 h) (S.edge_mem b u)
  let q : ℝ → ℝ := fun s => (localCoord o x₀ α (ψ (β s))).re
  have hqc : ContinuousOn q (Icc (c.re - R) (c.re + R)) :=
    Complex.continuous_re.comp_continuousOn (hk.comp (hc.comp hβ.continuousOn hβb) hβW)
  have hqi : InjOn q (Icc (c.re - R) (c.re + R)) := fun s hs s' hs' h => by
    have hb : ∀ t ∈ Icc (c.re - R) (c.re + R), ψ (β t) ∈ range (S.edge b) := fun t ht =>
      image_subset_range _ _ (hbot _ (hβb t ht) rfl)
    have h2 := hki (hβW s hs) (hβW s' hs') (Complex.ext h (by
      rw [hline _ (hβW s hs) (hb s hs), hline _ (hβW s' hs') (hb s' hs')]
      exact congrArg f h))
    exact congrArg Complex.re (hi (hβb s hs) (hβb s' hs') h2)
  have hcm : c.re ∈ Icc (c.re - R) (c.re + R) := ⟨by linarith, by linarith⟩
  have hpre : (ψ ⁻¹' W) ∈ 𝓝[BottomDirection.box c R] β c.re :=
    hc.continuousWithinAt (hβb _ hcm) (hWo.mem_nhds (hβW _ hcm))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  let r : ℝ := min (r₀ / 4) (R / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrR : r ≤ R / 2 := min_le_right _ _
  let d : ℂ := ⟨c.re, c.im - R + r⟩
  have hsub : BottomDirection.box d r ⊆ BottomDirection.box c R := fun z hz => by
    rw [mem_box] at hz ⊢
    simp only [d] at hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hdW : ∀ z ∈ BottomDirection.box d r, ψ z ∈ W := fun z hz => by
    refine hball ⟨?_, hsub hz⟩
    rw [mem_box] at hz
    simp only [d] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |(z - β c.re).re| ≤ r := by
      rw [Complex.sub_re, abs_le]; simp only [β]; constructor <;> linarith [hz.1.1, hz.1.2]
    have h2 : |(z - β c.re).im| ≤ 2 * r := by
      rw [Complex.sub_im, abs_le]; simp only [β]; constructor <;> linarith [hz.2.1, hz.2.2]
    linarith [min_le_left (r₀ / 4) (R / 2)]
  obtain ⟨hUo, hUc, hUs⟩ := isOpen_openBox c R
  have hUm : MapsTo ψ (Ioo (c.re - R) (c.re + R) ×ℂ Ioo (c.im - R) (c.im + R))
      (𝓝₀.interior F) := fun z hz => habove z (hUs hz) hz.2.1
  have hdU : d ∈ Ioo (c.re - R) (c.re + R) ×ℂ Ioo (c.im - R) (c.im + R) := by
    exact ⟨⟨by simp only [d]; linarith, by simp only [d]; linarith⟩,
      by simp only [d]; linarith, by simp only [d]; linarith⟩
  have hposd : IsPositiveAt o ψ d := IsPositiveAt.of_isPreconnected o hUo hUc (hc.mono hUs)
    (hi.mono hUs) hUm ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ hdU hpos
  have hdd : d ∈ BottomDirection.box d r :=
    mem_box.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hg := (hM'.isPositiveAt_iff o hUo (hc.mono hUs) hUm hdU (hdW d hdd)).2 hposd
  have key : q (c.re - r) < q c.re := by
    have h := BottomDirection.re_lt_re (g := fun z => localCoord o x₀ α (ψ z)) (c := d)
      (x := c.re - r) (x' := c.re) hr
      (hk.comp (hc.mono hsub) hdW) (fun z hz w hw h => hi (hsub hz) (hsub hw)
        (hki (hdW z hz) (hdW w hw) h)) hg hf
      (fun z hz hzb => hline _ (hdW z hz) (image_subset_range _ _
        (hbot z (hsub hz) (by rw [hzb]; simp [d]))))
      (fun z hz hzb => (hgraph _ (hdW z hz)).2.1 (habove z (hsub hz) (by
        simp only [d] at hzb; linarith)))
      (by simp [d]) (by linarith) (by simp [d]; linarith)
    simpa [q, β, d] using h
  rcases hqc.strictMonoOn_of_injOn_Icc' (by linarith) hqi with h | h
  · exact h ⟨hx, hxx.le.trans hx'⟩ ⟨hx.trans hxx.le, hx'⟩ hxx
  · exact absurd (h ⟨by linarith, by linarith⟩ hcm (show c.re - r < c.re by linarith))
      (not_lt.2 key.le)

omit [SecondCountableTopology F] in
/-- **Every point of an edge has a part around it along which all positive squares run alike,
and positive squares stand on every part that is a neighbourhood.** -/
theorem exists_runs_and_exists_isEdgeSquare (u₀ : I) :
    (∃ J ∈ 𝓝 u₀, ∃ ε, Runs o S b J ε) ∧ ∀ J ∈ 𝓝 u₀, ∃ ψ c R, IsEdgeSquare o S b J ψ c R := by
  obtain ⟨α, f, W, hM⟩ := exists_isGraphModel o (S.edge_mem b u₀)
  have hM' := hM
  obtain ⟨hα, hf, hWo, hx₀, hsrc, -, hgraph, hsurj⟩ := hM
  let k : I → ℂ := fun u => localCoord o (S.edge b u₀) α (S.edge b u)
  have hpre : S.edge b ⁻¹' W ∈ 𝓝 u₀ :=
    (S.edge b).continuous.continuousAt (hWo.mem_nhds hx₀)
  have hk : ContinuousOn k (S.edge b ⁻¹' W) :=
    (continuousOn_const.mul (((continuousOn_coord o _).mono hsrc).sub continuousOn_const)).comp
      (S.edge b).continuous.continuousOn fun u hu => hu
  have hkim : ∀ u ∈ S.edge b ⁻¹' W, (k u).im = f (k u).re := fun u hu => by
    refine le_antisymm (not_lt.1 fun h => ?_) (hgraph _ hu).1
    exact (𝓝₀.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hgraph _ hu).2.2 h) (S.edge_mem b u)
  have hki : InjOn (fun u => (k u).re) (S.edge b ⁻¹' W) := fun u hu v hv h => by
    have e : k u = k v := Complex.ext h (by rw [hkim u hu, hkim v hv]; exact congrArg f h)
    refine injective_edge S b (injOn_coord o _ (hsrc hu) (hsrc hv) ?_)
    simpa [k, localCoord, hα] using e
  -- intervals around the point
  have hint : ∀ N ∈ 𝓝 u₀, ∃ a a' : ℝ, a < a' ∧ Icc a a' ⊆ Icc (0 : ℝ) 1 ∧
      {u : I | (u : ℝ) ∈ Icc a a'} ∈ 𝓝 u₀ ∧ {u : I | (u : ℝ) ∈ Icc a a'} ⊆ N := fun N hN => by
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨max 0 ((u₀ : ℝ) - η / 2), min 1 ((u₀ : ℝ) + η / 2),
      lt_min (max_lt one_pos (by linarith [u₀.2.2])) (max_lt (by linarith [u₀.2.1]) (by linarith)),
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _), ?_, fun u hu => hball ?_⟩
    · filter_upwards [Metric.ball_mem_nhds u₀ (half_pos hη)] with u hu
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hu
      exact ⟨max_le u.2.1 (by linarith), le_min u.2.2 (by linarith)⟩
    · obtain ⟨h1, h2⟩ := hu
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) ((u₀ : ℝ) - η / 2)],
        by linarith [min_le_right (1 : ℝ) ((u₀ : ℝ) + η / 2)]⟩
  let φ : ℝ → ℝ := fun t => (k (projIcc 0 1 zero_le_one t)).re
  have hφ : ∀ a a' : ℝ, Icc a a' ⊆ Icc (0 : ℝ) 1 →
      {u : I | (u : ℝ) ∈ Icc a a'} ⊆ S.edge b ⁻¹' W →
      ContinuousOn φ (Icc a a') ∧ InjOn φ (Icc a a') := fun a a' h01 hW => by
    have hm : MapsTo (projIcc (0 : ℝ) 1 zero_le_one) (Icc a a') (S.edge b ⁻¹' W) := fun t ht =>
      hW (by
        show ((projIcc (0 : ℝ) 1 zero_le_one t : I) : ℝ) ∈ Icc a a'
        rw [projIcc_of_mem _ (h01 ht)]
        exact ht)
    refine ⟨Complex.continuous_re.comp_continuousOn
      (hk.comp continuous_projIcc.continuousOn hm), fun t ht t' ht' h => ?_⟩
    have e := congrArg Subtype.val (hki (hm ht) (hm ht') h)
    rwa [projIcc_of_mem _ (h01 ht), projIcc_of_mem _ (h01 ht')] at e
  constructor
  · obtain ⟨a, a', haa, h01, hJ, hJW⟩ := hint _ hpre
    obtain ⟨hφc, hφi⟩ := hφ a a' h01 hJW
    have hφu : ∀ u : I, φ u = (k u).re := fun u => by simp [φ]
    have hrun : ∀ ψ c R, IsEdgeSquare o S b {u : I | (u : ℝ) ∈ Icc a a'} ψ c R →
        ∀ x x' : ℝ, c.re - R ≤ x → x < x' → x' ≤ c.re + R →
        ∀ u v : I, ψ ⟨x, c.im - R⟩ = S.edge b u → ψ ⟨x', c.im - R⟩ = S.edge b v →
          (u : ℝ) ∈ Icc a a' ∧ (v : ℝ) ∈ Icc a a' ∧ φ u < φ v := by
      intro ψ c R hψ x x' hx hxx hx' u v hu hv
      have h := re_localCoord_lt o S b hM' (by rintro _ ⟨w, hw, rfl⟩; exact hJW hw) hψ hx hxx hx'
      have hmem : ∀ (s : ℝ) (w : I), c.re - R ≤ s → s ≤ c.re + R →
          ψ ⟨s, c.im - R⟩ = S.edge b w → (w : ℝ) ∈ Icc a a' := fun s w h1 h2 h3 => by
        obtain ⟨w', hw', e⟩ := hψ.2.2.2.1 ⟨s, c.im - R⟩
          (mem_box.2 ⟨⟨h1, h2⟩, le_refl (c.im - R), by
            show c.im - R ≤ c.im + R
            linarith [hψ.1]⟩) rfl
        rwa [← injective_edge S b (e.trans h3)]
      refine ⟨hmem x u hx (hxx.le.trans hx') hu, hmem x' v (hx.trans hxx.le) hx' hv, ?_⟩
      rw [hφu, hφu]
      rw [hu, hv] at h
      exact h
    refine ⟨_, hJ, ?_⟩
    rcases hφc.strictMonoOn_of_injOn_Icc' haa.le hφi with h | h
    · refine ⟨true, fun ψ c R hψ x x' hx hxx hx' u v hu hv => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hrun ψ c R hψ x x' hx hxx hx' u v hu hv
      exact Subtype.coe_lt_coe.1 ((h.lt_iff_lt h1 h2).1 h3)
    · refine ⟨false, fun ψ c R hψ x x' hx hxx hx' u v hu hv => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hrun ψ c R hψ x x' hx hxx hx' u v hu hv
      exact Subtype.coe_lt_coe.1 ((h.lt_iff_gt h1 h2).1 h3)
  · intro N hN
    let pt : ℂ → F := localPoint o (S.edge b u₀) α
    obtain ⟨δ, hδ, hgood⟩ := Metric.mem_nhds_iff.1 hsurj
    have hk0 : k u₀ = 0 := by simp [k, localCoord]
    have hsmall : ∀ᶠ u in 𝓝 u₀, u ∈ S.edge b ⁻¹' W ∧ ‖k u‖ < δ / 4 ∧ u ∈ N := by
      have h1 : ∀ᶠ u in 𝓝 u₀, ‖k u‖ < δ / 4 :=
        (hk.continuousAt hpre).norm.eventually_lt continuousAt_const (by
          rw [hk0, norm_zero]; linarith)
      exact Filter.eventually_mem_set.2 hpre |>.and (h1.and hN)
    obtain ⟨a, a', haa, h01, -, hJ⟩ := hint _ hsmall
    obtain ⟨hφc, hφi⟩ := hφ a a' h01 fun u hu => (hJ hu).1
    let L := min (φ a) (φ a')
    let L' := max (φ a) (φ a')
    have hLL : L < L' := min_lt_max.2 fun h =>
      haa.ne (hφi (left_mem_Icc.2 haa.le) (right_mem_Icc.2 haa.le) h)
    have hab : ∀ s ∈ Icc L L', ∃ u : I, (u : ℝ) ∈ Icc a a' ∧ (k u).re = s := fun s hs => by
      have hs' : s ∈ φ '' uIcc a a' :=
        intermediate_value_uIcc (by rwa [uIcc_of_le haa.le]) hs
      rw [uIcc_of_le haa.le] at hs'
      obtain ⟨t, ht, rfl⟩ := hs'
      exact ⟨projIcc 0 1 zero_le_one t, by rwa [projIcc_of_mem _ (h01 ht)], rfl⟩
    let R : ℝ := min ((L' - L) / 2) (δ / 8)
    have hR : 0 < R := lt_min (by linarith) (by linarith)
    let c : ℂ := ⟨(L + L') / 2, R⟩
    let h : ℂ → ℂ := fun z => ⟨z.re, z.im + f z.re⟩
    have hh : Continuous h := Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Complex.continuous_im.add (hf.comp Complex.continuous_re)))
    have hL : ∀ z ∈ BottomDirection.box c R, z.re ∈ Icc L L' := fun z hz => by
      rw [mem_box] at hz
      simp only [c] at hz
      exact ⟨by linarith [hz.1.1, min_le_left ((L' - L) / 2) (δ / 8)],
        by linarith [hz.1.2, min_le_left ((L' - L) / 2) (δ / 8)]⟩
    have hgood' : ∀ z ∈ BottomDirection.box c R, f (h z).re ≤ (h z).im ∧
        pt (h z) ∈ W ∧ localCoord o (S.edge b u₀) α (pt (h z)) = h z ∧
        (frame o (S.edge b u₀)).symm (coord o (S.edge b u₀) (S.edge b u₀) + h z / α) ∈
          (extChartAt 𝓝₀ (S.edge b u₀)).target := fun z hz => by
      obtain ⟨u, hu, hus⟩ := hab z.re (hL z hz)
      obtain ⟨huW, hus', -⟩ := hJ hu
      have e1 : |f z.re| < δ / 4 := by
        rw [← hus, ← hkim u huW]
        exact (Complex.abs_im_le_norm _).trans_lt hus'
      have e2 : |z.re| < δ / 4 := hus ▸ (Complex.abs_re_le_norm _).trans_lt hus'
      rw [mem_box] at hz
      simp only [c] at hz
      have hle : f (h z).re ≤ (h z).im := by simp only [h]; linarith [hz.2.1]
      refine ⟨hle, hgood (mem_ball_zero_iff.2
        ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)) hle⟩
      have e3 : |z.im + f z.re| ≤ |z.im| + |f z.re| := abs_add_le _ _
      have e4 : |z.im| ≤ δ / 4 := abs_le.2
        ⟨by linarith [hz.2.1, min_le_right ((L' - L) / 2) (δ / 8)],
          by linarith [hz.2.2, min_le_right ((L' - L) / 2) (δ / 8)]⟩
      simp only [h]
      linarith
    obtain ⟨hUo, -, hUs⟩ := isOpen_openBox c R
    have hψc : ContinuousOn (fun z => pt (h z)) (BottomDirection.box c R) :=
      (continuousOn_extChartAt_symm _).comp (by fun_prop) fun z hz => (hgood' z hz).2.2.2
    have habove : ∀ z ∈ BottomDirection.box c R, c.im - R < z.im →
        pt (h z) ∈ 𝓝₀.interior F := fun z hz hzR => by
      obtain ⟨-, hW', hco, -⟩ := hgood' z hz
      refine (hgraph _ hW').2.2 ?_
      rw [hco]
      simp only [h, c] at hzR ⊢
      linarith
    refine ⟨fun z => pt (h z), c, R, hR, hψc, fun z hz w hw e => ?_, fun z hz hzR => ?_,
      habove, ?_⟩
    · have e' := congrArg (localCoord o (S.edge b u₀) α) e
      rw [(hgood' z hz).2.2.1, (hgood' w hw).2.2.1] at e'
      have h1 : z.re = w.re := by simpa [h] using congrArg Complex.re e'
      have h2 : z.im + f z.re = w.im + f w.re := by simpa [h] using congrArg Complex.im e'
      exact Complex.ext h1 (by rw [h1] at h2; linarith)
    · obtain ⟨u, hu, hus⟩ := hab z.re (hL z hz)
      obtain ⟨huW, -, huN⟩ := hJ hu
      refine ⟨u, huN, ?_⟩
      obtain ⟨-, hW', hco, -⟩ := hgood' z hz
      refine injOn_coord o _ (hsrc huW) (hsrc hW') ?_
      have e : k u = localCoord o (S.edge b u₀) α (pt (h z)) := by
        rw [hco]
        refine Complex.ext hus ?_
        rw [hkim u huW, hus]
        simp only [h, c] at hzR ⊢
        linarith
      simpa [k, localCoord, hα] using e
    · have hcU : c ∈ Ioo (c.re - R) (c.re + R) ×ℂ Ioo (c.im - R) (c.im + R) :=
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      rw [← hM'.isPositiveAt_iff o hUo (hψc.mono hUs) (fun z hz => habove z (hUs hz) hz.2.1) hcU
        (hgood' c (hUs hcU)).2.1]
      have hpres : IsOrientationPreservingAt h c := by
        refine isOrientationPreservingAt_of_segment one_pos hh.continuousOn fun t _ y hy e => ?_
        have h1 := congrArg Complex.re e
        have h2 := congrArg Complex.im e
        simp only [h, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im, smul_eq_mul] at h1 h2
        have hre : y.re = c.re := by linarith
        rw [hre] at h2
        exact hy.2 (Complex.ext hre (by linarith))
      refine hpres.congr (Filter.eventually_of_mem (hUo.mem_nhds hcU) fun z hz => ?_)
      exact ((hgood' z (hUs hz)).2.2.1).symm

omit [SecondCountableTopology F] in
/-- **All positive squares run along the edge in one direction.** -/
theorem exists_forall_runs : ∃ ε, ∀ u : I, ∃ J ∈ 𝓝 u, Runs o S b J ε := by
  choose J hJ ε hε using fun u => (exists_runs_and_exists_isEdgeSquare o S b u).1
  have hloc : IsLocallyConstant ε := by
    refine (IsLocallyConstant.iff_eventually_eq ε).2 fun u => ?_
    obtain ⟨N, hNJ, hNo, hNu⟩ := mem_nhds_iff.1 (hJ u)
    filter_upwards [hNo.mem_nhds hNu] with v hv
    obtain ⟨ψ, c, R, hψ⟩ := (exists_runs_and_exists_isEdgeSquare o S b v).2 _
      (Filter.inter_mem (Filter.mem_of_superset (hNo.mem_nhds hv) hNJ) (hJ v))
    obtain ⟨hR, hc, hi, hbot, habove, hpos⟩ := hψ
    have hl : (⟨c.re - R, c.im - R⟩ : ℂ) ∈ BottomDirection.box c R :=
      ⟨⟨le_refl _, show c.re - R ≤ c.re + R by linarith⟩, le_refl _,
        show c.im - R ≤ c.im + R by linarith⟩
    have hr : (⟨c.re + R, c.im - R⟩ : ℂ) ∈ BottomDirection.box c R :=
      ⟨⟨show c.re - R ≤ c.re + R by linarith, le_refl _⟩, le_refl _,
        show c.im - R ≤ c.im + R by linarith⟩
    obtain ⟨p, -, hp⟩ := hbot _ hl rfl
    obtain ⟨p', -, hp'⟩ := hbot _ hr rfl
    have h1 := hε u ψ c R ⟨hR, hc, hi, fun z hz hzb =>
      image_mono inter_subset_left (hbot z hz hzb), habove, hpos⟩
      _ _ le_rfl (by linarith) le_rfl p p' hp.symm hp'.symm
    have h2 := hε v ψ c R ⟨hR, hc, hi, fun z hz hzb =>
      image_mono inter_subset_right (hbot z hz hzb), habove, hpos⟩
      _ _ le_rfl (by linarith) le_rfl p p' hp.symm hp'.symm
    cases hu : ε u <;> cases hv' : ε v <;> simp only [hu, hv', cond] at h1 h2
    · rfl
    · exact absurd h2 h1.not_gt
    · exact absurd h1 h2.not_gt
    · rfl
  exact ⟨ε 0, fun u => ⟨J u, hJ u, hloc.apply_eq_of_preconnectedSpace u 0 ▸ hε u⟩⟩

/-- **All edge charts at an edge run in the same direction.** -/
theorem edgeChart_direction :
    ∃ ε : Bool, ∀ T, S.IsEdgeChart o b T → ∀ p q : SkeinCube, p.1.2.1 = -1 → q.1.2.1 = -1 →
      p.1.1 < q.1.1 → ∀ u v : I, (T p).1 = S.edge b u → (T q).1 = S.edge b v →
        cond ε (u < v) (v < u) := by
  have := S.t2Space
  obtain ⟨ε, hε⟩ := exists_forall_runs o S b
  refine ⟨ε, fun T hT p q hp hq hpq u v hu hv => ?_⟩
  obtain ⟨hinj, hside⟩ := planar_properties o hT
  let β : ℝ → ℂ := fun s => ⟨s, -1⟩
  have hβ : Continuous β :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hβb : ∀ s ∈ Icc (-1 : ℝ) 1, β s ∈ BottomDirection.box 0 1 := fun s hs => by
    refine mem_box.2 ⟨?_, ?_, ?_⟩ <;> simp [β, hs.1, hs.2]
  have hex : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ w : I, S.edge b w = planar T (β s) := fun s hs =>
    (hside _ (hβb s hs)).2 rfl
  choose! w hw using hex
  have hwc : ContinuousOn w (Icc (-1 : ℝ) 1) := by
    rw [((S.edge b).continuous.isClosedEmbedding (injective_edge S b)).isEmbedding.isInducing
      |>.continuousOn_iff]
    exact ((continuous_planar T).comp hβ).continuousOn.congr hw
  have hwi : InjOn (fun s => (w s : ℝ)) (Icc (-1 : ℝ) 1) := fun s hs s' hs' h => by
    have e : planar T (β s) = planar T (β s') := by
      rw [← hw s hs, ← hw s' hs', show w s = w s' from Subtype.ext h]
    exact congrArg Complex.re (hinj (hβb s hs) (hβb s' hs') e)
  have hwc' : ContinuousOn (fun s => (w s : ℝ)) (Icc (-1 : ℝ) 1) :=
    continuous_subtype_val.comp_continuousOn hwc
  obtain ⟨J, hJ, hrun⟩ := hε (w 0)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, hη, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hwc 0 h0 hJ : w ⁻¹' J ∈ 𝓝[Icc (-1 : ℝ) 1] 0)
  let r : ℝ := min (η / 2) (1 / 2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr' : r ≤ 1 / 2 := min_le_right _ _
  let c : ℂ := ⟨0, -1 + r⟩
  have hsub : BottomDirection.box c r ⊆ BottomDirection.box 0 1 := fun z hz => by
    rw [mem_box] at hz ⊢
    simp only [c, Complex.zero_re, Complex.zero_im] at hz ⊢
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩
  have hsq : IsEdgeSquare o S b J (planar T) c r := by
    refine ⟨hr, (continuous_planar T).continuousOn, hinj.mono hsub, fun z hz hzb => ?_,
      fun z hz hzb => ?_, isPositiveAt_planar o hT ?_⟩
    · have hzr := (mem_box.1 hz).1
      simp only [c] at hzr hzb
      have hz1 : z.re ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨w z.re, hball ⟨?_, hz1⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [min_le_left (η / 2) (1 / 2)]
      · rw [hw _ hz1]
        congr 1
        exact Complex.ext rfl (by simp only [β]; linarith)
    · refine (𝓝₀.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ?_
      have := ((hside z (hsub hz)).1).1 h
      simp only [c] at hzb
      linarith
    · exact ⟨⟨by simp [c], by simp [c]⟩, by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hends := hrun (planar T) c r hsq (-r) r (by simp [c]) (by linarith) (by simp [c])
    (w (-r)) (w r)
    (by rw [hw _ ⟨by linarith, by linarith⟩]; congr 1; apply Complex.ext <;> simp [c, β])
    (by rw [hw _ ⟨by linarith, by linarith⟩]; congr 1; apply Complex.ext <;> simp [c, β])
  have hw' : ∀ (x : SkeinCube) (y : I), x.1.2.1 = -1 → (T x).1 = S.edge b y → w x.1.1 = y :=
    fun x y hx hy => injective_edge S b (by
      rw [hw _ ⟨x.2.1.1, x.2.2.1⟩, ← hy, ← planar_eq o hT x, hx])
  rw [← hw' p u hp hu, ← hw' q v hq hv]
  have hI : ∀ {s : ℝ}, |s| ≤ 1 → s ∈ Icc (-1 : ℝ) 1 := fun h => abs_le.1 h
  rcases hwc'.strictMonoOn_of_injOn_Icc' (by norm_num) hwi with h | h <;> cases ε <;>
    simp only [cond] at hends ⊢
  · exact absurd (h ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show -r < r by linarith))
      (not_lt.2 (Subtype.coe_le_coe.2 hends.le))
  · exact Subtype.coe_lt_coe.1 (h ⟨p.2.1.1, p.2.2.1⟩ ⟨q.2.1.1, q.2.2.1⟩ hpq)
  · exact Subtype.coe_lt_coe.1 (h ⟨p.2.1.1, p.2.2.1⟩ ⟨q.2.1.1, q.2.2.1⟩ hpq)
  · exact absurd (h ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show -r < r by linarith))
      (not_lt.2 (Subtype.coe_le_coe.2 hends.le))

/-- Points in the order of an edge lie on it, with parameters in the direction of its charts. -/
theorem edgeLT_parameters : ∃ ε : Bool, ∀ x y, S.EdgeLT o b x y →
    ∃ u v : I, x = S.edge b u ∧ y = S.edge b v ∧ cond ε (u < v) (v < u) := by
  obtain ⟨ε, hε⟩ := edgeChart_direction o S b
  refine ⟨ε, ?_⟩
  rintro x y ⟨T, hT, p, q, hp, hq, hpq, rfl, rfl⟩
  obtain ⟨u, hu⟩ := (hT.2.2 p p).2.2.2 hp
  obtain ⟨v, hv⟩ := (hT.2.2 q q).2.2.2 hq
  exact ⟨u, v, hu.symm, hv.symm, hε T hT p q hp hq hpq u v hu.symm hv.symm⟩

/-- **The order of the points of an edge is asymmetric.** -/
theorem not_edgeLT_and_edgeLT (x y : F) : ¬(S.EdgeLT o b x y ∧ S.EdgeLT o b y x) := by
  obtain ⟨ε, hε⟩ := edgeLT_parameters o S b
  rintro ⟨h1, h2⟩
  obtain ⟨u, v, hu, hv, huv⟩ := hε x y h1
  obtain ⟨v', u', hv', hu', hvu⟩ := hε y x h2
  rw [injective_edge S b (hu'.symm.trans hu), injective_edge S b (hv'.symm.trans hv)] at hvu
  cases ε <;> simp only [cond] at huv hvu <;> exact lt_asymm huv hvu

/-- **On an edge that runs along the bottom side of one of its charts, the order of the points is
that of the parameters**, so it is a strict total order there. -/
theorem edgeLT_iff_lt {T : C(SkeinCube, F × Icc (-1 : ℝ) 1)} (hT : S.IsEdgeChart o b T)
    (hb : ∀ t, (T (SkeinCube.bottomEdge t)).1 = S.edge b t) (s t : I) :
    S.EdgeLT o b (S.edge b s) (S.edge b t) ↔ s < t := by
  have hlt : ∀ {s t : I}, s < t → (SkeinCube.bottomEdge s).1.1 < (SkeinCube.bottomEdge t).1.1 :=
    fun {s t} h => by
      show 2 * (s : ℝ) - 1 < 2 * (t : ℝ) - 1
      have : (s : ℝ) < t := h
      linarith
  refine ⟨fun h => ?_, fun h =>
    ⟨T, hT, _, _, rfl, rfl, hlt h, (hb s).symm, (hb t).symm⟩⟩
  obtain ⟨ε, hε⟩ := edgeChart_direction o S b
  have h01 := hε T hT _ _ rfl rfl (hlt (zero_lt_one : (0 : I) < 1)) 0 1 (hb 0) (hb 1)
  cases ε
  · exact absurd h01 (zero_lt_one : (0 : I) < 1).not_gt
  · obtain ⟨T', hT', p, q, hp, hq, hpq, hx, hy⟩ := h
    exact hε T' hT' p q hp hq hpq s t hx.symm hy.symm

end SkeinFrame
