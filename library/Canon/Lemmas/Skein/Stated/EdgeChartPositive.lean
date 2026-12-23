/-
The planar part of an edge chart preserves orientation in positive coordinates.
-/
import Canon.Lemmas.Skein.Stated.PositiveFrame
import Canon.Lemmas.Skein.Stated.SquareEdgeChart
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarSignConstant
import Canon.Lemmas.Topology.SquareBottomDirection

/-!
# Edge charts are positive squares

A map `ψ` from the plane to the interior of a surface is positive at `p` when, read in the
positive coordinate at `ψ p`, it preserves orientation at `p`.  For an injective continuous map
of a connected open set this holds everywhere or nowhere.  The planar part of an edge chart of an
orientation `o` is positive at the centre of its square, hence on the whole open square.

## Main results

* `SkeinFrame.isPositiveAt_iff_coord`: positivity can be read in any nearby positive coordinate.
* `SkeinFrame.IsPositiveAt.of_isPreconnected`: positivity propagates over connected open sets.
* `SkeinFrame.isPositiveAt_planar`: edge charts are positive on their open square.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace SkeinFrame

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝₀ : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [FiniteDimensional ℝ E] [IsManifold 𝓝₀ ∞ F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

/-- A map of the plane into the surface is positive at `p`: in the positive coordinate at its
value it preserves orientation at `p`. -/
def IsPositiveAt (ψ : ℂ → F) (p : ℂ) : Prop :=
  IsOrientationPreservingAt (fun z => coord o (ψ p) (ψ z)) p

omit [IsManifold 𝓝₀ ∞ F] in
/-- A positive coordinate is injective on the domain of its chart. -/
theorem injOn_coord (a : F) : InjOn (coord o a) (chartAt H a).source := fun x hx x' hx' h =>
  (extChartAt 𝓝₀ a).injOn (by rwa [extChartAt_source]) (by rwa [extChartAt_source])
    ((frame o a).injective h)

omit [IsManifold 𝓝₀ ∞ F] in
/-- A positive coordinate is continuous on the domain of its chart. -/
theorem continuousOn_coord (a : F) : ContinuousOn (coord o a) (chartAt H a).source := by
  rw [← extChartAt_source 𝓝₀ a]
  exact (frame o a).continuous.comp_continuousOn (continuousOn_extChartAt a)

/-- An orientation-preserving change after a map does not affect its positivity. -/
theorem comp_iff_of_hasFDerivAt {g τ : ℂ → ℂ} {V : Set ℂ} {p : ℂ} (hg : ContinuousAt g p)
    (hV : IsOpen V) (hτ : ContinuousOn τ V) (hτi : InjOn τ V) (hgp : g p ∈ V) {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt τ L (g p)) (hdet : 0 < L.det) :
    IsOrientationPreservingAt (τ ∘ g) p ↔ IsOrientationPreservingAt g p := by
  have hτp : IsOrientationPreservingAt τ (g p) := isOrientationPreservingAt_of_hasFDerivAt hL
    (Filter.eventually_of_mem (hV.mem_nhds hgp) fun w hw => hτ.continuousAt (hV.mem_nhds hw)) hdet
  exact ⟨fun h => Complex.isOrientationPreservingAt_of_comp_left hg hV hτ hτi hgp h hτp,
    fun h => hτp.comp h⟩

/-- **Positivity in a nearby coordinate.** -/
theorem isPositiveAt_iff_coord {ψ : ℂ → F} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn ψ U)
    (hm : MapsTo ψ U (𝓝₀.interior F)) {p : ℂ} (hp : p ∈ U) {a : F}
    (ha : ψ p ∈ (chartAt H a).source) (hdet : 0 < (change o a (ψ p)).det) :
    IsOrientationPreservingAt (fun z => coord o a (ψ z)) p ↔ IsPositiveAt o ψ p := by
  let y := ψ p
  let φ := extChartAt 𝓝₀ y
  let V : Set ℂ := (frame o y).symm ⁻¹' (interior φ.target ∩ φ.symm ⁻¹' (chartAt H a).source)
  have hV : IsOpen V := ((continuousOn_extChartAt_symm y).mono interior_subset
    |>.isOpen_inter_preimage isOpen_interior (chartAt H a).open_source).preimage
      (frame o y).symm.continuous
  let τ : ℂ → ℂ := fun w => coord o a (φ.symm ((frame o y).symm w))
  have hτc : ContinuousOn τ V := (continuousOn_coord o a).comp
    (((continuousOn_extChartAt_symm y).mono interior_subset).comp
      (frame o y).symm.continuous.continuousOn fun w hw => hw.1) fun w hw => hw.2
  have hτi : InjOn τ V := fun w hw w' hw' h => by
    have h1 := injOn_coord o a hw.2 hw'.2 h
    exact (frame o y).symm.injective
      (φ.symm.injOn (interior_subset hw.1) (interior_subset hw'.1) h1)
  have hy : (frame o y).symm (coord o y y) = φ y := by simp [coord, φ]
  have hint : φ y ∈ interior φ.target := ModelWithCorners.isInteriorPoint_iff.1 (hm hp)
  have hyV : coord o y y ∈ V := by
    refine ⟨by rwa [hy], ?_⟩
    show φ.symm ((frame o y).symm (coord o y y)) ∈ (chartAt H a).source
    rw [hy, extChartAt_to_inv]
    exact ha
  have hder : HasFDerivAt τ (change o a y) (coord o y y) := by
    have h1 := ((mdifferentiableAt_extChartAt (I := 𝓝₀) ha).hasMFDerivAt).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at h1
    have h2 := h1.hasFDerivAt (mem_interior_iff_mem_nhds.1
      (OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hint))
    rw [← hy] at h2
    exact (frame o a : E →L[ℝ] ℂ).hasFDerivAt.comp _
      (h2.comp _ ((frame o y).symm : ℂ →L[ℝ] E).hasFDerivAt)
  have hsrc : ∀ᶠ z in 𝓝 p, ψ z ∈ (chartAt H y).source :=
    (hc.continuousAt (hU.mem_nhds hp)).eventually (chart_source_mem_nhds H y)
  have hev : (fun z => coord o a (ψ z)) =ᶠ[𝓝 p] τ ∘ fun z => coord o y (ψ z) := by
    filter_upwards [hsrc] with z hz
    simp only [Function.comp_apply, τ, coord, ContinuousLinearEquiv.symm_apply_apply, φ]
    rw [(extChartAt 𝓝₀ y).left_inv (by rwa [extChartAt_source])]
  have hg : ContinuousAt (fun z => coord o y (ψ z)) p :=
    ((continuousOn_coord o y).continuousAt (chart_source_mem_nhds H y)).comp
      (hc.continuousAt (hU.mem_nhds hp))
  refine Iff.trans ⟨fun h => h.congr hev, fun h => h.congr hev.symm⟩ ?_
  exact comp_iff_of_hasFDerivAt hg hV hτc hτi hyV hder hdet

/-- **Positivity is locally constant.** -/
theorem eventually_isPositiveAt_iff {ψ : ℂ → F} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn ψ U) (hi : InjOn ψ U) (hm : MapsTo ψ U (𝓝₀.interior F)) {p : ℂ}
    (hp : p ∈ U) : ∀ᶠ q in 𝓝 p, (IsPositiveAt o ψ q ↔ IsPositiveAt o ψ p) := by
  let a := ψ p
  obtain ⟨W, hWev, hWo, hWp⟩ := _root_.eventually_nhds_iff.1
    ((eventually_det_change_pos o a).and (chart_source_mem_nhds H a))
  let U' : Set ℂ := U ∩ ψ ⁻¹' W
  have hU' : IsOpen U' := hc.isOpen_inter_preimage hU hWo
  have hp' : p ∈ U' := ⟨hp, hWp⟩
  have hgc : ContinuousOn (fun z => coord o a (ψ z)) U' :=
    (continuousOn_coord o a).comp (hc.mono inter_subset_left) fun z hz => (hWev _ hz.2).2
  have hgi : InjOn (fun z => coord o a (ψ z)) U' := fun z hz z' hz' h =>
    hi hz.1 hz'.1 (injOn_coord o a (hWev _ hz.2).2 (hWev _ hz'.2).2 h)
  filter_upwards [Complex.eventually_localSign_eq hU' hgc hgi hp', hU'.mem_nhds hp'] with q hq hqU
  rw [← isPositiveAt_iff_coord o hU hc hm hqU.1 (hWev _ hqU.2).2 (hWev _ hqU.2).1]
  show _ ↔ IsOrientationPreservingAt (fun z => coord o a (ψ z)) p
  unfold Complex.localSign at hq
  by_cases h1 : IsOrientationPreservingAt (fun z => coord o a (ψ z)) q <;>
    by_cases h2 : IsOrientationPreservingAt (fun z => coord o a (ψ z)) p
  · exact iff_of_true h1 h2
  · rw [if_pos h1, if_neg h2] at hq; norm_num at hq
  · rw [if_neg h1, if_pos h2] at hq; norm_num at hq
  · exact iff_of_false h1 h2

/-- **Positivity propagates over connected open sets.** -/
theorem IsPositiveAt.of_isPreconnected {ψ : ℂ → F} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hc : ContinuousOn ψ U) (hi : InjOn ψ U)
    (hm : MapsTo ψ U (𝓝₀.interior F)) {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U)
    (h : IsPositiveAt o ψ p) : IsPositiveAt o ψ q := by
  by_contra hqn
  let A := {z ∈ U | IsPositiveAt o ψ z}
  let B := {z ∈ U | ¬IsPositiveAt o ψ z}
  have hA : IsOpen A := isOpen_iff_eventually.2 fun z hz => by
    filter_upwards [eventually_isPositiveAt_iff o hU hc hi hm hz.1, hU.mem_nhds hz.1] with w hw hwU
    exact ⟨hwU, hw.2 hz.2⟩
  have hB : IsOpen B := isOpen_iff_eventually.2 fun z hz => by
    filter_upwards [eventually_isPositiveAt_iff o hU hc hi hm hz.1, hU.mem_nhds hz.1] with w hw hwU
    exact ⟨hwU, fun hw' => hz.2 (hw.1 hw')⟩
  obtain ⟨w, -, hwA, hwB⟩ := hUc A B hA hB
    (fun z hz => (em _).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩) ⟨p, hp, hp, h⟩ ⟨q, hq, hq, hqn⟩
  exact hwB.2 hwA.2

/-- The planar part of a map of the cube, on its middle square. -/
def planar (T : C(SkeinCube, F × Icc (-1 : ℝ) 1)) (z : ℂ) : F :=
  (T (SquareEdgeChart.cubeRetract (z.re, z.im, 0))).1

omit [FiniteDimensional ℝ E] [IsManifold 𝓝₀ ∞ F] [Fact (Module.finrank ℝ E = 2)]
  [ChartedSpace H F] in
/-- The planar part is continuous. -/
theorem continuous_planar (T : C(SkeinCube, F × Icc (-1 : ℝ) 1)) : Continuous (planar T) :=
  continuous_fst.comp (T.continuous.comp (SquareEdgeChart.continuous_cubeRetract.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.prodMk continuous_const))))

section EdgeChart

variable [SecondCountableTopology F] {S : ArcMarkedSurface 𝓝₀ F} {b : S.Edge}
  {T : C(SkeinCube, F × Icc (-1 : ℝ) 1)}

/-- The value of the retraction inside the cube. -/
theorem cubeRetract_val {v : ℝ × ℝ × ℝ} (h1 : v.1 ∈ Icc (-1 : ℝ) 1) (h2 : v.2.1 ∈ Icc (-1 : ℝ) 1)
    (h3 : v.2.2 ∈ Icc (-1 : ℝ) 1) : (SquareEdgeChart.cubeRetract v).1 = v :=
  congrArg Subtype.val (SquareEdgeChart.cubeRetract_coe
    ⟨v, ⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩)

/-- The planar part gives the horizontal position of every point of the chart. -/
theorem planar_eq (hT : S.IsEdgeChart o b T) (p : SkeinCube) :
    planar T ⟨p.1.1, p.1.2.1⟩ = (T p).1 := by
  have e := cubeRetract_val (v := (p.1.1, p.1.2.1, 0)) ⟨p.2.1.1, p.2.2.1⟩
    ⟨p.2.1.2.1, p.2.2.2.1⟩ ⟨by norm_num, by norm_num⟩
  exact (hT.2.2 _ p).2.1 (congrArg Prod.fst e :) (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) e :)

/-- The planar part is injective on the square, meets the boundary exactly on the bottom side and
sends that side into the edge. -/
theorem planar_properties (hT : S.IsEdgeChart o b T) :
    InjOn (planar T) (BottomDirection.box 0 1) ∧
      ∀ z ∈ BottomDirection.box 0 1, (planar T z ∈ 𝓝₀.boundary F ↔ z.im = -1) ∧
        (z.im = -1 → planar T z ∈ range (S.edge b)) := by
  have hv : ∀ z ∈ BottomDirection.box 0 1,
      (SquareEdgeChart.cubeRetract (z.re, z.im, 0)).1 = (z.re, z.im, 0) := fun z hz =>
    cubeRetract_val (by simpa [BottomDirection.box] using hz.1)
      (by simpa [BottomDirection.box] using hz.2) ⟨by norm_num, by norm_num⟩
  refine ⟨fun z hz w hw h => ?_, fun z hz => ?_⟩
  · have h2 : (T (SquareEdgeChart.cubeRetract (z.re, z.im, 0))).2 =
        (T (SquareEdgeChart.cubeRetract (w.re, w.im, 0))).2 := Subtype.ext (by
      rw [(hT.2.2 _ (SquareEdgeChart.cubeRetract (0, 0, 0))).1,
        (hT.2.2 _ (SquareEdgeChart.cubeRetract (0, 0, 0))).1, hv z hz, hv w hw])
    have h3 := congrArg Subtype.val (hT.1.injective (Prod.ext h h2))
    rw [hv z hz, hv w hw] at h3
    exact Complex.ext (congrArg Prod.fst h3) (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h3)
  · have h := hT.2.2 (SquareEdgeChart.cubeRetract (z.re, z.im, 0))
      (SquareEdgeChart.cubeRetract (z.re, z.im, 0))
    simp only [hv z hz] at h
    exact ⟨h.2.2.1, h.2.2.2⟩

/-- The open square. -/
def openSquare : Set ℂ := Ioo (-1 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1

/-- The open square is open and connected. -/
theorem openSquare_topology : IsOpen openSquare ∧ IsPreconnected openSquare :=
  ⟨(isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im),
    (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected⟩

/-- The open square lies in the square. -/
theorem openSquare_subset : openSquare ⊆ BottomDirection.box 0 1 := fun z hz => by
  simp only [BottomDirection.box, Complex.zero_re, Complex.zero_im, zero_sub, zero_add]
  exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

/-- The planar part of an edge chart sends the open square to the interior. -/
theorem mapsTo_planar (hT : S.IsEdgeChart o b T) :
    MapsTo (planar T) openSquare (𝓝₀.interior F) := by
  intro z hz
  refine (𝓝₀.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ?_
  have := ((planar_properties o hT).2 z (openSquare_subset hz)).1.1 h
  linarith [hz.2.1]

/-- **An edge chart is positive at its centre.** -/
theorem isPositiveAt_planar_zero (hT : S.IsEdgeChart o b T) :
    IsPositiveAt o (planar T) 0 := by
  obtain ⟨-, U, g, hU, hcube, hsmooth, -, hder, hg⟩ := hT.2.1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc0 : (0 : ℝ × ℝ × ℝ) ∈ U := hcube (⟨0, h0⟩, ⟨0, h0⟩, ⟨0, h0⟩)
  let y := planar T 0
  let C := frame o y
  have hgT : ∀ v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1,
      g v = (planar T ⟨v.1 / 2, v.2.1 / 2⟩, (T (SquareEdgeChart.cubeRetract ((1 / 2 : ℝ) • v))).2) ∧
        (((T (SquareEdgeChart.cubeRetract ((1 / 2 : ℝ) • v))).2 : ℝ) = v.2.2 / 2) := by
    intro v hv
    have e1 : g v = T (SkeinCube.halfBall ⟨v, hv⟩) := by
      have := hg (⟨v.1, hv.1.1, hv.2.1⟩, ⟨v.2.1, hv.1.2.1, hv.2.2.1⟩,
        ⟨v.2.2, hv.1.2.2, hv.2.2.2⟩)
      exact this.symm
    have e2 : SquareEdgeChart.cubeRetract ((1 / 2 : ℝ) • v) = SkeinCube.halfBall ⟨v, hv⟩ :=
      SquareEdgeChart.cubeRetract_coe (SkeinCube.halfBall ⟨v, hv⟩)
    have e3 : (SkeinCube.halfBall ⟨v, hv⟩).1 = (1 / 2 : ℝ) • v := rfl
    rw [e2]
    refine ⟨e1.trans (Prod.ext ?_ rfl), ?_⟩
    · rw [← planar_eq o hT (SkeinCube.halfBall ⟨v, hv⟩), e3]
      congr 1
      apply Complex.ext <;> simp [div_eq_inv_mul]
    · rw [(hT.2.2 _ (SkeinCube.halfBall ⟨v, hv⟩)).1, e3]
      simp [div_eq_inv_mul]
  have hz0 : (0 : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨h0.1, h0.1, h0.1⟩, ⟨h0.2, h0.2, h0.2⟩⟩
  have hg0 : g 0 = (y, zeroHeight) := by
    rw [(hgT 0 hz0).1]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show planar T _ = planar T 0
      congr 1
      apply Complex.ext <;> simp
    · rw [(hgT 0 hz0).2]
      simp [zeroHeight]
  obtain ⟨e, he, heo⟩ := hder 0 hc0
  rw [hg0] at he heo
  have hdiff : DifferentiableAt ℝ
      (fun v => extChartAt (𝓝₀.prod (𝓡∂ 1)) (y, zeroHeight) (g v)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓝₀.prod (𝓡∂ 1)) ∞ g 0 :=
      hsmooth.contMDiffAt (hU.mem_nhds hc0)
    have h2 := (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_iff_target.1 h1).2).differentiableAt
      (by simp)
    rwa [hg0] at h2
  have hF : HasFDerivAt (fun v => extChartAt (𝓝₀.prod (𝓡∂ 1)) (y, zeroHeight) (g v))
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E × EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [he]
    exact hdiff.hasFDerivAt
  have hnear : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 0, v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) one_pos] with v hv
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
      abs_lt] at hv
    exact ⟨⟨hv.1.1.le, hv.2.1.1.le, hv.2.2.1.le⟩, ⟨hv.1.2.le, hv.2.1.2.le, hv.2.2.2.le⟩⟩
  let k : ℝ × ℝ × ℝ → E := fun v => extChartAt 𝓝₀ y (planar T ⟨v.1 / 2, v.2.1 / 2⟩)
  let half : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hFk : (fun v => extChartAt (𝓝₀.prod (𝓡∂ 1)) (y, zeroHeight) (g v)) =ᶠ[𝓝 0]
      fun v => (k v, ThickenedOrientation.toE 1 + ThickenedOrientation.toE (half v)) := by
    filter_upwards [hnear] with v hv
    rw [extChartAt_prod, PartialEquiv.prod_coe, (hgT v hv).1]
    refine Prod.ext rfl ?_
    show extChartAt (𝓡∂ 1) zeroHeight _ = _
    rw [ThickenedOrientation.extChartAt_Icc, (hgT v hv).2]
    simp [ThickenedOrientation.chartSign, zeroHeight, half, div_eq_inv_mul]
  have hF' := hF.congr_of_eventuallyEq hFk.symm
  let L₁ : ℝ × ℝ × ℝ →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin 1))).comp
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E × EuclideanSpace ℝ (Fin 1))
  have hk : HasFDerivAt k L₁ 0 :=
    (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp (0 : ℝ × ℝ × ℝ) hF'
  have hsnd : ∀ v, (e v).2 = ThickenedOrientation.toE (half v) := by
    have h1 : HasFDerivAt (fun v => ThickenedOrientation.toE 1 + ThickenedOrientation.toE (half v))
        ((ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 1))).comp
          (e : (ℝ × ℝ × ℝ) →L[ℝ] E × EuclideanSpace ℝ (Fin 1))) 0 :=
      (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp
        (0 : ℝ × ℝ × ℝ) hF'
    have h2 : HasFDerivAt (fun v => ThickenedOrientation.toE 1 + ThickenedOrientation.toE (half v))
        ((ThickenedOrientation.toE : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp half) 0 :=
      (((ThickenedOrientation.toE : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp half).hasFDerivAt
        ).const_add _
    exact fun v => DFunLike.congr_fun (h1.unique h2) v
  let π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0)
  have hflat : ∀ v, L₁ (π v) = L₁ v := by
    have h1 : HasFDerivAt k (L₁.comp π) 0 :=
      HasFDerivAt.comp (f := π) (g := k) 0 (by rwa [map_zero]) π.hasFDerivAt
    exact fun v => DFunLike.congr_fun (h1.unique hk) v
  let incl : ℂ →L[ℝ] ℝ × ℝ × ℝ := Complex.reCLM.prod (Complex.imCLM.prod 0)
  let N : ℂ →L[ℝ] ℂ := (C : E →L[ℝ] ℂ).comp (L₁.comp incl)
  have hN : 0 < N.det := by
    let M : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
      e.toLinearEquiv.trans (spaceEquiv C).toLinearEquiv.symm
    have hM : Orientation.map (Fin 3) M Canon.Skein.StandardBall.orientation =
        Canon.Skein.StandardBall.orientation := by
      rw [← ManifoldOrientation.orientation_map_map, heo, ← isPositiveFrame_frame o y,
        ManifoldOrientation.orientation_map_map, LinearEquiv.self_trans_symm,
        Orientation.map_refl]
      rfl
    have hMdet := (Orientation.map_eq_iff_det_pos _ _ (by simp)).1 hM
    have eM : (M : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
        (flatEquiv.toLinearEquiv.symm : (ℂ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ
          N.toLinearMap.prodMap ((1 / 2 : ℝ) • LinearMap.id) ∘ₗ
          (flatEquiv.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ × ℝ) := by
      refine LinearMap.ext fun v => ?_
      show (spaceEquiv C).symm (e v) = flatEquiv.symm (N (flatEquiv v).1, (1 / 2 : ℝ) • (flatEquiv v).2)
      have hv : e v = (L₁ v, ThickenedOrientation.toE (half v)) := Prod.ext rfl (hsnd v)
      rw [hv]
      simp only [spaceEquiv, flatEquiv_apply, N, incl, half]
      simp [← hflat v, π]
    rw [eM, det_conj_flatEquiv, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self] at hMdet
    exact (pos_iff_pos_of_mul_pos hMdet).2 (by norm_num)
  have hd : HasFDerivAt (fun z => coord o y (planar T z)) ((2 : ℝ) • N) 0 := by
    let J : ℂ →L[ℝ] ℝ × ℝ × ℝ := (2 : ℝ) • incl
    have h1 : HasFDerivAt (fun z => C (k (J z))) ((C : E →L[ℝ] ℂ).comp (L₁.comp J)) 0 :=
      (C : E →L[ℝ] ℂ).hasFDerivAt.comp 0
        (HasFDerivAt.comp (f := J) (g := k) 0 (by rwa [map_zero]) J.hasFDerivAt)
    have e1 : (fun z => C (k (J z))) = fun z => coord o y (planar T z) := by
      funext z
      show C (extChartAt 𝓝₀ y (planar T _)) = C (extChartAt 𝓝₀ y (planar T z))
      congr 3
      apply Complex.ext <;> simp [J, incl]
    rw [e1] at h1
    exact h1.congr_fderiv (by simp [J, N])
  refine isOrientationPreservingAt_of_hasFDerivAt hd ?_ ?_
  · exact ((continuous_planar T).continuousAt.eventually
      ((chartAt H y).open_source.eventually_mem (mem_chart_source H y))).mono fun z hz =>
        (ContinuousAt.comp (g := coord o y)
          ((continuousOn_coord o y).continuousAt ((chartAt H y).open_source.mem_nhds hz))
          (continuous_planar T).continuousAt)
  · show 0 < LinearMap.det (((2 : ℝ) • N : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    exact mul_pos (pow_pos two_pos _) hN

/-- **An edge chart is positive on its open square.** -/
theorem isPositiveAt_planar (hT : S.IsEdgeChart o b T) {z : ℂ} (hz : z ∈ openSquare) :
    IsPositiveAt o (planar T) z :=
  IsPositiveAt.of_isPreconnected o openSquare_topology.1 openSquare_topology.2
    (continuous_planar T).continuousOn
    ((planar_properties o hT).1.mono openSquare_subset) (mapsTo_planar o hT)
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ hz (isPositiveAt_planar_zero o hT)

end EdgeChart

end SkeinFrame
