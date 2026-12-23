import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Separation.Hausdorff

/-!
# Discs around marked points

A marked point has small coordinate discs, half discs at the boundary, free of other marked
points. For almost every radius finitely many ideal arcs cross the rim transversally, so their
parts inside are finitely many pieces, each with an end on the rim, no two sharing one.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric

namespace Canon

/-- The half-space coordinates of the plane as a complex number, the first one imaginary. -/
def halfPlaneCoord : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ⟨x 1, x 0⟩
      invFun := fun w => !₂[w.im, w.re]
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun a x => by apply Complex.ext <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun w => by apply Complex.ext <;> simp }

@[simp] lemma halfPlaneCoord_im (x : EuclideanSpace ℝ (Fin 2)) : (halfPlaneCoord x).im = x 0 := rfl

/-- A coordinate disc around a marked point, a half disc at a point of the boundary. -/
structure MarkedPointDisc {S : MarkedSurface} (p : S.carrier) where
  /-- The whole plane or the closed upper half plane. -/
  model : Set ℂ
  /-- The radius. -/
  radius : ℝ
  /-- The map from the model disc. -/
  map : ℂ → S.carrier
  /-- The coordinate. -/
  coord : S.carrier → ℂ
  radius_pos : 0 < radius
  cases : model = univ ∧ p ∈ S.interior ∨ model = {w | 0 ≤ w.im} ∧ p ∈ S.boundary
  map_boundary : p ∈ S.boundary →
    ∀ w ∈ model ∩ closedBall 0 radius, w.im = 0 → map w ∈ S.boundary
  continuousOn_map : ContinuousOn map (model ∩ closedBall 0 radius)
  map_zero : map 0 = p
  leftInvOn : LeftInvOn coord map (model ∩ closedBall 0 radius)
  isOpen_image : ∀ r ≤ radius, IsOpen (map '' (model ∩ ball 0 r))
  mdifferentiableAt : ∀ w ∈ model ∩ closedBall 0 radius,
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) coord (map w)
  eq_of_marked : ∀ w ∈ model ∩ closedBall 0 radius, map w ∈ S.marked → w = 0
  contMDiffOn_map : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ map (model ∩ closedBall 0 radius)
  map_interior : ∀ w ∈ model ∩ closedBall 0 radius, p ∈ S.interior ∨ 0 < w.im →
    map w ∈ S.interior

namespace MarkedPointDisc

variable {S : MarkedSurface} {p : S.carrier}

/-- A marked point has a disc inside any neighbourhood. -/
theorem exists_subset (p : S.carrier) {N : Set S.carrier} (hN : N ∈ 𝓝 p)
    (hNm : ∀ x ∈ N, x ∈ S.marked → x = p) :
    ∃ D : MarkedPointDisc p, D.map '' (D.model ∩ closedBall 0 D.radius) ⊆ N := by
  classical
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set q := φ p with hq
  have hran : range (𝓡∂ 2) = {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  set H : Set ℂ := if p ∈ S.boundary then {w | 0 ≤ w.im} else univ with hH
  have hHcl : IsClosed H := by
    rw [hH]; split_ifs
    exacts [isClosed_le continuous_const Complex.continuous_im, isClosed_univ]
  have hq0 : p ∈ S.boundary → q 0 = 0 := fun hp => by
    have : q ∈ frontier (range (𝓡∂ 2)) := hp
    rw [hran, frontier_halfSpace 2 0 0] at this
    exact this.symm
  set g : ℂ → EuclideanSpace ℝ (Fin 2) := fun w => q + halfPlaneCoord.symm w with hg
  have hgc : Continuous g := continuous_const.add halfPlaneCoord.symm.continuous
  have hg0 : g 0 = q := by simp [hg]
  have hgim : ∀ w, g w 0 = q 0 + w.im := fun w => by
    show q 0 + (halfPlaneCoord.symm w) 0 = _
    rw [← halfPlaneCoord_im (halfPlaneCoord.symm w), halfPlaneCoord.apply_symm_apply]
  have hgr : ∀ᶠ w in 𝓝[H] (0 : ℂ), g w ∈ range (𝓡∂ 2) := by
    rw [hran, hH]
    split_ifs with hp
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa [hgim, hq0 hp] using hw
    · have hi : (𝓡∂ 2).IsInteriorPoint p :=
        ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right hp
      rw [nhdsWithin_univ]
      have : range (𝓡∂ 2) ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 hi
      rw [hran] at this
      exact (hgc.tendsto' 0 q hg0).eventually this
  have hev : ∀ᶠ w in 𝓝[H] (0 : ℂ), g w ∈ φ.target ∧ φ.symm (g w) ∈ N := by
    have ht : Tendsto g (𝓝[H] 0) (𝓝[range (𝓡∂ 2)] q) :=
      tendsto_nhdsWithin_iff.2 ⟨(hgc.tendsto' 0 q hg0).mono_left nhdsWithin_le_nhds, hgr⟩
    have hpre : φ.symm ⁻¹' N ∈ 𝓝[range (𝓡∂ 2)] q := by
      refine mem_nhdsWithin_of_mem_nhds
        ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds ?_)
      rwa [← hφ, φ.left_inv (mem_extChartAt_source p)]
    exact (ht.eventually (extChartAt_target_mem_nhdsWithin p)).and (ht.eventually hpre)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hK : ∀ w ∈ H ∩ closedBall 0 (ε / 2), g w ∈ φ.target ∧ φ.symm (g w) ∈ N := fun w hw =>
    hsub ⟨closedBall_subset_ball (by linarith) hw.2, hw.1⟩
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add halfPlaneCoord.symm.contDiff
  have hnot : ∀ w, p ∈ S.boundary → 0 < w.im → g w ∈ _root_.interior (range (𝓡∂ 2)) :=
    fun w hp hw => by
      rw [hran, interior_halfSpace 2 0 0]
      simpa [hgim, hq0 hp] using hw
  have hinv : ∀ w ∈ H ∩ closedBall 0 (ε / 2), halfPlaneCoord (φ (φ.symm (g w)) - q) = w :=
    fun w hw => by rw [φ.right_inv (hK w hw).1]; simp [hg]
  refine ⟨{
    model := H
    radius := ε / 2
    map := fun w => φ.symm (g w)
    coord := fun x => halfPlaneCoord (φ x - q)
    radius_pos := by linarith
    cases := ?_
    map_boundary := fun hp w hw him => ?_
    continuousOn_map := (continuousOn_extChartAt_symm p).comp hgc.continuousOn fun w hw =>
      (hK w hw).1
    map_zero := by simp only [hg0, hq]; exact φ.left_inv (mem_extChartAt_source p)
    leftInvOn := hinv
    isOpen_image := fun r hr => ?_
    mdifferentiableAt := fun w hw => ?_
    eq_of_marked := fun w hw hm => ?_
    contMDiffOn_map := (contMDiffOn_extChartAt_symm p).comp hgs.contMDiff.contMDiffOn
      fun w hw => (hK w hw).1
    map_interior := fun w hw h => ?_ }, ?_⟩
  · rw [hH]; split_ifs with hp
    exacts [.inr ⟨rfl, hp⟩,
      .inl ⟨rfl, ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right hp⟩]
  · have hT := (hK w hw).1
    have hs : φ.symm (g w) ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
      rw [← extChartAt_source (𝓡∂ 2)]; exact φ.map_target hT
    rw [MarkedSurface.boundary, ModelWithCorners.boundary, Set.mem_ofPred_eq,
      (𝓡∂ 2).isBoundaryPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas _ p) hs]
    show extChartAt (𝓡∂ 2) p (φ.symm (g w)) ∈ frontier φ.target
    rw [← hφ, φ.right_inv hT]
    refine ⟨subset_closure hT, fun h => ?_⟩
    have hmem : g w ∈ frontier (range (𝓡∂ 2)) := by
      rw [hran, frontier_halfSpace 2 0 0]
      show (0 : ℝ) = g w 0
      simp [hgim, hq0 hp, him]
    exact hmem.2 (interior_mono (extChartAt_target_subset_range p) h)
  · have e : (fun w => φ.symm (g w)) '' (H ∩ ball 0 r) =
        φ.source ∩ (fun x => halfPlaneCoord (φ x - q)) ⁻¹' ball 0 r := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ H ∩ closedBall 0 (ε / 2) := ⟨hw.1, closedBall_subset_closedBall hr
          (ball_subset_closedBall hw.2)⟩
        refine ⟨φ.map_target (hK w hw').1, ?_⟩
        rw [mem_preimage, hinv w hw']
        exact hw.2
      · rintro ⟨hx, hxr⟩
        refine ⟨halfPlaneCoord (φ x - q), ⟨?_, hxr⟩, ?_⟩
        · rw [hH]; split_ifs with hp
          · show 0 ≤ (halfPlaneCoord (φ x - q)).im
            have : φ x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range p (φ.map_source hx)
            rw [hran] at this
            simpa [hq0 hp] using this
          · trivial
        · simp [hg, φ.left_inv hx]
    rw [e]
    exact (halfPlaneCoord.continuous.comp_continuousOn
      ((continuousOn_extChartAt (I := 𝓡∂ 2) p).sub continuousOn_const)).isOpen_inter_preimage
        (isOpen_extChartAt_source p) isOpen_ball
  · have hs : φ.symm (g w) ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
      rw [← extChartAt_source (𝓡∂ 2)]; exact φ.map_target (hK w hw).1
    have h1 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (φ.symm (g w)) :=
      mdifferentiableAt_extChartAt hs
    exact (halfPlaneCoord.differentiableAt.comp _ (differentiableAt_id.sub_const q)
      ).mdifferentiableAt.comp (φ.symm (g w)) h1
  · have h := hinv w hw
    have hp := hNm _ (hK w hw).2 hm
    simpa [hp, ← hq] using h.symm
  · have hT := (hK w hw).1
    have hs : φ.symm (g w) ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
      rw [← extChartAt_source (𝓡∂ 2)]; exact φ.map_target hT
    show (𝓡∂ 2).IsInteriorPoint (φ.symm (g w))
    rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas _ p) hs]
    show extChartAt (𝓡∂ 2) p (φ.symm (g w)) ∈ _root_.interior φ.target
    rw [← hφ, φ.right_inv hT, mem_interior_iff_mem_nhds]
    have hmem : range (𝓡∂ 2) ∈ 𝓝 (g w) := by
      by_cases hp : p ∈ S.boundary
      · refine mem_interior_iff_mem_nhds.1 (hnot w hp (h.resolve_left fun hi => ?_))
        exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1 hi hp
      · have hwb : w ∈ ball (0 : ℂ) ε := closedBall_subset_ball (by linarith) hw.2
        refine mem_of_superset ((isOpen_ball.preimage ((halfPlaneCoord.continuous.comp
          (continuous_id.sub continuous_const)))).mem_nhds
            (show halfPlaneCoord (g w - q) ∈ ball (0 : ℂ) ε by simpa [hg] using hwb)) fun u hu => ?_
        have hwu := (hsub ⟨hu, by simp [hH, hp]⟩).1
        rw [show g ((⇑halfPlaneCoord ∘ (id - fun _ => q)) u) = u by simp [hg]] at hwu
        exact extChartAt_target_subset_range p hwu
    rw [nhdsWithin_eq_nhds.2 hmem |>.symm]
    exact extChartAt_target_mem_nhdsWithin_of_mem hT
  · rintro _ ⟨w, hw, rfl⟩
    exact (hK w hw).2

variable (D : MarkedPointDisc p)

/-- The open disc of radius `r`. -/
def openDisc (r : ℝ) : Set S.carrier := D.map '' (D.model ∩ ball 0 r)

/-- The rim of radius `r`. -/
def rim (r : ℝ) : Set S.carrier := D.map '' (D.model ∩ sphere 0 r)

/-- The origin is in the model. -/
lemma zero_mem_model : (0 : ℂ) ∈ D.model := by
  rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- The model is closed. -/
lemma isClosed_model : IsClosed D.model := by
  rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [isClosed_univ, isClosed_le continuous_const Complex.continuous_im]

variable {D} {r : ℝ}

lemma ball_subset (hr : r ≤ D.radius) :
    D.model ∩ ball 0 r ⊆ D.model ∩ closedBall 0 D.radius :=
  inter_subset_inter_right _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hr))

lemma closedBall_subset (hr : r ≤ D.radius) :
    D.model ∩ closedBall 0 r ⊆ D.model ∩ closedBall 0 D.radius :=
  inter_subset_inter_right _ (closedBall_subset_closedBall hr)

lemma sphere_subset (hr : r ≤ D.radius) :
    D.model ∩ sphere 0 r ⊆ D.model ∩ closedBall 0 D.radius :=
  inter_subset_inter_right _ (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr))

/-- The closed disc is the open one with the rim. -/
lemma image_closedBall_eq (r : ℝ) :
    D.map '' (D.model ∩ closedBall 0 r) = D.openDisc r ∪ D.rim r := by
  rw [openDisc, rim, ← image_union, ← inter_union_distrib_left, ball_union_sphere]

/-- The closed disc is closed. -/
lemma isClosed_closedDisc (hr : r ≤ D.radius) :
    IsClosed (D.map '' (D.model ∩ closedBall 0 r)) :=
  ((isCompact_closedBall _ _).inter_left D.isClosed_model |>.image_of_continuousOn
    (D.continuousOn_map.mono (closedBall_subset hr))).isClosed

/-- The open disc and the rim are disjoint. -/
lemma disjoint_openDisc_rim (hr : r ≤ D.radius) : Disjoint (D.openDisc r) (D.rim r) := by
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, e⟩
  rw [D.leftInvOn.injOn (sphere_subset hr hy) (ball_subset hr hw) e,
    mem_inter_iff, mem_sphere] at hy
  exact (mem_ball.1 hw.2).ne hy.2

/-- The only marked point of a closed disc is its centre. -/
lemma eq_center_of_marked (hr : r ≤ D.radius) {x : S.carrier}
    (hx : x ∈ D.map '' (D.model ∩ closedBall 0 r)) (hm : x ∈ S.marked) : x = p := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [D.eq_of_marked w (closedBall_subset hr hw) hm, D.map_zero]

/-- A radius which the arcs cross finitely often, leaving or entering each time, and which avoids
given points. -/
structure IsGoodRadius (D : MarkedPointDisc p) {ι : Type*} (a : ι → IdealArc S)
    (avoid : Set S.carrier)
    (r : ℝ) : Prop where
  pos : 0 < r
  le_radius : r ≤ D.radius
  finite : ∀ i, (Ioo 0 1 ∩ a i ⁻¹' D.rim r).Finite
  crossing : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, a i s ∈ D.rim r →
    ¬∀ᶠ t in 𝓝[≠] s, a i t ∈ D.openDisc r
  avoid_rim : Disjoint avoid (D.rim r)

/-- A good radius for finitely many arcs and countably many points exists. -/
theorem exists_isGoodRadius (D : MarkedPointDisc p) (hp : p ∈ S.marked) {ι : Type*} [Finite ι]
    (a : ι → IdealArc S) {avoid : Set S.carrier} (hav : avoid.Countable) :
    ∃ r, D.IsGoodRadius a avoid r := by
  let O : ι → Set ℝ := fun i => Ioo 0 1 ∩ a i ⁻¹' D.openDisc D.radius
  let g : ι → ℝ → ℝ := fun i s => ‖D.coord (a i s)‖
  have hdiff : ∀ i, ∀ s ∈ O i, DifferentiableAt ℝ (g i) s := by
    rintro i s ⟨hs, w, hw, e⟩
    have hw' := ball_subset le_rfl hw
    have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (D.coord ∘ a i) s :=
      (e ▸ D.mdifferentiableAt w hw').comp s
        (((a i).contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp))
    refine DifferentiableAt.norm ℝ (mdifferentiableAt_iff_differentiableAt.1 h1) ?_
    show D.coord (a i s) ≠ 0
    rw [← e, D.leftInvOn hw']
    exact fun h0 => (a i).notMem_marked s hs (by rw [← e, h0, D.map_zero]; exact hp)
  let crit : ι → Set ℝ := fun i => g i '' {s | s ∈ O i ∧ HasDerivAt (g i) 0 s}
  have hcrit : ∀ i, volume (crit i) = 0 := fun i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun t ht => by simpa using ht.2.hasFDerivAt.hasFDerivWithinAt)
      (fun t _ => by simp [ContinuousLinearMap.det])
  obtain ⟨r, ⟨hr0, hrR⟩, hrN⟩ : ∃ r ∈ Ioo (0 : ℝ) D.radius,
      r ∉ (fun x => ‖D.coord x‖) '' avoid ∪ ⋃ i, crit i := by
    by_contra! h
    have h0 : volume ((fun x => ‖D.coord x‖) '' avoid ∪ ⋃ i, crit i) = 0 :=
      measure_union_null ((hav.image _).measure_zero _) (measure_iUnion_null hcrit)
    have := measure_mono_null h h0
    simp [Real.volume_Ioo, D.radius_pos.not_ge] at this
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hrN
  have hcoord : ∀ {x}, x ∈ D.rim r → ‖D.coord x‖ = r := by
    rintro _ ⟨w, hw, rfl⟩
    rw [D.leftInvOn (sphere_subset hrR.le hw)]
    exact mem_sphere_zero_iff_norm.1 hw.2
  have hmemO : ∀ i s, s ∈ Ioo (0 : ℝ) 1 → a i s ∈ D.rim r → s ∈ O i := fun i s hs hx =>
    ⟨hs, image_mono (inter_subset_inter_right _
      (sphere_subset_closedBall.trans (closedBall_subset_ball hrR))) hx⟩
  have hne : ∀ i s, s ∈ Ioo (0 : ℝ) 1 → a i s ∈ D.rim r → deriv (g i) s ≠ 0 :=
    fun i s hs hx h0 => hrN.2 i ⟨s, ⟨hmemO i s hs hx,
      h0 ▸ (hdiff i s (hmemO i s hs hx)).hasDerivAt⟩, hcoord hx⟩
  refine ⟨r, hr0, hrR.le, fun i => ?_, fun i s hs hx hev => ?_, ?_⟩
  · set Z := Ioo (0 : ℝ) 1 ∩ a i ⁻¹' D.rim r
    have hZ : Z = Icc 0 1 ∩ a i ⁻¹' D.rim r := by
      refine Subset.antisymm (inter_subset_inter_left _ Ioo_subset_Icc_self) ?_
      rintro s ⟨hs, hx⟩
      refine ⟨?_, hx⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      on_goal 3 => exact h
      all_goals
        obtain ⟨w, hw, e⟩ := id (show a i _ ∈ D.rim r from hx)
        have h0 := D.eq_of_marked w (sphere_subset hrR.le hw)
          (by rw [e]; first | exact (a i).zero_mem | exact (a i).one_mem)
        rw [h0, mem_inter_iff, mem_sphere_zero_iff_norm, norm_zero] at hw
        exact absurd hw.2 hr0.ne
    have hZc : IsCompact Z := by
      rw [hZ]
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      refine (a i).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc ?_
      exact (((isCompact_sphere _ _).inter_left D.isClosed_model).image_of_continuousOn
        (D.continuousOn_map.mono (sphere_subset hrR.le))).isClosed
    refine hZc.finite (isDiscrete_iff_discreteTopology.2
      (discreteTopology_subtype_iff.2 fun s hs => ?_))
    refine Filter.inf_principal_eq_bot.2 ?_
    filter_upwards [(hdiff i s (hmemO i s hs.1 hs.2)).hasDerivAt.eventually_ne
      (hne i s hs.1 hs.2) (c := r)] with t ht htZ
    exact ht (hcoord htZ.2)
  · have hd := hne i s hs hx
    have hlim := hasDerivAt_iff_tendsto_slope.1 (hdiff i s (hmemO i s hs hx)).hasDerivAt
    have hlt : ∀ᶠ t in 𝓝[≠] s, g i t < r := hev.mono fun t ht => by
      obtain ⟨w, hw, e⟩ := ht
      show ‖D.coord (a i t)‖ < r
      rw [← e, D.leftInvOn (ball_subset hrR.le hw)]
      exact mem_ball_zero_iff.1 hw.2
    have hgs : g i s = r := hcoord hx
    rcases hd.lt_or_gt with h | h
    · obtain ⟨t, ⟨ht, hsl⟩, hts⟩ :=
        ((((hlt.and (hlim.eventually (eventually_lt_nhds h)))).filter_mono
        (nhdsWithin_mono s
          (show Iio s ⊆ {s}ᶜ from fun x hx => (ne_of_lt hx : x ≠ s)))).and self_mem_nhdsWithin).exists
      rw [slope_def_field, hgs, div_lt_iff_of_neg (sub_neg.2 hts)] at hsl
      linarith
    · obtain ⟨t, ⟨ht, hsl⟩, hts⟩ :=
        ((((hlt.and (hlim.eventually (eventually_gt_nhds h)))).filter_mono
        (nhdsWithin_mono s
          (show Ioi s ⊆ {s}ᶜ from fun x hx => (ne_of_gt hx : x ≠ s)))).and self_mem_nhdsWithin).exists
      rw [slope_def_field, hgs, lt_div_iff₀ (sub_pos.2 hts)] at hsl
      linarith
  · rw [disjoint_left]
    exact fun x hx hxr => hrN.1 ⟨x, hx, hcoord hxr⟩

/-! ### The pieces of an arc inside a disc -/

/-- A maximal interval of parameters on which an arc is in the open disc. -/
def IsPiece (D : MarkedPointDisc p) (a : IdealArc S) (r : ℝ) (J : ℝ × ℝ) : Prop :=
  J.1 < J.2 ∧ MapsTo a (Ioo J.1 J.2) (D.openDisc r) ∧
    (J.1 ∈ Ioo (0 : ℝ) 1 ∧ a J.1 ∈ D.rim r ∨ J.1 = 0 ∧ a 0 = p) ∧
    (J.2 ∈ Ioo (0 : ℝ) 1 ∧ a J.2 ∈ D.rim r ∨ J.2 = 1 ∧ a 1 = p)

variable {ι : Type*} {a : ι → IdealArc S} {avoid : Set S.carrier}

/-- The ends of a piece lie in the unit interval. -/
lemma IsPiece.bounds {c : IdealArc S} {J : ℝ × ℝ} (h : D.IsPiece c r J) :
    0 ≤ J.1 ∧ J.2 ≤ 1 := by
  obtain ⟨-, -, h₁, h₂⟩ := h
  exact ⟨h₁.elim (fun h => h.1.1.le) fun h => h.1.ge,
    h₂.elim (fun h => h.1.2.le) fun h => h.1.le⟩

/-- Two pieces that share a parameter are equal. -/
lemma IsPiece.eq_of_mem (hr : r ≤ D.radius) {c : IdealArc S} {J K : ℝ × ℝ}
    (hJ : D.IsPiece c r J) (hK : D.IsPiece c r K) {s : ℝ} (hsJ : s ∈ Ioo J.1 J.2)
    (hsK : s ∈ Ioo K.1 K.2) : J = K := by
  have out : ∀ {J : ℝ × ℝ}, D.IsPiece c r J → J.1 ∉ Ioo K.1 K.2 ∧ J.2 ∉ Ioo K.1 K.2 := by
    intro J hJ
    obtain ⟨h₀, h₁⟩ := hK.bounds
    constructor <;> intro hm
    · rcases hJ.2.2.1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact (disjoint_openDisc_rim hr).notMem_of_mem_left (hK.2.1 hm) h
      · linarith [hm.1]
    · rcases hJ.2.2.2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact (disjoint_openDisc_rim hr).notMem_of_mem_left (hK.2.1 hm) h
      · linarith [hm.2]
  have out' : ∀ {K : ℝ × ℝ}, D.IsPiece c r K → K.1 ∉ Ioo J.1 J.2 ∧ K.2 ∉ Ioo J.1 J.2 := by
    intro K hK
    obtain ⟨h₀, h₁⟩ := hJ.bounds
    constructor <;> intro hm
    · rcases hK.2.2.1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact (disjoint_openDisc_rim hr).notMem_of_mem_left (hJ.2.1 hm) h
      · linarith [hm.1]
    · rcases hK.2.2.2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact (disjoint_openDisc_rim hr).notMem_of_mem_left (hJ.2.1 hm) h
      · linarith [hm.2]
  obtain ⟨a₁, a₂⟩ := out hJ
  obtain ⟨b₁, b₂⟩ := out' hK
  simp only [mem_Ioo, not_and, not_lt] at a₁ a₂ b₁ b₂
  refine Prod.ext (le_antisymm ?_ ?_) (le_antisymm ?_ ?_)
  · by_contra h; linarith [a₁ (not_le.1 h), hsJ.1, hsK.2]
  · by_contra h; linarith [b₁ (not_le.1 h), hsK.1, hsJ.2]
  · by_contra h; linarith [b₂ (by linarith [hsJ.1, hsK.2]), not_le.1 h]
  · by_contra h; linarith [a₂ (by linarith [hsK.1, hsJ.2]), not_le.1 h]

/-- The pieces are finitely many. -/
lemma IsGoodRadius.finite_isPiece (h : D.IsGoodRadius a avoid r) (i : ι) :
    {J | D.IsPiece (a i) r J}.Finite := by
  refine ((((h.finite i).insert 1).insert 0).prod (((h.finite i).insert 1).insert 0)).subset ?_
  rintro J ⟨-, -, h₁, h₂⟩
  refine ⟨?_, ?_⟩
  · rcases h₁ with h₁ | ⟨h₁, -⟩
    exacts [.inr (.inr h₁), .inl h₁]
  · rcases h₂ with h₂ | ⟨h₂, -⟩
    exacts [.inr (.inr h₂), .inr (.inl h₂)]

/-- Every parameter in the open disc lies in a piece. -/
lemma IsGoodRadius.exists_isPiece (h : D.IsGoodRadius a avoid r) (i : ι) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hin : a i s ∈ D.openDisc r) :
    ∃ J, D.IsPiece (a i) r J ∧ s ∈ Ioo J.1 J.2 := by
  classical
  set Z := (h.finite i).toFinset with hZdef
  have hZ : ∀ t, t ∈ Z ↔ t ∈ Ioo (0 : ℝ) 1 ∧ a i t ∈ D.rim r := fun t => by simp [Z]
  set A := (insert 0 Z).filter (· < s)
  set B := (insert 1 Z).filter (s < ·)
  have hA : A.Nonempty := ⟨0, by simp [A, hs.1]⟩
  have hB : B.Nonempty := ⟨1, by simp [B, hs.2]⟩
  set u := A.max' hA
  set v := B.min' hB
  obtain ⟨hu, hus⟩ := Finset.mem_filter.1 (A.max'_mem hA)
  obtain ⟨hv, hvs⟩ := Finset.mem_filter.1 (B.min'_mem hB)
  have hu01 : 0 ≤ u := A.le_max' 0 (by simp [A, hs.1])
  have hv01 : v ≤ 1 := B.min'_le 1 (by simp [B, hs.2])
  have hsub : Ioo u v ⊆ Ioo 0 1 := Ioo_subset_Ioo hu01 hv01
  have hnz : ∀ t ∈ Ioo u v, a i t ∉ D.rim r := by
    intro t ht hx
    have htZ : t ∈ Z := (hZ t).2 ⟨hsub ht, hx⟩
    rcases lt_trichotomy t s with hlt | rfl | hlt
    · linarith [ht.1, A.le_max' t (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem htZ, hlt⟩)]
    · exact (disjoint_openDisc_rim h.le_radius).notMem_of_mem_left hin hx
    · linarith [ht.2, B.min'_le t (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem htZ, hlt⟩)]
  have hmaps : MapsTo (a i) (Ioo u v) (D.openDisc r) := by
    set C := (D.map '' (D.model ∩ closedBall 0 r))ᶜ
    have hsplit : (a i) '' Ioo u v ⊆ D.openDisc r ∪ C := by
      rintro _ ⟨t, ht, rfl⟩
      by_contra hn
      simp only [mem_union, C, mem_compl_iff, not_or, image_closedBall_eq] at hn
      exact hn.2 ⟨hn.1, hnz t ht⟩
    refine mapsTo_iff_image_subset.2 ((isPreconnected_Ioo.image _ ((a i).continuousOn.mono
      (hsub.trans Ioo_subset_Icc_self))).subset_left_of_subset_union
        (D.isOpen_image r h.le_radius) (isClosed_closedDisc h.le_radius).isOpen_compl
        (disjoint_compl_right_iff_subset.2 ?_) hsplit
        ⟨_, mem_image_of_mem _ ⟨hus, hvs⟩, hin⟩)
    rw [image_closedBall_eq]
    exact subset_union_left
  have huv : u < v := hus.trans hvs
  have hend : ∀ e : ℝ, (e = u ∨ e = v) → a i e ∈ D.map '' (D.model ∩ closedBall 0 r) := by
    intro e he
    have hcl : e ∈ closure (Ioo u v) := by
      rw [closure_Ioo huv.ne]
      rcases he with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hcts : ContinuousWithinAt (a i) (Ioo u v) e :=
      (((a i).continuousOn e ⟨by rcases he with rfl | rfl <;> linarith,
        by rcases he with rfl | rfl <;> linarith⟩).mono (hsub.trans Ioo_subset_Icc_self))
    have hsub' : a i '' Ioo u v ⊆ D.map '' (D.model ∩ closedBall 0 r) := by
      rw [image_closedBall_eq]
      exact (mapsTo_iff_image_subset.1 hmaps).trans subset_union_left
    exact closure_minimal hsub' (isClosed_closedDisc h.le_radius) (hcts.mem_closure_image hcl)
  refine ⟨(u, v), ⟨huv, hmaps, ?_, ?_⟩, hus, hvs⟩
  · rcases Finset.mem_insert.1 hu with hu0 | hu
    · exact .inr ⟨hu0, eq_center_of_marked h.le_radius (hu0 ▸ hend u (.inl rfl)) (a i).zero_mem⟩
    · exact .inl ((hZ u).1 hu)
  · rcases Finset.mem_insert.1 hv with hv1 | hv
    · exact .inr ⟨hv1, eq_center_of_marked h.le_radius (hv1 ▸ hend v (.inr rfl)) (a i).one_mem⟩
    · exact .inl ((hZ v).1 hv)

/-- A point of the rim ends at most one piece. -/
lemma IsGoodRadius.eq_of_rim_end (h : D.IsGoodRadius a avoid r) {i : ι} {J K : ℝ × ℝ}
    (hJ : D.IsPiece (a i) r J) (hK : D.IsPiece (a i) r K) {s : ℝ}
    (hs : a i s ∈ D.rim r) (hs01 : s ∈ Ioo (0 : ℝ) 1)
    (hsJ : s = J.1 ∨ s = J.2) (hsK : s = K.1 ∨ s = K.2) : J = K := by
  have hboth : ∀ {J K : ℝ × ℝ}, D.IsPiece (a i) r J → D.IsPiece (a i) r K → s = J.2 → s = K.1 →
      False := by
    intro J K hJ hK eJ eK
    refine h.crossing i s hs01 hs ?_
    have hl : ∀ᶠ t in 𝓝[<] s, a i t ∈ D.openDisc r := by
      filter_upwards [Ioo_mem_nhdsLT (show J.1 < s from eJ ▸ hJ.1)] with t ht
      exact hJ.2.1 ⟨ht.1, eJ ▸ ht.2⟩
    have hr : ∀ᶠ t in 𝓝[>] s, a i t ∈ D.openDisc r := by
      filter_upwards [Ioo_mem_nhdsGT (show s < K.2 from eK ▸ hK.1)] with t ht
      exact hK.2.1 ⟨eK ▸ ht.1, ht.2⟩
    rw [← nhdsLT_sup_nhdsGT]
    exact eventually_sup.2 ⟨hl, hr⟩
  rcases hsJ with e | e <;> rcases hsK with e' | e'
  · refine hJ.eq_of_mem h.le_radius hK (s := (s + min J.2 K.2) / 2) ?_ ?_ <;>
      constructor <;>
      linarith [hJ.1, hK.1, min_le_left J.2 K.2, min_le_right J.2 K.2,
        lt_min (show s < J.2 from e ▸ hJ.1) (show s < K.2 from e' ▸ hK.1)]
  · exact (hboth hK hJ e' e).elim
  · exact (hboth hJ hK e e').elim
  · refine hJ.eq_of_mem h.le_radius hK (s := (s + max J.1 K.1) / 2) ?_ ?_ <;>
      constructor <;>
      linarith [hJ.1, hK.1, le_max_left J.1 K.1, le_max_right J.1 K.1,
        max_lt (show J.1 < s from e ▸ hJ.1) (show K.1 < s from e' ▸ hK.1)]

end MarkedPointDisc

end Canon
