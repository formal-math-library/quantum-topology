import Canon.Lemmas.Port.Manifold.IdealTriangulation.IdealArc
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

namespace Port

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

/-! ### The pieces of an arc inside a disc -/

end MarkedPointDisc

end Port
