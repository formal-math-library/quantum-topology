/-
Fat-vertex graphs in the 2-sphere and the official embedded graphs.
-/
import Canon.Lemmas.Links2.Proofs.Surface.ThickVertices
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphRegions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Graphs with fat vertices in the sphere

The proofs of Property R and of the Gordon–Luecke theorem draw graphs in the sphere whose vertices
are discs. In the official graphs the vertices are points. Shrinking every disc to its centre turns
a finite graph of the first kind into one of the second, with the same darts, directions, edges and
rotation. The region after a dart in the sense of the proofs is the official face beside the dart,
without the vertex discs. Every finite official graph arises in this way, up to the parameters of
its edges.

## Main definitions

* `Published3.Links.FatSphereGraph.toEmbedded`: the official graph of a fat-vertex graph.

## Main results

* `Published3.Links.FatSphereGraph.carrier_eq`: the two graphs differ only inside the discs.
* `Published3.Links.FatSphereGraph.sector_eq`: the regions are the faces without the discs.
* `Published3.Links.FatSphereGraph.exists_toEmbedded`: every finite official graph arises.
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology ContDiff Real RealInnerProductSpace

namespace Published3.Links.FatSphereGraph

/-! ### A radial map of the plane -/

/-- The factor of the radial shrinking. -/
def factor (w : ℂ) : ℝ := Real.smoothTransition (normSq w - 1)

/-- The plane with the closed unit disc shrunk to its centre, unchanged off a larger disc. -/
def shrink (w : ℂ) : ℂ := (factor w : ℂ) * w

theorem contDiff_factor : ContDiff ℝ ∞ factor := by
  have h : ContDiff ℝ ∞ fun w : ℂ => normSq w - 1 := by
    have : (fun w : ℂ => normSq w - 1) = fun w => ‖w‖ ^ 2 - 1 := by
      ext w; rw [Complex.sq_norm]
    rw [this]
    exact (contDiff_norm_sq ℝ).sub contDiff_const
  exact Real.smoothTransition.contDiff.comp h

theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  have : shrink = fun w => factor w • w := by ext w; rw [Complex.real_smul, shrink]
  rw [this]
  exact contDiff_factor.smul contDiff_id

theorem factor_mem (w : ℂ) : factor w ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem factor_pos {w : ℂ} (h : 1 < ‖w‖) : 0 < factor w :=
  Real.smoothTransition.pos_of_pos (by rw [← Complex.sq_norm]; nlinarith)

theorem shrink_of_norm_le {w : ℂ} (h : ‖w‖ ≤ 1) : shrink w = 0 := by
  rw [shrink, factor, Real.smoothTransition.zero_of_nonpos (by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]), ofReal_zero, zero_mul]

theorem shrink_of_le_norm {w : ℂ} (h : 3 / 2 ≤ ‖w‖) : shrink w = w := by
  rw [shrink, factor, Real.smoothTransition.one_of_one_le (by
    rw [← Complex.sq_norm]; nlinarith), ofReal_one, one_mul]

theorem norm_shrink (w : ℂ) : ‖shrink w‖ = factor w * ‖w‖ := by
  rw [shrink, norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_mem w).1]

theorem norm_shrink_le (w : ℂ) : ‖shrink w‖ ≤ ‖w‖ := by
  rw [norm_shrink]
  exact mul_le_of_le_one_left (norm_nonneg w) (factor_mem w).2

theorem factor_mono {w z : ℂ} (h : ‖w‖ ≤ ‖z‖) : factor w ≤ factor z :=
  Real.smoothTransition.monotone (by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    nlinarith [norm_nonneg w])

/-- Off the closed unit disc no two points are brought together. -/
theorem injOn_shrink : InjOn shrink {w | 1 < ‖w‖} := by
  intro w hw z hz h
  have hn : factor w * ‖w‖ = factor z * ‖z‖ := by rw [← norm_shrink, ← norm_shrink, h]
  have key : ∀ {w z : ℂ}, 1 < ‖w‖ → 1 < ‖z‖ → factor w * ‖w‖ = factor z * ‖z‖ →
      ¬ ‖w‖ < ‖z‖ := fun {w z} hw hz hn hlt => by
    have h1 := factor_mono hlt.le
    have h2 := factor_pos hz
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg w), mul_lt_mul_of_pos_left hlt h2]
  have he : ‖w‖ = ‖z‖ := le_antisymm (not_lt.1 (key hz hw hn.symm)) (not_lt.1 (key hw hz hn))
  have hf : factor w = factor z := le_antisymm (factor_mono he.le) (factor_mono he.ge)
  rw [shrink, shrink, hf] at h
  exact mul_left_cancel₀ (ofReal_ne_zero.2 (factor_pos hz).ne') h

/-- Off the closed unit disc the derivative of the shrinking is injective. -/
theorem fderiv_shrink_ne_zero {w u : ℂ} (hw : 1 < ‖w‖) (hu : u ≠ 0) :
    fderiv ℝ shrink w u ≠ 0 := by
  intro h0
  set s := deriv Real.smoothTransition (‖w‖ ^ 2 - 1)
  have hs : 0 ≤ s := Real.smoothTransition.monotone.deriv_nonneg
  have hf : HasFDerivAt factor (s • ((2 : ℝ) • innerSL ℝ w)) w := by
    have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ w) w := by
      have := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const (1 : ℝ)
      rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at this
    have h2 : HasDerivAt Real.smoothTransition s (‖w‖ ^ 2 - 1) :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt
    have := h2.comp_hasFDerivAt w h1
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    rw [factor, ← Complex.sq_norm]; rfl
  have hg : HasFDerivAt shrink _ w :=
    (hf.smul (hasFDerivAt_id w)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by rw [shrink]; simp)
  rw [hg.fderiv] at h0
  have h1 : ⟪factor w • u + (s * (2 * ⟪w, u⟫)) • w, u⟫ = 0 := by
    have : factor w • u + (s * (2 * ⟪w, u⟫)) • w = 0 := by simpa using h0
    rw [this, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
  have h2 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  nlinarith [mul_pos (factor_pos hw) h2, mul_nonneg hs (mul_self_nonneg ⟪w, u⟫)]

/-- A map of the plane into space with injective derivative has a smooth inverse near a point. -/
theorem exists_leftInverse {C : ℂ → EuclideanSpace ℝ (Fin 3)} {w : ℂ} (hC : ContDiffAt ℝ ∞ C w)
    (hi : ∀ u, fderiv ℝ C w u = 0 → u = 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffAt ℝ ∞ ψ (C w) ∧ ∀ᶠ z in 𝓝 w, ψ (C z) = z := by
  obtain ⟨A, hA⟩ := (fderiv ℝ C w).toLinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker_eq_bot' (f := (fderiv ℝ C w).toLinearMap)).2 hi)
  set A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap A
  have hd : HasFDerivAt (fun z => A' (C z)) ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ)) w := by
    have h1 := A'.hasFDerivAt.comp w (hC.differentiableAt (by simp)).hasFDerivAt
    have h2 : A'.comp (fderiv ℝ C w) = ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ)) := by
      ext u
      exact LinearMap.congr_fun hA u
    rw [h2] at h1
    exact h1
  have hs : ContDiffAt ℝ ∞ (fun z => A' (C z)) w := A'.contDiff.contDiffAt.comp w hC
  refine ⟨fun x => hs.localInverse hd (by simp) (A' x), ?_, ?_⟩
  · exact (hs.to_localInverse hd (by simp)).comp (C w) A'.contDiff.contDiffAt
  · exact (hs.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse

/-! ### Maps of the sphere that work inside the discs -/

open Canon (Sphere2)
open Canon.PropertyR (SphereGraph)

variable {V D : Type*} (G : SphereGraph V D)

open Classical in
/-- The map of the sphere that is a given map of the plane in every chart about a vertex. -/
def inCharts (η : ℂ → ℂ) (x : Sphere2) : Sphere2 :=
  if h : ∃ v, x ∈ G.chart v '' ball 0 2 then
    G.chart h.choose (η (invFunOn (G.chart h.choose) (ball 0 2) x)) else x

variable {G}

theorem inCharts_chart (η : ℂ → ℂ) (v : V) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    inCharts G η (G.chart v w) = G.chart v (η w) := by
  have h : ∃ u, G.chart v w ∈ G.chart u '' ball 0 2 := ⟨v, w, hw, rfl⟩
  have hv : h.choose = v := by
    obtain ⟨z, hz, he⟩ := h.choose_spec
    exact G.disjoint_chart.eq fun hd => hd.ne_of_mem (mem_image_of_mem _ hz)
      (mem_image_of_mem _ hw) he
  rw [inCharts, dif_pos h, hv, (G.injOn_chart v).leftInvOn_invFunOn hw]

theorem inCharts_of_notMem (η : ℂ → ℂ) {x : Sphere2} (h : ∀ v, x ∉ G.chart v '' ball 0 2) :
    inCharts G η x = x := dif_neg (not_exists.2 h)

theorem continuousAt_inCharts {η : ℂ → ℂ} (hη : MapsTo η (ball 0 2) (ball 0 2)) (v : V) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 2) (hc : ContinuousAt η w) :
    ContinuousAt (inCharts G η) (G.chart v w) := by
  have hU : G.chart v '' ball 0 2 ∈ 𝓝 (G.chart v w) :=
    (G.isOpen_image_chart v isOpen_ball subset_rfl).mem_nhds (mem_image_of_mem _ hw)
  have hinv := (G.continuousOn_invFunOn_chart v).continuousAt hU
  have hl := (G.injOn_chart v).leftInvOn_invFunOn hw
  have h1 : ContinuousAt (fun x => G.chart v (η (invFunOn (G.chart v) (ball 0 2) x)))
      (G.chart v w) := by
    refine ContinuousAt.comp (g := G.chart v) ?_ (ContinuousAt.comp (g := η) (by rwa [hl]) hinv)
    rw [hl]
    exact (G.continuousOn_chart v).continuousAt (isOpen_ball.mem_nhds (hη hw))
  refine h1.congr ?_
  filter_upwards [hU]
  rintro _ ⟨z, hz, rfl⟩
  rw [inCharts_chart η v hz, (G.injOn_chart v).leftInvOn_invFunOn hz]

/-- Off the charts nothing moves near a point, if the map of the plane moves nothing near the
boundary of the disc. -/
theorem inCharts_eventuallyEq [Finite V] {η : ℂ → ℂ} {R : ℝ} (hR : R < 2)
    (hη : ∀ w, R ≤ ‖w‖ → η w = w) {x : Sphere2} (h : ∀ v, x ∉ G.chart v '' ball 0 2) :
    inCharts G η =ᶠ[𝓝 x] id := by
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 2 := closedBall_subset_ball hR
  have hcl : IsClosed (⋃ v, G.chart v '' closedBall 0 R) :=
    isClosed_iUnion_of_finite fun v => ((isCompact_closedBall _ _).image_of_continuousOn
      ((G.continuousOn_chart v).mono hsub)).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds fun hx => by
    obtain ⟨v, hv⟩ := mem_iUnion.1 hx
    exact h v (image_mono hsub hv)] with y hy
  by_cases hy' : ∃ v, y ∈ G.chart v '' ball 0 2
  · obtain ⟨v, w, hw, rfl⟩ := hy'
    rw [inCharts_chart η v hw, hη w, id]
    by_contra! hlt
    exact hy (mem_iUnion.2 ⟨v, w, mem_closedBall_zero_iff.2 hlt.le, rfl⟩)
  · exact inCharts_of_notMem η (not_exists.1 hy')

theorem mapsTo_shrink : MapsTo shrink (ball 0 2) (ball 0 2) := fun w hw => by
  rw [mem_ball_zero_iff] at hw ⊢
  exact (norm_shrink_le w).trans_lt hw

variable (G) in
/-- The sphere with every vertex disc shrunk to its centre. -/
def collapse : Sphere2 → Sphere2 := inCharts G shrink

theorem collapse_chart (v : V) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    collapse G (G.chart v w) = G.chart v (shrink w) := inCharts_chart shrink v hw

theorem collapse_of_notMem {x : Sphere2} (h : ∀ v, x ∉ G.chart v '' ball 0 2) :
    collapse G x = x := inCharts_of_notMem shrink h

theorem collapse_eventuallyEq [Finite V] {x : Sphere2} (h : ∀ v, x ∉ G.chart v '' ball 0 2) :
    collapse G =ᶠ[𝓝 x] id :=
  inCharts_eventuallyEq (R := 3 / 2) (by norm_num) (fun _ => shrink_of_le_norm) h

theorem continuous_collapse [Finite V] : Continuous (collapse G) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : ∃ v, x ∈ G.chart v '' ball 0 2
  · obtain ⟨v, w, hw, rfl⟩ := h
    exact continuousAt_inCharts mapsTo_shrink v hw contDiff_shrink.continuous.continuousAt
  · exact continuousAt_id.congr (collapse_eventuallyEq (not_exists.1 h)).symm

/-- A positive chart has injective derivative. -/
theorem eq_zero_of_fderiv_chart {v : V} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) {u : ℂ}
    (h : fderiv ℝ (fun z => (G.chart v z : EuclideanSpace ℝ (Fin 3))) w u = 0) : u = 0 := by
  have hdet := G.chartDet_pos v w hw
  set L := fderiv ℝ (fun z => (G.chart v z : EuclideanSpace ℝ (Fin 3))) w
  have hp : u = (u.re : ℝ) • (1 : ℂ) + (u.im : ℝ) • I := by simp
  rw [hp, map_add, map_smul, map_smul] at h
  set γ := (G.chart v w : EuclideanSpace ℝ (Fin 3))
  have hd : Canon.Link.frameDet γ (L 1) (L I) ≠ 0 := hdet.ne'
  have e1 : Canon.Link.frameDet γ (u.re • L 1 + u.im • L I) (L I) =
      u.re * Canon.Link.frameDet γ (L 1) (L I) := by
    simp [Canon.Link.frameDet, Matrix.det_fin_three]; ring
  have e2 : Canon.Link.frameDet γ (L 1) (u.re • L 1 + u.im • L I) =
      u.im * Canon.Link.frameDet γ (L 1) (L I) := by
    simp [Canon.Link.frameDet, Matrix.det_fin_three]; ring
  rw [h] at e1 e2
  exact Complex.ext
    ((mul_eq_zero.1 (e1.symm.trans (by simp [Canon.Link.frameDet, Matrix.det_fin_three])
      )).resolve_right hd)
    ((mul_eq_zero.1 (e2.symm.trans (by simp [Canon.Link.frameDet, Matrix.det_fin_three])
      )).resolve_right hd)

/-- Inside an arc a point in a chart is outside the disc. -/
theorem one_lt_norm_of_arc {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {v : V} {w : ℂ}
    (h : G.chart v w = G.arc d t) : 1 < ‖w‖ := by
  by_contra! hle
  exact (G.eq_of_arc_mem ht).1 v ⟨w, mem_closedBall_zero_iff.2 hle, h⟩

/-- The collapsed arcs are smooth and regular inside. -/
theorem contDiffAt_collapse_arc [Finite V] (d : D) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 1 (fun s => (collapse G (G.arc d s) : EuclideanSpace ℝ (Fin 3))) t ∧
      deriv (fun s => (collapse G (G.arc d s) : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
  have hca : ContinuousAt (G.arc d) t :=
    (G.continuousOn_arc d).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hda : ContDiffAt ℝ 1 (fun s => (G.arc d s : EuclideanSpace ℝ (Fin 3))) t :=
    (G.contDiffOn_arc d).contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  by_cases h : ∃ v, G.arc d t ∈ G.chart v '' ball 0 2
  · obtain ⟨v, w, hw, hwt⟩ := h
    set C : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => (G.chart v z : EuclideanSpace ℝ (Fin 3))
    have hCs : ∀ z ∈ ball (0 : ℂ) 2, ContDiffAt ℝ ∞ C z := fun z hz =>
      (G.contDiffOn_chart v).contDiffAt (isOpen_ball.mem_nhds hz)
    obtain ⟨ψ, hψ, hψC⟩ := exists_leftInverse (hCs w hw) fun u => eq_zero_of_fderiv_chart hw
    have hCw : C w = (G.arc d t : EuclideanSpace ℝ (Fin 3)) := congrArg Subtype.val hwt
    set q : ℝ → ℂ := fun s => ψ (G.arc d s)
    have hq : ContDiffAt ℝ 1 q t := ((hCw ▸ hψ).of_le (by simp)).comp t hda
    have hqt : q t = w := by
      simp only [q]; rw [← hCw]; exact hψC.self_of_nhds
    obtain ⟨U, hUs, hUo, hwU⟩ := _root_.mem_nhds_iff.1
      (Filter.inter_mem hψC (isOpen_ball.mem_nhds hw))
    have hev : ∀ᶠ s in 𝓝 t, q s ∈ ball (0 : ℂ) 2 ∧ G.arc d s = G.chart v (q s) := by
      filter_upwards [hca.preimage_mem_nhds ((G.isOpen_image_chart v hUo fun z hz =>
        (hUs hz).2).mem_nhds ⟨w, hwU, hwt⟩)]
      rintro s ⟨z, hz, hzs⟩
      have : q s = z := by
        simp only [q]; rw [← hzs]; exact (hUs hz).1
      rw [this]
      exact ⟨(hUs hz).2, hzs.symm⟩
    have hq' : HasDerivAt q (deriv q t) t := (hq.differentiableAt one_ne_zero).hasDerivAt
    have hne : deriv q t ≠ 0 := fun h0 => by
      refine G.deriv_arc_ne d t ht ?_
      have h1 : HasDerivAt (fun s => C (q s)) (fderiv ℝ C w (deriv q t)) t := by
        have := (hCs w hw).differentiableAt (by simp) |>.hasFDerivAt
        rw [← hqt] at this ⊢
        exact this.comp_hasDerivAt t hq'
      rw [h0, map_zero] at h1
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [hev] with s hs
      rw [hs.2]
    have hw1 : 1 < ‖w‖ := one_lt_norm_of_arc ht hwt
    have hsw : shrink w ∈ ball (0 : ℂ) 2 := mapsTo_shrink hw
    have heq : (fun s => (collapse G (G.arc d s) : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 t]
        fun s => C (shrink (q s)) := by
      filter_upwards [hev] with s hs
      rw [hs.2, collapse_chart v hs.1]
    have hCt : ContDiffAt ℝ ∞ C (shrink (q t)) := by rw [hqt]; exact hCs _ hsw
    refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ heq, ?_⟩
    · exact ContDiffAt.comp (g := C) (f := fun s => shrink (q s)) t (hCt.of_le (by simp))
        (ContDiffAt.comp (g := shrink) (f := q) t (contDiff_shrink.contDiffAt.of_le (by simp)) hq)
    · have h1 : HasDerivAt (fun s => C (shrink (q s)))
          (fderiv ℝ C (shrink (q t)) (fderiv ℝ shrink (q t) (deriv q t))) t :=
        HasFDerivAt.comp_hasDerivAt (l := C) (f := fun s => shrink (q s)) t
          (hCt.differentiableAt (by simp)).hasFDerivAt
          (HasFDerivAt.comp_hasDerivAt (l := shrink) (f := q) t
            (contDiff_shrink.differentiable (by simp) _).hasFDerivAt hq')
      rw [heq.deriv_eq, h1.deriv, hqt]
      exact fun h0 => fderiv_shrink_ne_zero hw1 hne (eq_zero_of_fderiv_chart hsw h0)
  · have heq : (fun s => (collapse G (G.arc d s) : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 t]
        fun s => (G.arc d s : EuclideanSpace ℝ (Fin 3)) := by
      filter_upwards [hca.eventually (collapse_eventuallyEq (not_exists.1 h))] with s hs
      rw [hs, id]
    exact ⟨hda.congr_of_eventuallyEq heq, heq.deriv_eq ▸ G.deriv_arc_ne d t ht⟩

/-- In the chart about its vertex the ray of a dart lies on its arc. -/
theorem chart_ray_mem_arc [Finite D] (d : D) {r : ℝ} (hr : r ∈ Ico (1 : ℝ) 2) :
    G.chart (G.base d) ((r : ℂ) * G.point d) ∈ G.arc d '' Icc 0 1 := by
  have hball : ∀ s ∈ Ico (1 : ℝ) 2, (s : ℂ) * G.point d ∈ ball (0 : ℂ) 2 := fun s hs => by
    simp [G.norm_point, abs_of_nonneg (zero_le_one.trans hs.1), hs.2]
  have hcl : ∀ e, IsClosed (G.arc e '' Icc 0 1) := fun e =>
    (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed
  have hray : IsPreconnected ((fun s : ℝ => G.chart (G.base d) ((s : ℂ) * G.point d)) '' Ico 1 2) :=
    isPreconnected_Ico.image _ ((G.continuousOn_chart _).comp (by fun_prop) hball)
  have hother : IsClosed (⋃ e ∈ {e | e ≠ d ∧ e ≠ G.flip d}, G.arc e '' Icc 0 1) :=
    (Set.toFinite _).isClosed_biUnion fun e _ => hcl e
  have hdisj : Disjoint (G.arc d '' Icc 0 1)
      (⋃ e ∈ {e | e ≠ d ∧ e ≠ G.flip d}, G.arc e '' Icc 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ h
    obtain ⟨e, ⟨h1, h2⟩, s, hs, h⟩ := mem_iUnion₂.1 h
    exact (G.eq_of_arc_eq ht hs h.symm).elim h1 h2
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hray _ _ (hcl d) hother ?_ (by
    rw [hdisj.inter_eq, inter_empty])).resolve_right fun h => ?_) ⟨r, hr, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 ((G.chart_mem_arcs _ _ (hball s hs)).2 ⟨d, s, rfl, hs, rfl⟩)
    by_cases h1 : e = d
    · exact Or.inl (h1 ▸ he)
    by_cases h2 : e = G.flip d
    · exact Or.inl (G.image_arc_flip d ▸ h2 ▸ he)
    · exact Or.inr (mem_biUnion (x := e) ⟨h1, h2⟩ he)
  · refine disjoint_left.1 hdisj ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (h ⟨1, by norm_num, ?_⟩)
    simp [G.arc_zero]

/-- The part of an arc in the chart about its vertex is the ray of its dart. -/
theorem exists_arc_image [Finite D] (d : D) : ∃ s ∈ Ioc (0 : ℝ) 1, G.arc d '' Ioo 0 s =
    (fun r : ℝ => G.chart (G.base d) ((r : ℂ) * G.point d)) '' Ioo 1 2 := by
  set g : ℝ → Sphere2 := fun r => G.chart (G.base d) ((r : ℂ) * G.point d)
  have hball : ∀ r ∈ Ico (1 : ℝ) 2, (r : ℂ) * G.point d ∈ ball (0 : ℂ) 2 := fun r hr => by
    simp [G.norm_point, abs_of_nonneg (zero_le_one.trans hr.1), hr.2]
  have hg : ContinuousOn g (Ico 1 2) := (G.continuousOn_chart _).comp (by fun_prop) hball
  have hginj : InjOn g (Ico 1 2) := fun a ha b hb h => by
    have := G.injOn_chart _ (hball a ha) (hball b hb) h
    exact ofReal_injective (mul_right_cancel₀ (G.point_ne_zero d) this)
  have hτ' : ∀ r ∈ Ico (1 : ℝ) 2, ∃ t ∈ Icc (0 : ℝ) 1, G.arc d t = g r :=
    fun r hr => chart_ray_mem_arc d hr
  choose! τ hτI hτ using hτ'
  have hinj : InjOn τ (Ico 1 2) := fun a ha b hb h =>
    hginj ha hb (by rw [← hτ a ha, ← hτ b hb, h])
  have hτ1 : τ 1 = 0 := G.injOn_arc d (hτI 1 (by norm_num)) ⟨le_rfl, zero_le_one⟩ (by
    rw [hτ 1 (by norm_num), G.arc_zero]; simp [g])
  have hτc : ContinuousOn τ (Ico 1 2) := by
    have he : Topology.IsClosedEmbedding ((Icc (0 : ℝ) 1).domRestrict (G.arc d)) :=
      (G.continuousOn_arc d).domRestrict.isClosedEmbedding (injOn_iff_injective.1 (G.injOn_arc d))
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun r : Ico (1 : ℝ) 2 => (⟨τ r, hτI r r.2⟩ : Icc (0 : ℝ) 1) := by
      refine he.isInducing.continuous_iff.2 ?_
      refine hg.domRestrict.congr fun r => ?_
      exact (hτ r r.2).symm
    exact continuous_subtype_val.comp h1
  have hmono : StrictMonoOn τ (Ico 1 2) := fun a ha b hb hab => by
    have hsub : Icc 1 b ⊆ Ico (1 : ℝ) 2 := fun x hx => ⟨hx.1, hx.2.trans_lt hb.2⟩
    exact (hτc.mono hsub).strictMonoOn_of_injOn_Icc hb.1 (hτ1 ▸ (hτI b hb).1) (hinj.mono hsub)
      ⟨ha.1, hab.le⟩ ⟨hb.1, le_rfl⟩ hab
  set S := τ '' Ioo 1 2
  have hSne : S.Nonempty := ⟨_, 3 / 2, by norm_num, rfl⟩
  have hSb : ∀ t ∈ S, t ≤ 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact (hτI r (Ioo_subset_Ico_self hr)).2
  have hpos : ∀ r ∈ Ioo (1 : ℝ) 2, 0 < τ r ∧ τ r < sSup S := fun r hr => by
    refine ⟨hτ1 ▸ hmono (by norm_num) (Ioo_subset_Ico_self hr) hr.1, ?_⟩
    have hr' : (r + 2) / 2 ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact (hmono (Ioo_subset_Ico_self hr) (Ioo_subset_Ico_self hr') (by linarith [hr.2])).trans_le
      (le_csSup ⟨1, hSb⟩ ⟨_, hr', rfl⟩)
  refine ⟨sSup S, ⟨(hpos (3 / 2) (by norm_num)).1.trans (hpos (3 / 2) (by norm_num)).2,
    csSup_le hSne hSb⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, htr⟩ := exists_lt_of_lt_csSup hSne ht.2
    have hsub : Icc 1 r ⊆ Ico (1 : ℝ) 2 := fun x hx => ⟨hx.1, hx.2.trans_lt hr.2⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hr.1.le (hτc.mono hsub)
      (show t ∈ Icc (τ 1) (τ r) from ⟨hτ1 ▸ ht.1.le, htr.le⟩)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => ?_, (hsub hx).2⟩, (hτ x (hsub hx)).symm⟩
    rw [← h, hτ1] at ht
    exact lt_irrefl _ ht.1
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨τ r, hpos r hr, hτ r (Ioo_subset_Ico_self hr)⟩

/-! ### The graph with a point for each vertex disc -/

theorem two_mul_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 2 * w ∈ ball (0 : ℂ) 2 := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_two]
  linarith

/-- Two points of the arcs, inside, with the same image under the collapse agree. -/
theorem eq_of_collapse_arc {d e : D} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : collapse G (G.arc d s) = collapse G (G.arc e t)) : G.arc d s = G.arc e t := by
  have hmem : ∀ (x : Sphere2) (v : V),
      collapse G x ∈ G.chart v '' ball 0 2 → x ∈ G.chart v '' ball 0 2 := fun x v hx => by
    by_cases hx' : ∃ u, x ∈ G.chart u '' ball 0 2
    · obtain ⟨u, w, hw, rfl⟩ := hx'
      rw [collapse_chart u hw] at hx
      obtain rfl : u = v := by
        obtain ⟨z, hz, he⟩ := hx
        exact (G.disjoint_chart.eq fun hd => hd.ne_of_mem (mem_image_of_mem _ hz)
          (mem_image_of_mem _ (mapsTo_shrink hw)) he).symm
      exact ⟨w, hw, rfl⟩
    · rwa [collapse_of_notMem (not_exists.1 hx')] at hx
  by_cases hx : ∃ v, G.arc d s ∈ G.chart v '' ball 0 2
  · obtain ⟨v, w, hw, hws⟩ := hx
    obtain ⟨z, hz, hzt⟩ := hmem (G.arc e t) v (by
      rw [← h, ← hws, collapse_chart v hw]; exact mem_image_of_mem _ (mapsTo_shrink hw))
    rw [← hws, ← hzt, collapse_chart v hw, collapse_chart v hz] at h
    rw [← hws, ← hzt, injOn_shrink (one_lt_norm_of_arc hs hws) (one_lt_norm_of_arc ht hzt)
      (G.injOn_chart v (mapsTo_shrink hw) (mapsTo_shrink hz) h)]
  · have hy : ¬ ∃ v, G.arc e t ∈ G.chart v '' ball 0 2 := by
      rintro ⟨v, w, hw, hwt⟩
      refine hx ⟨v, hmem _ v ?_⟩
      rw [h, ← hwt, collapse_chart v hw]
      exact mem_image_of_mem _ (mapsTo_shrink hw)
    rwa [collapse_of_notMem (not_exists.1 hx), collapse_of_notMem (not_exists.1 hy)] at h

/-- The shrinking carries the outer part of a ray to the whole ray. -/
theorem image_shrink_ray {p : ℂ} (hp : ‖p‖ = 1) :
    (fun r : ℝ => shrink ((r : ℂ) * p)) '' Ioo 1 2 = (fun r : ℝ => (r : ℂ) * p) '' Ioo 0 2 := by
  have hn : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ) * p‖ = r := fun r hr => by
    rw [norm_mul, hp, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  set k : ℝ → ℝ := fun r => factor ((r : ℂ) * p) * r
  have hk : ∀ r : ℝ, shrink ((r : ℂ) * p) = ((k r : ℝ) : ℂ) * p := fun r => by
    simp only [shrink, k]; push_cast; ring
  have hkc : Continuous k := (contDiff_factor.continuous.comp (by fun_prop)).mul continuous_id
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    refine ⟨k r, ⟨mul_pos (factor_pos (by rw [hn r hr0]; exact hr.1)) (by linarith [hr.1]), ?_⟩,
      (hk r).symm⟩
    exact (mul_le_of_le_one_left hr0 (factor_mem _).2).trans_lt hr.2
  · rintro _ ⟨r, hr, rfl⟩
    have h1 : k 1 = 0 := by
      have := hk 1
      rw [shrink_of_norm_le (by rw [hn 1 zero_le_one])] at this
      have hp0 : p ≠ 0 := fun h => by simp [h] at hp
      exact_mod_cast (mul_eq_zero.1 this.symm).resolve_right hp0
    set b := max r (3 / 2)
    have hb2 : b < 2 := max_lt hr.2 (by norm_num)
    have hb1 : 3 / 2 ≤ b := le_max_right _ _
    have hkb : k b = b := by
      have := hk b
      rw [shrink_of_le_norm (by rw [hn b (by linarith)]; exact hb1)] at this
      have hp0 : p ≠ 0 := fun h => by simp [h] at hp
      exact_mod_cast (mul_right_cancel₀ hp0 this).symm
    obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ b by linarith) hkc.continuousOn
      (show r ∈ Icc (k 1) (k b) by rw [h1, hkb]; exact ⟨hr.1.le, le_max_left _ _⟩)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => ?_, hx.2.trans_lt hb2⟩, by rw [← hxr]; exact hk x⟩
    rw [← h, h1] at hxr
    exact hr.1.ne hxr

theorem fderiv_chart_two_mul {v : V} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (u : ℂ) :
    fderiv ℝ (fun z => (G.chart v (2 * z) : EuclideanSpace ℝ (Fin 3))) w u =
      (2 : ℝ) • fderiv ℝ (fun z => (G.chart v z : EuclideanSpace ℝ (Fin 3))) (2 * w) u := by
  have h1 : HasFDerivAt (fun z : ℂ => 2 * z) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) w := by
    have := (hasFDerivAt_id (𝕜 := ℝ) w).const_smul (2 : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp
  have h2 := (G.differentiableAt_chart v (two_mul_mem hw)).hasFDerivAt.comp w h1
  rw [show (fun z => (G.chart v (2 * z) : EuclideanSpace ℝ (Fin 3))) =
    (SphereGraph.space (G.chart v)) ∘ fun z : ℂ => 2 * z from rfl, h2.fderiv]
  simp

variable (G) in
/-- The direction of a dart as a point of the circle. -/
def direction (d : D) : Circle := ⟨G.point d, mem_sphere_zero_iff_norm.2 (G.norm_point d)⟩

@[simp] theorem coe_direction (d : D) : (direction G d : ℂ) = G.point d := rfl

variable (G) in
/-- The graph with a point for each vertex disc: the disc is shrunk to its centre, and the arcs
are carried along, so that they run on to the centres. -/
def toEmbedded [Finite V] [Finite D] : Surface.EmbeddedSphereGraph V D where
  chart v w := G.chart v (2 * w)
  contDiffOn_chart v := (G.contDiffOn_chart v).comp (by fun_prop) fun w => two_mul_mem
  injOn_chart v a ha b hb h :=
    mul_left_cancel₀ two_ne_zero (G.injOn_chart v (two_mul_mem ha) (two_mul_mem hb) h)
  tripleProduct_pos v w hw := by
    have h := G.chartDet_pos v (2 * w) (two_mul_mem hw)
    rw [Surface.tripleProduct, fderiv_chart_two_mul hw, fderiv_chart_two_mul hw]
    rw [Canon.PropertyR.chartDet, Canon.Link.frameDet, Matrix.det_fin_three] at h
    rw [Matrix.det_fin_three]
    simp at h ⊢
    nlinarith
  disjoint_chart v v' h := (G.disjoint_chart h).mono
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨2 * w, two_mul_mem hw, rfl⟩)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨2 * w, two_mul_mem hw, rfl⟩)
  base := G.base
  direction := direction G
  direction_injective h h' := G.eq_of_point_eq h (congrArg Subtype.val h')
  flip := G.flip
  flip_flip := G.flip_flip
  flip_ne := G.flip_ne
  rotation := G.rotation
  base_rotation := G.base_rotation
  rotation_next d := by
    obtain ⟨θ, hθ, h1, h2⟩ := G.rotation_next d
    exact ⟨θ, hθ, Circle.ext (by simpa using h1),
      fun e he φ hφ h => h2 e he φ hφ (by simpa using Circle.coe_inj.2 h)⟩
  arc d t := collapse G (G.arc d t)
  continuousOn_arc d := continuous_collapse.comp_continuousOn (G.continuousOn_arc d)
  contDiffOn_arc d t ht := (contDiffAt_collapse_arc d ht).1.contDiffWithinAt
  deriv_arc_ne_zero d t ht := (contDiffAt_collapse_arc d ht).2
  arc_zero d := by
    rw [G.arc_zero, collapse_chart _ (G.point_mem_ball d), shrink_of_norm_le (G.norm_point d).le,
      mul_zero]
  arc_flip d t _ := by rw [G.arc_flip]
  eq_of_arc_eq hs ht h := by
    rcases (G.eq_of_arc_mem hs).2 _ _ (Ioo_subset_Icc_self ht) (eq_of_collapse_arc hs ht h).symm
      with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by linarith⟩
  exists_radius d := by
    obtain ⟨s, hs, h⟩ := exists_arc_image (G := G) d
    refine ⟨s, hs, ?_⟩
    rw [show (fun t => collapse G (G.arc d t)) = collapse G ∘ G.arc d from rfl, image_comp, h,
      image_image]
    have h1 : (fun r : ℝ => collapse G (G.chart (G.base d) ((r : ℂ) * G.point d))) '' Ioo 1 2 =
        G.chart (G.base d) '' ((fun r : ℝ => shrink ((r : ℂ) * G.point d)) '' Ioo 1 2) := by
      rw [image_image]
      refine image_congr fun r hr => collapse_chart _ ?_
      simp [G.norm_point, abs_of_nonneg (zero_le_one.trans hr.1.le), hr.2]
    have h2 : Ioo (0 : ℝ) 2 = (fun r : ℝ => 2 * r) '' Ioo 0 1 := by
      rw [image_mul_left_Ioo two_pos, mul_zero, mul_one]
    rw [h1, image_shrink_ray (G.norm_point d), image_image, h2, image_image]
    refine image_congr fun r _ => ?_
    push_cast
    rw [mul_assoc, coe_direction]
  mem_radius v w hw d t ht h := by
    have h2 := two_mul_mem hw
    by_cases hx : ∃ u, G.arc d t ∈ G.chart u '' ball 0 2
    · obtain ⟨u, z, hz, hzt⟩ := hx
      rw [← hzt, collapse_chart u hz] at h
      obtain rfl : v = u := G.disjoint_chart.eq fun hd => hd.ne_of_mem (mem_image_of_mem _ h2)
        (mem_image_of_mem _ (mapsTo_shrink hz)) h
      have hwz := G.injOn_chart v h2 (mapsTo_shrink hz) h
      obtain ⟨e, r, he, hr, rfl⟩ := (G.chart_mem_arcs v z hz).1
        (mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, hzt.symm⟩)
      have hf := factor_pos (one_lt_norm_of_arc ht hzt)
      set c := factor ((r : ℂ) * G.point e)
      have hwe : w = ((c * r / 2 : ℝ) : ℂ) * (G.point e) := by
        refine mul_left_cancel₀ two_ne_zero (hwz.trans ?_)
        rw [shrink]; push_cast; ring
      have hpos : 0 < c * r / 2 := by have := hr.1; positivity
      refine ⟨e, he, c * r / 2, ⟨hpos, ?_⟩, hwe⟩
      rwa [mem_ball_zero_iff, hwe, norm_mul, G.norm_point, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hpos.le] at hw
    · rw [collapse_of_notMem (not_exists.1 hx)] at h
      exact absurd ⟨v, _, h2, h⟩ hx

/-! ### Pushing points out of the discs -/

/-- The plane without its origin pushed out of the open disc of a given radius. -/
def push (ρ : ℝ) (w : ℂ) : ℂ := ((max 1 (ρ / ‖w‖) : ℝ) : ℂ) * w

theorem norm_push {ρ : ℝ} {w : ℂ} (hw : w ≠ 0) : ‖push ρ w‖ = max ‖w‖ ρ := by
  have h : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [push, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)), max_mul_of_nonneg _ _ h.le, one_mul,
    div_mul_cancel₀ _ h.ne']

theorem push_of_le {ρ : ℝ} {w : ℂ} (h : ρ ≤ ‖w‖) : push ρ w = w := by
  rw [push, max_eq_left (div_le_one_of_le₀ h (norm_nonneg w)), ofReal_one, one_mul]

theorem mapsTo_push {ρ : ℝ} (hρ : ρ < 2) : MapsTo (push ρ) (ball 0 2) (ball 0 2) := fun w hw => by
  by_cases h0 : w = 0
  · simp [push, h0]
  · rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_push h0]
    exact max_lt hw hρ

theorem continuousAt_push (ρ : ℝ) {w : ℂ} (hw : w ≠ 0) : ContinuousAt (push ρ) w := by
  have h : ContinuousAt (fun w : ℂ => max 1 (ρ / ‖w‖)) w :=
    continuousAt_const.max
      (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hw))
  exact (continuous_ofReal.continuousAt.comp h).mul continuousAt_id

/-! ### The regions -/

variable (G) in
/-- The closed discs of the vertices. -/
def discs : Set Sphere2 := ⋃ v, G.chart v '' closedBall 0 1

variable [Finite V] [Finite D]

/-- The two graphs differ only inside the discs. -/
theorem carrier_eq : G.carrier = (toEmbedded G).carrier ∪ discs G := by
  refine Subset.antisymm (union_subset subset_union_right (iUnion_subset fun d => ?_))
    (union_subset (union_subset ?_ (iUnion_subset fun d => ?_)) subset_union_left)
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hx : ∃ v, G.arc d t ∈ G.chart v '' ball 0 2
    · obtain ⟨v, w, hw, hwt⟩ := hx
      rw [← hwt]
      obtain ⟨e, r, rfl, hr, rfl⟩ := (G.chart_mem_arcs v w hw).1 (mem_iUnion.2 ⟨d, t, ht, hwt.symm⟩)
      rcases eq_or_lt_of_le hr.1 with h1 | h1
      · exact Or.inr (mem_iUnion.2 ⟨_, _, by simp [← h1, G.norm_point], rfl⟩)
      · obtain ⟨s, hs, h⟩ := (toEmbedded G).chart_radius_mem_arc e
          (r := r / 2) ⟨by linarith, by linarith [hr.2]⟩
        refine Or.inl (Or.inr (mem_iUnion.2 ⟨e, s, hs, h.trans ?_⟩))
        show G.chart (G.base e) (2 * (((r / 2 : ℝ) : ℂ) * G.point e)) = _
        congr 1
        push_cast
        ring
    · have h0 : t ≠ 0 := by
        rintro rfl
        exact hx ⟨_, _, G.point_mem_ball d, (G.arc_zero d).symm⟩
      have h1 : t ≠ 1 := by
        rintro rfl
        exact hx ⟨_, _, G.point_mem_ball (G.flip d), (G.arc_one d).symm⟩
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨d, t, ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩,
        collapse_of_notMem (not_exists.1 hx)⟩))
  · rintro _ ⟨v, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨v, 0, by simp, by simp [toEmbedded]⟩)
  · rintro _ ⟨t, ht, rfl⟩
    show collapse G (G.arc d t) ∈ G.carrier
    by_cases hx : ∃ v, G.arc d t ∈ G.chart v '' ball 0 2
    · obtain ⟨v, w, hw, hwt⟩ := hx
      obtain ⟨e, r, rfl, hr, rfl⟩ := (G.chart_mem_arcs v w hw).1
        (mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, hwt.symm⟩)
      rw [← hwt, collapse_chart _ hw]
      have hs := mapsTo_shrink hw
      by_cases h1 : ‖shrink ((r : ℂ) * G.point e)‖ ≤ 1
      · exact Or.inl (mem_iUnion.2 ⟨_, _, mem_closedBall_zero_iff.2 h1, rfl⟩)
      · refine Or.inr ((G.chart_mem_arcs _ _ hs).2
          ⟨e, factor ((r : ℂ) * G.point e) * r, rfl, ?_, ?_⟩)
        · have hn : ‖shrink ((r : ℂ) * G.point e)‖ = factor ((r : ℂ) * G.point e) * r := by
            rw [norm_shrink, norm_mul, G.norm_point, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (zero_le_one.trans hr.1)]
          rw [← hn]
          exact ⟨(not_le.1 h1).le, mem_ball_zero_iff.1 hs⟩
        · rw [shrink]; push_cast; ring
    · rw [collapse_of_notMem (not_exists.1 hx)]
      exact G.arc_mem_carrier (Ioo_subset_Icc_self ht)

theorem gap_eq (d : D) : (toEmbedded G).gap d = G.gap d := by
  have h1 := (toEmbedded G).gap_spec d
  have h2 := G.gap_mem d
  rcases lt_trichotomy ((toEmbedded G).gap d) (G.gap d) with h | h | h
  · exact absurd h1.2.1 (G.gap_free d (G.base_rotation d) ⟨h1.1.1, h⟩)
  · exact h
  · exact absurd (G.point_rotation d) (h1.2.2 (G.rotation d) (G.base_rotation d) _ ⟨h2.1, h⟩)

theorem sectorPoint_mem_face (d : D) : G.sectorPoint d ∈ (toEmbedded G).face d := by
  have hg := (G.gap_mem d).1
  refine (toEmbedded G).chart_wedge_subset_face d ⟨_, ⟨(3 / 4, G.gap d / 2),
    ⟨⟨by norm_num, by norm_num⟩, by linarith, by rw [gap_eq]; linarith⟩, rfl⟩, ?_⟩
  show G.chart (G.base d) (2 * (((3 / 4 : ℝ) : ℂ) *
    (exp ((G.gap d / 2 : ℝ) * I) * G.point d))) = G.sectorPoint d
  rw [SphereGraph.sectorPoint, ← mul_assoc]
  congr 2
  push_cast
  norm_num

theorem continuousOn_push {ρ : ℝ} (hρ : ρ < 2) :
    ContinuousOn (inCharts G (push ρ)) (toEmbedded G).carrierᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : ∃ v, x ∈ G.chart v '' ball 0 2
  · obtain ⟨v, w, hw, rfl⟩ := h
    refine continuousAt_inCharts (mapsTo_push hρ) v hw (continuousAt_push ρ fun h0 => hx ?_)
    exact Or.inl ⟨v, by simp [toEmbedded, h0]⟩
  · exact continuousAt_id.congr
      (inCharts_eventuallyEq hρ (fun w => push_of_le) (not_exists.1 h)).symm

/-- A point off the graph is pushed off the graph and the discs. -/
theorem push_notMem_carrier {ρ : ℝ} (hρ : ρ ∈ Ioo (1 : ℝ) 2) {x : Sphere2}
    (hx : x ∉ (toEmbedded G).carrier) : inCharts G (push ρ) x ∉ G.carrier := by
  by_cases h : ∃ v, x ∈ G.chart v '' ball 0 2
  · obtain ⟨v, w, hw, rfl⟩ := h
    have h0 : w ≠ 0 := fun h0 => hx (Or.inl ⟨v, by simp [toEmbedded, h0]⟩)
    rw [inCharts_chart _ v hw]
    refine G.chart_notMem_carrier (mapsTo_push hρ.2 hw) ?_ fun d hd he => hx ?_
    · rw [norm_push h0]; exact hρ.1.trans_le (le_max_right _ _)
    · subst hd
      have hc : 0 < max 1 (ρ / ‖w‖) := zero_lt_one.trans_le (le_max_left _ _)
      have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
      obtain ⟨s, hs, hs'⟩ := (toEmbedded G).chart_radius_mem_arc d (r := ‖w‖ / 2)
        ⟨by positivity, by linarith [mem_ball_zero_iff.1 hw]⟩
      refine Or.inr (mem_iUnion.2 ⟨d, s, hs, hs'.trans ?_⟩)
      show G.chart (G.base d) (2 * (((‖w‖ / 2 : ℝ) : ℂ) * G.point d)) = _
      congr 1
      refine mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne') ?_
      rw [← push, he, push, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      push_cast
      ring
  · rw [inCharts_of_notMem _ (not_exists.1 h), carrier_eq]
    rintro (h1 | h1)
    · exact hx h1
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h1
      exact h ⟨v, image_mono SphereGraph.closedBall_subset_ball hv⟩

/-- **The region after a dart is the face beside it without the vertex discs.** The region is that
of the proofs, and the face is the official one of the graph with a point for each disc. -/
theorem sector_eq (d : D) : G.sector d = (toEmbedded G).face d \ discs G := by
  have hp := sectorPoint_mem_face (G := G) d
  refine Subset.antisymm (fun x hx => ⟨?_, fun h => ?_⟩) ?_
  · rw [(toEmbedded G).face_eq_of_mem hp]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (G.sectorPoint_notMem d)) ?_ hx
    refine (connectedComponentIn_subset _ _).trans (compl_subset_compl.2 ?_)
    rw [carrier_eq]
    exact subset_union_left
  · exact connectedComponentIn_subset _ _ hx (Or.inl h)
  · rintro x ⟨hx, hxd⟩
    -- a radius between those of the discs and of the two points
    obtain ⟨ρ, hρ, hρ3, hρx⟩ : ∃ ρ ∈ Ioo (1 : ℝ) 2, ρ ≤ 3 / 2 ∧ inCharts G (push ρ) x = x := by
      by_cases h : ∃ v, x ∈ G.chart v '' ball 0 2
      · obtain ⟨v, w, hw, rfl⟩ := h
        have hw1 : 1 < ‖w‖ := by
          by_contra! hle
          exact hxd (mem_iUnion.2 ⟨v, w, mem_closedBall_zero_iff.2 hle, rfl⟩)
        refine ⟨min ‖w‖ (3 / 2), ⟨lt_min hw1 (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num)⟩, min_le_right _ _, ?_⟩
        rw [inCharts_chart _ v hw, push_of_le (min_le_left _ _)]
      · exact ⟨3 / 2, by norm_num, le_rfl, inCharts_of_notMem _ (not_exists.1 h)⟩
    have hface : (toEmbedded G).face d ⊆ (toEmbedded G).carrierᶜ := (toEmbedded G).face_subset d
    have hpre : IsPreconnected (inCharts G (push ρ) '' (toEmbedded G).face d) := by
      refine IsPreconnected.image ?_ _ ((continuousOn_push hρ.2).mono hface)
      rw [Surface.EmbeddedSphereGraph.face]
      exact isPreconnected_connectedComponentIn
    refine hpre.subset_connectedComponentIn ⟨_, hp, ?_⟩ ?_ ⟨x, hx, hρx⟩
    · have hn : ‖((3 / 2 : ℝ) : ℂ) * (exp ((G.gap d / 2 : ℝ) * I) * G.point d)‖ = 3 / 2 :=
        G.norm_of_wedge d _ _ (by norm_num)
      rw [SphereGraph.sectorPoint, inCharts_chart _ _ (by
        rw [mem_ball_zero_iff, hn]; norm_num), push_of_le (by rw [hn]; exact hρ3)]
    · rintro _ ⟨y, hy, rfl⟩
      exact push_notMem_carrier hρ (hface hy)

/-! ### Every finite official graph arises -/

/-- **Every finite official graph is the shrunk form of a graph with vertex discs**, up to the
parameters of its edges: the discs, the darts with their directions, the rotation, the point set and
the faces are the same. -/
theorem exists_toEmbedded (E : Surface.EmbeddedSphereGraph V D) : ∃ G : SphereGraph V D,
    (toEmbedded G).chart = E.chart ∧ (toEmbedded G).base = E.base ∧
      (toEmbedded G).direction = E.direction ∧ (toEmbedded G).flip = E.flip ∧
      (toEmbedded G).rotation = E.rotation ∧ (toEmbedded G).carrier = E.carrier ∧
      (toEmbedded G).face = E.face := by
  obtain ⟨G, hchart, hbase, hpoint, hflip, hrot, hcarrier, -⟩ :=
    Published2.Links.SphereGraph.exists_sphereGraph E
  have h1 : (toEmbedded G).chart = E.chart := by
    ext1 v
    ext1 w
    show G.chart v (2 * w) = _
    rw [hchart, mul_div_cancel_left₀ _ two_ne_zero]
  have h2 : (toEmbedded G).base = E.base := hbase
  have h3 : (toEmbedded G).direction = E.direction := funext fun d => Circle.ext (hpoint d)
  have h6 : (toEmbedded G).carrier = E.carrier := by
    ext x
    by_cases hx : ∃ v, x ∈ E.chart v '' ball 0 1
    · obtain ⟨v, w, hw, rfl⟩ := hx
      by_cases h0 : w = 0
      · subst h0
        exact iff_of_true (Or.inl ⟨v, congrFun (congrFun h1 v) 0⟩) (Or.inl ⟨v, rfl⟩)
      · rw [E.chart_mem_carrier_iff hw h0, ← h1, (toEmbedded G).chart_mem_carrier_iff hw h0, h2]
        simp only [Surface.EmbeddedSphereGraph.point, h3]
    · have hd : x ∉ discs G := fun h => by
        obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 h
        refine hx ⟨v, w / 2, ?_, (hchart v w).symm⟩
        rw [mem_closedBall_zero_iff] at hw
        rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
        linarith
      have hd' : x ∉ ⋃ v, E.chart v '' closedBall 0 (1 / 2) := fun h => by
        obtain ⟨v, hv⟩ := mem_iUnion.1 h
        exact hx ⟨v, image_mono (closedBall_subset_ball (by norm_num)) hv⟩
      have h := Set.ext_iff.1 ((carrier_eq (G := G)).symm.trans hcarrier) x
      rwa [mem_union, mem_union, or_iff_left hd, or_iff_right hd'] at h
  refine ⟨G, h1, h2, h3, hflip, hrot, h6, funext fun d => ?_⟩
  have hgap : (toEmbedded G).gap d = E.gap d := by
    rw [Surface.EmbeddedSphereGraph.gap, Surface.EmbeddedSphereGraph.gap, h3]
    show toIocMod _ 0 (arg ((E.direction (G.rotation d) : ℂ) / _)) = _
    rw [hrot]
  rw [Surface.EmbeddedSphereGraph.face, Surface.EmbeddedSphereGraph.face, hgap, h1, h2, h3, h6]

end Published3.Links.FatSphereGraph
