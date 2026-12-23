/-
Holomorphic maps of a Riemann surface with boundary to the disc, boundary to circle, as covers.
-/
import Canon.Lemmas.Analysis.Complex.LocalFibres
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Branched covers of the closed disc

A continuous map of a compact Riemann surface with boundary to the closed unit disc that is
holomorphic inside, sends the boundary to the circle and is nowhere locally constant is a
branched cover: near a boundary point it is injective, only boundary points go to the circle, and
the number of preimages with multiplicity is the same for all points of the closed disc.

## Main results

* `DiscBranchedCover.IsDiscMap`, `DiscBranchedCover.IsNowhereConstant`: the hypotheses.
* `DiscBranchedCover.IsDiscMap.isNowhereConstant`: it is enough to have one good point in each
  component.
* `DiscBranchedCover.IsDiscMap.exists_injOn_of_mem_boundary`,
  `DiscBranchedCover.IsDiscMap.mem_boundary_of_norm_eq_one`.
* `DiscBranchedCover.IsDiscMap.finite_not_isSimplePoint`,
  `DiscBranchedCover.IsDiscMap.exists_degree`.
-/

noncomputable section

open Complex Set Metric Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace DiscBranchedCover

open EuclideanHalfSpace

variable {X : Type*} [TopologicalSpace X]

/-- The complex coordinate of a chart. -/
def coord (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) (q : X) : ℂ :=
  toComplex (e q)

/-- The point with a given complex coordinate. -/
def param (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) (z : ℂ) : X :=
  e.symm (ofComplex z)

/-- The coordinates of the points of the domain of a chart. -/
def half (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) : Set ℂ :=
  {z | 0 ≤ z.im ∧ ofComplex z ∈ e.target}

variable (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2))

/-- Coordinates lie in the closed upper half-plane. -/
theorem coord_im_nonneg (q : X) : 0 ≤ (coord e q).im :=
  (e q).2

/-- A point of the domain has its coordinate among those of the domain. -/
theorem coord_mem_half {q : X} (hq : q ∈ e.source) : coord e q ∈ half e :=
  ⟨coord_im_nonneg e q, by rw [coord, ofComplex_toComplex]; exact e.map_source hq⟩

/-- A point is the point with its coordinate. -/
theorem param_coord {q : X} (hq : q ∈ e.source) : param e (coord e q) = q := by
  rw [param, coord, ofComplex_toComplex, e.left_inv hq]

/-- The point with a coordinate lies in the domain. -/
theorem param_mem_source {z : ℂ} (hz : z ∈ half e) : param e z ∈ e.source :=
  e.map_target hz.2

/-- The coordinate of the point with a given coordinate. -/
theorem coord_param {z : ℂ} (hz : z ∈ half e) : coord e (param e z) = z := by
  rw [coord, param, e.right_inv hz.2, toComplex_ofComplex hz.1]

/-- The coordinate is continuous on the domain. -/
theorem continuousOn_coord : ContinuousOn (coord e) e.source := by
  have h : Continuous (toComplex : EuclideanHalfSpace 2 → ℂ) := by
    have : toComplex = fun p : EuclideanHalfSpace 2 =>
        ((p.val 1 : ℝ) : ℂ) + ((p.val 0 : ℝ) : ℂ) * Complex.I :=
      funext fun p => Complex.ext (by simp [toComplex]) (by simp [toComplex])
    rw [this]
    fun_prop
  exact h.comp_continuousOn e.continuousOn

/-- The point depends continuously on the coordinate. -/
theorem continuousOn_param : ContinuousOn (param e) (ofComplex ⁻¹' e.target) :=
  e.continuousOn_symm.comp continuous_ofComplex.continuousOn fun _ h => h

/-- The coordinates whose point is in the domain form an open set of the plane. -/
theorem isOpen_preimage_target : IsOpen (ofComplex ⁻¹' e.target) :=
  e.open_target.preimage continuous_ofComplex

/-- A small half-disc about a coordinate consists of coordinates and its points are near. -/
theorem exists_half_disc {q : X} (hq : q ∈ e.source) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ r > 0, ∀ z ∈ ball (coord e q) r, 0 ≤ z.im → z ∈ half e ∧ param e z ∈ N := by
  have hm := (coord_mem_half e hq).2
  have hc : ContinuousAt (param e) (coord e q) :=
    (continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hm)
  obtain ⟨r, hr, h'⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((isOpen_preimage_target e).mem_nhds hm)
    (hc.preimage_mem_nhds (t := N) (by rw [param_coord e hq]; exact hN)))
  exact ⟨r, hr, fun z hz hi => ⟨⟨hi, (h' hz).1⟩, (h' hz).2⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The boundary points are those with real coordinate, in any chart. -/
theorem coord_im_eq_zero_iff [IsManifold (𝓡∂ 2) ∞ X] {e : OpenPartialHomeomorph X _}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source) :
    (coord e q).im = 0 ↔ q ∈ (𝓡∂ 2).boundary X := by
  have h := (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hq
  show _ ↔ (𝓡∂ 2).IsBoundaryPoint q
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, h]
  refine ⟨fun h0 h' => ?_, fun h' => (coord_im_nonneg e q).antisymm' ?_⟩
  · have h1 : (e.extend (𝓡∂ 2)) q ∈ interior (range (𝓡∂ 2)) :=
      interior_mono e.extend_target_subset_range h'
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
    exact (h1 : (0 : ℝ) < (e q).val 0).ne' h0
  · by_contra hlt
    refine h' (mem_interior.2 ⟨{y | 0 < y 0} ∩ (𝓡∂ 2).symm ⁻¹' e.target, fun y hy => ?_,
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (e.open_target.preimage (𝓡∂ 2).continuous_symm), not_le.1 hlt, ?_⟩)
    · rw [OpenPartialHomeomorph.extend_target, range_modelWithCornersEuclideanHalfSpace]
      exact ⟨hy.2, (show (0 : ℝ) < y 0 from hy.1).le⟩
    · show (𝓡∂ 2).symm ((𝓡∂ 2) (e q)) ∈ e.target
      rw [(𝓡∂ 2).left_inv]
      exact e.map_source hq

/-- A map to the closed disc, holomorphic inside and sending the boundary to the circle. -/
structure IsDiscMap (f : X → ℂ) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous f
  /-- It is holomorphic inside. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    DifferentiableOn ℂ (f ∘ e.symm ∘ ofComplex) {z | 0 < z.im ∧ ofComplex z ∈ e.target}
  /-- It takes values in the closed disc. -/
  norm_le : ∀ q, ‖f q‖ ≤ 1
  /-- The boundary goes to the circle. -/
  norm_boundary : ∀ q ∈ (𝓡∂ 2).boundary X, ‖f q‖ = 1

/-- The map is constant near no point. -/
def IsNowhereConstant (f : X → ℂ) : Prop :=
  ∀ q, ¬ ∀ᶠ r in 𝓝 q, f r = f q

/-- The map is injective near the point. -/
def IsSimplePoint (f : X → ℂ) (q : X) : Prop :=
  ∃ U ∈ 𝓝 q, InjOn f U

/-- The coordinate of the disc which takes the point `c` of the circle to zero and the disc to
the upper half-plane. -/
def toHalfPlane (c w : ℂ) : ℂ := I * (c - w) / (c + w)

/-- The imaginary part of the coordinate. -/
theorem im_toHalfPlane {c w : ℂ} (hc : ‖c‖ = 1) :
    (toHalfPlane c w).im = (1 - ‖w‖ ^ 2) / ‖c + w‖ ^ 2 := by
  have h : c.re * c.re + c.im * c.im = 1 := by
    rw [← normSq_apply, ← Complex.sq_norm, hc, one_pow]
  rw [Complex.sq_norm, Complex.sq_norm, toHalfPlane, Complex.div_im, ← sub_div]
  simp only [Complex.normSq_apply, mul_re, mul_im, I_re, I_im, sub_re, sub_im, add_re, add_im]
  congr 1
  linear_combination h

/-- The coordinate determines the point. -/
theorem toHalfPlane_inj {c w w' : ℂ} (hc : c ≠ 0) (h : c + w ≠ 0) (h' : c + w' ≠ 0)
    (heq : toHalfPlane c w = toHalfPlane c w') : w = w' := by
  rw [toHalfPlane, toHalfPlane, div_eq_div_iff h h'] at heq
  have : I * 2 * c * (w' - w) = 0 := by linear_combination heq
  simp only [mul_eq_zero, I_ne_zero, two_ne_zero, hc, false_or, sub_eq_zero] at this
  exact this.symm

variable [BorderedRiemannSurface X] {f : X → ℂ}

namespace IsDiscMap

variable (hf : IsDiscMap f)
include hf

omit [BorderedRiemannSurface X] in
/-- At a point with coordinate off the real line the map is differentiable in the coordinate. -/
theorem differentiableAt_param {e : OpenPartialHomeomorph X _}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : z ∈ half e) (hpos : 0 < z.im) :
    DifferentiableAt ℂ (fun z => f (param e z)) z :=
  (hf.holomorphic e he).differentiableAt
    (((isOpen_lt continuous_const continuous_im).inter (isOpen_preimage_target e)).mem_nhds
      ⟨hpos, hz.2⟩)

/-- Near a boundary point the map is, in the coordinates, a holomorphic function that is real on
the real line. -/
theorem exists_boundary_extension {e : OpenPartialHomeomorph X _}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source)
    (hb : q ∈ (𝓡∂ 2).boundary X) :
    ∃ r > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (coord e q) r) ∧ F (coord e q) = 0 ∧
      ∀ z ∈ ball (coord e q) r, conj z ∈ ball (coord e q) r ∧ F (conj z) = conj (F z) ∧
        (0 ≤ z.im → z ∈ half e ∧ f q + f (param e z) ≠ 0 ∧
          F z = toHalfPlane (f q) (f (param e z)) ∧ 0 ≤ (F z).im) := by
  set c := f q with hc
  set x := coord e q with hxdef
  have hc1 : ‖c‖ = 1 := hf.norm_boundary q hb
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc1
  have hx : x.im = 0 := (coord_im_eq_zero_iff he hq).2 hb
  have hN : {p | c + f p ≠ 0} ∈ 𝓝 q :=
    (continuous_const.add hf.continuous).continuousAt.eventually_ne (by
      simp [← hc, ← two_mul, hc0])
  obtain ⟨r, hr, h⟩ := exists_half_disc e hq hN
  set g : ℂ → ℂ := fun z => toHalfPlane c (f (param e z)) with hg
  have hsym : ∀ z ∈ ball x r, conj z ∈ ball x r := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    rwa [← conj_eq_iff_im.2 hx, ← map_sub, norm_conj]
  have hgc : ContinuousOn g (ball x r ∩ {z | 0 ≤ z.im}) := fun z hz => by
    have h1 : ContinuousAt (fun z => f (param e z)) z :=
      hf.continuous.continuousAt.comp
        ((continuousOn_param e).continuousAt
          ((isOpen_preimage_target e).mem_nhds (h z hz.1 hz.2).1.2))
    exact ((continuousAt_const.mul (continuousAt_const.sub h1)).div
      (continuousAt_const.add h1) (h z hz.1 hz.2).2).continuousWithinAt
  have hgd : ∀ z ∈ ball x r, 0 < z.im → DifferentiableAt ℂ g z := fun z hz hi => by
    have h1 := hf.differentiableAt_param he (h z hz hi.le).1 hi
    exact ((h1.const_sub c).const_mul I).div (h1.const_add c) (h z hz hi.le).2
  have hgr : ∀ z ∈ ball x r, z.im = 0 → (g z).im = 0 := fun z hz hi => by
    obtain ⟨hz', -⟩ := h z hz hi.ge
    have hbz : param e z ∈ (𝓡∂ 2).boundary X := (coord_im_eq_zero_iff he
      (param_mem_source e hz')).1 (by rw [coord_param e hz']; exact hi)
    rw [hg, im_toHalfPlane hc1, hf.norm_boundary _ hbz]
    simp
  obtain ⟨F, hF, hFg, hFc⟩ :=
    RealLineReflection.exists_symmetric_extension isOpen_ball hsym hgc hgd hgr
  refine ⟨r, hr, F, hF.analyticOnNhd isOpen_ball, ?_, fun z hz => ⟨hsym z hz, hFc z hz,
    fun hi => ⟨(h z hz hi).1, (h z hz hi).2, hFg ⟨hz, hi⟩, ?_⟩⟩⟩
  · rw [hFg ⟨mem_ball_self hr, hx.ge⟩, hg]
    simp [toHalfPlane, x, param_coord e hq, ← hc]
  · rw [hFg ⟨hz, hi⟩, hg, im_toHalfPlane hc1]
    have := hf.norm_le (param e z)
    exact div_nonneg (by nlinarith [norm_nonneg (f (param e z))]) (sq_nonneg _)

/-- Near any point the fibres of the map are those of an analytic function of the coordinate. -/
theorem exists_analytic_model {e : OpenPartialHomeomorph X _}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source) :
    ∃ r > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (coord e q) r) ∧
      ∀ z ∈ ball (coord e q) r, 0 ≤ z.im → z ∈ half e ∧
        ∀ z' ∈ ball (coord e q) r, 0 ≤ z'.im →
          (F z = F z' ↔ f (param e z) = f (param e z')) := by
  by_cases hb : q ∈ (𝓡∂ 2).boundary X
  · obtain ⟨r, hr, F, hF, -, h⟩ := hf.exists_boundary_extension he hq hb
    refine ⟨r, hr, F, hF, fun z hz hi => ⟨((h z hz).2.2 hi).1, fun z' hz' hi' => ?_⟩⟩
    obtain ⟨-, hne, heq, -⟩ := (h z hz).2.2 hi
    obtain ⟨-, hne', heq', -⟩ := (h z' hz').2.2 hi'
    have hc : f q ≠ 0 := fun h0 => by simpa [h0] using hf.norm_boundary q hb
    rw [heq, heq']
    exact ⟨toHalfPlane_inj hc hne hne', fun h' => by rw [h']⟩
  · have hpos : 0 < (coord e q).im := (coord_im_nonneg e q).lt_of_ne
      fun h => hb ((coord_im_eq_zero_iff he hq).1 h.symm)
    have hm : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} ∈ 𝓝 (coord e q) :=
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_preimage_target e)).mem_nhds
        ⟨hpos, (coord_mem_half e hq).2⟩
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hm
    exact ⟨r, hr, fun z => f (param e z), ((hf.holomorphic e he).mono h).analyticOnNhd isOpen_ball,
      fun z hz hi => ⟨⟨hi, (h hz).2⟩, fun _ _ _ => Iff.rfl⟩⟩

/-- One point in each component where the map is not locally constant is enough. -/
theorem isNowhereConstant
    (h : ∀ q, ∃ p ∈ connectedComponent q, ¬ ∀ᶠ r in 𝓝 p, f r = f p) : IsNowhereConstant f := by
  set S := {q : X | ∀ᶠ r in 𝓝 q, f r = f q}
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun q hq => by
    filter_upwards [hq.eventually_nhds, hq] with r hr hrq
    exact hr.mono fun s hs => hs.trans hrq.symm
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun q hq => ?_
    set e := chartAt (EuclideanHalfSpace 2) q
    have hqs : q ∈ e.source := mem_chart_source _ q
    obtain ⟨r, hr, F, hF, hmod⟩ := hf.exists_analytic_model (chart_mem_atlas _ q) hqs
    -- a point of local constancy with coordinate in the disc
    have hU : e.source ∩ coord e ⁻¹' ball (coord e q) r ∈ 𝓝 q :=
      ((continuousOn_coord e).isOpen_inter_preimage e.open_source isOpen_ball).mem_nhds
        ⟨hqs, mem_ball_self hr⟩
    obtain ⟨p, ⟨hps, hpb⟩, hp⟩ := mem_closure_iff_nhds.1 hq _ hU
    obtain ⟨ρ, hρ, hρ'⟩ := exists_half_disc e hps hp
    set z₁ := coord e p with hz₁
    -- an open disc above it on which the model is constant
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1
      (inter_mem (isOpen_ball.mem_nhds hpb) (ball_mem_nhds z₁ hρ))
    set z₂ : ℂ := z₁ + (δ / 2 : ℝ) * I with hz₂
    have hz₂b : z₂ ∈ ball z₁ δ := by
      rw [mem_ball_iff_norm, hz₂, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hz₂i : 0 < z₂.im := by
      have := coord_im_nonneg e p
      simp [hz₂]
      linarith
    have hFc : EqOn F (fun _ => F z₁) (ball (coord e q) r) := by
      refine hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ r).isPreconnected (hδ' hz₂b).1 ?_
      filter_upwards [isOpen_ball.mem_nhds hz₂b,
        (isOpen_lt continuous_const continuous_im).mem_nhds hz₂i] with w hw (hwi : 0 < w.im)
      have h1 := (hρ' w (hδ' hw).2 hwi.le).2
      refine ((hmod w (hδ' hw).1 hwi.le).2 z₁ hpb (coord_im_nonneg e p)).2 ?_
      rw [h1, hz₁, param_coord e hps]
    filter_upwards [hU] with s hs
    have h1 := hFc hs.2
    have h2 := hFc (mem_ball_self hr)
    have := ((hmod _ hs.2 (coord_im_nonneg e s)).2 _ (mem_ball_self hr)
      (coord_im_nonneg e q)).1 (h1.trans h2.symm)
    rwa [param_coord e hs.1, param_coord e hqs] at this
  intro q hq
  obtain ⟨p, hp, hp'⟩ := h q
  exact hp' ((IsClopen.connectedComponent_subset ⟨hSc, hSo⟩ hq) hp)

variable (hnc : IsNowhereConstant f)
include hnc

/-- Near a boundary point the map is injective, and takes once every value of the disc near the
value at the point. -/
theorem exists_injOn_of_mem_boundary {q : X} (hb : q ∈ (𝓡∂ 2).boundary X) {N : Set X}
    (hN : N ∈ 𝓝 q) :
    ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ InjOn f U ∧
      ∀ᶠ w in 𝓝 (f q), ‖w‖ ≤ 1 → ∃ p ∈ U, f p = w := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have hqs : q ∈ e.source := mem_chart_source _ q
  obtain ⟨r, hr, F, hF, hF0, h⟩ := hf.exists_boundary_extension (chart_mem_atlas _ q) hqs hb
  set x := coord e q with hxdef
  have hx : x.im = 0 := (coord_im_eq_zero_iff (chart_mem_atlas _ q) hqs).2 hb
  have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hx])
  have hc : f q ≠ 0 := fun h0 => by simpa [h0] using hf.norm_boundary q hb
  have hne : ¬ ∀ᶠ z in 𝓝 x, F z = F x := fun hev => hnc q <| by
    have hcs := (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hqs)
    filter_upwards [hcs.eventually hev, e.open_source.mem_nhds hqs,
      hcs.eventually (ball_mem_nhds x hr)] with s hs hss hsb
    obtain ⟨-, hne1, heq1, -⟩ := (h _ hsb).2.2 (coord_im_nonneg e s)
    obtain ⟨-, hne2, heq2, -⟩ := (h x (mem_ball_self hr)).2.2 hx.ge
    rw [heq1, heq2] at hs
    rw [param_coord e hss] at hne1 hs
    rw [param_coord e hqs] at hne2 hs
    exact toHalfPlane_inj hc hne1 hne2 hs
  obtain ⟨a, ha, hd⟩ := RealLineReflection.deriv_pos_of_mapsTo (x := x.re)
    (by rw [← hxr]; exact hF x (mem_ball_self hr)) (by simp [← hxr, hF0])
    (by
      rw [← hxr]
      filter_upwards [ball_mem_nhds x hr] with z hz hi
      exact ((h z hz).2.2 hi).2.2.2)
    (by rwa [← hxr])
  rw [← hxr] at hd
  have hFa : AnalyticAt ℂ F x := hF x (mem_ball_self hr)
  have hda : deriv F x ≠ 0 := by
    rw [hd.deriv]
    exact_mod_cast ha.ne'
  have hs := hFa.hasStrictDerivAt.hasStrictFDerivAt_equiv hda
  set φ := hs.toOpenPartialHomeomorph F
  have hφ : (φ : ℂ → ℂ) = F := hs.toOpenPartialHomeomorph_coe
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_half_disc e hqs hN
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds x hr)
    (inter_mem (ball_mem_nhds x hρ₁) (φ.open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source)))
  have hinj : InjOn F (ball x ρ) := by
    rw [← hφ]
    exact φ.injOn.mono fun z hz => (hρ' hz).2.2
  refine ⟨e.source ∩ coord e ⁻¹' ball x ρ, fun s hs' => ?_,
    (continuousOn_coord e).isOpen_inter_preimage e.open_source isOpen_ball,
    ⟨hqs, mem_ball_self hρ⟩, fun s hs₁ t ht₁ hst => ?_, ?_⟩
  · have := (h₁ _ (hρ' hs'.2).2.1 (coord_im_nonneg e s)).2
    rwa [param_coord e hs'.1] at this
  · have e1 := ((h _ (hρ' hs₁.2).1).2.2 (coord_im_nonneg e s)).2.2.1
    have e2 := ((h _ (hρ' ht₁.2).1).2.2 (coord_im_nonneg e t)).2.2.1
    rw [param_coord e hs₁.1] at e1
    rw [param_coord e ht₁.1] at e2
    rw [← param_coord e hs₁.1, ← param_coord e ht₁.1,
      hinj hs₁.2 ht₁.2 (e1.trans (by rw [hst, ← e2]))]
  · have hopen : IsOpen (F '' ball x ρ) := by
      rw [← hφ]
      exact φ.isOpen_image_of_subset_source isOpen_ball fun z hz => (hρ' hz).2.2
    have hM : ContinuousAt (toHalfPlane (f q)) (f q) :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) (by simp [← two_mul, hc])
    have hM0 : toHalfPlane (f q) (f q) = 0 := by simp [toHalfPlane]
    have hev : ∀ᶠ w in 𝓝 (f q), toHalfPlane (f q) w ∈ F '' ball x ρ :=
      hM.preimage_mem_nhds (by
        rw [hM0]
        exact hopen.mem_nhds ⟨x, mem_ball_self hρ, hF0⟩)
    have hev' : ∀ᶠ w in 𝓝 (f q), f q + w ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp [← two_mul, hc])
    filter_upwards [hev, hev'] with w ⟨z, hz, hzw⟩ hw' hw
    have hzρ : ∀ v ∈ ball x ρ, conj v ∈ ball x ρ := fun v hv => by
      rw [mem_ball_iff_norm] at hv ⊢
      rwa [← conj_eq_iff_im.2 hx, ← map_sub, norm_conj]
    have hi : 0 ≤ z.im := by
      by_contra hneg
      rw [not_le] at hneg
      obtain ⟨hcb, hFc, -⟩ := h z (hρ' hz).1
      have h2 := ((h _ hcb).2.2 (by simpa using hneg.le)).2.2.2
      rw [hFc, conj_im] at h2
      have h3 : 0 ≤ (F z).im := by
        rw [hzw, im_toHalfPlane (hf.norm_boundary q hb)]
        exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
      have h4 : F (conj z) = F z := by rw [hFc, conj_eq_iff_im.2 (by linarith)]
      have := congrArg Complex.im (hinj (hzρ z hz) hz h4)
      simp at this
      linarith
    obtain ⟨hzh, hzne, hzeq, -⟩ := (h z (hρ' hz).1).2.2 hi
    refine ⟨param e z, ⟨param_mem_source e hzh, by
      show coord e (param e z) ∈ ball x ρ
      rwa [coord_param e hzh]⟩, ?_⟩
    exact toHalfPlane_inj hc hzne hw' (hzeq.symm.trans hzw)

/-- A boundary point is simple. -/
theorem isSimplePoint_of_mem_boundary {q : X} (hb : q ∈ (𝓡∂ 2).boundary X) :
    IsSimplePoint f q :=
  let ⟨U, _, hU, hq, hi, _⟩ := hf.exists_injOn_of_mem_boundary hnc hb univ_mem
  ⟨U, hU.mem_nhds hq, hi⟩

/-- Only boundary points go to the circle. -/
theorem mem_boundary_of_norm_eq_one {q : X} (h : ‖f q‖ = 1) : q ∈ (𝓡∂ 2).boundary X := by
  by_contra hb
  set e := chartAt (EuclideanHalfSpace 2) q
  have hqs : q ∈ e.source := mem_chart_source _ q
  have hpos : 0 < (coord e q).im := (coord_im_nonneg e q).lt_of_ne
    fun h => hb ((coord_im_eq_zero_iff (chart_mem_atlas _ q) hqs).1 h.symm)
  have han : AnalyticAt ℂ (fun z => f (param e z)) (coord e q) := by
    refine (hf.holomorphic e (chart_mem_atlas _ q)).analyticAt ?_
    exact ((isOpen_lt continuous_const continuous_im).inter (isOpen_preimage_target e)).mem_nhds
      ⟨hpos, (coord_mem_half e hqs).2⟩
  rcases han.eventually_constant_or_nhds_le_map_nhds with hcon | hop
  · refine hnc q ?_
    filter_upwards [((continuousOn_coord e).continuousAt
      (e.open_source.mem_nhds hqs)).eventually hcon, e.open_source.mem_nhds hqs] with s hs hss
    rwa [param_coord e hss, param_coord e hqs] at hs
  · rw [param_coord e hqs] at hop
    have hmem : closedBall (0 : ℂ) 1 ∈ 𝓝 (f q) :=
      hop (Filter.mem_map.2 (Filter.univ_mem' fun z => mem_closedBall_zero_iff.2 (hf.norm_le _)))
    have := mem_interior_iff_mem_nhds.2 hmem
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    linarith

/-- The nearby fibres at any point. -/
theorem exists_local_fibres (q : X) :
    ∃ n : ℕ, 0 < n ∧ ∀ N ∈ 𝓝 q, ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ (∀ p ∈ U, f p = f q → p = q) ∧
      (n = 1 → InjOn f U) ∧
      ∀ᶠ w in 𝓝 (f q), ‖w‖ ≤ 1 → w ≠ f q →
        {p ∈ U | f p = w}.ncard = n ∧ ∀ p ∈ U, f p = w → IsSimplePoint f p := by
  by_cases hb : q ∈ (𝓡∂ 2).boundary X
  · refine ⟨1, one_pos, fun N hN => ?_⟩
    obtain ⟨U, hUN, hUo, hqU, hinj, hev⟩ := hf.exists_injOn_of_mem_boundary hnc hb hN
    refine ⟨U, hUN, hUo, hqU, fun p hp h => hinj hp hqU h, fun _ => hinj, ?_⟩
    filter_upwards [hev] with w hw hwle _
    obtain ⟨p, hp, hpw⟩ := hw hwle
    refine ⟨ncard_eq_one.2 ⟨p, eq_singleton_iff_unique_mem.2
      ⟨⟨hp, hpw⟩, fun p' hp' => hinj hp'.1 hp (hp'.2.trans hpw.symm)⟩⟩,
      fun p hp _ => ⟨U, hUo.mem_nhds hp, hinj⟩⟩
  set e := chartAt (EuclideanHalfSpace 2) q
  have hqs : q ∈ e.source := mem_chart_source _ q
  have hpos : 0 < (coord e q).im := (coord_im_nonneg e q).lt_of_ne
    fun h => hb ((coord_im_eq_zero_iff (chart_mem_atlas _ q) hqs).1 h.symm)
  set Z := coord e q
  set F : ℂ → ℂ := fun z => f (param e z) with hFdef
  have hFq : F Z = f q := by simp [hFdef, Z, param_coord e hqs]
  have hD : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} ∈ 𝓝 Z :=
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_preimage_target e)).mem_nhds
      ⟨hpos, (coord_mem_half e hqs).2⟩
  have hFa : AnalyticAt ℂ F Z := (hf.holomorphic e (chart_mem_atlas _ q)).analyticAt hD
  have hcoord := (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hqs)
  obtain ⟨n, hn, hfib⟩ := HolomorphicLocalFibres.exists_fibres hFa fun hcon => hnc q <| by
    filter_upwards [hcoord.eventually hcon, e.open_source.mem_nhds hqs] with s hs hss
    simpa [hFdef, param_coord e hss, Z, param_coord e hqs] using hs
  refine ⟨n, hn, fun N hN => ?_⟩
  obtain ⟨ρ, hρ, hρ'⟩ := exists_half_disc e hqs hN
  obtain ⟨V, hV, hVo, hZV, huniq, hinj, hev⟩ := hfib _ (inter_mem hD (ball_mem_nhds Z hρ))
  have hsub : ∀ s ∈ e.source ∩ coord e ⁻¹' V, F (coord e s) = f s := fun s hs => by
    simp [hFdef, param_coord e hs.1]
  refine ⟨e.source ∩ coord e ⁻¹' V, fun s hs => ?_,
    (continuousOn_coord e).isOpen_inter_preimage e.open_source hVo, ⟨hqs, hZV⟩,
    fun p hp h => ?_, fun h1 s hs t ht hst => ?_, ?_⟩
  · have := (hρ' _ (hV hs.2).2 (coord_im_nonneg e s)).2
    rwa [param_coord e hs.1] at this
  · rw [← param_coord e hp.1, ← param_coord e hqs,
      huniq _ hp.2 (by rw [hsub p hp, hFq, h])]
  · rw [← param_coord e hs.1, ← param_coord e ht.1,
      hinj h1 hs.2 ht.2 (by rw [hsub s hs, hsub t ht, hst])]
  · rw [hFq] at hev
    filter_upwards [hev] with w hw _ hwne
    obtain ⟨hcard, hsimp⟩ := hw hwne
    have himg : {p ∈ e.source ∩ coord e ⁻¹' V | f p = w} = param e '' {z ∈ V | F z = w} := by
      ext p
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨coord e p, ⟨hp.2, hsub p hp⟩, param_coord e hp.1⟩
      · rintro ⟨z, ⟨hz, hzw⟩, rfl⟩
        have hzh : z ∈ half e := ⟨(hV hz).1.1.le, (hV hz).1.2⟩
        exact ⟨⟨param_mem_source e hzh, by
          show coord e (param e z) ∈ V
          rwa [coord_param e hzh]⟩, hzw⟩
    refine ⟨?_, fun p hp hpw => ?_⟩
    · rw [himg, InjOn.ncard_image fun z hz z' hz' h => ?_, hcard]
      have h1 := coord_param e (z := z) ⟨(hV hz.1).1.1.le, (hV hz.1).1.2⟩
      rwa [h, coord_param e ⟨(hV hz'.1).1.1.le, (hV hz'.1).1.2⟩, eq_comm] at h1
    · obtain ⟨hFp, hdp⟩ := hsimp _ hp.2 ((hsub p hp).trans hpw)
      obtain ⟨W, hW, hWi⟩ := HolomorphicLocalFibres.exists_injOn_of_deriv_ne_zero hFp hdp
      refine ⟨(e.source ∩ coord e ⁻¹' V) ∩ coord e ⁻¹' W, inter_mem
        (((continuousOn_coord e).isOpen_inter_preimage e.open_source hVo).mem_nhds hp)
        (((continuousOn_coord e).continuousAt (e.open_source.mem_nhds hp.1)).preimage_mem_nhds hW),
        fun s hs t ht hst => ?_⟩
      rw [← param_coord e hs.1.1, ← param_coord e ht.1.1,
        hWi hs.2 ht.2 (by rw [hsub s hs.1, hsub t ht.1, hst])]

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] hf hnc in
/-- Next to any point of the closed disc there are other points of it. -/
theorem exists_ne_of_eventually {c : ℂ} (hc : ‖c‖ ≤ 1) {P : ℂ → Prop} (hP : ∀ᶠ w in 𝓝 c, P w) :
    ∃ w, P w ∧ ‖w‖ ≤ 1 ∧ w ≠ c := by
  obtain ⟨d, hd, hdc⟩ : ∃ d : ℂ, ‖d‖ ≤ 1 ∧ d ≠ c := by
    by_cases h : c = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨0, by simp, fun h' => h h'.symm⟩
  have ht : Tendsto (fun t : ℝ => c + (t : ℂ) * (d - c)) (𝓝[>] 0) (𝓝 c) := by
    have : ContinuousAt (fun t : ℝ => c + (t : ℂ) * (d - c)) 0 := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, hPt, ht0, ht1⟩ := ((ht.eventually hP).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  refine ⟨_, hPt, mem_closedBall_zero_iff.1 <|
    (convex_closedBall (0 : ℂ) 1).segment_subset (mem_closedBall_zero_iff.2 hc)
      (mem_closedBall_zero_iff.2 hd) ⟨1 - t, t, by linarith, ht0.le, by ring, ?_⟩, ?_⟩
  · simp only [real_smul, ofReal_sub, ofReal_one]
    ring
  · simp [ht0.ne', sub_eq_zero, hdc]

omit [BorderedRiemannSurface X] hnc in
/-- A simple point counts once. -/
theorem exists_local_fibres_simple {q : X} (h : IsSimplePoint f q) {n : ℕ} (hn : 0 < n)
    (hspec : ∀ N ∈ 𝓝 q, ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ (∀ p ∈ U, f p = f q → p = q) ∧
      (n = 1 → InjOn f U) ∧
      ∀ᶠ w in 𝓝 (f q), ‖w‖ ≤ 1 → w ≠ f q →
        {p ∈ U | f p = w}.ncard = n ∧ ∀ p ∈ U, f p = w → IsSimplePoint f p) : n = 1 := by
  obtain ⟨W, hW, hWi⟩ := h
  obtain ⟨U, hU, -, -, -, -, hev⟩ := hspec W hW
  obtain ⟨w, hw, hw1, hw2⟩ := exists_ne_of_eventually (hf.norm_le q) hev
  have hcard := (hw hw1 hw2).1
  have : {p ∈ U | f p = w}.Subsingleton :=
    fun a ha b hb => hWi (hU ha.1) (hU hb.1) (ha.2.trans hb.2.symm)
  have := (ncard_le_one this.finite).2 this
  omega

variable [CompactSpace X]

/-- The fibres are finite. -/
theorem finite_fibre (w : ℂ) : (f ⁻¹' {w}).Finite := by
  refine ((isClosed_singleton.preimage hf.continuous).isCompact).finite
    (isDiscrete_iff_nhdsWithin.2 fun q hq => ?_)
  obtain ⟨n, -, hn⟩ := hf.exists_local_fibres hnc q
  obtain ⟨U, -, hU, hqU, huniq, -, -⟩ := hn univ univ_mem
  refine le_antisymm ?_ (pure_le_nhdsWithin hq)
  refine le_pure_iff.2 (mem_nhdsWithin.2 ⟨U, hU, hqU, fun p hp => ?_⟩)
  exact huniq p hp.1 ((show f p = w from hp.2).trans (show f q = w from hq).symm)

/-- All but finitely many points are simple. -/
theorem finite_not_isSimplePoint : {q | ¬ IsSimplePoint f q}.Finite := by
  have hopen : IsOpen {q | IsSimplePoint f q} := isOpen_iff_mem_nhds.2 fun q ⟨U, hU, hi⟩ => by
    filter_upwards [eventually_eventually_nhds.2 hU] with r hr
    exact ⟨U, hr, hi⟩
  refine (hopen.isClosed_compl.isCompact).finite (isDiscrete_iff_nhdsWithin.2 fun q hq => ?_)
  obtain ⟨n, -, hn⟩ := hf.exists_local_fibres hnc q
  obtain ⟨U, -, hU, hqU, huniq, -, hev⟩ := hn univ univ_mem
  refine le_antisymm ?_ (pure_le_nhdsWithin hq)
  have hnear : U ∩ f ⁻¹' {w | ‖w‖ ≤ 1 → w ≠ f q →
      {p ∈ U | f p = w}.ncard = n ∧ ∀ p ∈ U, f p = w → IsSimplePoint f p} ∈ 𝓝 q :=
    inter_mem (hU.mem_nhds hqU) (hf.continuous.continuousAt.preimage_mem_nhds hev)
  refine le_pure_iff.2 (mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, hnear, ?_⟩)
  rintro p ⟨⟨hpU, hpw⟩, hps⟩
  by_contra hne
  exact hps ((hpw (hf.norm_le p) fun h => hne (huniq p hpU h)).2 p hpU rfl)

/-- **The degree on a part.** On a clopen part of the source there is a number `d` such that every
point of the closed disc has at most `d` preimages in the part, and exactly `d` when all of them
are simple. -/
theorem exists_degree_on {C : Set X} (hC : IsClopen C) :
    ∃ d : ℕ, ∀ w : ℂ, ‖w‖ ≤ 1 → (f ⁻¹' {w} ∩ C).ncard ≤ d ∧
      ((∀ q ∈ C, f q = w → IsSimplePoint f q) → (f ⁻¹' {w} ∩ C).ncard = d) := by
  classical
  choose deg hdeg0 hdeg using fun q => hf.exists_local_fibres hnc q
  let N : closedBall (0 : ℂ) 1 → ℕ := fun w =>
    ∑ q ∈ ((hf.finite_fibre hnc (w : ℂ)).inter_of_left C).toFinset, deg q
  have hsimple : ∀ w : closedBall (0 : ℂ) 1, (∀ q ∈ C, f q = w → IsSimplePoint f q) →
      (f ⁻¹' {(w : ℂ)} ∩ C).ncard = N w := fun w h => by
    rw [ncard_eq_toFinset_card _ ((hf.finite_fibre hnc (w : ℂ)).inter_of_left C),
      Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hqw, hqC⟩ := (Finite.mem_toFinset _).1 hq
    exact (hf.exists_local_fibres_simple (h q hqC hqw) (hdeg0 q) (hdeg q)).symm
  have hloc : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq N).2 fun w₀ => ?_
    set S := ((hf.finite_fibre hnc (w₀ : ℂ)).inter_of_left C).toFinset with hS
    obtain ⟨O, hO, hdisj⟩ := ((hf.finite_fibre hnc (w₀ : ℂ)).inter_of_left C).t2_separation
    have hmem : ∀ q ∈ S, f q = w₀ := fun q hq => ((Finite.mem_toFinset _).1 hq).1
    choose U hUsub' hUo hqU _ _ hUev using fun q : X => hdeg q (O q ∩ (if q ∈ C then C else univ))
      (inter_mem ((hO q).2.mem_nhds (hO q).1) (by split_ifs with h <;> [exact hC.isOpen.mem_nhds h; exact univ_mem]))
    have hUsub : ∀ q, U q ⊆ O q := fun q p hp => (hUsub' q hp).1
    have hUC : ∀ q ∈ S, U q ⊆ C := fun q hq p hp => by
      have h2 := (hUsub' q hp).2
      rwa [if_pos ((Finite.mem_toFinset _).1 hq).2] at h2
    have hclosed : IsClosed (f '' (C \ ⋃ q ∈ S, U q)) :=
      ((hC.isClosed.sdiff (isOpen_biUnion fun q _ => hUo q)).isCompact.image
        hf.continuous).isClosed
    have hnot : (w₀ : ℂ) ∉ f '' (C \ ⋃ q ∈ S, U q) := by
      rintro ⟨q, hq, hqw⟩
      exact hq.2 (mem_biUnion ((Finite.mem_toFinset _).2 ⟨hqw, hq.1⟩) (hqU q))
    have h1 : ∀ᶠ w in 𝓝 (w₀ : ℂ), w ∉ f '' (C \ ⋃ q ∈ S, U q) :=
      hclosed.isOpen_compl.mem_nhds hnot
    have h2 : ∀ᶠ w in 𝓝 (w₀ : ℂ), ∀ q ∈ S, ‖w‖ ≤ 1 → w ≠ f q →
        {p ∈ U q | f p = w}.ncard = deg q ∧ ∀ p ∈ U q, f p = w → IsSimplePoint f p :=
      (eventually_all_finset S).2 fun q hq => by
        have := hUev q
        rwa [hmem q hq] at this ⊢
    filter_upwards [continuous_subtype_val.continuousAt.eventually (h1.and h2)] with w ⟨hw, hw'⟩
    by_cases hne : (w : ℂ) = w₀
    · rw [Subtype.ext hne]
    have hwle : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have hin : ∀ p ∈ C, f p = w → ∃ q ∈ S, p ∈ U q := fun p hpC hp => by
      by_contra h
      exact hw ⟨p, ⟨hpC, fun h' => h (by simpa using h')⟩, hp⟩
    have hspl : f ⁻¹' {(w : ℂ)} ∩ C = ⋃ q ∈ S, {p ∈ U q | f p = w} := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
        exists_prop]
      exact ⟨fun ⟨hp, hpC⟩ => let ⟨q, hq, hpq⟩ := hin p hpC hp; ⟨q, hq, hpq, hp⟩,
        fun ⟨q, hq, hpq, hp⟩ => ⟨hp, hUC q hq hpq⟩⟩
    rw [← hsimple w fun p hpC hp => ?_, hspl]
    · rw [show (⋃ q ∈ S, {p ∈ U q | f p = (w : ℂ)}) =
          ⋃ q : S, {p ∈ U q | f p = (w : ℂ)} by simp [iUnion_subtype],
        ncard_iUnion_of_finite (fun q => ?_) fun q r hqr => ?_, finsum_eq_sum_of_fintype,
        show N w₀ = ∑ q : S, deg q from (Finset.sum_coe_sort S deg).symm]
      · refine Finset.sum_congr rfl fun q _ => (hw' q.1 q.2 hwle ?_).1
        rw [hmem q.1 q.2]
        exact hne
      · exact (hf.finite_fibre hnc (w : ℂ)).subset fun p hp => hp.2
      · exact (hdisj ((Finite.mem_toFinset _).1 q.2) ((Finite.mem_toFinset _).1 r.2)
          (Subtype.coe_ne_coe.2 hqr)).mono (fun p hp => hUsub _ hp.1) fun p hp => hUsub _ hp.1
    · obtain ⟨q, hq, hpq⟩ := hin p hpC hp
      exact (hw' q hq hwle (by rw [hmem q hq]; exact hne)).2 p hpq hp
  have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  refine ⟨N ⟨0, mem_closedBall_self zero_le_one⟩, fun w hw => ?_⟩
  rw [hloc.apply_eq_of_preconnectedSpace ⟨0, mem_closedBall_self zero_le_one⟩
    ⟨w, mem_closedBall_zero_iff.2 hw⟩]
  refine ⟨?_, fun h => hsimple ⟨w, mem_closedBall_zero_iff.2 hw⟩ h⟩
  rw [ncard_eq_toFinset_card _ ((hf.finite_fibre hnc w).inter_of_left C), Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun q _ => hdeg0 q

/-- **The degree.** There is a number `d` such that every point of the closed disc has at most `d`
preimages, and exactly `d` when all of them are simple. -/
theorem exists_degree :
    ∃ d : ℕ, ∀ w : ℂ, ‖w‖ ≤ 1 → (f ⁻¹' {w}).ncard ≤ d ∧
      ((∀ q, f q = w → IsSimplePoint f q) → (f ⁻¹' {w}).ncard = d) := by
  simpa using hf.exists_degree_on hnc isClopen_univ

end IsDiscMap

end DiscBranchedCover
