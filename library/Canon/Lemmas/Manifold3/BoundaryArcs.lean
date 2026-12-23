/-
Arcs with end points on the boundary: a boundary-parallel annulus and a torus touching the
boundary in the solid torus.
-/
import Canon.Lemmas.Manifold3.CircleLoop
import Canon.Lemmas.Surface.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arcs with end points on the boundary

Support for boundary-incompressibility: facts about paths that do not mention the notion.

* `Path.Homotopic.cast_map_of_leftInverse`: a retraction `r` of `M` onto `S` turns a homotopy in
  `M`, with fixed end points, from a path `α` of `S` to a path `β` of `M` into a homotopy in `S`
  from `α` to `r ∘ β`.
* `Path.exists_apply_eq_of_lt_of_lt`: a real function takes every intermediate value along a
  path.
* `Path.exists_pairHomotopy_iff`: a path can be moved into a set `B` with its end points staying
  in `B` exactly when it is homotopic, with fixed end points, to a path lying in `B`.
* `Manifold3.BoundaryArcs.diameterArc`: in the solid torus `D² × S¹` the annulus
  `{(z, w) | re z = 0}` is cut across by the arc `t ↦ (i (1 - 2 t), 1)`.  This arc is injective
  and homotopic in the solid torus, with fixed end points, to the arc `boundaryArc` of the
  boundary torus, but its end points lie on different boundary circles of the annulus
  (`Manifold3.BoundaryArcs.not_forall_norm_eq_one`).
* `Manifold3.BoundaryArcs.tangentTorus`: the torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid
  torus touches the boundary torus along the longitude `{1} × S¹`.  Its meridian through `(1, 1)`
  is homotopic in the solid torus to a constant path
  (`Manifold3.BoundaryArcs.homotopic_map_tangentMeridian_refl`), but in the torus it is not
  homotopic to any path of the longitude (`Manifold3.BoundaryArcs.not_homotopic_tangentMeridian`).
  Every path of the solid torus with end points on the longitude is homotopic there to a path of
  the longitude (`Manifold3.BoundaryArcs.homotopic_longitudePath`).
* `Manifold3.BoundaryArcs.tangentSpiral`: an arc of that torus from `(1, 1)` to `(1, exp i)`
  that makes one turn around the meridian.  It is injective and is not homotopic in the torus to
  any path of the longitude (`Manifold3.BoundaryArcs.not_homotopic_tangentSpiral`).
-/

open Topology unitInterval

namespace Path

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- Let `i : S → M` have a continuous left inverse `r`.  If the image of a path `α` of `S` is
homotopic in `M`, with fixed end points, to a path `β`, then `α` is homotopic in `S`, with fixed
end points, to `r ∘ β`. -/
theorem Homotopic.cast_map_of_leftInverse (i : C(S, M)) (r : C(M, S)) (hr : ∀ s, r (i s) = s)
    {x y : S} {α : Path x y} {β : Path (i x) (i y)} (h : (α.map i.continuous).Homotopic β) :
    α.Homotopic ((β.map r.continuous).cast (hr x).symm (hr y).symm) := by
  have h' := h.map r
  have e : α = ((α.map i.continuous).map r.continuous).cast (hr x).symm (hr y).symm := by
    ext t
    exact (hr (α t)).symm
  rw [e]
  obtain ⟨F⟩ := h'
  exact ⟨F.cast rfl rfl⟩

/-- A continuous real function takes every intermediate value along a path. -/
theorem exists_apply_eq_of_lt_of_lt {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    {f : X → ℝ} (hf : Continuous f) {c : ℝ} (hx : f x < c) (hy : c < f y) :
    ∃ t, f (γ t) = c := by
  have h := intermediate_value_univ (0 : I) 1 (hf.comp γ.continuous)
  have hc : c ∈ Set.Icc ((f ∘ γ) 0) ((f ∘ γ) 1) := by
    simp only [Function.comp_apply, γ.source, γ.target]
    exact ⟨hx.le, hy.le⟩
  obtain ⟨t, ht⟩ := h hc
  exact ⟨t, ht⟩

/-- A path `α` can be moved into a set `B` by a homotopy during which its two end points stay in
`B` (a homotopy of maps of pairs `([0, 1], {0, 1}) → (X, B)`) exactly when it is homotopic, with
fixed end points, to a path lying in `B`: the tracks of the two end points are added to the final
path, and the three sides of a square are homotopic to the fourth. -/
theorem exists_pairHomotopy_iff {X : Type*} [TopologicalSpace X] {x y : X} (α : Path x y)
    (B : Set X) :
    (∃ H : C(I × I, X), (∀ t, H (t, 0) = α t) ∧ (∀ t, H (t, 1) ∈ B) ∧
      ∀ s, H (0, s) ∈ B ∧ H (1, s) ∈ B) ↔
    ∃ β : Path x y, Set.range β ⊆ B ∧ α.Homotopic β := by
  constructor
  · rintro ⟨H, h0, h1, hs⟩
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    let bottom : Path ((0 : I), (0 : I)) (1, 0) := Path.id.prod (Path.refl 0)
    let left : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl 0).prod Path.id
    let top : Path ((0 : I), (1 : I)) (1, 1) := Path.id.prod (Path.refl 1)
    let right : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl 1).prod Path.id
    have hsq : bottom.Homotopic (left.trans (top.trans right.symm)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hx : H (0, 0) = x := (h0 0).trans α.source
    have hy : H (1, 0) = y := (h0 1).trans α.target
    have e : (bottom.map H.continuous).cast hx.symm hy.symm = α := by
      ext t
      exact h0 t
    refine ⟨((left.trans (top.trans right.symm)).map H.continuous).cast hx.symm hy.symm, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      have ht : (left.trans (top.trans right.symm)) t ∈
          Set.range left ∪ (Set.range top ∪ Set.range right) := by
        have h := Set.mem_range_self (f := left.trans (top.trans right.symm)) t
        rwa [Path.trans_range, Path.trans_range, Path.symm_range] at h
      change H ((left.trans (top.trans right.symm)) t) ∈ B
      rcases ht with ⟨s, hs'⟩ | ⟨s, hs'⟩ | ⟨s, hs'⟩
      · rw [← hs']
        exact (hs s).1
      · rw [← hs']
        exact h1 s
      · rw [← hs']
        exact (hs s).2
    · rw [← e]
      exact (hsq.map ⟨H, H.continuous⟩).pathCast hx.symm hy.symm
  · rintro ⟨β, hβ, ⟨F⟩⟩
    refine ⟨⟨fun p => F (p.2, p.1), by fun_prop⟩, fun t => F.apply_zero t, fun t => ?_,
      fun s => ⟨?_, ?_⟩⟩
    · change F (1, t) ∈ B
      rw [F.apply_one]
      exact hβ ⟨t, rfl⟩
    · change F (s, 0) ∈ B
      rw [F.source]
      have h := hβ ⟨0, rfl⟩
      rwa [β.source] at h
    · change F (s, 1) ∈ B
      rw [F.target]
      have h := hβ ⟨1, rfl⟩
      rwa [β.target] at h

end Path

namespace Manifold3

namespace BoundaryArcs

/-- The point `i` of the closed unit disc. -/
noncomputable def discI : Metric.closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩

/-- The point `-i` of the closed unit disc. -/
noncomputable def discNegI : Metric.closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩

/-- The diameter `t ↦ i (1 - 2 t)` of the closed unit disc, from `i` to `-i`. -/
noncomputable def diameter : Path discI discNegI where
  toFun t := ⟨((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := by
    apply Subtype.ext
    simp [discI]
  target' := by
    apply Subtype.ext
    simp [discNegI]
    norm_num

theorem diameter_coe (t : I) : (diameter t : ℂ) = ((1 - 2 * (t : ℝ) : ℝ) : ℂ) * Complex.I := rfl

theorem re_diameter (t : I) : (diameter t : ℂ).re = 0 := by
  rw [diameter_coe]
  simp

/-- The left half `t ↦ i exp (π i t)` of the unit circle, from `i` to `-i`. -/
noncomputable def halfCircle : Path discI discNegI where
  toFun t := ⟨Complex.I * (Circle.exp (Real.pi * t) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, Circle.norm_coe, mul_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := by
    apply Subtype.ext
    simp [discI]
  target' := by
    apply Subtype.ext
    simp [discNegI, Circle.coe_exp]

theorem norm_halfCircle (t : I) : ‖(halfCircle t : ℂ)‖ = 1 := by
  change ‖Complex.I * (Circle.exp (Real.pi * t) : ℂ)‖ = 1
  rw [norm_mul, Complex.norm_I, Circle.norm_coe, mul_one]

/-- The diameter of the closed disc is homotopic, with fixed end points, to the half circle. -/
theorem homotopic_diameter_halfCircle : diameter.Homotopic halfCircle :=
  have := Circle.contractibleSpace_closedBall
  SimplyConnectedSpace.paths_homotopic _ _

/-- The annulus `{(z, w) | re z = 0}` of the solid torus `D² × S¹`: the product of the vertical
diameter of the disc with the circle.  It is parallel to either half of the boundary torus. -/
def diameterAnnulus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | (p.1 : ℂ).re = 0}

/-- The end point `(i, 1)` of the arc `diameterArc`, on the annulus. -/
noncomputable def diameterTop : diameterAnnulus := ⟨(discI, 1), by simp [diameterAnnulus, discI]⟩

/-- The end point `(-i, 1)` of the arc `diameterArc`, on the annulus. -/
noncomputable def diameterBottom : diameterAnnulus :=
  ⟨(discNegI, 1), by simp [diameterAnnulus, discNegI]⟩

/-- The arc `t ↦ (i (1 - 2 t), 1)` across the annulus `{(z, w) | re z = 0}` of the solid torus,
from `(i, 1)` to `(-i, 1)`. -/
noncomputable def diameterArc : Path diameterTop diameterBottom where
  toFun t := ⟨(diameter t, 1), re_diameter t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := by
    apply Subtype.ext
    simp [diameterTop]
  target' := by
    apply Subtype.ext
    simp [diameterBottom]

/-- The arc `t ↦ (i (1 - 2 t), 1)` across the annulus `{re z = 0}` is injective. -/
theorem injective_diameterArc : Function.Injective diameterArc := by
  intro s t hst
  have h1 : (diameter s : ℂ) = diameter t :=
    congrArg (fun q : diameterAnnulus =>
      ((q : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)) hst
  rw [diameter_coe, diameter_coe] at h1
  have h2 := congrArg Complex.im h1
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, mul_zero, add_zero] at h2
  exact Subtype.ext (by linarith)

/-- The arc `t ↦ (i exp (π i t), 1)` of the boundary torus of the solid torus, from `(i, 1)` to
`(-i, 1)`. -/
noncomputable def boundaryArc :
    Path (diameterTop : Metric.closedBall (0 : ℂ) 1 × Circle) diameterBottom :=
  halfCircle.map (f := fun z : Metric.closedBall (0 : ℂ) 1 => (z, (1 : Circle))) (by fun_prop)

theorem norm_boundaryArc (t : I) : ‖((boundaryArc t).1 : ℂ)‖ = 1 := norm_halfCircle t

/-- The arc across the annulus is homotopic in the solid torus, with fixed end points, to an arc
of the boundary torus. -/
theorem homotopic_map_diameterArc_boundaryArc :
    (diameterArc.map continuous_subtype_val).Homotopic boundaryArc := by
  have h := homotopic_diameter_halfCircle.map
    (⟨fun z : Metric.closedBall (0 : ℂ) 1 => (z, (1 : Circle)), by fun_prop⟩ :
      C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1 × Circle))
  exact h

/-- No path of the solid torus from a point `(i, w)` to a point `(-i, w')` stays in the two
boundary circles `{(± i, w)}` of the annulus `{(z, w) | re z = 0}`. -/
theorem not_forall_norm_eq_one {x y : Metric.closedBall (0 : ℂ) 1 × Circle} (β : Path x y)
    (hx : (x.1 : ℂ) = Complex.I) (hy : (y.1 : ℂ) = -Complex.I)
    (hβ : ∀ t, β t ∈ diameterAnnulus) : ¬ ∀ t, ‖((β t).1 : ℂ)‖ = 1 := by
  intro h
  have hf : Continuous fun p : Metric.closedBall (0 : ℂ) 1 × Circle => -(p.1 : ℂ).im := by
    fun_prop
  obtain ⟨t, ht⟩ := β.exists_apply_eq_of_lt_of_lt hf (c := 0) (by simp [hx]) (by simp [hy])
  have h1 := h t
  have h2 : ((β t).1 : ℂ).re = 0 := hβ t
  have h3 : ((β t).1 : ℂ).im = 0 := by linarith
  have h4 : ((β t).1 : ℂ) = 0 := Complex.ext h2 h3
  rw [h4, norm_zero] at h1
  exact zero_ne_one h1

/-- The torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` of the solid torus `D² × S¹`.  It touches the
boundary torus along the longitude `{1} × S¹`. -/
def tangentTorus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | ‖(p.1 : ℂ) - 1 / 2‖ = 1 / 2}

/-- The torus `{(z, w) | ‖z - 1 / 2‖ = 1 / 2}` meets the boundary torus `{(z, w) | ‖z‖ = 1}` only
along the longitude `{1} × S¹`. -/
theorem eq_one_of_mem_tangentTorus {p : Metric.closedBall (0 : ℂ) 1 × Circle}
    (hp : p ∈ tangentTorus) (h : ‖(p.1 : ℂ)‖ = 1) : (p.1 : ℂ) = 1 := by
  have h1 : ‖(p.1 : ℂ) - 1 / 2‖ ^ 2 = (1 / 2) ^ 2 := by rw [hp]
  have h2 : ‖(p.1 : ℂ)‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, zero_div, sub_zero] at h1
  have hre : (p.1 : ℂ).re = 1 := by nlinarith
  have him : (p.1 : ℂ).im = 0 := by
    have : (p.1 : ℂ).im * (p.1 : ℂ).im = 0 := by nlinarith
    simpa using this
  exact Complex.ext hre him

/-- The point `(1, 1)` at which the meridian of the torus `tangentTorus` touches the boundary. -/
noncomputable def tangentPoint : tangentTorus :=
  ⟨(⟨1, by simp⟩, 1), by simp only [tangentTorus, Set.mem_ofPred_eq]; norm_num⟩

/-- The meridian `t ↦ (1 / 2 + exp (2 π i t) / 2, 1)` of the torus `tangentTorus`, a loop at the
point `(1, 1)` of the boundary torus. -/
noncomputable def tangentMeridian : Path tangentPoint tangentPoint where
  toFun t := ⟨(⟨1 / 2 + (Circle.exp (2 * Real.pi * t) : ℂ) / 2, by
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_div, Circle.norm_coe]
      norm_num⟩, 1), by
    simp only [tangentTorus, Set.mem_ofPred_eq, add_sub_cancel_left, norm_div, Circle.norm_coe]
    norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
    · fun_prop
    · fun_prop
  source' := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    simp [tangentPoint]
    norm_num
  target' := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    simp [tangentPoint]
    norm_num

/-- The angle `(z, w) ↦ 2 z - 1` around the meridian of the torus `tangentTorus`. -/
noncomputable def tangentAngle : C(tangentTorus, Circle) where
  toFun p := ⟨2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) - 1, by
    refine mem_sphere_zero_iff_norm.2 ?_
    have h : ‖((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) - 1 / 2‖ = 1 / 2 := p.2
    have e : 2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) - 1 =
        2 * (((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) - 1 / 2) := by ring
    rw [e, norm_mul, h]
    norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem tangentAngle_tangentMeridian (t : I) :
    tangentAngle (tangentMeridian t) = Circle.exp (2 * Real.pi * t) := by
  apply Subtype.ext
  change 2 * (1 / 2 + (Circle.exp (2 * Real.pi * t) : ℂ) / 2) - 1 = _
  ring

/-- The angle is constant on the longitude `{1} × S¹`. -/
theorem tangentAngle_eq_one {p : tangentTorus}
    (hp : ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 1) : tangentAngle p = 1 := by
  apply Subtype.ext
  change 2 * ((p : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) - 1 = _
  rw [hp]
  norm_num

/-- The meridian of the torus `tangentTorus` is homotopic in the solid torus, with fixed end
points, to the constant path: it bounds a disc. -/
theorem homotopic_map_tangentMeridian_refl :
    (tangentMeridian.map continuous_subtype_val).Homotopic
      (Path.refl (tangentPoint : Metric.closedBall (0 : ℂ) 1 × Circle)) := by
  have := Circle.contractibleSpace_closedBall
  let q : Path (tangentPoint : Metric.closedBall (0 : ℂ) 1 × Circle).1
      (tangentPoint : Metric.closedBall (0 : ℂ) 1 × Circle).1 :=
    (tangentMeridian.map continuous_subtype_val).map continuous_fst
  have hq : q.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  exact hq.map (⟨fun z : Metric.closedBall (0 : ℂ) 1 => (z, (1 : Circle)), by fun_prop⟩ :
      C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1 × Circle))

/-- The meridian of the torus `tangentTorus` is not homotopic in the torus, with fixed end points,
to a path lying in the longitude `{1} × S¹` along which the torus touches the boundary. -/
theorem not_homotopic_tangentMeridian (β : Path tangentPoint tangentPoint)
    (hβ : ∀ t, ((β t : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 1) :
    ¬ tangentMeridian.Homotopic β := by
  intro h
  have h1 : (tangentMeridian.map tangentAngle.continuous).Homotopic
      (β.map tangentAngle.continuous) := h.map tangentAngle
  have e : β.map tangentAngle.continuous = Path.refl (tangentAngle tangentPoint) := by
    ext t
    simp only [Path.map_coe, Function.comp_apply, Path.refl_apply]
    rw [tangentAngle_eq_one (hβ t), tangentAngle_eq_one]
    simp [tangentPoint]
  rw [e] at h1
  exact Path.not_homotopic_refl_of_circle_exp _ (ContinuousMap.id Circle)
    (fun t => tangentAngle_tangentMeridian t) h1

/-- The projection `t ↦ (1, w t)` of a path `t ↦ (z t, w t)` of the solid torus, with end points
on the longitude `{1} × S¹`, to this longitude. -/
noncomputable def longitudePath {x y : Metric.closedBall (0 : ℂ) 1 × Circle} (α : Path x y)
    (hx : (x.1 : ℂ) = 1) (hy : (y.1 : ℂ) = 1) : Path x y where
  toFun t := (⟨1, by simp⟩, (α t).2)
  continuous_toFun := by fun_prop
  source' := by
    refine Prod.ext (Subtype.ext hx.symm) ?_
    simp
  target' := by
    refine Prod.ext (Subtype.ext hy.symm) ?_
    simp

theorem longitudePath_apply {x y : Metric.closedBall (0 : ℂ) 1 × Circle} (α : Path x y)
    (hx : (x.1 : ℂ) = 1) (hy : (y.1 : ℂ) = 1) (t : I) :
    longitudePath α hx hy t = (⟨1, by simp⟩, (α t).2) := rfl

/-- A path of the solid torus with end points on the longitude `{1} × S¹` is homotopic, with fixed
end points, to its projection to the longitude: move `z` along the segment to `1`. -/
theorem homotopic_longitudePath {x y : Metric.closedBall (0 : ℂ) 1 × Circle} (α : Path x y)
    (hx : (x.1 : ℂ) = 1) (hy : (y.1 : ℂ) = 1) : α.Homotopic (longitudePath α hx hy) := by
  have hmem : ∀ p : I × I, (1 - (p.1 : ℝ) : ℂ) * ((α p.2).1 : ℂ) + (p.1 : ℝ) ∈
      Metric.closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖((α p.2).1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (α p.2).1.2
    have h2 : ‖(1 - (p.1 : ℝ) : ℂ)‖ = 1 - (p.1 : ℝ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [p.1.2.2])]
    have h3 : ‖((p.1 : ℝ) : ℂ)‖ = (p.1 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, h2, h3]
    nlinarith [p.1.2.1, p.1.2.2]
  refine ⟨{
    toFun := fun p => (⟨(1 - (p.1 : ℝ) : ℂ) * ((α p.2).1 : ℂ) + (p.1 : ℝ), hmem p⟩, (α p.2).2)
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
      · fun_prop
      · fun_prop
    map_zero_left := fun t => by
      refine Prod.ext (Subtype.ext ?_) rfl
      simp
    map_one_left := fun t => by
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [longitudePath_apply]
    prop' := ?_ }⟩
  intro s t ht
  rcases ht with rfl | ht
  · refine Prod.ext (Subtype.ext ?_) ?_
    · simp [hx]
    · simp
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [hy]
    · simp

/-! ### An arc of the tangent torus that leaves the longitude -/

/-- The end point `(1, exp i)` of the arc `tangentSpiral`, on the longitude `{1} × S¹`. -/
noncomputable def tangentSpiralEnd : tangentTorus :=
  ⟨(⟨1, by simp⟩, Circle.exp 1), by simp only [tangentTorus, Set.mem_ofPred_eq]; norm_num⟩

/-- The arc `t ↦ (1 / 2 + exp (2 π i t) / 2, exp (i t))` of the torus `tangentTorus`: it runs once
around the meridian while it advances along the longitude, from `(1, 1)` to `(1, exp i)`. -/
noncomputable def tangentSpiral : Path tangentPoint tangentSpiralEnd where
  toFun t := ⟨(⟨1 / 2 + (Circle.exp (2 * Real.pi * t) : ℂ) / 2, by
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_div, Circle.norm_coe]
      norm_num⟩, Circle.exp t), by
    simp only [tangentTorus, Set.mem_ofPred_eq, add_sub_cancel_left, norm_div, Circle.norm_coe]
    norm_num⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
    · fun_prop
    · fun_prop
  source' := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · simp [tangentPoint]
      norm_num
    · simp [tangentPoint]
  target' := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · simp [tangentSpiralEnd]
      norm_num
    · simp [tangentSpiralEnd]

theorem tangentAngle_tangentSpiral (t : I) :
    tangentAngle (tangentSpiral t) = Circle.exp (2 * Real.pi * t) := by
  apply Subtype.ext
  change 2 * (1 / 2 + (Circle.exp (2 * Real.pi * t) : ℂ) / 2) - 1 = _
  ring

/-- The arc `tangentSpiral` is injective: its circle coordinate `exp (i t)`, `0 ≤ t ≤ 1`, is. -/
theorem injective_tangentSpiral : Function.Injective tangentSpiral := by
  intro s t hst
  have h1 : Circle.exp (s : ℝ) = Circle.exp (t : ℝ) :=
    congrArg (fun q : tangentTorus => (q : Metric.closedBall (0 : ℂ) 1 × Circle).2) hst
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpi := Real.two_le_pi
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have h3 : (m : ℝ) * (2 * Real.pi) ≤ -4 := by nlinarith
      linarith [s.2.1, t.2.2]
    · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      have h3 : 4 ≤ (m : ℝ) * (2 * Real.pi) := by nlinarith
      linarith [s.2.2, t.2.1]
  rw [hm0] at hm
  exact Subtype.ext (by simpa using hm)

/-- The arc `tangentSpiral` is not homotopic in the torus, with fixed end points, to a path lying
in the longitude `{1} × S¹`: its angle around the meridian makes a full turn. -/
theorem not_homotopic_tangentSpiral (β : Path tangentPoint tangentSpiralEnd)
    (hβ : ∀ t, ((β t : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 1) :
    ¬ tangentSpiral.Homotopic β := by
  intro h
  have h0 : tangentAngle tangentPoint = 1 := tangentAngle_eq_one (by simp [tangentPoint])
  have h1 : tangentAngle tangentSpiralEnd = 1 := tangentAngle_eq_one (by simp [tangentSpiralEnd])
  have h2 : ((tangentSpiral.map tangentAngle.continuous).cast h0.symm h1.symm).Homotopic
      ((β.map tangentAngle.continuous).cast h0.symm h1.symm) :=
    (h.map tangentAngle).pathCast h0.symm h1.symm
  have e : (β.map tangentAngle.continuous).cast h0.symm h1.symm = Path.refl (1 : Circle) := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.refl_apply]
    rw [tangentAngle_eq_one (hβ t)]
  rw [e] at h2
  exact Path.not_homotopic_refl_of_circle_exp _ (ContinuousMap.id Circle)
    (fun t => tangentAngle_tangentSpiral t) h2

end BoundaryArcs

end Manifold3
