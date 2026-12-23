/-
Charts of the closed half-plane with values in the plane, and its boundary points.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Plane charts of the closed half-plane

The closed half-plane `EuclideanHalfSpace 2` is the simplest surface with boundary.  A local
homeomorphism `ψ` of the plane whose domain lies in the open half-plane gives a chart of the
half-plane with values in the plane, and the chart is smooth in both directions when `ψ` is.
This file depends on Mathlib only, so that it can serve any reading of the local models of link
diagrams.

## Main definitions and results

* `Skein.SurfaceDiagram.halfPlaneChart`: the chart of the half-plane given by `ψ`.
* `Skein.SurfaceDiagram.contMDiffOn_halfPlaneChart`,
  `Skein.SurfaceDiagram.contMDiffOn_halfPlaneChart_symm`: it is smooth in both directions.
* `Skein.SurfaceDiagram.exists_halfPlaneChart_image_eq`: a diffeomorphism of the plane that
  carries a subset of the half-plane to a model set gives smooth coordinates, centred at a given
  point of the open half-plane, in which the subset is the model set.
* `Skein.SurfaceDiagram.swapSub`: the affine change of coordinates that puts a given point at
  the origin and the vertical line through it on the first coordinate axis.
* `Skein.SurfaceDiagram.graphChart`: the shear that straightens the graph of a smooth function
  over one of the two coordinates; it is smooth in both directions and carries the graph to the
  first coordinate axis (`graphChart_image_graph`).
* `Skein.SurfaceDiagram.isBoundaryPoint_halfSpace_iff`: the boundary of the half-plane is the
  line on which the first coordinate vanishes.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

section Plane

variable (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))

/-- The chart of the closed half-plane, with values in the plane, given by a local homeomorphism
`ψ` of the plane whose domain lies in the open half-plane: a point `x` of the half-plane is sent
to `ψ x`. -/
noncomputable def halfPlaneChart (hψ : ψ.source ⊆ {x | 0 < x 0}) :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) where
  toFun x := ψ x.1
  invFun y := (𝓡∂ 2).symm (ψ.symm y)
  source := Subtype.val ⁻¹' ψ.source
  target := ψ.target
  map_source' _ hx := ψ.map_source hx
  map_target' y hy := by
    have h0 : 0 < ψ.symm y 0 := hψ (ψ.map_target hy)
    change (𝓡∂ 2) ((𝓡∂ 2).symm (ψ.symm y)) ∈ ψ.source
    rw [(𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h0.le)]
    exact ψ.map_target hy
  left_inv' x hx := by
    rw [ψ.left_inv hx]
    exact (𝓡∂ 2).left_inv x
  right_inv' y hy := by
    have h0 : 0 < ψ.symm y 0 := hψ (ψ.map_target hy)
    change ψ ((𝓡∂ 2) ((𝓡∂ 2).symm (ψ.symm y))) = y
    rw [(𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h0.le),
      ψ.right_inv hy]
  open_source := ψ.open_source.preimage continuous_subtype_val
  open_target := ψ.open_target
  continuousOn_toFun := ψ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx
  continuousOn_invFun := (𝓡∂ 2).continuous_symm.comp_continuousOn ψ.continuousOn_symm

variable (hψ : ψ.source ⊆ {x | 0 < x 0})

@[simp]
theorem halfPlaneChart_apply (x : EuclideanHalfSpace 2) : halfPlaneChart ψ hψ x = ψ x.1 :=
  rfl

@[simp]
theorem halfPlaneChart_source : (halfPlaneChart ψ hψ).source = Subtype.val ⁻¹' ψ.source :=
  rfl

@[simp]
theorem halfPlaneChart_target : (halfPlaneChart ψ hψ).target = ψ.target :=
  rfl

/-- The chart of the half-plane given by a smooth local homeomorphism of the plane is smooth. -/
theorem contMDiffOn_halfPlaneChart (h1 : ContDiffOn ℝ ∞ ψ ψ.source) :
    ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ (halfPlaneChart ψ hψ) (halfPlaneChart ψ hψ).source :=
  h1.contMDiffOn.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).contMDiffOn fun _ hx => hx

/-- The inverse of the chart of the half-plane given by a local homeomorphism of the plane with
smooth inverse is smooth. -/
theorem contMDiffOn_halfPlaneChart_symm (h2 : ContDiffOn ℝ ∞ ψ.symm ψ.target) :
    ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ (halfPlaneChart ψ hψ).symm (halfPlaneChart ψ hψ).target := by
  refine (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp h2.contMDiffOn fun y hy => ?_
  have h0 : 0 < ψ.symm y 0 := hψ (ψ.map_target hy)
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact h0.le

/-- The image of a subset `K` of the half-plane under the chart given by `ψ` is the image under
`ψ` of `K`, seen in the plane. -/
theorem halfPlaneChart_image (K : Set (EuclideanHalfSpace 2)) :
    halfPlaneChart ψ hψ '' (K ∩ (halfPlaneChart ψ hψ).source) =
      ψ '' (Subtype.val '' K ∩ ψ.source) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxK, hxs⟩, rfl⟩
    exact ⟨x.1, ⟨⟨x, hxK, rfl⟩, hxs⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, hxK, rfl⟩, hxs⟩, rfl⟩
    exact ⟨x, ⟨hxK, hxs⟩, rfl⟩

end Plane

section PlaneHomeomorph

/-- The open half-plane is an open subset of the plane. -/
theorem isOpen_setOf_zero_lt_apply_zero : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
  isOpen_lt continuous_const (by fun_prop)

/-- A diffeomorphism `Ψ` of the plane gives smooth coordinates of the closed half-plane on its
interior, with values in the plane.  If `Ψ` sends the point `p` of the open half-plane to the
origin and carries the part of a subset `K` in the open half-plane into the set `S`, and no
other point of the open half-plane, then in these coordinates, centred at `p`, the subset `K` is
the set `S`. -/
theorem exists_halfPlaneChart_image_eq {K : Set (EuclideanHalfSpace 2)}
    {p : EuclideanHalfSpace 2} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (h1 : ContDiff ℝ ∞ Ψ)
    (h2 : ContDiff ℝ ∞ Ψ.symm) (hp : 0 < p.1 0) (hp0 : Ψ p.1 = 0)
    (hK : ∀ x : EuclideanHalfSpace 2, 0 < x.1 0 → (x ∈ K ↔ Ψ x.1 ∈ S)) :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)),
      (∀ z, e z = Ψ z.1) ∧
      (ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target) ∧
      p ∈ e.source ∧ e p = 0 ∧ e '' (K ∩ e.source) = S ∩ e.target := by
  refine ⟨halfPlaneChart
      (Ψ.toOpenPartialHomeomorphOfImageEq _ isOpen_setOf_zero_lt_apply_zero _ rfl) fun _ hx => hx,
    fun _ => rfl, ⟨contMDiffOn_halfPlaneChart _ _ h1.contDiffOn,
      contMDiffOn_halfPlaneChart_symm _ _ h2.contDiffOn⟩, hp, hp0, ?_⟩
  set e := halfPlaneChart
    (Ψ.toOpenPartialHomeomorphOfImageEq _ isOpen_setOf_zero_lt_apply_zero _ rfl) fun _ hx => hx
  ext y
  constructor
  · rintro ⟨x, ⟨hxK, hxs⟩, rfl⟩
    exact ⟨(hK x hxs).1 hxK, e.map_source hxs⟩
  · rintro ⟨hyS, hyT⟩
    have hs : e.symm y ∈ e.source := e.map_target hyT
    refine ⟨e.symm y, ⟨(hK _ hs).2 ?_, hs⟩, e.right_inv hyT⟩
    have h3 : Ψ (e.symm y).1 = y := e.right_inv hyT
    rw [h3]
    exact hyS

/-- The affine change of coordinates `(x₀, x₁) ↦ (x₁ - b, x₀ - a)` of the plane: it puts the
point `(a, b)` at the origin and the line `x₀ = a` on the first coordinate axis. -/
noncomputable def swapSub (a b : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 1 - b, x 0 - a]
  invFun y := !₂[y 1 + a, y 0 + b]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The affine change of coordinates `swapSub a b` is smooth. -/
theorem contDiff_swapSub (a b : ℝ) : ContDiff ℝ ∞ (swapSub a b) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 - b
    fun_prop
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 - a
    fun_prop

/-- The inverse of the affine change of coordinates `swapSub a b` is smooth. -/
theorem contDiff_swapSub_symm (a b : ℝ) : ContDiff ℝ ∞ (swapSub a b).symm := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 1 + a
    fun_prop
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 0 + b
    fun_prop

/-- The affine change of coordinates `swapSub a b` sends exactly the point `(a, b)` to the
origin. -/
theorem swapSub_eq_zero_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    swapSub a b x = 0 ↔ x 0 = a ∧ x 1 = b := by
  constructor
  · intro h
    have h0 : x 1 - b = 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
    have h1 : x 0 - a = 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · show x 1 - b = 0
      rw [h1, sub_self]
    · show x 0 - a = 0
      rw [h0, sub_self]

end PlaneHomeomorph

section Graph

/-- The point of the plane whose coordinate of index `c` is `s` and whose other coordinate is
`t`. -/
noncomputable def pointOf (c : Fin 2) (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if c = 0 then !₂[s, t] else !₂[t, s]

@[simp]
theorem pointOf_apply_self (c : Fin 2) (s t : ℝ) : pointOf c s t c = s := by
  fin_cases c <;> simp [pointOf]

@[simp]
theorem pointOf_apply_other (c : Fin 2) (s t : ℝ) : pointOf c s t (1 - c) = t := by
  fin_cases c <;> simp [pointOf]

@[simp]
theorem pointOf_eta (c : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    pointOf c (x c) (x (1 - c)) = x := by
  ext i
  fin_cases c <;> fin_cases i <;> simp [pointOf]

variable (c : Fin 2) (g : ℝ → ℝ) (a : ℝ) {W : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}

/-- The shear `x ↦ (x c - a, x (1 - c) - g (x c))` is smooth where `g` is. -/
theorem contDiffOn_graphShear (hg : ContDiffOn ℝ ∞ g W) (hUW : ∀ x ∈ U, x c ∈ W) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[x c - a, x (1 - c) - g (x c)] : EuclideanSpace ℝ (Fin 2))) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => g (x c)) U :=
    hg.comp (by fun_prop) hUW
  refine contDiffOn_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x c - a) U
    fun_prop
  · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x (1 - c) - g (x c)) U
    exact (by fun_prop : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x (1 - c)) U).sub h1

/-- The inverse shear `y ↦` the point with coordinates `y 0 + a` and `y 1 + g (y 0 + a)` is
smooth where `g` is. -/
theorem contDiffOn_graphShear_symm (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) =>
      pointOf c (y 0 + a) (y 1 + g (y 0 + a))) {y | y 0 + a ∈ W} := by
  have h1 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => g (y 0 + a))
      {y | y 0 + a ∈ W} := hg.comp (by fun_prop) fun y hy => hy
  have h2 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y 1 + g (y 0 + a))
      {y | y 0 + a ∈ W} :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y 1) _).add h1
  have h3 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y 0 + a) {y | y 0 + a ∈ W} := by
    fun_prop
  refine contDiffOn_piLp' 2 fun i => ?_
  fin_cases c <;> fin_cases i
  · exact h3
  · exact h2
  · exact h2
  · exact h3

/-- The shear of the plane that straightens a graph: for a function `g` on an open set `W` of
the line and an open subset `U` of the plane on which the coordinate of index `c` lies in `W`,
the local homeomorphism `x ↦ (x c - a, x (1 - c) - g (x c))` with domain `U`.  It carries the
part in `U` of the graph `x (1 - c) = g (x c)` to the first coordinate axis. -/
noncomputable def graphChart (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (hU : IsOpen U)
    (hUW : ∀ x ∈ U, x c ∈ W) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun x := !₂[x c - a, x (1 - c) - g (x c)]
  invFun y := pointOf c (y 0 + a) (y 1 + g (y 0 + a))
  source := U
  target := {y | y 0 + a ∈ W} ∩
    (fun y : EuclideanSpace ℝ (Fin 2) => pointOf c (y 0 + a) (y 1 + g (y 0 + a))) ⁻¹' U
  map_source' x hx := by
    refine ⟨by simpa using hUW x hx, ?_⟩
    simpa using hx
  map_target' y hy := hy.2
  left_inv' x hx := by simp
  right_inv' y hy := by
    ext i
    fin_cases i <;> simp
  open_source := hU
  open_target := (contDiffOn_graphShear_symm c g a hg).continuousOn.isOpen_inter_preimage
    (hW.preimage (by fun_prop)) hU
  continuousOn_toFun := (contDiffOn_graphShear c g a hg hUW).continuousOn
  continuousOn_invFun := (contDiffOn_graphShear_symm c g a hg).continuousOn.mono
    inter_subset_left

variable (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (hU : IsOpen U) (hUW : ∀ x ∈ U, x c ∈ W)

@[simp]
theorem graphChart_apply (x : EuclideanSpace ℝ (Fin 2)) :
    graphChart c g a hW hg hU hUW x = !₂[x c - a, x (1 - c) - g (x c)] :=
  rfl

@[simp]
theorem graphChart_source : (graphChart c g a hW hg hU hUW).source = U :=
  rfl

/-- The shear that straightens a graph is smooth. -/
theorem contDiffOn_graphChart :
    ContDiffOn ℝ ∞ (graphChart c g a hW hg hU hUW) (graphChart c g a hW hg hU hUW).source :=
  contDiffOn_graphShear c g a hg hUW

/-- The inverse of the shear that straightens a graph is smooth. -/
theorem contDiffOn_graphChart_symm :
    ContDiffOn ℝ ∞ (graphChart c g a hW hg hU hUW).symm
      (graphChart c g a hW hg hU hUW).target :=
  (contDiffOn_graphShear_symm c g a hg).mono inter_subset_left

/-- The shear that straightens the graph of `g` carries the part of the graph in its domain to
the first coordinate axis. -/
theorem graphChart_image_graph :
    graphChart c g a hW hg hU hUW '' ({x | x (1 - c) = g (x c)} ∩ U) =
      {y | y 1 = 0} ∩ (graphChart c g a hW hg hU hUW).target := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxU⟩, rfl⟩
    refine ⟨?_, (graphChart c g a hW hg hU hUW).map_source hxU⟩
    have hx' : x (1 - c) = g (x c) := hx
    simp [hx']
  · rintro ⟨hy, hyT⟩
    have hy' : y 1 = 0 := hy
    refine ⟨(graphChart c g a hW hg hU hUW).symm y, ⟨?_, (graphChart c g a hW hg hU hUW).map_target hyT⟩,
      (graphChart c g a hW hg hU hUW).right_inv hyT⟩
    show pointOf c (y 0 + a) (y 1 + g (y 0 + a)) (1 - c) =
      g (pointOf c (y 0 + a) (y 1 + g (y 0 + a)) c)
    simp [hy']

end Graph

section Boundary

/-- The retraction of the plane onto the closed half-plane fixes the points with nonnegative
first coordinate. -/
theorem coe_symm_of_nonneg {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0) :
    ((𝓡∂ 2).symm y).1 = y :=
  (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hy)

/-- A point lies on the boundary of the closed half-plane exactly when its first coordinate
vanishes. -/
theorem isBoundaryPoint_halfSpace_iff (x : EuclideanHalfSpace 2) :
    (𝓡∂ 2).IsBoundaryPoint x ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [extChartAt, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
    OpenPartialHomeomorph.extend, PartialEquiv.coe_trans, ModelWithCorners.toPartialEquiv_coe,
    Function.comp_apply, modelWithCornersEuclideanHalfSpace_toFun, Set.mem_ofPred_eq]
  exact eq_comm

end Boundary

end SurfaceDiagram

end Skein
