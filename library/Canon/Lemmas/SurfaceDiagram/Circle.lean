/-
A round circle in the closed half-plane: a smooth arc near each point, a contractible curve.
-/
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A round circle in the closed half-plane

The closed half-plane `EuclideanHalfSpace 2` is a surface with boundary, and the round circle of
radius `1` about the point `(2, a)` is a simple closed curve in its interior.  This file shows
that the circle is a smooth arc near each of its points, that it is the image of an embedding of
the circle, and that it is a contractible curve.

## Main definitions and results

* `Skein.SurfaceDiagram.Circle.circle a`: the circle, and `isArcAt_circle`: it is an arc near
  each of its points.
* `Skein.SurfaceDiagram.Circle.loop a`: the circle as a map of the unit circle, with
  `range_loop`.
* `Skein.SurfaceDiagram.Circle.isContractibleCurve_circle`: the circle is a contractible curve.
* `Skein.SurfaceDiagram.Circle.connectedComponentIn_circle`: the circle is connected.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SurfaceDiagram.Circle

/-! ### The chart around a point of the circle -/

/-- An identity used to recover the distance to the tangent line of the circle. -/
theorem sqrt_aux {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (ξ η : ℝ) (hn : 0 < α * ξ + β * η) :
    √(ξ ^ 2 + η ^ 2 - 1 + 1 - (-β * ξ + α * η) ^ 2) = α * ξ + β * η := by
  have h1 : ξ ^ 2 + η ^ 2 - 1 + 1 - (-β * ξ + α * η) ^ 2 = (α * ξ + β * η) ^ 2 := by
    linear_combination (-(ξ ^ 2 + η ^ 2)) * h
  rw [h1, Real.sqrt_sq hn.le]

/-- Coordinates of the plane adapted to the circle of radius `1` about `(2, a)` near its point
`(2 + α, a + β)`: the first coordinate of a point `x` is its component along the tangent of the
circle at that point, the second is the square of its distance to the centre minus `1`.  They
are defined on the part of the open half-plane on the side of the centre where the point
lies. -/
def arcChart (a α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun x := !₂[-β * (x 0 - 2) + α * (x 1 - a), (x 0 - 2) ^ 2 + (x 1 - a) ^ 2 - 1]
  invFun y := !₂[2 + α * √(y 1 + 1 - y 0 ^ 2) - β * y 0, a + β * √(y 1 + 1 - y 0 ^ 2) + α * y 0]
  source := {x | 0 < α * (x 0 - 2) + β * (x 1 - a) ∧ 0 < x 0}
  target := {y | 0 < y 1 + 1 - y 0 ^ 2 ∧ 0 < 2 + α * √(y 1 + 1 - y 0 ^ 2) - β * y 0}
  map_source' x hx := by
    obtain ⟨hn, h0⟩ := hx
    have hs := sqrt_aux h (x 0 - 2) (x 1 - a) hn
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hs ⊢
    constructor
    · have h1 : (x 0 - 2) ^ 2 + (x 1 - a) ^ 2 - 1 + 1 - (-β * (x 0 - 2) + α * (x 1 - a)) ^ 2 =
          (α * (x 0 - 2) + β * (x 1 - a)) ^ 2 := by
        linear_combination (-((x 0 - 2) ^ 2 + (x 1 - a) ^ 2)) * h
      rw [h1]
      positivity
    · rw [hs]
      have h2 : 2 + α * (α * (x 0 - 2) + β * (x 1 - a)) -
          β * (-β * (x 0 - 2) + α * (x 1 - a)) = x 0 := by
        linear_combination (x 0 - 2) * h
      rw [h2]
      exact h0
  map_target' y hy := by
    obtain ⟨hr, h0⟩ := hy
    have hpos := Real.sqrt_pos.2 hr
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, h0⟩
    have h2 : α * (2 + α * √(y 1 + 1 - y 0 ^ 2) - β * y 0 - 2) +
        β * (a + β * √(y 1 + 1 - y 0 ^ 2) + α * y 0 - a) = √(y 1 + 1 - y 0 ^ 2) := by
      linear_combination √(y 1 + 1 - y 0 ^ 2) * h
    rw [h2]
    exact hpos
  left_inv' x hx := by
    obtain ⟨hn, -⟩ := hx
    have hs := sqrt_aux h (x 0 - 2) (x 1 - a) hn
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
      rw [hs]
      linear_combination (x 0 - 2) * h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      rw [hs]
      linear_combination (x 1 - a) * h
  right_inv' y hy := by
    obtain ⟨hr, -⟩ := hy
    have hsq := Real.sq_sqrt hr.le
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
      linear_combination y 0 * h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      linear_combination (√(y 1 + 1 - y 0 ^ 2) ^ 2 + y 0 ^ 2) * h + hsq
  open_source := (isOpen_lt continuous_const (by fun_prop)).and
    (isOpen_lt continuous_const (by fun_prop))
  open_target := (isOpen_lt continuous_const (by fun_prop)).and
    (isOpen_lt continuous_const (by fun_prop))
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := Continuous.continuousOn (by fun_prop)

variable (a α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)

/-- The value of the adapted coordinates at a point of the plane. -/
theorem arcChart_apply (x : EuclideanSpace ℝ (Fin 2)) :
    arcChart a α β h x =
      !₂[-β * (x 0 - 2) + α * (x 1 - a), (x 0 - 2) ^ 2 + (x 1 - a) ^ 2 - 1] :=
  rfl

/-- The first adapted coordinate: the component along the tangent of the circle. -/
theorem arcChart_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    arcChart a α β h x 0 = -β * (x 0 - 2) + α * (x 1 - a) :=
  rfl

/-- The second adapted coordinate: the squared distance to the centre, minus `1`. -/
theorem arcChart_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    arcChart a α β h x 1 = (x 0 - 2) ^ 2 + (x 1 - a) ^ 2 - 1 :=
  rfl

/-- The point of the plane with given adapted coordinates. -/
theorem arcChart_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    (arcChart a α β h).symm y =
      !₂[2 + α * √(y 1 + 1 - y 0 ^ 2) - β * y 0, a + β * √(y 1 + 1 - y 0 ^ 2) + α * y 0] :=
  rfl

/-- The domain of the adapted coordinates: the points of the open half-plane on the chosen
side of the centre of the circle. -/
theorem arcChart_source :
    (arcChart a α β h).source = {x | 0 < α * (x 0 - 2) + β * (x 1 - a) ∧ 0 < x 0} :=
  rfl

/-- The range of the adapted coordinates. -/
theorem arcChart_target :
    (arcChart a α β h).target =
      {y | 0 < y 1 + 1 - y 0 ^ 2 ∧ 0 < 2 + α * √(y 1 + 1 - y 0 ^ 2) - β * y 0} :=
  rfl

/-- The coordinates adapted to the circle are smooth. -/
theorem contDiff_arcChart : ContDiff ℝ ∞ (arcChart a α β h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => -β * (x 0 - 2) + α * (x 1 - a)
    fun_prop
  · change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (x 0 - 2) ^ 2 + (x 1 - a) ^ 2 - 1
    fun_prop

/-- The inverse of the coordinates adapted to the circle is smooth. -/
theorem contDiffOn_arcChart_symm :
    ContDiffOn ℝ ∞ (arcChart a α β h).symm (arcChart a α β h).target := by
  have hsq : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => √(y 1 + 1 - y 0 ^ 2))
      (arcChart a α β h).target :=
    ContDiffOn.sqrt (by fun_prop) fun y hy => hy.1.ne'
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) =>
      2 + α * √(y 1 + 1 - y 0 ^ 2) - β * y 0) _
    fun_prop
  · change ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) =>
      a + β * √(y 1 + 1 - y 0 ^ 2) + α * y 0) _
    fun_prop

/-! ### The circle -/

/-- The round circle of radius `1` about the point `(2, a)` of the closed half-plane. -/
def circle (a : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | (x.1 0 - 2) ^ 2 + (x.1 1 - a) ^ 2 = 1}

variable {a}

/-- A point of the half-plane is on the circle when its distance to `(2, a)` is `1`. -/
theorem mem_circle_iff {x : EuclideanHalfSpace 2} :
    x ∈ circle a ↔ (x.1 0 - 2) ^ 2 + (x.1 1 - a) ^ 2 = 1 :=
  Iff.rfl

/-- The circle stays at distance at least `1` from the boundary of the half-plane. -/
theorem one_le_of_mem_circle {x : EuclideanHalfSpace 2} (hx : x ∈ circle a) : 1 ≤ x.1 0 := by
  have h1 := mem_circle_iff.1 hx
  nlinarith [sq_nonneg (x.1 1 - a), sq_nonneg (x.1 0 - 2 + 1)]

/-- The circle is an arc near each of its points. -/
theorem isArcAt_circle {p : EuclideanHalfSpace 2} (hp : p ∈ circle a) : IsArcAt (circle a) p := by
  have hc : (p.1 0 - 2) ^ 2 + (p.1 1 - a) ^ 2 = 1 := hp
  have h1 := one_le_of_mem_circle hp
  refine isArcAt_of_plane_chart (ψ := arcChart a (p.1 0 - 2) (p.1 1 - a) hc) (fun x hx => hx.2)
    (contDiff_arcChart a _ _ hc).contDiffOn (contDiffOn_arcChart_symm a _ _ hc) ?_ ?_ ?_
  · exact ⟨by nlinarith, by linarith⟩
  · ext i
    fin_cases i
    · change arcChart a _ _ hc p.1 0 = 0
      rw [arcChart_apply_zero]
      ring
    · change arcChart a _ _ hc p.1 1 = 0
      rw [arcChart_apply_one]
      linarith
  · ext y
    constructor
    · rintro ⟨x, ⟨⟨q, hq, rfl⟩, hxs⟩, rfl⟩
      refine ⟨?_, (arcChart a _ _ hc).map_source hxs⟩
      have hq' := mem_circle_iff.1 hq
      change arcChart a _ _ hc q.1 1 = 0
      rw [arcChart_apply_one]
      linarith
    · rintro ⟨hy1, hyt⟩
      have hxs := (arcChart a _ _ hc).map_target hyt
      have hx0 : 0 < (arcChart a _ _ hc).symm y 0 := hxs.2
      have hr := (arcChart a _ _ hc).right_inv hyt
      refine ⟨(arcChart a _ _ hc).symm y, ⟨⟨⟨(arcChart a _ _ hc).symm y, hx0.le⟩, ?_, rfl⟩, hxs⟩,
        hr⟩
      have h2 : arcChart a _ _ hc ((arcChart a _ _ hc).symm y) 1 = y 1 := by rw [hr]
      rw [arcChart_apply_one] at h2
      have hy1' : y 1 = 0 := hy1
      rw [mem_circle_iff]
      linarith

/-! ### The circle as a curve -/

/-- The parametrisation of the circle by the unit complex numbers. -/
def loop (a : ℝ) : C(Circle, EuclideanHalfSpace 2) where
  toFun z := ⟨!₂[2 + (z : ℂ).re, a + (z : ℂ).im], by
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at h1
    have h2 := (abs_le.1 h1).1
    simp only [Matrix.cons_val_zero]
    linarith⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The point of the circle with parameter `z`. -/
theorem loop_apply_val (a : ℝ) (z : Circle) :
    (loop a z).1 = !₂[2 + (z : ℂ).re, a + (z : ℂ).im] :=
  rfl

/-- Distinct unit complex numbers give distinct points of the circle. -/
theorem loop_injective (a : ℝ) : Function.Injective (loop a) := by
  intro z w hzw
  have h := congrArg Subtype.val hzw
  rw [loop_apply_val, loop_apply_val] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

/-- The parametrisation by the unit complex numbers covers exactly the circle. -/
theorem range_loop (a : ℝ) : range (loop a) = circle a := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rw [mem_circle_iff, loop_apply_val]
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · intro hx
    have hx' := mem_circle_iff.1 hx
    have hz : ‖(⟨x.1 0 - 2, x.1 1 - a⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only
      rw [hx', Real.sqrt_one]
    refine ⟨⟨⟨x.1 0 - 2, x.1 1 - a⟩, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
    apply Subtype.ext
    change (!₂[2 + (x.1 0 - 2), a + (x.1 1 - a)] : EuclideanSpace ℝ (Fin 2)) = x.1
    ext i
    fin_cases i <;> simp

/-- The circle is a simple closed curve of the half-plane. -/
theorem isSimpleClosedCurve_circle (a : ℝ) : Surface.IsSimpleClosedCurve (circle a) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  rw [← range_loop]
  exact Surface.isSimpleClosedCurve_range_of_injective (loop a) (loop_injective a)

/-- The circle is contractible in the half-plane. -/
theorem isContractibleCurve_circle (a : ℝ) : Surface.IsContractibleCurve (circle a) := by
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  exact (isSimpleClosedCurve_circle a).isContractibleCurve

/-- The circle is compact. -/
theorem isCompact_circle (a : ℝ) : IsCompact (circle a) := by
  rw [← range_loop]
  exact isCompact_range (loop a).continuous

/-- The circle is closed in the half-plane. -/
theorem isClosed_circle (a : ℝ) : IsClosed (circle a) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact (isCompact_circle a).isClosed

/-- The circle is connected. -/
theorem isConnected_circle (a : ℝ) : IsConnected (circle a) :=
  (isSimpleClosedCurve_circle a).isConnected

/-- Two circles whose centres are more than `2` apart are disjoint. -/
theorem disjoint_circle {a a' : ℝ} (h : 2 < |a - a'|) : Disjoint (circle a) (circle a') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 := mem_circle_iff.1 hx
  have h2 := mem_circle_iff.1 hx'
  have h3 : |x.1 1 - a| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (x.1 0 - 2)])
  have h4 : |x.1 1 - a'| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (x.1 0 - 2)])
  have h5 : |a - a'| ≤ |x.1 1 - a| + |x.1 1 - a'| := by
    have := abs_sub_le a (x.1 1) a'
    rw [abs_sub_comm a (x.1 1)] at this
    exact this
  linarith

/-- The circles about `(2, 0)` and `(2, 3)` are disjoint. -/
theorem disjoint_circle_zero_three : Disjoint (circle 0) (circle 3) :=
  disjoint_circle (by norm_num)

/-- The circle is its own connected component. -/
theorem connectedComponentIn_circle {p : EuclideanHalfSpace 2} (hp : p ∈ circle a) :
    connectedComponentIn (circle a) p = circle a :=
  (isConnected_circle a).isPreconnected.connectedComponentIn hp

/-- In the union of the two disjoint circles, the component of a point of the first circle is
the first circle. -/
theorem connectedComponentIn_twoCircles {p : EuclideanHalfSpace 2} (hp : p ∈ circle 0) :
    connectedComponentIn (circle 0 ∪ circle 3) p = circle 0 :=
  connectedComponentIn_union_left (isConnected_circle 0).isPreconnected (isClosed_circle 0)
    (isClosed_circle 3) disjoint_circle_zero_three hp

/-- The point `(3, a)` lies on the circle about `(2, a)`. -/
theorem loop_one_mem_circle (a : ℝ) : loop a 1 ∈ circle a := by
  rw [← range_loop]
  exact mem_range_self _

end Skein.SurfaceDiagram.Circle
