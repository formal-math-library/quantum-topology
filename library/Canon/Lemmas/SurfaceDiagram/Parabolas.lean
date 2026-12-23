/-
Parabola arcs in the closed half-plane as link diagrams: one arc, and two arcs that cross once.
-/
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parabola arcs in the half-plane

Explicit link diagrams on the simplest marked surface with boundary: the closed half-plane
`EuclideanHalfSpace 2`, with coordinates `x₀ ≥ 0` and `x₁`, marked at its boundary point
`(0, 5)`.

## Main definitions and results

* `Skein.SurfaceDiagram.Parabolas.arc`: the parabola arc `x₀ = 1 - (x₁ - c)²`, which joins the
  boundary points `(0, c - 1)` and `(0, c + 1)`.  It is compact (`isCompact_arc`), an arc near
  each of its points in the open half-plane (`isArcAt_arc`), and the end of an arc exactly at
  its two boundary points (`isEndAt_arc_iff`).
* `Skein.SurfaceDiagram.Parabolas.isCrossingAt_c₀`: the arcs with `c = 0` and `c = 1` cross at
  the point `c₀ = (3/4, 1/2)`, and the two corners `m₀` outside both parabolas and inside both
  are one of the two pairs of opposite corners there.
* `Skein.SurfaceDiagram.Parabolas.oneArc`: the arc with `c = 0` as a link diagram; it has no
  crossing (`crossings_oneArc`).
* `Skein.SurfaceDiagram.Parabolas.twoArcs`: the two arcs as a link diagram whose only crossing
  is `c₀`, marked by `m₀` (`crossings_twoArcs`, `twoArcs_mark_c₀`).

* `Skein.SurfaceDiagram.Parabolas.symm_image_sector`: in any plane coordinates centred at the
  crossing in which the two arcs are the axes, the marked pair of corners is the region `marked`
  on the same side of both parabolas, throughout the quadrants of the disc of radius `2` that it
  occupies near the crossing.
* `Skein.SurfaceDiagram.Parabolas.not_isContractibleCurve_of_subset_arc`: an arc contains no
  closed curve.

All changes of coordinates are explicit: polynomial diffeomorphisms of the plane at the points
of the open half-plane, and a map with a square root at the ends.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram.Parabolas

/-! ### The changes of coordinates -/

/-- The polynomial change of coordinates of the plane that straightens the parabola
`x₀ = 1 - (x₁ - c)²` to the first coordinate axis and puts its point of height `s` at the
origin: `(x₀, x₁) ↦ (x₁ - s, x₀ + (x₁ - c)² - 1)`. -/
def arcMap (c s : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 1 - s, x 0 + (x 1 - c) ^ 2 - 1]
  invFun y := !₂[y 1 - (y 0 + s - c) ^ 2 + 1, y 0 + s]
  left_inv x := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  right_inv y := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The straightening map of a parabola is smooth. -/
theorem contDiff_arcMap (c s : ℝ) : ContDiff ℝ ∞ (arcMap c s) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 - s
    fun_prop
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 + (x 1 - c) ^ 2 - 1
    fun_prop

/-- The inverse of the straightening map of a parabola is smooth. -/
theorem contDiff_arcMap_symm (c s : ℝ) : ContDiff ℝ ∞ (arcMap c s).symm := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 1 - (y 0 + s - c) ^ 2 + 1
    fun_prop
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 0 + s
    fun_prop

/-- The polynomial change of coordinates of the plane that straightens the parabolas
`x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 1)²` to the two coordinate axes:
`(x₀, x₁) ↦ (x₀ + x₁² - 1, x₀ + (x₁ - 1)² - 1)`. -/
def crossMap : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0 + x 1 ^ 2 - 1, x 0 + (x 1 - 1) ^ 2 - 1]
  invFun w := !₂[w 0 + 1 - ((w 0 - w 1 + 1) / 2) ^ 2, (w 0 - w 1 + 1) / 2]
  left_inv x := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
  right_inv w := by
    ext i
    fin_cases i
    · simp
    · simp
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The straightening map of the two parabolas is smooth. -/
theorem contDiff_crossMap : ContDiff ℝ ∞ crossMap := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 + x 1 ^ 2 - 1
    fun_prop
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 + (x 1 - 1) ^ 2 - 1
    fun_prop

/-- The inverse of the straightening map of the two parabolas is smooth. -/
theorem contDiff_crossMap_symm : ContDiff ℝ ∞ crossMap.symm := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      w 0 + 1 - ((w 0 - w 1 + 1) / 2) ^ 2
    fun_prop
  · show ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => (w 0 - w 1 + 1) / 2
    fun_prop

/-- Near an end of the parabola `x₀ = 1 - (x₁ - c)²`, on the side of its axis given by the sign
`σ`, the coordinates `(x₀, x₁) ↦ (x₀, x₀ + (x₁ - c)² - 1)` of the plane, which keep the first
coordinate and straighten the parabola to the first coordinate axis. -/
def endMap (c σ : ℝ) (hσ : σ ^ 2 = 1) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun x := !₂[x 0, x 0 + (x 1 - c) ^ 2 - 1]
  invFun z := !₂[z 0, c + σ * Real.sqrt (1 + z 1 - z 0)]
  source := {x | 0 < σ * (x 1 - c)}
  target := {z | 0 < 1 + z 1 - z 0}
  map_source' x hx := by
    have hx' : 0 < σ * (x 1 - c) := hx
    have h1 : (σ * (x 1 - c)) ^ 2 = (x 1 - c) ^ 2 := by rw [mul_pow, hσ, one_mul]
    have h2 : 0 < (σ * (x 1 - c)) ^ 2 := by positivity
    show 0 < 1 + (x 0 + (x 1 - c) ^ 2 - 1) - x 0
    linarith
  map_target' z hz := by
    have hz' : 0 < 1 + z 1 - z 0 := hz
    show 0 < σ * (c + σ * Real.sqrt (1 + z 1 - z 0) - c)
    have h1 : σ * (c + σ * Real.sqrt (1 + z 1 - z 0) - c) =
        σ ^ 2 * Real.sqrt (1 + z 1 - z 0) := by
      ring
    rw [h1, hσ, one_mul]
    exact Real.sqrt_pos.2 hz'
  left_inv' x hx := by
    have hx' : 0 < σ * (x 1 - c) := hx
    have h1 : (x 1 - c) ^ 2 = (σ * (x 1 - c)) ^ 2 := by rw [mul_pow, hσ, one_mul]
    ext i
    fin_cases i
    · rfl
    · show c + σ * Real.sqrt (1 + (x 0 + (x 1 - c) ^ 2 - 1) - x 0) = x 1
      have h2 : 1 + (x 0 + (x 1 - c) ^ 2 - 1) - x 0 = (σ * (x 1 - c)) ^ 2 := by
        rw [← h1]
        ring
      rw [h2, Real.sqrt_sq hx'.le, ← mul_assoc, ← pow_two, hσ]
      ring
  right_inv' z hz := by
    have hz' : 0 < 1 + z 1 - z 0 := hz
    ext i
    fin_cases i
    · rfl
    · show z 0 + (c + σ * Real.sqrt (1 + z 1 - z 0) - c) ^ 2 - 1 = z 1
      have h2 : c + σ * Real.sqrt (1 + z 1 - z 0) - c = σ * Real.sqrt (1 + z 1 - z 0) := by ring
      rw [h2, mul_pow, hσ, one_mul, Real.sq_sqrt hz'.le]
      ring
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

/-- The coordinates near an end of a parabola keep the first coordinate. -/
theorem endMap_apply_zero (c σ : ℝ) (hσ : σ ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    endMap c σ hσ x 0 = x 0 := rfl

/-- The coordinates near an end of a parabola are smooth. -/
theorem contDiffOn_endMap (c σ : ℝ) (hσ : σ ^ 2 = 1) :
    ContDiffOn ℝ ∞ (endMap c σ hσ) (endMap c σ hσ).source := by
  refine contDiffOn_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) _
    fun_prop
  · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + (x 1 - c) ^ 2 - 1) _
    fun_prop

/-- The inverse of the coordinates near an end of a parabola is smooth. -/
theorem contDiffOn_endMap_symm (c σ : ℝ) (hσ : σ ^ 2 = 1) :
    ContDiffOn ℝ ∞ (endMap c σ hσ).symm (endMap c σ hσ).target := by
  refine contDiffOn_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => z 0) _
    fun_prop
  · show ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 2) => c + σ * Real.sqrt (1 + z 1 - z 0))
      {z : EuclideanSpace ℝ (Fin 2) | 0 < 1 + z 1 - z 0}
    have h1 : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => 1 + z 1 - z 0)
        {z : EuclideanSpace ℝ (Fin 2) | 0 < 1 + z 1 - z 0} := by fun_prop
    have h2 := h1.sqrt fun z hz => ne_of_gt hz
    exact contDiffOn_const.add (contDiffOn_const.mul h2)

/-! ### Points of the half-plane and the marked point -/

/-- The point of the closed half-plane with coordinates `(a, b)`, where `0 ≤ a`. -/
def pt (a b : ℝ) (ha : 0 ≤ a) : EuclideanHalfSpace 2 := ⟨!₂[a, b], ha⟩

/-- The first coordinate of the point `(a, b)`. -/
@[simp] theorem pt_coe_zero (a b : ℝ) (ha : 0 ≤ a) : (pt a b ha).1 0 = a := rfl

/-- The second coordinate of the point `(a, b)`. -/
@[simp] theorem pt_coe_one (a b : ℝ) (ha : 0 ≤ a) : (pt a b ha).1 1 = b := rfl

/-- A point of the closed half-plane is determined by its two coordinates. -/
theorem eq_pt (x : EuclideanHalfSpace 2) {a b : ℝ} (ha : 0 ≤ a) (h0 : x.1 0 = a)
    (h1 : x.1 1 = b) : x = pt a b ha := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The marked point `(0, 5)` on the boundary of the half-plane. -/
def b₀ : EuclideanHalfSpace 2 := pt 0 5 le_rfl

/-- The set of marked points: the single boundary point `(0, 5)`. -/
def B₀ : Set (EuclideanHalfSpace 2) := {b₀}

/-- The marked point lies on the boundary of the half-plane. -/
theorem isBoundaryPoint_b₀ : (𝓡∂ 2).IsBoundaryPoint b₀ :=
  (isBoundaryPoint_halfSpace_iff b₀).2 rfl

/-- The boundary of the closed half-plane is connected: the marked point lies in the boundary
component of every boundary point. -/
theorem b₀_mem_connectedComponentIn_boundary {p : EuclideanHalfSpace 2}
    (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    b₀ ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p :=
  mem_connectedComponentIn_boundary_halfSpace hp isBoundaryPoint_b₀

/-! ### One parabola arc -/

/-- The parabola arc `x₀ = 1 - (x₁ - c)²` in the closed half-plane; its ends are the boundary
points `(0, c - 1)` and `(0, c + 1)`. -/
def arc (c : ℝ) : Set (EuclideanHalfSpace 2) := {x | x.1 0 = 1 - (x.1 1 - c) ^ 2}

/-- The parabola arc is compact. -/
theorem isCompact_arc (c : ℝ) : IsCompact (arc c) := by
  have hcont : Continuous fun t : ℝ =>
      (𝓡∂ 2).symm (!₂[1 - (t - c) ^ 2, t] : EuclideanSpace ℝ (Fin 2)) :=
    (𝓡∂ 2).continuous_symm.comp (by fun_prop)
  have himg : arc c = (fun t : ℝ =>
      (𝓡∂ 2).symm (!₂[1 - (t - c) ^ 2, t] : EuclideanSpace ℝ (Fin 2))) ''
        Set.Icc (c - 1) (c + 1) := by
    ext x
    constructor
    · intro hx
      have hx' : x.1 0 = 1 - (x.1 1 - c) ^ 2 := hx
      have h0 : (0 : ℝ) ≤ x.1 0 := x.2
      refine ⟨x.1 1, ⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · nlinarith
      · apply Subtype.ext
        rw [coe_symm_of_nonneg (by show (0 : ℝ) ≤ 1 - (x.1 1 - c) ^ 2; linarith)]
        ext i
        fin_cases i
        · exact hx'.symm
        · rfl
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have h0 : (0 : ℝ) ≤ 1 - (t - c) ^ 2 := by nlinarith
      show ((𝓡∂ 2).symm (!₂[1 - (t - c) ^ 2, t] : EuclideanSpace ℝ (Fin 2))).1 0 =
        1 - (((𝓡∂ 2).symm (!₂[1 - (t - c) ^ 2, t] : EuclideanSpace ℝ (Fin 2))).1 1 - c) ^ 2
      rw [coe_symm_of_nonneg (by exact h0)]
      rfl
  rw [himg]
  exact isCompact_Icc.image hcont

/-- The parabola arc is a closed subset of the half-plane. -/
theorem isClosed_arc (c : ℝ) : IsClosed (arc c) := by
  have h : IsClosed {y : EuclideanSpace ℝ (Fin 2) | y 0 = 1 - (y 1 - c) ^ 2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact h.preimage continuous_subtype_val

/-- Near each of its points in the open half-plane the parabola arc is an arc. -/
theorem isArcAt_arc {c : ℝ} {p : EuclideanHalfSpace 2} (hp : p ∈ arc c) (h0 : 0 < p.1 0) :
    IsArcAt (arc c) p := by
  have hp' : p.1 0 = 1 - (p.1 1 - c) ^ 2 := hp
  refine isArcAt_of_plane_homeomorph (contDiff_arcMap c (p.1 1)) (contDiff_arcMap_symm c _) h0
    ?_ fun x _ => ?_
  · show (!₂[p.1 1 - p.1 1, p.1 0 + (p.1 1 - c) ^ 2 - 1] : EuclideanSpace ℝ (Fin 2)) = 0
    ext i
    fin_cases i
    · simp
    · simp [hp']
  · show x.1 0 = 1 - (x.1 1 - c) ^ 2 ↔ x.1 0 + (x.1 1 - c) ^ 2 - 1 = 0
    constructor <;> intro h <;> linarith

/-- At its boundary point `(0, c + σ)`, where `σ = ± 1`, the parabola arc is the end of an
arc. -/
theorem isEndAt_arc (c σ : ℝ) (hσ : σ ^ 2 = 1) : IsEndAt (arc c) (pt 0 (c + σ) le_rfl) := by
  refine isEndAt_of_boundary_chart (fun y _ => endMap_apply_zero c σ hσ y)
    (contDiffOn_endMap c σ hσ) (contDiffOn_endMap_symm c σ hσ) ?_ ?_ fun x _ => ?_
  · show 0 < σ * (c + σ - c)
    have h : σ * (c + σ - c) = σ ^ 2 := by ring
    rw [h, hσ]
    exact one_pos
  · show (!₂[(0 : ℝ), 0 + (c + σ - c) ^ 2 - 1] : EuclideanSpace ℝ (Fin 2)) = 0
    have h : (0 : ℝ) + (c + σ - c) ^ 2 - 1 = 0 := by
      have h' : (c + σ - c) ^ 2 = σ ^ 2 := by ring
      rw [h', hσ]
      ring
    rw [h]
    ext i
    fin_cases i
    · rfl
    · rfl
  · show x.1 0 = 1 - (x.1 1 - c) ^ 2 ↔ x.1 0 + (x.1 1 - c) ^ 2 - 1 = 0
    constructor <;> intro h <;> linarith

/-- The points of the parabola arc on the boundary of the half-plane are `(0, c + 1)` and
`(0, c - 1)`. -/
theorem eq_pt_of_mem_arc {c : ℝ} {p : EuclideanHalfSpace 2} (hp : p ∈ arc c) (h0 : p.1 0 = 0) :
    p = pt 0 (c + 1) le_rfl ∨ p = pt 0 (c + -1) le_rfl := by
  have hp' : p.1 0 = 1 - (p.1 1 - c) ^ 2 := hp
  have h1 : (p.1 1 - c) ^ 2 = 1 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm) with h2 | h2
  · exact Or.inl (eq_pt p le_rfl h0 (by linarith))
  · exact Or.inr (eq_pt p le_rfl h0 (by linarith))

/-- Near each of its points the parabola arc is an arc or the end of an arc. -/
theorem isArcAt_or_isEndAt_arc {c : ℝ} {p : EuclideanHalfSpace 2} (hp : p ∈ arc c) :
    IsArcAt (arc c) p ∨ IsEndAt (arc c) p := by
  rcases (p.2 : (0 : ℝ) ≤ p.1 0).lt_or_eq with h | h
  · exact Or.inl (isArcAt_arc hp h)
  · right
    rcases eq_pt_of_mem_arc hp h.symm with hpt | hpt
    · rw [hpt]
      exact isEndAt_arc c 1 (by norm_num)
    · rw [hpt]
      exact isEndAt_arc c (-1) (by norm_num)

/-- The parabola arc ends exactly at its two points on the boundary of the half-plane,
`(0, c + 1)` and `(0, c - 1)`. -/
theorem isEndAt_arc_iff {c : ℝ} {p : EuclideanHalfSpace 2} :
    IsEndAt (arc c) p ↔ p = pt 0 (c + 1) le_rfl ∨ p = pt 0 (c + -1) le_rfl := by
  constructor
  · intro h
    exact eq_pt_of_mem_arc h.mem
      ((isBoundaryPoint_halfSpace_iff p).1 (isBoundaryPoint_of_isEndAt h))
  · rintro (rfl | rfl)
    · exact isEndAt_arc c 1 (by norm_num)
    · exact isEndAt_arc c (-1) (by norm_num)

/-- The marked point `(0, 5)` is not on the parabola arc `x₀ = 1 - (x₁ - c)²` unless
`(5 - c)² = 1`. -/
theorem b₀_notMem_arc {c : ℝ} (hc : (5 - c) ^ 2 ≠ 1) : b₀ ∉ arc c := by
  intro h
  have h' : (0 : ℝ) = 1 - (5 - c) ^ 2 := h
  exact hc (by linarith)

/-! ### Two crossing parabola arcs -/

/-- The point `(3/4, 1/2)`, where the parabola arcs `x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 1)²`
cross. -/
def c₀ : EuclideanHalfSpace 2 := pt (3 / 4) (1 / 2) (by norm_num)

/-- The crossing point lies on the first parabola arc. -/
theorem c₀_mem_arc_zero : c₀ ∈ arc 0 := by
  show (3 / 4 : ℝ) = 1 - (1 / 2 - 0) ^ 2
  norm_num

/-- The crossing point lies on the second parabola arc. -/
theorem c₀_mem_arc_one : c₀ ∈ arc 1 := by
  show (3 / 4 : ℝ) = 1 - (1 / 2 - 1) ^ 2
  norm_num

/-- The two parabola arcs meet in the crossing point only. -/
theorem eq_c₀_of_mem_arc {x : EuclideanHalfSpace 2} (h0 : x ∈ arc 0) (h1 : x ∈ arc 1) :
    x = c₀ := by
  have h0' : x.1 0 = 1 - (x.1 1 - 0) ^ 2 := h0
  have h1' : x.1 0 = 1 - (x.1 1 - 1) ^ 2 := h1
  have hx1 : x.1 1 = 1 / 2 := by nlinarith
  refine eq_pt x _ ?_ hx1
  rw [h0', hx1]
  norm_num

/-- The two opposite corners at the crossing point that lie outside both parabolas and inside
both, as a germ of a subset of the half-plane: the points at which `x₀ + x₁² - 1` and
`x₀ + (x₁ - 1)² - 1` are both positive or both negative. -/
def m₀ : Filter.Germ (𝓝 c₀) Prop :=
  ((fun q : EuclideanHalfSpace 2 =>
    0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) :
    EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 c₀) Prop)

/-- The union of the two parabola arcs has a transverse crossing at `(3/4, 1/2)`, and the two
corners outside both parabolas and inside both are one of its two pairs of opposite corners. -/
theorem isCrossingAt_c₀ : IsCrossingAt (arc 0 ∪ arc 1) c₀ m₀ := by
  refine isCrossingAt_of_plane_homeomorph contDiff_crossMap contDiff_crossMap_symm ?_ ?_
    fun x _ => ?_
  · show (0 : ℝ) < 3 / 4
    norm_num
  · show (!₂[(3 / 4 : ℝ) + (1 / 2) ^ 2 - 1, 3 / 4 + (1 / 2 - 1) ^ 2 - 1] :
      EuclideanSpace ℝ (Fin 2)) = 0
    ext i
    fin_cases i
    · show (3 / 4 : ℝ) + (1 / 2) ^ 2 - 1 = 0
      norm_num
    · show (3 / 4 : ℝ) + (1 / 2 - 1) ^ 2 - 1 = 0
      norm_num
  · show (x.1 0 = 1 - (x.1 1 - 0) ^ 2 ∨ x.1 0 = 1 - (x.1 1 - 1) ^ 2) ↔
      (x.1 0 + x.1 1 ^ 2 - 1 = 0 ∨ x.1 0 + (x.1 1 - 1) ^ 2 - 1 = 0)
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [h]; ring)
      · exact Or.inr (by rw [h]; ring)
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

/-- Near a point of one parabola arc that is not on a second one, the union of the two is an
arc or the end of an arc. -/
theorem isArcAt_or_isEndAt_union {c c' : ℝ} {p : EuclideanHalfSpace 2} (hp : p ∈ arc c)
    (hp' : p ∉ arc c') : IsArcAt (arc c ∪ arc c') p ∨ IsEndAt (arc c ∪ arc c') p := by
  have hs : IsOpen (arc c')ᶜ := (isClosed_arc c').isOpen_compl
  have hK : (arc c ∪ arc c') ∩ (arc c')ᶜ = arc c ∩ (arc c')ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  rcases isArcAt_or_isEndAt_arc hp with h | h
  · exact Or.inl ((isArcAt_congr hs hp' hK).2 h)
  · exact Or.inr ((isEndAt_congr hs hp' hK).2 h)

/-- Near each of its points other than the crossing point, the union of the two parabola arcs is
an arc or the end of an arc. -/
theorem isArcAt_or_isEndAt_of_ne_c₀ {p : EuclideanHalfSpace 2} (hp : p ∈ arc 0 ∪ arc 1)
    (hne : p ≠ c₀) : IsArcAt (arc 0 ∪ arc 1) p ∨ IsEndAt (arc 0 ∪ arc 1) p := by
  rcases hp with h0 | h1
  · exact isArcAt_or_isEndAt_union h0 fun h1 => hne (eq_c₀_of_mem_arc h0 h1)
  · rw [Set.union_comm]
    exact isArcAt_or_isEndAt_union h1 fun h0 => hne (eq_c₀_of_mem_arc h0 h1)

/-! ### The two diagrams -/

/-- The parabola arc `x₀ = 1 - x₁²` as a link diagram on the half-plane marked at `(0, 5)`: one
arc from the boundary to the boundary, without crossings. -/
def oneArc : SurfaceDiagram B₀ where
  carrier := arc 0
  mark p := ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := isCompact_arc 0
  local_model _ hp := (isArcAt_or_isEndAt_arc hp).elim Or.inl fun h => Or.inr (Or.inr h)
  mark_eq _ _ := rfl
  end_mem p hp hb := by
    refine ⟨fun h => ?_, b₀, rfl, b₀_mem_connectedComponentIn_boundary hb⟩
    have h' : p = b₀ := h
    rw [h'] at hp
    exact b₀_notMem_arc (by norm_num) hp

/-- The curve of the one-arc diagram is the parabola arc `x₀ = 1 - x₁²`. -/
@[simp] theorem oneArc_carrier : oneArc.carrier = arc 0 := rfl

/-- The one-arc diagram has no marked corner. -/
@[simp] theorem oneArc_mark (p : EuclideanHalfSpace 2) :
    oneArc.mark p = ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop) :=
  rfl

/-- The one-arc diagram has no crossing. -/
@[simp] theorem crossings_oneArc : oneArc.crossings = ∅ := by
  ext p
  simp [mem_crossings_iff]

/-- The parabola arc `x₀ = 1 - (x₁ - 10)²` as a link diagram on the half-plane marked at
`(0, 5)`: one arc without crossings whose ends `(0, 9)` and `(0, 11)` lie beyond the marked
point, whereas the ends `(0, -1)` and `(0, 1)` of the one-arc diagram lie before it. -/
def highArc : SurfaceDiagram B₀ where
  carrier := arc 10
  mark p := ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := isCompact_arc 10
  local_model _ hp := (isArcAt_or_isEndAt_arc hp).elim Or.inl fun h => Or.inr (Or.inr h)
  mark_eq _ _ := rfl
  end_mem p hp hb := by
    refine ⟨fun h => ?_, b₀, rfl, b₀_mem_connectedComponentIn_boundary hb⟩
    have h' : p = b₀ := h
    rw [h'] at hp
    exact b₀_notMem_arc (by norm_num) hp

/-- The curve of the high arc is the parabola arc `x₀ = 1 - (x₁ - 10)²`. -/
@[simp] theorem highArc_carrier : highArc.carrier = arc 10 := rfl

/-- The high arc has no marked corner. -/
@[simp] theorem highArc_mark (p : EuclideanHalfSpace 2) :
    highArc.mark p = ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop) :=
  rfl

/-- The high arc has no crossing. -/
@[simp] theorem crossings_highArc : highArc.crossings = ∅ := by
  ext p
  simp [mem_crossings_iff]

/-- The two parabola arcs `x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 1)²` as a link diagram on the
half-plane marked at `(0, 5)`: two arcs from the boundary to the boundary with one crossing, at
`(3/4, 1/2)`, where the two corners outside both parabolas and inside both are marked. -/
def twoArcs : SurfaceDiagram B₀ where
  carrier := arc 0 ∪ arc 1
  mark p := ((fun q : EuclideanHalfSpace 2 =>
    p = c₀ ∧ 0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := (isCompact_arc 0).union (isCompact_arc 1)
  local_model p hp := by
    by_cases h : p = c₀
    · subst h
      refine Or.inr (Or.inl ?_)
      have hm : ((fun q : EuclideanHalfSpace 2 =>
          c₀ = c₀ ∧ 0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) :
            EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 c₀) Prop) = m₀ := by
        refine congrArg _ (funext fun q => ?_)
        simp
      rw [hm]
      exact isCrossingAt_c₀
    · exact (isArcAt_or_isEndAt_of_ne_c₀ hp h).elim Or.inl fun h => Or.inr (Or.inr h)
  mark_eq p hn := by
    by_cases h : p = c₀
    · subst h
      exfalso
      apply hn
      have hm : ((fun q : EuclideanHalfSpace 2 =>
          c₀ = c₀ ∧ 0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) :
            EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 c₀) Prop) = m₀ := by
        refine congrArg _ (funext fun q => ?_)
        simp
      rw [hm]
      exact isCrossingAt_c₀
    · refine congrArg _ (funext fun q => ?_)
      simp [h]
  end_mem p hp hb := by
    refine ⟨fun h => ?_, b₀, rfl, b₀_mem_connectedComponentIn_boundary hb⟩
    have h' : p = b₀ := h
    rw [h'] at hp
    rcases hp with hp | hp
    · exact b₀_notMem_arc (by norm_num) hp
    · exact b₀_notMem_arc (by norm_num) hp

/-- The curves of the two-arc diagram are the two parabola arcs. -/
@[simp] theorem twoArcs_carrier : twoArcs.carrier = arc 0 ∪ arc 1 := rfl

/-- The marked pair of corners of the two-arc diagram at the crossing point is the pair outside
both parabolas and inside both. -/
@[simp] theorem twoArcs_mark_c₀ : twoArcs.mark c₀ = m₀ := by
  refine congrArg _ (funext fun q => ?_)
  simp

/-- Away from the crossing point the two-arc diagram has no marked corner. -/
theorem twoArcs_mark_of_ne {p : EuclideanHalfSpace 2} (h : p ≠ c₀) :
    twoArcs.mark p =
      ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop) := by
  refine congrArg _ (funext fun q => ?_)
  simp [h]

/-- The point `(3/4, 1/2)` is a crossing of the two-arc diagram. -/
theorem c₀_mem_crossings_twoArcs : c₀ ∈ twoArcs.crossings := by
  show IsCrossingAt twoArcs.carrier c₀ (twoArcs.mark c₀)
  rw [twoArcs_mark_c₀]
  exact isCrossingAt_c₀

/-- The point `(3/4, 1/2)` is the only crossing of the two-arc diagram. -/
@[simp] theorem crossings_twoArcs : twoArcs.crossings = {c₀} := by
  ext p
  constructor
  · intro hp
    by_contra hne
    exact (mem_crossings_iff twoArcs).1 hp (twoArcs_mark_of_ne hne)
  · intro hp
    rw [Set.mem_singleton_iff.1 hp]
    exact c₀_mem_crossings_twoArcs

/-! ### Charts at the crossing of the two arcs -/

/-- The region of the half-plane on the same side of both parabolas, outside both or inside
both: the marked pair of corners of the two-arc diagram at its crossing is the germ of this
region. -/
def marked : Set (EuclideanHalfSpace 2) :=
  {q | 0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1)}

/-- The marked pair of corners of the two-arc diagram at its crossing is the germ of the region
on the same side of both parabolas. -/
theorem m₀_eq_marked :
    m₀ = ((fun q => q ∈ marked : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 c₀) Prop) :=
  rfl

/-- The region on the same side of both parabolas does not meet the two arcs. -/
theorem disjoint_twoArcs_marked : Disjoint twoArcs.carrier marked := by
  rw [Set.disjoint_left]
  rintro q (hq | hq) h
  · have h0 : q.1 0 = 1 - (q.1 1 - 0) ^ 2 := hq
    have h1 : q.1 0 + q.1 1 ^ 2 - 1 = 0 := by rw [h0]; ring
    have h' : 0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) := h
    rw [h1, zero_mul] at h'
    exact lt_irrefl _ h'
  · have h0 : q.1 0 = 1 - (q.1 1 - 1) ^ 2 := hq
    have h1 : q.1 0 + (q.1 1 - 1) ^ 2 - 1 = 0 := by rw [h0]; ring
    have h' : 0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) := h
    rw [h1, mul_zero] at h'
    exact lt_irrefl _ h'

/-- **The corners of the crossing of the two arcs, seen in a chart.**  Let `e` be plane
coordinates centred at a point `p`, defined on the closed disc of radius `2`, in which the two
arcs are the two coordinate axes and the marked pair of corners at `p` is the germ of the
preimage of a set `Q`.  Let `S` be a convex subset of the open disc of radius `2` that avoids the
axes and is stable under the homotheties of ratio in `(0, 1]`, such as an open quadrant of the
disc.  If `S ⊆ Q`, then `p` is the crossing point and `e.symm` maps `S` into the region on the
same side of both parabolas.  If `S` is disjoint from `Q` and `p` is the crossing point, then
`e.symm` maps `S` into the complement of that region. -/
theorem symm_image_sector
    {e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanHalfSpace 2} (hp : p ∈ e.source) (hp0 : e p = 0)
    (hball : Metric.closedBall 0 2 ⊆ e.target)
    (hD : e '' (twoArcs.carrier ∩ e.source) = {x | x 0 = 0 ∨ x 1 = 0} ∩ e.target)
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hm : twoArcs.mark p =
      ((fun q => e q ∈ Q : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) (hS2 : S ⊆ Metric.ball 0 2)
    (hSc : ∀ x ∈ S, x 0 ≠ 0 ∧ x 1 ≠ 0) (hS0 : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 → t • x ∈ S)
    (hSne : S.Nonempty) :
    (S ⊆ Q → p = c₀ ∧ ∀ x ∈ S, e.symm x ∈ marked) ∧
      (Disjoint S Q → p = c₀ → ∀ x ∈ S, e.symm x ∉ marked) := by
  have hSt : S ⊆ e.target := fun x hx => hball (Metric.ball_subset_closedBall (hS2 hx))
  -- the image of the sector avoids the two arcs
  have hT : ∀ x ∈ S, e.symm x ∉ twoArcs.carrier := by
    intro x hx hmem
    have h1 : x ∈ e '' (twoArcs.carrier ∩ e.source) :=
      ⟨e.symm x, ⟨hmem, e.map_target (hSt hx)⟩, e.right_inv (hSt hx)⟩
    rw [hD] at h1
    rcases h1.1 with h | h
    · exact (hSc x hx).1 h
    · exact (hSc x hx).2 h
  -- it is connected
  have hconn : IsPreconnected (e.symm '' S) :=
    hS.isPreconnected.image _ (e.continuousOn_symm.mono hSt)
  -- the two sides of the arcs
  set other : Set (EuclideanHalfSpace 2) :=
    {q | (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) < 0} with hother
  have hc : Continuous fun q : EuclideanHalfSpace 2 =>
      (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) := by fun_prop
  have ho : IsOpen marked := isOpen_lt continuous_const hc
  have hi : IsOpen other := isOpen_lt hc continuous_const
  have hdisj : Disjoint marked other := by
    rw [Set.disjoint_left]
    intro q h h'
    have h1 : 0 < (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) := h
    have h2 : (q.1 0 + q.1 1 ^ 2 - 1) * (q.1 0 + (q.1 1 - 1) ^ 2 - 1) < 0 := h'
    exact lt_asymm h1 h2
  have hcover : e.symm '' S ⊆ marked ∪ other := by
    rintro _ ⟨x, hx, rfl⟩
    have hn := hT x hx
    have h0 : (e.symm x).1 0 + (e.symm x).1 1 ^ 2 - 1 ≠ 0 := fun h =>
      hn (Or.inl (show (e.symm x).1 0 = 1 - ((e.symm x).1 1 - 0) ^ 2 by linarith))
    have h1 : (e.symm x).1 0 + ((e.symm x).1 1 - 1) ^ 2 - 1 ≠ 0 := fun h =>
      hn (Or.inr (show (e.symm x).1 0 = 1 - ((e.symm x).1 1 - 1) ^ 2 by linarith))
    rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hside := hconn.subset_or_subset ho hi hdisj hcover
  -- points of the image of the sector converge to `p`
  obtain ⟨x₁, hx₁⟩ := hSne
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := hp0 ▸ e.map_source hp
  have hsymm0 : e.symm 0 = p := by rw [← hp0, e.left_inv hp]
  have htend : Filter.Tendsto (fun t : ℝ => e.symm (t • x₁)) (𝓝[>] 0) (𝓝 p) := by
    have h1 : Filter.Tendsto (fun t : ℝ => t • x₁) (𝓝[>] 0)
        (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      have : Filter.Tendsto (fun t : ℝ => t • x₁) (𝓝 0) (𝓝 ((0 : ℝ) • x₁)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto e.symm (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) (𝓝 p) := by
      have := e.continuousAt_symm h0t
      rwa [ContinuousAt, hsymm0] at this
    exact h2.comp h1
  have hIoc : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have key : ∀ {E : EuclideanHalfSpace 2 → Prop}, (∀ᶠ q in 𝓝 p, E q) →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ E (e.symm (t • x₁)) := by
    intro E hE
    obtain ⟨t, hEt, ht⟩ := ((htend.eventually hE).and hIoc).exists
    exact ⟨t, ht.1, ht.2, hEt⟩
  have happ : ∀ t : ℝ, 0 < t → t ≤ 1 → e (e.symm (t • x₁)) = t • x₁ := fun t ht ht1 =>
    e.right_inv (hSt (hS0 x₁ hx₁ t ht ht1))
  refine ⟨fun hSQ => ?_, fun hSQ hpc => ?_⟩
  · have hpc : p = c₀ := by
      by_contra hne
      rw [twoArcs_mark_of_ne hne] at hm
      obtain ⟨t, ht, ht1, hE⟩ := key (germ_eq_iff.1 hm)
      rw [happ t ht ht1] at hE
      exact hE.2 (hSQ (hS0 x₁ hx₁ t ht ht1))
    refine ⟨hpc, ?_⟩
    subst hpc
    rw [twoArcs_mark_c₀, m₀_eq_marked] at hm
    obtain ⟨t, ht, ht1, hE⟩ := key (germ_eq_iff.1 hm)
    rw [happ t ht ht1] at hE
    have hout : e.symm (t • x₁) ∈ marked := hE.2 (hSQ (hS0 x₁ hx₁ t ht ht1))
    rcases hside with h | h
    · exact fun x hx => h ⟨x, hx, rfl⟩
    · exact absurd (h ⟨t • x₁, hS0 x₁ hx₁ t ht ht1, rfl⟩) (Set.disjoint_left.1 hdisj hout)
  · subst hpc
    rw [twoArcs_mark_c₀, m₀_eq_marked] at hm
    obtain ⟨t, ht, ht1, hE⟩ := key (germ_eq_iff.1 hm)
    rw [happ t ht ht1] at hE
    have hnout : e.symm (t • x₁) ∉ marked := fun h =>
      Set.disjoint_left.1 hSQ (hS0 x₁ hx₁ t ht ht1) (hE.1 h)
    rcases hside with h | h
    · exact absurd (h ⟨t • x₁, hS0 x₁ hx₁ t ht ht1, rfl⟩) hnout
    · exact fun x hx hxo => Set.disjoint_left.1 hdisj hxo (h ⟨x, hx, rfl⟩)

/-- The same in an open quadrant of the disc of radius `2`, at one of its points `x`: the
quadrant is the set of the points with `0 < a * x 0` and `0 < b * x 1`. -/
theorem symm_mem_marked_of_quadrant
    {e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanHalfSpace 2} (hp : p ∈ e.source) (hp0 : e p = 0)
    (hball : Metric.closedBall 0 2 ⊆ e.target)
    (hD : e '' (twoArcs.carrier ∩ e.source) = {x | x 0 = 0 ∨ x 1 = 0} ∩ e.target)
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hm : twoArcs.mark p =
      ((fun q => e q ∈ Q : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop))
    (a b : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < a * x 0) (hx1 : 0 < b * x 1)
    (hx2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    ({y : EuclideanSpace ℝ (Fin 2) | 0 < a * y 0 ∧ 0 < b * y 1} ⊆ Q →
        p = c₀ ∧ e.symm x ∈ marked) ∧
      (Disjoint {y : EuclideanSpace ℝ (Fin 2) | 0 < a * y 0 ∧ 0 < b * y 1} Q → p = c₀ →
        e.symm x ∉ marked) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | 0 < a * y 0 ∧ 0 < b * y 1} ∩ Metric.ball 0 2 with hS
  have hconv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_ball 0 2)
    intro y hy z hz s t hs ht hst
    refine ⟨?_, ?_⟩
    · show 0 < a * (s • y + t • z) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := hy.1
      have h2 := hz.1
      rcases hs.eq_or_lt with rfl | hs'
      · have : t = 1 := by linarith
        subst this
        simpa using h2
      · nlinarith [mul_pos hs' h1, mul_nonneg ht h2.le]
    · show 0 < b * (s • y + t • z) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := hy.2
      have h2 := hz.2
      rcases hs.eq_or_lt with rfl | hs'
      · have : t = 1 := by linarith
        subst this
        simpa using h2
      · nlinarith [mul_pos hs' h1, mul_nonneg ht h2.le]
  have hstar : ∀ y ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 → t • y ∈ S := by
    intro y hy t ht ht1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 < a * (t • y) 0
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_pos ht hy.1.1]
    · show 0 < b * (t • y) 1
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_pos ht hy.1.2]
    · have h2 := hy.2
      rw [Metric.mem_ball, dist_zero_right] at h2 ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      nlinarith [norm_nonneg y]
  have haxes : ∀ y ∈ S, y 0 ≠ 0 ∧ y 1 ≠ 0 := by
    intro y hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hy.1.1
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    · have := hy.1.2
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
  have hxS : x ∈ S := ⟨⟨hx0, hx1⟩, hx2⟩
  have main := symm_image_sector hp hp0 hball hD hm hconv Set.inter_subset_right haxes hstar
    ⟨x, hxS⟩
  refine ⟨fun hQ => ?_, fun hQ hpc => ?_⟩
  · obtain ⟨hpc, h⟩ := main.1 (Set.inter_subset_left.trans hQ)
    exact ⟨hpc, h x hxS⟩
  · exact main.2 (hQ.mono_left Set.inter_subset_left) hpc x hxS

/-- The point `(s / 2, t / 2)` of the plane, for `s² = t² = 1`, lies in the open disc of radius
`2`. -/
theorem half_mem_ball (s t : ℝ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    (!₂[s / 2, t / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  nlinarith

/-! ### Arcs are not closed curves -/

/-- No subset of a parabola arc is a contractible closed curve: the arc is the graph of a
function over an interval, and a circle does not embed in the real line. -/
theorem not_isContractibleCurve_of_subset_arc {c : ℝ} {C : Set (EuclideanHalfSpace 2)}
    (hC : C ⊆ arc c) : ¬ Surface.IsContractibleCurve C := by
  rintro ⟨γ, hγ, hr, -⟩
  have hmem : ∀ z, γ z ∈ arc c := fun z => hC (hr ▸ Set.mem_range_self z)
  have hcont : Continuous fun z : Circle => (γ z).1 1 := by
    have h1 : Continuous fun q : EuclideanHalfSpace 2 => q.1 1 := by fun_prop
    exact h1.comp γ.continuous
  refine Circle.not_injective_of_continuous_real hcont fun z z' h => hγ.injective ?_
  have h0 : (γ z).1 0 = (γ z').1 0 := by
    have e1 : (γ z).1 0 = 1 - ((γ z).1 1 - c) ^ 2 := hmem z
    have e2 : (γ z').1 0 = 1 - ((γ z').1 1 - c) ^ 2 := hmem z'
    have h' : (γ z).1 1 = (γ z').1 1 := h
    rw [e1, e2, h']
  rw [eq_pt (γ z) (γ z').2 h0 h, ← eq_pt (γ z') (γ z').2 rfl rfl]

/-- The crossing point of the two arcs lies on the first arc: the one-arc diagram is not
empty. -/
theorem oneArc_carrier_nonempty : oneArc.carrier.Nonempty :=
  ⟨c₀, c₀_mem_arc_zero⟩

end Skein.SurfaceDiagram.Parabolas
