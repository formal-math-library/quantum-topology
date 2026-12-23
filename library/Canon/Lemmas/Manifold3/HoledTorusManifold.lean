/-
The one-holed torus is a surface with boundary, and its product with the circle is a 3-manifold.
-/
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# The one-holed torus is a surface

The one-holed torus `Manifold3.HoledTorus.Surface` is the torus `Circle × Circle` without the open
square of the points `(u, v)` with `Re u < 0` and `Re v < 0`.  Its boundary is the edge of the
square, which has four corners, the points with `Re u = Re v = 0`.  This file gives charts at all
its points, so that the ambient spaces of the tests on tori in 3-manifolds are manifolds.

## Charts

* Off the edge of the square the one-holed torus is an open subset of the torus.
* Near a corner, and near a point of the edge with `Im u ≠ 0` and `Im v ≠ 0`, the chart is
  `(u, v) ↦ (max (Re u) (Re v), Re u - Re v)` (`cornerChart`): on a quarter of the torus the real
  parts are coordinates, the surface is the set where `max (Re u) (Re v) ≥ 0`, and the map
  `(x, y) ↦ (max x y, x - y)` is a homeomorphism of the plane.
* Near a point of the edge with `Re v < 0` the chart is `(u, v) ↦ (Re u, Im v)` (`edgeChart`),
  and near a point with `Re u < 0` it is the same chart after exchanging the factors (`swap`).

## Main statements

* `Manifold3.HoledTorus.isTopologicalManifold_surface`: the one-holed torus is a surface.
* `Manifold3.HoledTorus.isTopologicalManifold_surface_prod_circle`: its product with the circle
  is a 3-manifold.
-/

open Real Set TopManifold

namespace Manifold3

namespace HoledTorus

/-! ### Arcs of the circle as graphs -/

/-- The point of the circle with real part `x` on the open half circle where `s * Im > 0`, for
a sign `s = ±1`. -/
noncomputable def arcRe (s x : ℝ) : Circle := Circle.exp (s * arccos x)

/-- The map `arcRe s` is continuous. -/
theorem continuous_arcRe (s : ℝ) : Continuous (arcRe s) :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_arccos)

/-- The real part of `arcRe s x` is `x`. -/
theorem arcRe_re {s : ℝ} (hs : s = 1 ∨ s = -1) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    (arcRe s x : ℂ).re = x := by
  rw [arcRe, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rcases hs with rfl | rfl
  · rw [one_mul, cos_arccos h1 h2]
  · rw [neg_one_mul, cos_neg, cos_arccos h1 h2]

/-- The imaginary part of `arcRe s x` is `s √(1 - x²)`. -/
theorem arcRe_im {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    (arcRe s x : ℂ).im = s * √(1 - x ^ 2) := by
  rw [arcRe, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul, sin_arccos]
  · rw [neg_one_mul, sin_neg, sin_arccos, neg_one_mul]

/-- The real and imaginary parts of a point of the circle: `Re² + Im² = 1`. -/
theorem re_sq_add_im_sq (w : Circle) : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (w : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  nlinarith [h]

/-- A point of the circle that is not real has real part in `(-1, 1)`. -/
theorem abs_re_lt_one_of_im_ne {w : Circle} (h : (w : ℂ).im ≠ 0) : |(w : ℂ).re| < 1 := by
  have h1 := re_sq_add_im_sq w
  have h2 : 0 < (w : ℂ).im ^ 2 := by positivity
  rw [abs_lt]
  constructor <;> nlinarith

/-- A point of the circle that is not imaginary has imaginary part in `(-1, 1)`. -/
theorem abs_im_lt_one_of_re_ne {w : Circle} (h : (w : ℂ).re ≠ 0) : |(w : ℂ).im| < 1 := by
  have h1 := re_sq_add_im_sq w
  have h2 : 0 < (w : ℂ).re ^ 2 := by positivity
  rw [abs_lt]
  constructor <;> nlinarith

/-- A point of the half circle where `s * Im > 0` is recovered from its real part. -/
theorem arcRe_re_self {s : ℝ} (hs : s = 1 ∨ s = -1) {w : Circle} (hw : 0 < s * (w : ℂ).im) :
    arcRe s (w : ℂ).re = w := by
  have h1 := re_sq_add_im_sq w
  have hre : |(w : ℂ).re| ≤ 1 := by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  rw [abs_le] at hre
  apply Circle.ext
  apply Complex.ext
  · exact arcRe_re hs hre.1 hre.2
  · rw [arcRe_im hs]
    have h2 : 1 - (w : ℂ).re ^ 2 = (w : ℂ).im ^ 2 := by linarith
    rw [h2, sqrt_sq_eq_abs]
    rcases hs with rfl | rfl
    · rw [one_mul] at hw ⊢
      exact abs_of_pos hw
    · have : (w : ℂ).im < 0 := by linarith
      rw [abs_of_neg this]
      ring

/-- For `x` in `(-1, 1)` the point `arcRe s x` lies on the half circle where `s * Im > 0`. -/
theorem arcRe_mem {s : ℝ} (hs : s = 1 ∨ s = -1) {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    0 < s * (arcRe s x : ℂ).im := by
  rw [arcRe_im hs]
  have h3 : 0 < √(1 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  rcases hs with rfl | rfl
  · simpa using h3
  · have : -1 * (-1 * √(1 - x ^ 2)) = √(1 - x ^ 2) := by ring
    rw [this]
    exact h3

/-- The point of the circle with imaginary part `y` on the open half circle where `Re < 0`. -/
noncomputable def arcIm (y : ℝ) : Circle := Circle.exp (π - arcsin y)

/-- The map `arcIm` is continuous. -/
theorem continuous_arcIm : Continuous arcIm :=
  Circle.exp.continuous.comp (continuous_const.sub continuous_arcsin)

/-- The imaginary part of `arcIm y` is `y`. -/
theorem arcIm_im {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) : (arcIm y : ℂ).im = y := by
  rw [arcIm, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_sub, sin_arcsin h1 h2]

/-- The real part of `arcIm y` is `-√(1 - y²)`. -/
theorem arcIm_re (y : ℝ) : (arcIm y : ℂ).re = -√(1 - y ^ 2) := by
  rw [arcIm, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_pi_sub, cos_arcsin]

/-- A point of the half circle where `Re < 0` is recovered from its imaginary part. -/
theorem arcIm_im_self {w : Circle} (hw : (w : ℂ).re < 0) : arcIm (w : ℂ).im = w := by
  have h1 := re_sq_add_im_sq w
  have him : |(w : ℂ).im| ≤ 1 := by
    have := Complex.abs_im_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  rw [abs_le] at him
  apply Circle.ext
  apply Complex.ext
  · rw [arcIm_re]
    have h2 : 1 - (w : ℂ).im ^ 2 = (w : ℂ).re ^ 2 := by linarith
    rw [h2, sqrt_sq_eq_abs, abs_of_neg hw, neg_neg]
  · exact arcIm_im him.1 him.2

/-- For `y` in `(-1, 1)` the point `arcIm y` lies on the half circle where `Re < 0`. -/
theorem arcIm_re_neg {y : ℝ} (h1 : -1 < y) (h2 : y < 1) : (arcIm y : ℂ).re < 0 := by
  rw [arcIm_re]
  have h3 : 0 < √(1 - y ^ 2) := sqrt_pos.2 (by nlinarith)
  linarith

/-- A point of the circle that is not real lies on one of the two open half circles
`s * Im > 0`, `s = ±1`. -/
theorem exists_sign {w : Circle} (h : (w : ℂ).im ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (w : ℂ).im := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

/-- A real point of the circle with real part at most `0` is the point `-1`: its real part is
negative. -/
theorem re_neg_of_im_eq_zero {w : Circle} (h : (w : ℂ).im = 0) (h' : (w : ℂ).re ≤ 0) :
    (w : ℂ).re < 0 := by
  have h1 := re_sq_add_im_sq w
  rw [h] at h1
  rcases h'.lt_or_eq with h2 | h2
  · exact h2
  · rw [h2] at h1
    norm_num at h1

/-- An imaginary point of the circle is not real. -/
theorem im_ne_zero_of_re_eq_zero {w : Circle} (h : (w : ℂ).re = 0) : (w : ℂ).im ≠ 0 := by
  intro h0
  have h1 := re_sq_add_im_sq w
  rw [h, h0] at h1
  norm_num at h1

/-! ### The homeomorphism `(x, y) ↦ (max x y, x - y)` of the plane -/

/-- The first coordinate is recovered from `(max x y, x - y)`. -/
theorem max_add_min_sub (x y : ℝ) : max x y + min (x - y) 0 = x := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]; ring
  · rw [max_eq_left h, min_eq_right (by linarith)]; ring

/-- The second coordinate is recovered from `(max x y, x - y)`. -/
theorem max_sub_max_sub (x y : ℝ) : max x y - max (x - y) 0 = y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

/-- The point `(b + min a 0, b - max a 0)` has maximum `b`. -/
theorem max_add_min_sub_max (b a : ℝ) : max (b + min a 0) (b - max a 0) = b := by
  rcases le_total a 0 with h | h
  · rw [min_eq_left h, max_eq_right h, sub_zero, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left h, add_zero, max_eq_left (by linarith)]

/-- The point `(b + min a 0, b - max a 0)` has difference of coordinates `a`. -/
theorem add_min_sub_sub_max (b a : ℝ) : (b + min a 0) - (b - max a 0) = a := by
  rcases le_total a 0 with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

/-! ### Charts at the edge of the square -/

/-- The corner chart of the one-holed torus, with source the part where `s * Im u > 0` and
`t * Im v > 0`: the map `(u, v) ↦ (max (Re u) (Re v), Re u - Re v)` into the half-plane.  The
four corners of the square and the points of the edge near them lie in the sources of these
charts, for the four choices of the signs. -/
noncomputable def cornerChart {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (a₀ : Surface) : OpenPartialHomeomorph Surface (EuclideanHalfSpace 2) :=
  subtypeChart (p := fun q : Circle × Circle => 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re)
    (q := fun y : EuclideanSpace ℝ (Fin 2) => 0 ≤ y 0)
    (fun q => !₂[max (q.1 : ℂ).re (q.2 : ℂ).re, (q.1 : ℂ).re - (q.2 : ℂ).re])
    (fun y => (arcRe s (y 0 + min (y 1) 0), arcRe t (y 0 - max (y 1) 0)))
    {q | 0 < s * (q.1 : ℂ).im ∧ 0 < t * (q.2 : ℂ).im}
    {y | (-1 < y 0 + min (y 1) 0 ∧ y 0 + min (y 1) 0 < 1) ∧
      (-1 < y 0 - max (y 1) 0 ∧ y 0 - max (y 1) 0 < 1)}
    a₀ ⟨0, by simp⟩
    (IsOpen.and (isOpen_lt continuous_const (by fun_prop))
      (isOpen_lt continuous_const (by fun_prop)))
    (IsOpen.and
      (IsOpen.and (isOpen_lt continuous_const (by fun_prop))
        (isOpen_lt (by fun_prop) continuous_const))
      (IsOpen.and (isOpen_lt continuous_const (by fun_prop))
        (isOpen_lt (by fun_prop) continuous_const)))
    (fun q hq hU => by
      have h0 : (0 : ℝ) < s * (q.1 : ℂ).im := hU.1
      have h0' : (0 : ℝ) < t * (q.2 : ℂ).im := hU.2
      have h1 := abs_lt.1 (abs_re_lt_one_of_im_ne (right_ne_zero_of_mul h0.ne'))
      have h2 := abs_lt.1 (abs_re_lt_one_of_im_ne (right_ne_zero_of_mul h0'.ne'))
      refine ⟨?_, ?_⟩
      · simpa using le_max_iff.2 hq
      · simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, max_add_min_sub,
          max_sub_max_sub]
        exact ⟨h1, h2⟩)
    (fun y hy hV => by
      refine ⟨?_, arcRe_mem hs hV.1.1 hV.1.2, arcRe_mem ht hV.2.1 hV.2.2⟩
      rw [arcRe_re hs hV.1.1.le hV.1.2.le, arcRe_re ht hV.2.1.le hV.2.2.le]
      rcases le_total (y 1) 0 with h | h
      · right
        rw [max_eq_right h, sub_zero]
        exact hy
      · left
        rw [min_eq_right h, add_zero]
        exact hy)
    (fun q hq hU => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_add_min_sub, max_sub_max_sub]
      exact Prod.ext (arcRe_re_self hs hU.1) (arcRe_re_self ht hU.2))
    (fun y hy hV => by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [arcRe_re hs hV.1.1.le hV.1.2.le, arcRe_re ht hV.2.1.le hV.2.2.le,
          max_add_min_sub_max]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [arcRe_re hs hV.1.1.le hV.1.2.le, arcRe_re ht hV.2.1.le hV.2.2.le,
          add_min_sub_sub_max])
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by
      have h1 := continuous_arcRe s
      have h2 := continuous_arcRe t
      fun_prop))

/-- The edge chart of the one-holed torus, with source the part where `s * Im u > 0` and
`Re v < 0`: the map `(u, v) ↦ (Re u, Im v)` into the half-plane. -/
noncomputable def edgeChart {s : ℝ} (hs : s = 1 ∨ s = -1) (a₀ : Surface) :
    OpenPartialHomeomorph Surface (EuclideanHalfSpace 2) :=
  subtypeChart (p := fun q : Circle × Circle => 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re)
    (q := fun y : EuclideanSpace ℝ (Fin 2) => 0 ≤ y 0)
    (fun q => !₂[(q.1 : ℂ).re, (q.2 : ℂ).im])
    (fun y => (arcRe s (y 0), arcIm (y 1)))
    {q | 0 < s * (q.1 : ℂ).im ∧ (q.2 : ℂ).re < 0}
    {y | (-1 < y 0 ∧ y 0 < 1) ∧ (-1 < y 1 ∧ y 1 < 1)}
    a₀ ⟨0, by simp⟩
    (IsOpen.and (isOpen_lt continuous_const (by fun_prop))
      (isOpen_lt (by fun_prop) continuous_const))
    (IsOpen.and
      (IsOpen.and (isOpen_lt continuous_const (by fun_prop))
        (isOpen_lt (by fun_prop) continuous_const))
      (IsOpen.and (isOpen_lt continuous_const (by fun_prop))
        (isOpen_lt (by fun_prop) continuous_const)))
    (fun q hq hU => by
      have h0 : (0 : ℝ) < s * (q.1 : ℂ).im := hU.1
      have h0' : (q.2 : ℂ).re < 0 := hU.2
      have h1 := abs_lt.1 (abs_re_lt_one_of_im_ne (right_ne_zero_of_mul h0.ne'))
      have h2 := abs_lt.1 (abs_im_lt_one_of_re_ne h0'.ne)
      refine ⟨?_, ?_⟩
      · simpa using hq.resolve_right (not_le.2 h0')
      · simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨h1, h2⟩)
    (fun y hy hV => by
      refine ⟨Or.inl ?_, arcRe_mem hs hV.1.1 hV.1.2, arcIm_re_neg hV.2.1 hV.2.2⟩
      rw [arcRe_re hs hV.1.1.le hV.1.2.le]
      exact hy)
    (fun q hq hU => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Prod.ext (arcRe_re_self hs hU.1) (arcIm_im_self hU.2))
    (fun y hy hV => by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [arcRe_re hs hV.1.1.le hV.1.2.le]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [arcIm_im hV.2.1.le hV.2.2.le])
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by
      have h1 := continuous_arcRe s
      have h2 := continuous_arcIm
      fun_prop))

/-- Exchanging the two factors is a homeomorphism of the one-holed torus. -/
noncomputable def swap : Surface ≃ₜ Surface where
  toFun q := ⟨(q.1.2, q.1.1), q.2.symm⟩
  invFun q := ⟨(q.1.2, q.1.1), q.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-! ### The part off the edge -/

/-- The complement of the closed square `{Re u ≤ 0, Re v ≤ 0}` is open in the torus. -/
theorem isOpen_offEdge :
    IsOpen {q : Circle × Circle | 0 < (q.1 : ℂ).re ∨ 0 < (q.2 : ℂ).re} := by
  have h1 : Continuous fun q : Circle × Circle => (q.1 : ℂ).re := by fun_prop
  have h2 : Continuous fun q : Circle × Circle => (q.2 : ℂ).re := by fun_prop
  exact (isOpen_lt continuous_const h1).union (isOpen_lt continuous_const h2)

/-- The one-holed torus is compact: it is a closed subset of the torus. -/
theorem compactSpace_surface : CompactSpace Surface := by
  have h1 : Continuous fun q : Circle × Circle => (q.1 : ℂ).re := by fun_prop
  have h2 : Continuous fun q : Circle × Circle => (q.2 : ℂ).re := by fun_prop
  have hclosed : IsClosed {q : Circle × Circle | 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re} :=
    (isClosed_le continuous_const h1).union (isClosed_le continuous_const h2)
  exact isCompact_iff_compactSpace.1 hclosed.isCompact

/-- The inclusion into the one-holed torus of its part off the edge of the square. -/
def offEdgeInclusion (q : {q : Circle × Circle | 0 < (q.1 : ℂ).re ∨ 0 < (q.2 : ℂ).re}) :
    Surface :=
  ⟨q.1, q.2.imp le_of_lt le_of_lt⟩

/-- The part of the one-holed torus off the edge of the square is open in it. -/
theorem isOpenEmbedding_offEdgeInclusion : Topology.IsOpenEmbedding offEdgeInclusion := by
  have hc : Continuous offEdgeInclusion := Continuous.subtype_mk continuous_subtype_val _
  have he : Topology.IsEmbedding offEdgeInclusion :=
    Topology.IsEmbedding.of_comp hc continuous_subtype_val Topology.IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : Set.range offEdgeInclusion =
      Subtype.val ⁻¹' {q : Circle × Circle | 0 < (q.1 : ℂ).re ∨ 0 < (q.2 : ℂ).re} := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hq
      exact ⟨⟨q.1, hq⟩, rfl⟩
  rw [hr]
  exact isOpen_offEdge.preimage continuous_subtype_val

/-- A chart of a space gives a chart of every space in which it embeds as an open subset. -/
theorem exists_chart_of_isOpenEmbedding {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → X} (hf : Topology.IsOpenEmbedding f) {y : Y}
    (Ψ : OpenPartialHomeomorph Y Z) (hy : y ∈ Ψ.source) :
    ∃ Φ : OpenPartialHomeomorph X Z, f y ∈ Φ.source := by
  have : Nonempty Y := ⟨y⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans Ψ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨⟨y, mem_univ y, rfl⟩, ?_⟩
  have h1 : (hf.toOpenPartialHomeomorph f).symm (f y) = y :=
    (hf.toOpenPartialHomeomorph f).left_inv (x := y) (mem_univ y)
  rw [mem_preimage, h1]
  exact hy

/-! ### The manifolds -/

/-- The one-holed torus is a surface with boundary. -/
theorem isTopologicalManifold_surface : IsTopologicalManifold 2 Surface := by
  have := compactSpace_surface
  refine isTopologicalManifold_of_compactSpace fun x => ?_
  obtain ⟨⟨u, v⟩, hx⟩ := x
  -- points off the edge of the square
  by_cases hint : 0 < (u : ℂ).re ∨ 0 < (v : ℂ).re
  · obtain ⟨Ψ, hΨ⟩ := (isTopologicalManifold_torus.of_isOpen isOpen_offEdge).exists_halfSpace_chart
      ⟨(u, v), hint⟩
    exact exists_chart_of_isOpenEmbedding isOpenEmbedding_offEdgeInclusion Ψ hΨ
  · simp only [not_or, not_lt] at hint
    by_cases hu : (u : ℂ).im = 0
    · -- `u = -1`, so `Re v = 0`: an edge point, seen after exchanging the factors
      have hu' : (u : ℂ).re < 0 := re_neg_of_im_eq_zero hu hint.1
      have hv0 : (v : ℂ).re = 0 := le_antisymm hint.2 (hx.resolve_left (not_le.2 hu'))
      obtain ⟨t, ht, htv⟩ := exists_sign (im_ne_zero_of_re_eq_zero hv0)
      refine ⟨swap.toOpenPartialHomeomorph.trans (edgeChart ht ⟨(u, v), hx⟩), ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨mem_univ _, htv, hu'⟩
    · obtain ⟨s, hs, hsu⟩ := exists_sign hu
      by_cases hv : (v : ℂ).im = 0
      · -- `v = -1`: an edge point
        have hv' : (v : ℂ).re < 0 := re_neg_of_im_eq_zero hv hint.2
        exact ⟨edgeChart hs ⟨(u, v), hx⟩, hsu, hv'⟩
      · -- a corner, or an edge point near a corner
        obtain ⟨t, ht, htv⟩ := exists_sign hv
        exact ⟨cornerChart hs ht ⟨(u, v), hx⟩, hsu, htv⟩

/-- The product of the one-holed torus and the circle is a 3-manifold with boundary. -/
theorem isTopologicalManifold_surface_prod_circle :
    IsTopologicalManifold 3 (Surface × Circle) :=
  isTopologicalManifold_surface.prod_one isTopologicalManifold_circle

end HoledTorus

end Manifold3
