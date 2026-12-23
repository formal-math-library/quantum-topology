/-
A round circle of the closed half-plane and arcs to the boundary line: common points, and the
arcs that every deformation of the circle around its centre must meet.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneDiscs
import Canon.Lemmas.MarkedSurface.HalfPlaneParabolaArcs
import Canon.Lemmas.MarkedSurface.HalfPlanePLink
import Canon.Lemmas.MarkedSurface.HalfPlaneTouchArc
import Canon.Lemmas.Topology.CircleWinding

/-!
# A round circle and arcs of the closed half-plane

Model pairs of a knot and an arc in the closed half-plane
`EuclideanHalfSpace 2 = {(x₀, x₁) | 0 ≤ x₀}`, for tests about the number of the common points
of a knot and an arc.

## Main definitions and results

* `Manifold.HalfPlane.disjoint_range_roundCircle_range_parabolaArc`: a parabola arc that stays
  near the boundary line does not meet a round circle.
* `Manifold.HalfPlane.crossingParabola`, `Manifold.HalfPlane.slimParabola`: two parabola arcs
  from `(0, -3/4)` to `(0, 3/4)`; the first meets the round circle about `(5/4, 0)` in exactly
  two points (`Manifold.HalfPlane.range_roundCircle_inter_range_crossingParabola`), the second
  does not meet it. `Manifold.HalfPlane.topParabola`: a parabola arc from `(0, 3/4)` to `(0, 2)`
  which does not meet that circle either.
* `Manifold.HalfPlane.range_roundCircle_inter_range_radialSegment`: the round circle about
  `(2, 0)` and the segment from the origin to `(2, 0)` have exactly one common point.
* `Manifold.HalfPlane.exists_eq_of_homotopy_roundCircle`: a loop that is joined to the round
  circle by a continuous family of loops off the centre meets every path from a point of the
  boundary line to the centre.
* `Manifold.HalfPlane.range_mfderiv_roundCircle_inf_range_mfderiv_radialSegment`: the round
  circle about `(2, 0)` and the radial segment have different tangent lines at their common
  point.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold.HalfPlane

/-- The second coordinate of the point `z + a` of the round circle. -/
theorem val_roundCircle_one (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    (roundCircle a ha z).val 1 = (z : ℂ).im :=
  shift_apply_one a z

/-- The coordinates of a point of the unit circle. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [sq, sq]
  exact h

/-- The point `x + i y` of the unit circle, for `x ^ 2 + y ^ 2 = 1`. -/
noncomputable def circlePoint (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : Circle :=
  ⟨⟨x, y⟩, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    exact norm_eq_one_of_sq_add_sq h⟩

/-- The point `x + i y` of the unit circle, as a complex number. -/
theorem coe_circlePoint (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    (circlePoint x y h : ℂ) = ⟨x, y⟩ :=
  rfl

/-- A parabola arc between two points of the boundary line that stays closer to the line than
the round circle about `(a, 0)` does not meet that circle. -/
theorem disjoint_range_roundCircle_range_parabolaArc {a p q c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (h : c * (q - p) ^ 2 < 4 * (a - 1)) :
    Disjoint (range (roundCircle a ha)) (range (parabolaArc p q c hc)) := by
  rw [Set.disjoint_left]
  rintro x ⟨z, rfl⟩ ⟨t, e⟩
  have h0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  simp only [val_parabolaArc_zero, val_roundCircle_zero] at h0
  have hz := circle_re_sq_add_im_sq z
  have hre : -1 ≤ (z : ℂ).re := by nlinarith [sq_nonneg (z : ℂ).im]
  have h4 : (t : ℝ) * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc (sq_nonneg (q - p)))
  nlinarith

/-- The arc of the parabola `x₀ = 20/9 (x₁ + 3/4) (3/4 - x₁)` from `(0, -3/4)` to `(0, 3/4)`: it
passes through the centre `(5/4, 0)` of a round circle. -/
noncomputable def crossingParabola : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (-3 / 4) (3 / 4) (20 / 9) (by norm_num)

/-- The arc of the parabola `x₀ = 1/3 (x₁ + 3/4) (3/4 - x₁)` from `(0, -3/4)` to `(0, 3/4)`: it
stays within `3/16` of the boundary line. -/
noncomputable def slimParabola : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (-3 / 4) (3 / 4) (1 / 3) (by norm_num)

/-- The arc of the parabola `x₀ = 1/2 (x₁ - 3/4) (2 - x₁)` from `(0, 3/4)` to `(0, 2)`. -/
noncomputable def topParabola : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  parabolaArc (3 / 4) 2 (1 / 2) (by norm_num)

/-- The round circle about `(5/4, 0)` and the crossing parabola arc have exactly two common
points, `(9/20, -3/5)` and `(9/20, 3/5)`: the points of the arc at the parameters `1/10` and
`9/10`. -/
theorem range_roundCircle_inter_range_crossingParabola :
    range (roundCircle (5 / 4) (by norm_num)) ∩ range crossingParabola =
      {crossingParabola ⟨1 / 10, by norm_num, by norm_num⟩,
        crossingParabola ⟨9 / 10, by norm_num, by norm_num⟩} := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨t, e⟩⟩
    have h0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
    have h1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [crossingParabola, val_parabolaArc_zero, val_parabolaArc_one, val_roundCircle_zero,
      val_roundCircle_one] at h0 h1
    have hz := circle_re_sq_add_im_sq z
    have hre : (z : ℂ).re = 5 * (t : ℝ) * (1 - t) - 5 / 4 := by linear_combination -h0
    have him : (z : ℂ).im = -3 / 4 + 3 / 2 * (t : ℝ) := by linear_combination -h1
    rw [hre, him] at hz
    have key : (100 * (t : ℝ) ^ 2 - 100 * t + 9) * ((2 * (t : ℝ) - 1) ^ 2 + 1) = 0 := by
      linear_combination 16 * hz
    have hpos : (2 * (t : ℝ) - 1) ^ 2 + 1 ≠ 0 := by positivity
    have h2 : ((t : ℝ) - 1 / 10) * ((t : ℝ) - 9 / 10) = 0 := by
      have h3 := (mul_eq_zero.1 key).resolve_right hpos
      linear_combination h3 / 100
    rw [← e]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (congrArg crossingParabola (Subtype.ext (by linarith)))
    · exact Or.inr (congrArg crossingParabola (Subtype.ext (by linarith)))
  · have hm : ∀ (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) (t : Icc (0 : ℝ) 1),
        x + 5 / 4 = 5 * (t : ℝ) * (1 - t) → y = -3 / 4 + 3 / 2 * (t : ℝ) →
        crossingParabola t ∈ range (roundCircle (5 / 4) (by norm_num)) := by
      intro x y hxy t hx hy
      refine ⟨circlePoint x y hxy, eq_of_val_eq ?_ ?_⟩
      · rw [val_roundCircle_zero, crossingParabola, val_parabolaArc_zero, coe_circlePoint]
        linear_combination hx
      · rw [val_roundCircle_one, crossingParabola, val_parabolaArc_one, coe_circlePoint]
        linear_combination hy
    rintro (rfl | rfl)
    · exact ⟨hm (-4 / 5) (-3 / 5) (by norm_num) _ (by norm_num) (by norm_num),
        mem_range_self _⟩
    · exact ⟨hm (-4 / 5) (3 / 5) (by norm_num) _ (by norm_num) (by norm_num), mem_range_self _⟩

/-- The two common points of the round circle about `(5/4, 0)` and the crossing parabola arc
are different. -/
theorem crossingParabola_tenth_ne :
    crossingParabola ⟨1 / 10, by norm_num, by norm_num⟩ ≠
      crossingParabola ⟨9 / 10, by norm_num, by norm_num⟩ := fun h => by
  have h1 := congrArg Subtype.val
    (injective_parabolaArc (p := -3 / 4) (q := 3 / 4) (by norm_num) (20 / 9) (by norm_num) h)
  norm_num at h1

/-- The slim parabola arc does not meet the round circle about `(5/4, 0)`. -/
theorem disjoint_range_roundCircle_range_slimParabola :
    Disjoint (range (roundCircle (5 / 4) (by norm_num))) (range slimParabola) :=
  disjoint_range_roundCircle_range_parabolaArc _ _ (by norm_num)

/-- The top parabola arc does not meet the round circle about `(5/4, 0)`. -/
theorem disjoint_range_roundCircle_range_topParabola :
    Disjoint (range (roundCircle (5 / 4) (by norm_num))) (range topParabola) :=
  disjoint_range_roundCircle_range_parabolaArc _ _ (by norm_num)

/-! ### The round circle about `(2, 0)` and the radial segment -/

/-- The radial segment ends at the centre `(2, 0)`. -/
theorem radialSegment_one : radialSegment 1 = center 2 one_le_two := by
  refine eq_of_val_eq ?_ ?_
  · change radialPath 1 0 = shift 2 (0 : ℂ) 0
    rw [radialPath_apply_zero, shift_apply_zero]
    simp
  · change radialPath 1 1 = shift 2 (0 : ℂ) 1
    rw [shift_apply_one]
    simp [radialPath]

/-- The round circle about `(2, 0)` and the radial segment have exactly one common point,
`(1, 0)`: the point of the segment at the parameter `1/2`. -/
theorem range_roundCircle_inter_range_radialSegment :
    range (roundCircle 2 one_le_two) ∩ range radialSegment =
      {radialSegment ⟨1 / 2, by norm_num, by norm_num⟩} := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨t, e⟩⟩
    have h0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
    have h1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [val_roundCircle_zero, val_roundCircle_one] at h0 h1
    have h0' : 2 * (t : ℝ) = (z : ℂ).re + 2 := (radialPath_apply_zero t).symm.trans h0
    have h1' : (0 : ℝ) = (z : ℂ).im := by
      rw [← h1]
      change (0 : ℝ) = radialPath t 1
      simp [radialPath]
    have hz := circle_re_sq_add_im_sq z
    rw [← h1'] at hz
    have h2 : ((t : ℝ) - 1 / 2) * ((t : ℝ) - 3 / 2) = 0 := by
      have h3 : (z : ℂ).re = 2 * (t : ℝ) - 2 := by linarith
      rw [h3] at hz
      linear_combination hz / 4
    rw [← e]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact congrArg radialSegment (Subtype.ext (by linarith))
    · linarith [t.2.2]
  · rintro rfl
    refine ⟨⟨-1, eq_of_val_eq ?_ ?_⟩, mem_range_self _⟩
    · rw [val_roundCircle_zero]
      change _ = radialPath (1 / 2) 0
      rw [radialPath_apply_zero]
      norm_num
    · rw [val_roundCircle_one]
      change _ = radialPath (1 / 2) 1
      simp [radialPath]

/-! ### Loops around the centre -/

/-- The complex coordinate `x₀ + i x₁` of a point of the closed half-plane. -/
noncomputable def complexCoord (p : EuclideanHalfSpace 2) : ℂ :=
  planeEquiv.symm p.val

/-- The complex coordinate of the closed half-plane is continuous. -/
theorem continuous_complexCoord : Continuous complexCoord :=
  planeEquiv.symm.continuous.comp continuous_subtype_val

/-- The complex coordinate of the closed half-plane is injective. -/
theorem injective_complexCoord : Function.Injective complexCoord := fun _ _ h =>
  Subtype.ext (planeEquiv.symm.injective h)

/-- The complex coordinate of the point `z` of the round circle with centre `a` is `z + a`. -/
theorem complexCoord_roundCircle (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    complexCoord (roundCircle a ha z) = (z : ℂ) + a :=
  planeEquiv.symm_apply_apply _

/-- The complex coordinate of the centre of the round circle `roundCircle a ha` is `a`. -/
theorem complexCoord_center (a : ℝ) (ha : 1 ≤ a) : complexCoord (center a ha) = a := by
  have h : (center a ha).val = planeEquiv ((0 : ℂ) + a) := rfl
  rw [complexCoord, h, ContinuousLinearEquiv.symm_apply_apply, zero_add]

/-- The real part of the complex coordinate is the distance to the boundary line. -/
theorem re_complexCoord (p : EuclideanHalfSpace 2) : (complexCoord p).re = p.val 0 := by
  have h := shift_apply_zero 0 (complexCoord p)
  rw [shift, Complex.ofReal_zero, add_zero, complexCoord,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [complexCoord]
  linarith

/-- The winding number of a loop of non-zero complex numbers depends on the loop only. -/
theorem degree_direction_congr_fun {g g' : Circle → ℂ} (hg : Continuous g)
    (h0 : ∀ u, g u ≠ 0) (hg' : Continuous g') (h0' : ∀ u, g' u ≠ 0) (e : ∀ u, g u = g' u) :
    Circle.degree ⟨fun u => Circle.direction (g u) (h0 u), Circle.continuous_direction hg h0⟩ =
      Circle.degree
        ⟨fun u => Circle.direction (g' u) (h0' u), Circle.continuous_direction hg' h0'⟩ := by
  obtain rfl : g = g' := funext e
  rfl

/-- A loop in the closed half-plane that is joined to the round circle about `(a, 0)` by a
continuous family of loops, none of which passes through the centre `(a, 0)`, meets every path
from a point of the boundary line to the centre: the winding number about the centre is `1`
all along the family, the winding number about a point of the boundary line off the loop is
`0`, and the winding number about the points of a path that does not meet the loop is
constant. -/
theorem exists_eq_of_homotopy_roundCircle {a : ℝ} (ha : 1 ≤ a)
    {h : Icc (0 : ℝ) 1 × Circle → EuclideanHalfSpace 2} (hh : Continuous h)
    (hc : ∀ p, h p ≠ center a ha) (h0 : ∀ u, h (0, u) = roundCircle a ha u)
    {β : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2} (hβ : Continuous β)
    (hβ0 : (β 0).val 0 = 0) (hβ1 : β 1 = center a ha) :
    ∃ u t, h (1, u) = β t := by
  by_contra hne
  have hne' : ∀ u t, h (1, u) ≠ β t := fun u t e => hne ⟨u, t, e⟩
  let G₁ : Icc (0 : ℝ) 1 × Circle → ℂ := fun p => complexCoord (h p) - a
  have hG₁ : Continuous G₁ := (continuous_complexCoord.comp hh).sub continuous_const
  have n₁ : ∀ p, G₁ p ≠ 0 := fun p e =>
    hc p (injective_complexCoord ((sub_eq_zero.1 e).trans (complexCoord_center a ha).symm))
  let G₂ : Icc (0 : ℝ) 1 × Circle → ℂ := fun p =>
    complexCoord (h (1, p.2)) - complexCoord (β p.1)
  have hG₂ : Continuous G₂ :=
    (continuous_complexCoord.comp (hh.comp (by fun_prop))).sub
      (continuous_complexCoord.comp (hβ.comp continuous_fst))
  have n₂ : ∀ p, G₂ p ≠ 0 := fun p e =>
    hne' p.2 p.1 (injective_complexCoord (sub_eq_zero.1 e))
  let G₃ : Icc (0 : ℝ) 1 × Circle → ℂ := fun p =>
    complexCoord (h (1, p.2)) - complexCoord (β 0) + ((p.1 : ℝ) : ℂ)
  have hG₃ : Continuous G₃ :=
    ((continuous_complexCoord.comp (hh.comp (by fun_prop))).sub continuous_const).add
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  have re₃ : ∀ p, (G₃ p).re = (h (1, p.2)).val 0 + (p.1 : ℝ) := fun p => by
    change (complexCoord (h (1, p.2)) - complexCoord (β 0) + ((p.1 : ℝ) : ℂ)).re = _
    rw [Complex.add_re, Complex.sub_re, re_complexCoord, re_complexCoord, hβ0,
      Complex.ofReal_re, sub_zero]
  have n₃ : ∀ p, G₃ p ≠ 0 := fun p e => by
    have hr := re₃ p
    rw [e, Complex.zero_re] at hr
    have h1 : 0 ≤ (h (1, p.2)).val 0 := (h (1, p.2)).2
    have h2 : (p.1 : ℝ) = 0 := by linarith [p.1.2.1]
    refine n₂ (0, p.2) ?_
    rw [← e]
    change complexCoord (h (1, p.2)) - complexCoord (β 0) =
      complexCoord (h (1, p.2)) - complexCoord (β 0) + ((p.1 : ℝ) : ℂ)
    rw [h2, Complex.ofReal_zero, add_zero]
  have c₁ : ∀ s : Icc (0 : ℝ) 1, Continuous fun u : Circle => G₁ (s, u) := fun s =>
    hG₁.comp (by fun_prop)
  have c₂ : ∀ s : Icc (0 : ℝ) 1, Continuous fun u : Circle => G₂ (s, u) := fun s =>
    hG₂.comp (by fun_prop)
  have c₃ : ∀ s : Icc (0 : ℝ) 1, Continuous fun u : Circle => G₃ (s, u) := fun s =>
    hG₃.comp (by fun_prop)
  have d₁ : Circle.degree ⟨fun u => Circle.direction (G₁ (0, u)) (n₁ _),
        Circle.continuous_direction (c₁ 0) fun u => n₁ (0, u)⟩ =
      Circle.degree ⟨fun u => Circle.direction (G₁ (1, u)) (n₁ _),
        Circle.continuous_direction (c₁ 1) fun u => n₁ (1, u)⟩ :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => Circle.direction (G₁ p) (n₁ p),
      Circle.continuous_direction hG₁ n₁⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have d₂ : Circle.degree ⟨fun u => Circle.direction (G₂ (0, u)) (n₂ _),
        Circle.continuous_direction (c₂ 0) fun u => n₂ (0, u)⟩ =
      Circle.degree ⟨fun u => Circle.direction (G₂ (1, u)) (n₂ _),
        Circle.continuous_direction (c₂ 1) fun u => n₂ (1, u)⟩ :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => Circle.direction (G₂ p) (n₂ p),
      Circle.continuous_direction hG₂ n₂⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have d₃ : Circle.degree ⟨fun u => Circle.direction (G₃ (0, u)) (n₃ _),
        Circle.continuous_direction (c₃ 0) fun u => n₃ (0, u)⟩ =
      Circle.degree ⟨fun u => Circle.direction (G₃ (1, u)) (n₃ _),
        Circle.continuous_direction (c₃ 1) fun u => n₃ (1, u)⟩ :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => Circle.direction (G₃ p) (n₃ p),
      Circle.continuous_direction hG₃ n₃⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have e₀ : Circle.degree ⟨fun u => Circle.direction (G₁ (0, u)) (n₁ _),
      Circle.continuous_direction (c₁ 0) fun u => n₁ (0, u)⟩ = 1 := by
    rw [← Circle.degree_id]
    refine congrArg Circle.degree (ContinuousMap.ext fun u => Subtype.ext ?_)
    change G₁ (0, u) / ‖G₁ (0, u)‖ = u
    have h1 : G₁ (0, u) = u := by
      change complexCoord (h (0, u)) - a = u
      rw [h0, complexCoord_roundCircle, add_sub_cancel_right]
    rw [h1, Circle.norm_coe, Complex.ofReal_one, div_one]
  have e₁ := degree_direction_congr_fun (c₁ 1) (fun u => n₁ (1, u)) (c₂ 1) (fun u => n₂ (1, u))
    fun u => by
      change complexCoord (h (1, u)) - a = complexCoord (h (1, u)) - complexCoord (β 1)
      rw [hβ1, complexCoord_center]
  have e₂ := degree_direction_congr_fun (c₂ 0) (fun u => n₂ (0, u)) (c₃ 0) (fun u => n₃ (0, u))
    fun u => by
      change complexCoord (h (1, u)) - complexCoord (β 0) =
        complexCoord (h (1, u)) - complexCoord (β 0) + (((0 : Icc (0 : ℝ) 1) : ℝ) : ℂ)
      rw [Icc.coe_zero, Complex.ofReal_zero, add_zero]
  have e₃ := Circle.degree_direction_eq_zero_of_re_pos (c₃ 1) (fun u => n₃ (1, u)) fun u => by
    rw [re₃]
    have h1 : 0 ≤ (h (1, u)).val 0 := (h (1, u)).2
    change 0 < (h (1, u)).val 0 + ((1 : Icc (0 : ℝ) 1) : ℝ)
    rw [Icc.coe_one]
    linarith
  have : (1 : ℤ) = 0 := by
    rw [← e₀, d₁, e₁, ← d₂, e₂, d₃, e₃]
  exact one_ne_zero this

/-! ### Tangent lines -/

/-- The differential of the round circle at the point `z + a` takes its values on the line
orthogonal to `z`: the tangent line of the circle is orthogonal to the radius. -/
theorem mfderiv_roundCircle_apply_orthogonal (a : ℝ) (ha : 1 ≤ a) (z : Circle)
    (v : TangentSpace (𝓡 1) z) {x : EuclideanSpace ℝ (Fin 2)}
    (hxv : mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle a ha) z v = x) :
    x 0 * (z : ℂ).re + x 1 * (z : ℂ).im = 0 := by
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (roundCircle a ha z) :=
    (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2)).mdifferentiableAt
  have hx : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (roundCircle a ha) z :=
    (contMDiff_roundCircle a ha z).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z :=
    (contMDiff_circle_coe z).mdifferentiableAt (by simp)
  have hL := (hasFDerivAt_shift a (z : ℂ)).hasMFDerivAt
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 2) ∘ roundCircle a ha) z =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (roundCircle a ha z)).comp
        (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle a ha) z) :=
    mfderiv_comp z hval hx
  have h2 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (shift a ∘ fun z : Circle => (z : ℂ)) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (shift a) (z : ℂ)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) :=
    mfderiv_comp z hL.mdifferentiableAt hc
  have h4 : ((𝓡∂ 2) ∘ roundCircle a ha) = (shift a ∘ fun z : Circle => (z : ℂ)) := rfl
  rw [h4, h2, hL.mfderiv, (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2)).mfderiv] at h1
  have h5 := congrArg
    (fun L : TangentSpace (𝓡 1) z →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) h1
  set w : ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z v with hw
  have h6 : x = planeEquiv w := hxv.symm.trans h5.symm
  have hr : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z).range = (ℝ ∙ (z : ℂ))ᗮ := by
    have := finrank_real_complex_fact'
    convert! range_mvfderiv_subtypeVal (E := ℂ) (n := 1) z
  have hmem : w ∈ (ℝ ∙ (z : ℂ))ᗮ := by
    rw [← hr]
    exact ⟨v, rfl⟩
  have hin : inner ℝ (z : ℂ) w = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hmem
  rw [Complex.inner] at hin
  have e0 : planeEquiv w 0 = w.re := by
    have h := shift_apply_zero 0 w
    rwa [shift, Complex.ofReal_zero, add_zero, add_zero] at h
  have e1 : planeEquiv w 1 = w.im := by
    have h := shift_apply_one 0 w
    rwa [shift, Complex.ofReal_zero, add_zero] at h
  rw [h6, e0, e1]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hin
  linarith

/-- The round circle about `(2, 0)` at a point of the axis `x₁ = 0` and the radial segment
have tangent lines which meet only in the zero vector: the first is orthogonal to the axis,
the second is the axis. -/
theorem range_mfderiv_roundCircle_inf_range_mfderiv_radialSegment {z : Circle}
    (hz : (z : ℂ).im = 0) (t : Icc (0 : ℝ) 1) :
    (LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle 2 one_le_two) z).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ⊓
      (LinearMap.range (mfderiv (𝓡∂ 1) (𝓡∂ 2) radialSegment t).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
  have h1 := mfderiv_roundCircle_apply_orthogonal 2 one_le_two z v hv
  have hre : (z : ℂ).re ≠ 0 := fun h => by
    have h2 := circle_re_sq_add_im_sq z
    rw [h, hz] at h2
    norm_num at h2
  obtain ⟨k, hk⟩ := exists_mfderiv_arc_eq_smul
    (fun t ht => by rw [radialPath_apply_zero]; exact mul_nonneg zero_le_two ht.1)
    contDiff_radialPath t w
  have hx0 : x 0 = 0 := by
    rw [hz, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hre
  have hx1 : x 1 = 0 := by
    have h2 : x = k • deriv radialPath t := hw.symm.trans hk
    rw [h2, (hasDerivAt_radialPath t).deriv]
    simp
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

end Manifold.HalfPlane
