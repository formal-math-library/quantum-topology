/-
The once-punctured torus, cut into two ideal triangles by three arcs.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.PuncturedTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The once-punctured torus as a triangulated surface

The torus `Circle × Circle` is the unit square with its opposite sides glued, by the map
`(u, v) ↦ (exp (2π u), exp (2π v))`, and the four corners of the square go to the point `(1, 1)`.
The diagonal cuts the square into two triangles; so the once-punctured torus, the torus without
the point `(1, 1)`, is cut into two ideal triangles by three arcs: what is left of the meridian
`Circle × {1}`, of the longitude `{1} × Circle` and of the diagonal.  Two faces, three edges, no
boundary edge.  The file contains the triangulation and lemmas on it; it is used by the tests
of notions which need a triangulated surface with closed curves that are not contractible.

## Main definitions

* `Surface.IdealTriangulation.puncturedTorus`: the ideal triangulation of the once-punctured
  torus with two faces; its edges `0`, `1`, `2` are the arcs of the meridian, of the longitude
  and of the diagonal (`Surface.IdealTriangulation.puncturedTorus_edgeSet_zero`, `_one`,
  `_two`).
-/

open Topology Set

noncomputable section

namespace Surface

namespace IdealTriangulation

/-- The corners of the unit square: the points both of whose coordinates are `0` or `1`. -/
def unitSquareCorners : Set (unitInterval × unitInterval) :=
  {p | ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1)}

/-- The unit square is the union of two triangles along its diagonal `u = v`.  In barycentric
coordinates `x` the point of the triangle `0`, where `v ≤ u`, is `(x 1 + x 2, x 2)`, and the
point of the triangle `1`, where `u ≤ v`, is `(x 1, x 1 + x 2)`; the vertex `0` of both is the
corner `(0, 0)` and the vertices on the diagonal are `(0, 0)` and `(1, 1)`. -/
def unitSquareMap (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : unitInterval × unitInterval :=
  if f = 0 then
    (⟨x 1 + x 2, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩,
      ⟨x 2, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩)
  else
    (⟨x 1, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩,
      ⟨x 1 + x 2, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩)

/-- The point of the triangle `0` with barycentric coordinates `x` is `(x 1 + x 2, x 2)`. -/
theorem unitSquareMap_zero (x : stdSimplex ℝ (Fin 3)) :
    ((unitSquareMap 0 x).1 : ℝ) = x 1 + x 2 ∧ ((unitSquareMap 0 x).2 : ℝ) = x 2 := by
  simp [unitSquareMap]

/-- The point of the triangle `1` with barycentric coordinates `x` is `(x 1, x 1 + x 2)`. -/
theorem unitSquareMap_one (x : stdSimplex ℝ (Fin 3)) :
    ((unitSquareMap 1 x).1 : ℝ) = x 1 ∧ ((unitSquareMap 1 x).2 : ℝ) = x 1 + x 2 := by
  simp [unitSquareMap]

/-- The points of the two triangles depend continuously on their barycentric coordinates. -/
theorem continuous_unitSquareMap (f : Fin 2) : Continuous (unitSquareMap f) := by
  have h : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have h12 : Continuous fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 :=
    (h 1).add (h 2)
  refine Continuous.prodMk (f := fun x => (unitSquareMap f x).1) (g := fun x => (unitSquareMap f x).2)
    (IsInducing.subtypeVal.continuous_iff.2 ?_) (IsInducing.subtypeVal.continuous_iff.2 ?_)
  · fin_cases f
    · simpa [unitSquareMap, Function.comp_def] using h12
    · simpa [unitSquareMap, Function.comp_def] using h 1
  · fin_cases f
    · simpa [unitSquareMap, Function.comp_def] using h 2
    · simpa [unitSquareMap, Function.comp_def] using h12

/-- Every point of the unit square lies in one of the two triangles. -/
theorem unitSquareMap_cover (y : unitInterval × unitInterval) :
    ∃ f x, unitSquareMap f x = y := by
  obtain ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩ := y
  rcases le_total v u with h | h
  · have hx : ![1 - u, u - v, v] ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
      fin_cases i <;> simp <;> linarith
    refine ⟨0, ⟨_, hx⟩, ?_⟩
    ext <;> simp [unitSquareMap]
  · have hx : ![1 - v, u, v - u] ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
      fin_cases i <;> simp <;> linarith
    refine ⟨1, ⟨_, hx⟩, ?_⟩
    ext <;> simp [unitSquareMap]

/-- The corners of the unit square are the vertices of the two triangles. -/
theorem unitSquareMap_mem_corners (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    unitSquareMap f x ∈ unitSquareCorners ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
  have e0 := unitSquareMap_zero x
  have e1 := unitSquareMap_one x
  simp only [unitSquareCorners, Set.mem_ofPred_eq, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  change _ ↔ x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1
  fin_cases f
  · change (((unitSquareMap 0 x).1 : ℝ) = 0 ∨ ((unitSquareMap 0 x).1 : ℝ) = 1) ∧
      (((unitSquareMap 0 x).2 : ℝ) = 0 ∨ ((unitSquareMap 0 x).2 : ℝ) = 1) ↔ _
    rw [e0.1, e0.2]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · left; linarith
      · left; linarith
      · right; left; linarith
      · right; right; linarith
    · rintro (h | h | h)
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
  · change (((unitSquareMap 1 x).1 : ℝ) = 0 ∨ ((unitSquareMap 1 x).1 : ℝ) = 1) ∧
      (((unitSquareMap 1 x).2 : ℝ) = 0 ∨ ((unitSquareMap 1 x).2 : ℝ) = 1) ↔ _
    rw [e1.1, e1.2]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · left; linarith
      · right; right; linarith
      · right; left; linarith
      · right; left; linarith
    · rintro (h | h | h)
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
      · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩

/-- For `a` and `b` between `0` and `1`, the points `exp (2π a)` and `exp (2π b)` of the circle
are equal exactly when `a = b` or `a` and `b` are the two ends `0` and `1`. -/
theorem circle_exp_two_pi_mul_eq_iff {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) ↔
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  have hpi := Real.pi_pos
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have hab : a = b + m := by
      have h2 : 2 * Real.pi * (a - (b + m)) = 0 := by linarith
      have h3 : a - (b + m) = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (by positivity)
        · exact h
      linarith
    have hm1 : (m : ℝ) ≤ 1 := by linarith [ha.2, hb.1]
    have hm2 : (-1 : ℝ) ≤ m := by linarith [ha.1, hb.2]
    have hm1' : m ≤ 1 := by exact_mod_cast hm1
    have hm2' : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hab
      constructor <;> linarith [ha.1, hb.2]
    · left
      push_cast at hab
      linarith
    · right; right
      push_cast at hab
      constructor <;> linarith [ha.2, hb.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩

/-- For `a` between `0` and `1`, the point `exp (2π a)` of the circle is `1` exactly when `a`
is `0` or `1`. -/
theorem circle_exp_two_pi_mul_eq_one_iff {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * Real.pi * a) = 1 ↔ a = 0 ∨ a = 1 := by
  have h := circle_exp_two_pi_mul_eq_iff ha (b := 0) ⟨le_rfl, zero_le_one⟩
  rw [mul_zero, Circle.exp_zero] at h
  rw [h]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- Every point of the circle is `exp (2π a)` for some `a` between `0` and `1`. -/
theorem exists_circle_exp_two_pi_mul (z : Circle) :
    ∃ a ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * a) = z := by
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := Complex.arg_le_pi (z : ℂ)
  rcases le_or_gt 0 (Complex.arg (z : ℂ)) with h0 | h0
  · refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [mul_div_cancel₀ _ (by positivity)]
      exact Circle.exp_arg z
  · refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
    · have : -1 ≤ Complex.arg (z : ℂ) / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    · have : Complex.arg (z : ℂ) / (2 * Real.pi) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h0.le (by positivity)
      linarith
    · rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one, Circle.exp_add_two_pi]
      exact Circle.exp_arg z

/-- The point of the torus over a point `(u, v)` of the unit square:
`(exp (2π u), exp (2π v))`. -/
def torusPoint (p : unitInterval × unitInterval) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * (p.1 : ℝ)), Circle.exp (2 * Real.pi * (p.2 : ℝ)))

/-- The map of the square onto the torus is continuous. -/
theorem continuous_torusPoint : Continuous torusPoint := by
  unfold torusPoint
  fun_prop

/-- Two points of the square go to the same point of the torus exactly when each of their
coordinates agrees or is `0` for one and `1` for the other. -/
theorem torusPoint_eq_iff (p q : unitInterval × unitInterval) :
    torusPoint p = torusPoint q ↔
      ((p.1 : ℝ) = q.1 ∨ ((p.1 : ℝ) = 0 ∧ (q.1 : ℝ) = 1) ∨ ((p.1 : ℝ) = 1 ∧ (q.1 : ℝ) = 0)) ∧
      ((p.2 : ℝ) = q.2 ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 1) ∨ ((p.2 : ℝ) = 1 ∧ (q.2 : ℝ) = 0)) := by
  unfold torusPoint
  rw [Prod.mk.injEq, circle_exp_two_pi_mul_eq_iff p.1.2 q.1.2,
    circle_exp_two_pi_mul_eq_iff p.2.2 q.2.2]

/-- A point of the square goes to the point `(1, 1)` of the torus exactly when it is a
corner. -/
theorem torusPoint_eq_one_iff (p : unitInterval × unitInterval) :
    torusPoint p = 1 ↔ p ∈ unitSquareCorners := by
  unfold torusPoint unitSquareCorners
  rw [Prod.mk_eq_one, circle_exp_two_pi_mul_eq_one_iff p.1.2,
    circle_exp_two_pi_mul_eq_one_iff p.2.2]
  rfl

/-- The square covers the torus. -/
theorem torusPoint_surjective : Function.Surjective torusPoint := by
  rintro ⟨z, w⟩
  obtain ⟨a, ha, rfl⟩ := exists_circle_exp_two_pi_mul z
  obtain ⟨b, hb, rfl⟩ := exists_circle_exp_two_pi_mul w
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- The side labelling of the torus cut along the meridian, the longitude and the diagonal: the
edge `0` is the meridian, the edge `1` the longitude and the edge `2` the diagonal. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![2, 0, 1]]

/-- The two triangles of the torus: the images of the two triangles of the unit square below and
above the diagonal. -/
def torusMap (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : Circle × Circle :=
  torusPoint (unitSquareMap f x)

/-- The two triangle maps of the torus are continuous. -/
theorem continuous_torusMap (f : Fin 2) : Continuous (torusMap f) :=
  continuous_torusPoint.comp (continuous_unitSquareMap f)

/-- The two triangles cover the torus. -/
theorem torusMap_cover (y : Circle × Circle) : ∃ f x, torusMap f x = y := by
  obtain ⟨p, rfl⟩ := torusPoint_surjective y
  obtain ⟨f, x, hx⟩ := unitSquareMap_cover p
  exact ⟨f, x, congrArg torusPoint hx⟩

/-- A point of a triangle goes to the point `(1, 1)` of the torus exactly when it is a vertex. -/
theorem torusMap_mem_singleton (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    torusMap f x ∈ ({1} : Set (Circle × Circle)) ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  rw [mem_singleton_iff, ← unitSquareMap_mem_corners f x]
  exact torusPoint_eq_one_iff _

/-- The triangle below the diagonal is embedded in the torus, its vertices left out. -/
theorem torus00 (x y : idealTriangle) :
    torusMap 0 (toSimplex x) = torusMap 0 (toSimplex y) ↔
      (⟨0, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨0, y⟩ ∨ SideGlued torusSide ⟨0, x⟩ ⟨0, y⟩ := by
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  unfold torusMap
  rw [torusPoint_eq_iff, (unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_zero _).1,
    (unitSquareMap_zero _).2]
  simp only [toSimplex_apply]
  constructor
  · rintro ⟨hu | ⟨hu, hu'⟩ | ⟨hu, hu'⟩, hv | ⟨hv, hv'⟩ | ⟨hv, hv'⟩⟩ <;>
      first
        | (exfalso; linarith)
        | (left
           rw [idealTriangle_ext (x := x) (y := y) (by linarith) (by linarith) (by linarith)])
  · rintro (h | h)
    · rw [Sigma.mk.injEq] at h
      rw [eq_of_heq h.2]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
      exfalso
      fin_cases k <;> fin_cases l <;> simp [torusSide] at hs hne

/-- A point of the lower triangle and a point of the upper triangle have the same image in the
torus exactly when they are glued: along the diagonal, along the meridian, where the bottom of
the square meets its top, or along the longitude, where its right side meets its left side. -/
theorem torus01 (x y : idealTriangle) :
    torusMap 0 (toSimplex x) = torusMap 1 (toSimplex y) ↔
      (⟨0, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨1, y⟩ ∨ SideGlued torusSide ⟨0, x⟩ ⟨1, y⟩ := by
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  unfold torusMap
  rw [torusPoint_eq_iff, (unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_one _).1,
    (unitSquareMap_one _).2]
  simp only [toSimplex_apply]
  constructor
  · rintro ⟨hu | ⟨hu, hu'⟩ | ⟨hu, hu'⟩, hv | ⟨hv, hv'⟩ | ⟨hv, hv'⟩⟩
    · refine Or.inr ⟨2, 0, by simp, rfl, ?_, ?_, ?_, ?_⟩
      · show (x : Fin 3 → ℝ) 1 = 0
        linarith
      · show (y : Fin 3 → ℝ) 2 = 0
        linarith
      · show (y : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 0
        linarith
      · show (y : Fin 3 → ℝ) 1 = (x : Fin 3 → ℝ) 2
        linarith
    · refine Or.inr ⟨0, 1, by simp, rfl, ?_, ?_, ?_, ?_⟩
      · show (x : Fin 3 → ℝ) 2 = 0
        linarith
      · show (y : Fin 3 → ℝ) 0 = 0
        linarith
      · show (y : Fin 3 → ℝ) 1 = (x : Fin 3 → ℝ) 1
        linarith
      · show (y : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 0
        linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · refine Or.inr ⟨1, 2, by simp, rfl, ?_, ?_, ?_, ?_⟩
      · show (x : Fin 3 → ℝ) 0 = 0
        linarith
      · show (y : Fin 3 → ℝ) 1 = 0
        linarith
      · show (y : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 2
        linarith
      · show (y : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 1
        linarith
    · exfalso; linarith
    · exfalso; linarith
  · rintro (h | h)
    · simp at h
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
      fin_cases k <;> fin_cases l <;>
        first
          | (exfalso; simp [torusSide] at hs; done)
          | (simp at hp hq h1 h2
             constructor <;>
               first
                 | (left; linarith)
                 | (right; left; constructor <;> linarith)
                 | (right; right; constructor <;> linarith))

/-- The symmetric statement for a point of the upper and a point of the lower triangle. -/
theorem torus10 (x y : idealTriangle) :
    torusMap 1 (toSimplex x) = torusMap 0 (toSimplex y) ↔
      (⟨1, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨0, y⟩ ∨ SideGlued torusSide ⟨1, x⟩ ⟨0, y⟩ := by
  rw [eq_comm, torus01]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- The triangle above the diagonal is embedded in the torus, its vertices left out. -/
theorem torus11 (x y : idealTriangle) :
    torusMap 1 (toSimplex x) = torusMap 1 (toSimplex y) ↔
      (⟨1, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨1, y⟩ ∨ SideGlued torusSide ⟨1, x⟩ ⟨1, y⟩ := by
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  unfold torusMap
  rw [torusPoint_eq_iff, (unitSquareMap_one _).1, (unitSquareMap_one _).2, (unitSquareMap_one _).1,
    (unitSquareMap_one _).2]
  simp only [toSimplex_apply]
  constructor
  · rintro ⟨hu | ⟨hu, hu'⟩ | ⟨hu, hu'⟩, hv | ⟨hv, hv'⟩ | ⟨hv, hv'⟩⟩ <;>
      first
        | (exfalso; linarith)
        | (left
           rw [idealTriangle_ext (x := x) (y := y) (by linarith) (by linarith) (by linarith)])
  · rintro (h | h)
    · rw [Sigma.mk.injEq] at h
      rw [eq_of_heq h.2]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
      exfalso
      fin_cases k <;> fin_cases l <;> simp [torusSide] at hs hne

/-- Two points of the triangles have the same image in the torus exactly when they are equal or
glued. -/
theorem torusMap_eq_iff (p q : (_ : Fin 2) × idealTriangle) :
    torusMap p.1 (toSimplex p.2) = torusMap q.1 (toSimplex q.2) ↔
      p = q ∨ SideGlued torusSide p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨f', y⟩ := q
  fin_cases f <;> fin_cases f'
  · exact torus00 x y
  · exact torus01 x y
  · exact torus10 x y
  · exact torus11 x y

/-- Each of the three edges of the cut torus is a side of a triangle. -/
theorem torusSide_surjective (e : Fin 3) : ∃ f k, torusSide f k = e := by
  fin_cases e
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨0, 2, rfl⟩

/-- No edge of the cut torus is a side three times. -/
theorem torusSide_le_two : SideLeTwo torusSide := by
  intro p q r
  revert p q r
  decide

/-- The points of the torus over the two triangles, in coordinates. -/
theorem torusMap_zero (x : stdSimplex ℝ (Fin 3)) :
    torusMap 0 x = (Circle.exp (2 * Real.pi * (x 1 + x 2)), Circle.exp (2 * Real.pi * x 2)) := by
  unfold torusMap torusPoint
  rw [(unitSquareMap_zero x).1, (unitSquareMap_zero x).2]

/-- The points of the torus over the upper triangle, in coordinates. -/
theorem torusMap_one (x : stdSimplex ℝ (Fin 3)) :
    torusMap 1 x = (Circle.exp (2 * Real.pi * x 1), Circle.exp (2 * Real.pi * (x 1 + x 2))) := by
  unfold torusMap torusPoint
  rw [(unitSquareMap_one x).1, (unitSquareMap_one x).2]

/-- The once-punctured torus, the torus `Circle × Circle` without the point `(1, 1)`, cut into
two ideal triangles by the arcs of the meridian `Circle × {1}`, of the longitude `{1} × Circle`
and of the diagonal. -/
def puncturedTorus : IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3) :=
  ofClosed {1} torusSide torusSide_surjective torusSide_le_two torusMap continuous_torusMap
    (fun y _ => torusMap_cover y) torusMap_mem_singleton torusMap_eq_iff

/-- The points of the two faces of the cut torus. -/
theorem puncturedTorus_faceMap_coe (f : Fin 2) (x : idealTriangle) :
    ((puncturedTorus.faceMap f x : Surface.puncturedTorus) : Circle × Circle) =
      torusMap f (toSimplex x) :=
  rfl

/-- A point of the circle other than `1` is `exp (2π a)` for some `a` strictly between `0`
and `1`. -/
theorem exists_circle_exp_two_pi_mul_of_ne_one {z : Circle} (hz : z ≠ 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ Circle.exp (2 * Real.pi * a) = z := by
  obtain ⟨a, ha, rfl⟩ := exists_circle_exp_two_pi_mul z
  have hne : ¬ (a = 0 ∨ a = 1) := fun h => hz ((circle_exp_two_pi_mul_eq_one_iff ha).2 h)
  push Not at hne
  exact ⟨a, lt_of_le_of_ne ha.1 (Ne.symm hne.1), lt_of_le_of_ne ha.2 hne.2, rfl⟩

/-- The point with barycentric coordinates `(0, 1 - t, t)` lies in the ideal triangle for
`0 < t < 1`. -/
theorem sideOne_mem {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (![0, 1 - t, t] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, by simp, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith

/-- The point with barycentric coordinates `(1 - t, 0, t)` lies in the ideal triangle for
`0 < t < 1`. -/
theorem sideTwo_mem {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (![1 - t, 0, t] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, by simp, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith

/-- The edge `0` of the cut torus is the arc of the meridian `Circle × {1}`. -/
theorem puncturedTorus_edgeSet_zero :
    puncturedTorus.edgeSet 0 = {p : Surface.puncturedTorus | (p : Circle × Circle).2 = 1} := by
  ext p
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨a0, a1, a2, as, -⟩ := idealTriangle_facts x
    have hs : puncturedTorus.side f k = torusSide f k := rfl
    rw [hs] at hk
    show ((puncturedTorus.faceMap f x : Surface.puncturedTorus) : Circle × Circle).2 = 1
    rw [puncturedTorus_faceMap_coe]
    fin_cases f <;> fin_cases k <;> simp [torusSide] at hk
    · have hx' : (x : Fin 3 → ℝ) 2 = 0 := hx
      show (torusMap 0 (toSimplex x)).2 = 1
      rw [torusMap_zero]
      show Circle.exp (2 * Real.pi * (x : Fin 3 → ℝ) 2) = 1
      rw [hx', mul_zero, Circle.exp_zero]
    · have hx' : (x : Fin 3 → ℝ) 0 = 0 := hx
      show (torusMap 1 (toSimplex x)).2 = 1
      rw [torusMap_one]
      have h1 : (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := by linarith
      show Circle.exp (2 * Real.pi * ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2)) = 1
      rw [h1, mul_one, Circle.exp_two_pi]
  · intro hp
    have hp' : (p : Circle × Circle).2 = 1 := hp
    have hz : (p : Circle × Circle).1 ≠ 1 := fun h => p.2 (Prod.ext h hp')
    obtain ⟨a, h0, h1, ha⟩ := exists_circle_exp_two_pi_mul_of_ne_one hz
    refine ⟨0, 0, ⟨_, sideZero_mem h0 h1⟩, rfl, by simp, Subtype.ext ?_⟩
    rw [puncturedTorus_faceMap_coe, torusMap_zero]
    refine Prod.ext ?_ ?_
    · show Circle.exp (2 * Real.pi * ((![1 - a, a, 0] : Fin 3 → ℝ) 1 +
        (![1 - a, a, 0] : Fin 3 → ℝ) 2)) = (p : Circle × Circle).1
      rw [← ha]
      simp
    · show Circle.exp (2 * Real.pi * (![1 - a, a, 0] : Fin 3 → ℝ) 2) = (p : Circle × Circle).2
      rw [hp']
      simp

/-- The edge `1` of the cut torus is the arc of the longitude `{1} × Circle`. -/
theorem puncturedTorus_edgeSet_one :
    puncturedTorus.edgeSet 1 = {p : Surface.puncturedTorus | (p : Circle × Circle).1 = 1} := by
  ext p
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨a0, a1, a2, as, -⟩ := idealTriangle_facts x
    have hs : puncturedTorus.side f k = torusSide f k := rfl
    rw [hs] at hk
    show ((puncturedTorus.faceMap f x : Surface.puncturedTorus) : Circle × Circle).1 = 1
    rw [puncturedTorus_faceMap_coe]
    fin_cases f <;> fin_cases k <;> simp [torusSide] at hk
    · have hx' : (x : Fin 3 → ℝ) 0 = 0 := hx
      show (torusMap 0 (toSimplex x)).1 = 1
      rw [torusMap_zero]
      have h1 : (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := by linarith
      show Circle.exp (2 * Real.pi * ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2)) = 1
      rw [h1, mul_one, Circle.exp_two_pi]
    · have hx' : (x : Fin 3 → ℝ) 1 = 0 := hx
      show (torusMap 1 (toSimplex x)).1 = 1
      rw [torusMap_one]
      show Circle.exp (2 * Real.pi * (x : Fin 3 → ℝ) 1) = 1
      rw [hx', mul_zero, Circle.exp_zero]
  · intro hp
    have hp' : (p : Circle × Circle).1 = 1 := hp
    have hz : (p : Circle × Circle).2 ≠ 1 := fun h => p.2 (Prod.ext hp' h)
    obtain ⟨b, h0, h1, hb⟩ := exists_circle_exp_two_pi_mul_of_ne_one hz
    refine ⟨0, 1, ⟨_, sideOne_mem h0 h1⟩, rfl, by simp, Subtype.ext ?_⟩
    rw [puncturedTorus_faceMap_coe, torusMap_zero]
    refine Prod.ext ?_ ?_
    · show Circle.exp (2 * Real.pi * ((![0, 1 - b, b] : Fin 3 → ℝ) 1 +
        (![0, 1 - b, b] : Fin 3 → ℝ) 2)) = (p : Circle × Circle).1
      rw [hp']
      simp
    · show Circle.exp (2 * Real.pi * (![0, 1 - b, b] : Fin 3 → ℝ) 2) = (p : Circle × Circle).2
      rw [← hb]
      simp

/-- The edge `2` of the cut torus is the arc of the diagonal. -/
theorem puncturedTorus_edgeSet_two :
    puncturedTorus.edgeSet 2 = {p : Surface.puncturedTorus |
      (p : Circle × Circle).1 = (p : Circle × Circle).2} := by
  ext p
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨a0, a1, a2, as, -⟩ := idealTriangle_facts x
    have hs : puncturedTorus.side f k = torusSide f k := rfl
    rw [hs] at hk
    show ((puncturedTorus.faceMap f x : Surface.puncturedTorus) : Circle × Circle).1 =
      ((puncturedTorus.faceMap f x : Surface.puncturedTorus) : Circle × Circle).2
    rw [puncturedTorus_faceMap_coe]
    fin_cases f <;> fin_cases k <;> simp [torusSide] at hk
    · have hx' : (x : Fin 3 → ℝ) 1 = 0 := hx
      show (torusMap 0 (toSimplex x)).1 = (torusMap 0 (toSimplex x)).2
      rw [torusMap_zero]
      show Circle.exp (2 * Real.pi * ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2)) =
        Circle.exp (2 * Real.pi * (x : Fin 3 → ℝ) 2)
      rw [hx', zero_add]
    · have hx' : (x : Fin 3 → ℝ) 2 = 0 := hx
      show (torusMap 1 (toSimplex x)).1 = (torusMap 1 (toSimplex x)).2
      rw [torusMap_one]
      show Circle.exp (2 * Real.pi * (x : Fin 3 → ℝ) 1) =
        Circle.exp (2 * Real.pi * ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2))
      rw [hx', add_zero]
  · intro hp
    have hp' : (p : Circle × Circle).1 = (p : Circle × Circle).2 := hp
    have hz : (p : Circle × Circle).1 ≠ 1 := fun h => p.2 (Prod.ext h (hp' ▸ h))
    obtain ⟨a, h0, h1, ha⟩ := exists_circle_exp_two_pi_mul_of_ne_one hz
    refine ⟨0, 2, ⟨_, sideTwo_mem h0 h1⟩, rfl, by simp, Subtype.ext ?_⟩
    rw [puncturedTorus_faceMap_coe, torusMap_zero]
    refine Prod.ext ?_ ?_
    · show Circle.exp (2 * Real.pi * ((![1 - a, 0, a] : Fin 3 → ℝ) 1 +
        (![1 - a, 0, a] : Fin 3 → ℝ) 2)) = (p : Circle × Circle).1
      rw [← ha]
      simp
    · show Circle.exp (2 * Real.pi * (![1 - a, 0, a] : Fin 3 → ℝ) 2) = (p : Circle × Circle).2
      rw [← hp', ← ha]
      simp

/-- The family of the edges of the cut torus: the arcs of the meridian, of the longitude and of
the diagonal. -/
theorem range_puncturedTorus_edgeSet :
    range puncturedTorus.edgeSet =
      {{p : Surface.puncturedTorus | (p : Circle × Circle).2 = 1},
        {p : Surface.puncturedTorus | (p : Circle × Circle).1 = 1},
        {p : Surface.puncturedTorus | (p : Circle × Circle).1 = (p : Circle × Circle).2}} := by
  ext a
  constructor
  · rintro ⟨e, rfl⟩
    fin_cases e
    · exact Or.inl puncturedTorus_edgeSet_zero
    · exact Or.inr (Or.inl puncturedTorus_edgeSet_one)
    · exact Or.inr (Or.inr puncturedTorus_edgeSet_two)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, puncturedTorus_edgeSet_zero⟩
    · exact ⟨1, puncturedTorus_edgeSet_one⟩
    · exact ⟨2, puncturedTorus_edgeSet_two⟩

/-- No edge of the cut torus is a boundary edge: each is a side of both triangles. -/
theorem not_puncturedTorus_isBoundaryEdge (e : Fin 3) : ¬ puncturedTorus.IsBoundaryEdge e := by
  have h : ∀ e : Fin 3, puncturedTorus.IsBoundaryEdge e ↔
      ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := fun _ => Iff.rfl
  rw [h]
  unfold ExistsUnique
  revert e
  decide

end IdealTriangulation

end Surface

end
