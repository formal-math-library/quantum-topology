/-
Ideal triangles of the upper half-plane and the developed square.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Lemmas.Teichmuller.ShearTriangle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ideal triangles of the upper half-plane

The ideal triangle of the upper half-plane with vertices `∞, a, b` is parametrised by the
barycentric coordinates of the ideal triangle.

The last section develops a square cut by a diagonal as two ideal triangles next to each other.

## Main statements

* `Teichmuller.idealVertex_neBot`: each missing vertex is a limit of points of the triangle.
* `Teichmuller.idealPoint`, `Teichmuller.idealPoint_injOn`: the parametrisation of the triangle
  `∞, a, b`, and its injectivity.
* `Teichmuller.squareSide`, `Teichmuller.squareTriangulation`, `Teichmuller.squareDev`: the
  square cut by a diagonal and its development onto the ideal triangles with vertices `∞, -1, 0`
  and `∞, 0, t`, which is continuous and injective.
* `Teichmuller.exists_square_development`: the developed square, without its names.
-/

open Topology Filter UpperHalfPlane

namespace Teichmuller

/-! ### The ideal triangle with vertices `∞, a, b` -/

/-- The missing vertex `k` of the ideal triangle is a limit of points of the triangle. -/
theorem idealVertex_neBot (k : Fin 3) :
    (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1))).NeBot := by
  rw [← mem_closure_iff_comap_neBot]
  let c : ℝ → Fin 3 → ℝ := fun s i => if i = k then 1 - 2 * s else s
  have hc : Continuous c := by
    refine continuous_pi fun i => ?_
    by_cases h : i = k
    · simp only [c, h, if_true]; fun_prop
    · simp only [c, h, if_false]; fun_prop
  have h0 : c 0 = Pi.single k 1 := by
    ext i
    by_cases h : i = k <;> simp [c, h]
  have ht : Tendsto c (𝓝[>] 0) (𝓝 (Pi.single k 1)) :=
    h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · by_cases h : i = k
    · simp only [c, h, if_true]; linarith
    · simp only [c, h, if_false]; linarith
  · fin_cases k <;> simp [Fin.sum_univ_three, c] <;> ring
  · by_cases h : i = k
    · simp only [c, h, if_true]; intro h'; linarith
    · simp only [c, h, if_false]; intro h'; linarith

/-- The point with barycentric coordinates `y` of the ideal triangle of the upper half-plane with
vertices `∞, a, b`, as a complex number: the vertex `0` of the triangle is at `∞`, the vertex `1`
at `a` and the vertex `2` at `b`. -/
noncomputable def idealPoint (a b : ℝ) (y : Fin 3 → ℝ) : ℂ :=
  ((a * y 1 + b * y 2 : ℝ) + ((y 0 + (b - a) * Real.sqrt (y 1 * y 2) : ℝ) : ℂ) * Complex.I) /
    ((y 1 + y 2 : ℝ) : ℂ)

/-- The real part of a point of the ideal triangle with vertices `∞, a, b`. -/
theorem idealPoint_re (a b : ℝ) (y : Fin 3 → ℝ) :
    (idealPoint a b y).re = (a * y 1 + b * y 2) / (y 1 + y 2) := by
  unfold idealPoint
  rw [Complex.div_ofReal_re]
  simp

/-- The imaginary part of a point of the ideal triangle with vertices `∞, a, b`. -/
theorem idealPoint_im (a b : ℝ) (y : Fin 3 → ℝ) :
    (idealPoint a b y).im = (y 0 + (b - a) * Real.sqrt (y 1 * y 2)) / (y 1 + y 2) := by
  unfold idealPoint
  rw [Complex.div_ofReal_im]
  simp

/-- For `a < b` the points of the ideal triangle with vertices `∞, a, b` lie in the upper
half-plane. -/
theorem idealPoint_im_pos {a b : ℝ} (hab : a < b) {y : Fin 3 → ℝ} (hy : y ∈ Surface.idealTriangle) :
    0 < (idealPoint a b y).im := by
  rw [idealPoint_im]
  have hd := idealTriangle_add_pos hy
  refine div_pos ?_ hd
  have h0 := Surface.idealTriangle_nonneg hy 0
  have h1 := Surface.idealTriangle_nonneg hy 1
  have h2 := Surface.idealTriangle_nonneg hy 2
  have hs : 0 ≤ Real.sqrt (y 1 * y 2) := Real.sqrt_nonneg _
  rcases h0.lt_or_eq with h | h
  · have : 0 ≤ (b - a) * Real.sqrt (y 1 * y 2) := mul_nonneg (by linarith) hs
    linarith
  · have hsum := Surface.idealTriangle_sum hy 0
    simp at hsum
    have l1 := Surface.idealTriangle_lt_one hy 1
    have l2 := Surface.idealTriangle_lt_one hy 2
    have p1 : 0 < y 1 := by linarith
    have p2 : 0 < y 2 := by linarith
    have : 0 < (b - a) * Real.sqrt (y 1 * y 2) :=
      mul_pos (by linarith) (Real.sqrt_pos.2 (mul_pos p1 p2))
    linarith

/-! ### Glued points and the developed square -/

/-- For `a < b` the parametrisation of the ideal triangle with vertices `∞, a, b` by barycentric
coordinates is injective. -/
theorem idealPoint_injOn {a b : ℝ} (hab : a < b) :
    Set.InjOn (idealPoint a b) Surface.idealTriangle := by
  intro y hy y' hy' h
  have hs := idealTriangle_add_pos hy
  have hs' := idealTriangle_add_pos hy'
  have hsum := Surface.idealTriangle_sum_three hy
  have hsum' := Surface.idealTriangle_sum_three hy'
  have n1 := Surface.idealTriangle_nonneg hy 1
  have n2 := Surface.idealTriangle_nonneg hy 2
  have n1' := Surface.idealTriangle_nonneg hy' 1
  have n2' := Surface.idealTriangle_nonneg hy' 2
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [idealPoint_re, idealPoint_re, div_eq_div_iff hs.ne' hs'.ne'] at hre
  rw [idealPoint_im, idealPoint_im, div_eq_div_iff hs.ne' hs'.ne'] at him
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have e2 : y 2 * (y' 1 + y' 2) = y' 2 * (y 1 + y 2) := by
    have : (b - a) * (y 2 * (y' 1 + y' 2) - y' 2 * (y 1 + y 2)) = 0 := by linear_combination hre
    have := (mul_eq_zero.mp this).resolve_left hba
    linarith
  have e1 : y 1 * (y' 1 + y' 2) = y' 1 * (y 1 + y 2) := by linear_combination -e2
  have esq : Real.sqrt (y 1 * y 2) * (y' 1 + y' 2) = Real.sqrt (y' 1 * y' 2) * (y 1 + y 2) := by
    rw [← Real.sqrt_sq hs'.le, ← Real.sqrt_sq hs.le, ← Real.sqrt_mul (mul_nonneg n1 n2),
      ← Real.sqrt_mul (mul_nonneg n1' n2')]
    congr 1
    calc y 1 * y 2 * (y' 1 + y' 2) ^ 2 = (y 1 * (y' 1 + y' 2)) * (y 2 * (y' 1 + y' 2)) := by ring
      _ = (y' 1 * (y 1 + y 2)) * (y' 2 * (y 1 + y 2)) := by rw [e1, e2]
      _ = y' 1 * y' 2 * (y 1 + y 2) ^ 2 := by ring
  have e0 : y 0 * (y' 1 + y' 2) = y' 0 * (y 1 + y 2) := by linear_combination him - (b - a) * esq
  have hss : y 1 + y 2 = y' 1 + y' 2 := by
    have h0 : y 0 = 1 - (y 1 + y 2) := by linarith
    have h0' : y' 0 = 1 - (y' 1 + y' 2) := by linarith
    rw [h0, h0'] at e0
    linarith
  rw [hss] at e0 e1 e2
  funext i
  fin_cases i
  · exact mul_right_cancel₀ hs'.ne' e0
  · exact mul_right_cancel₀ hs'.ne' e1
  · exact mul_right_cancel₀ hs'.ne' e2

/-- The ideal triangles with vertices `∞, -1, 0` and `∞, 0, t`, for `t > 0`, meet only along
their common side, at points with the same parameter. -/
theorem idealPoint_eq_idealPoint {t : ℝ} (ht : 0 < t) {y y' : Fin 3 → ℝ}
    (hy : y ∈ Surface.idealTriangle) (hy' : y' ∈ Surface.idealTriangle)
    (h : idealPoint (-1) 0 y = idealPoint 0 t y') :
    y 1 = 0 ∧ y' 2 = 0 ∧ y' 0 = y 0 ∧ y' 1 = y 2 := by
  have hs := idealTriangle_add_pos hy
  have hs' := idealTriangle_add_pos hy'
  have hsum := Surface.idealTriangle_sum_three hy
  have hsum' := Surface.idealTriangle_sum_three hy'
  have n1 := Surface.idealTriangle_nonneg hy 1
  have n2' := Surface.idealTriangle_nonneg hy' 2
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [idealPoint_re, idealPoint_re, div_eq_div_iff hs.ne' hs'.ne'] at hre
  rw [idealPoint_im, idealPoint_im, div_eq_div_iff hs.ne' hs'.ne'] at him
  have hle : 0 ≤ y 1 * (y' 1 + y' 2) := mul_nonneg n1 hs'.le
  have hle' : 0 ≤ t * y' 2 * (y 1 + y 2) := mul_nonneg (mul_nonneg ht.le n2') hs.le
  have h1 : y 1 * (y' 1 + y' 2) = 0 := by nlinarith
  have h2 : t * y' 2 * (y 1 + y 2) = 0 := by nlinarith
  have y1 : y 1 = 0 := (mul_eq_zero.mp h1).resolve_right hs'.ne'
  have y2' : y' 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact (mul_eq_zero.mp h3).resolve_left ht.ne'
    · exact absurd h3 hs.ne'
  rw [y1, y2'] at him
  simp only [zero_mul, mul_zero, Real.sqrt_zero, add_zero, zero_add] at him
  rw [y1] at hsum
  rw [y2'] at hsum'
  have h0 : y 0 = 1 - y 2 := by linarith
  have h0' : y' 0 = 1 - y' 1 := by linarith
  rw [h0, h0'] at him
  have hfin : y' 1 = y 2 := by linarith
  exact ⟨y1, y2', by rw [h0, h0', hfin], hfin⟩

/-! ### The square cut by a diagonal -/

/-- The side labelling of a square cut by a diagonal into two triangles: the diagonal, labelled
`0`, is the side `2` of the face `0` and the side `0` of the face `1`, and the four sides of the
square are labelled `1, 2, 3, 4`. -/
def squareSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- In the square cut by a diagonal every edge is one side or two. -/
instance instFactSideLeTwoSquareSide : Fact (Surface.SideLeTwo squareSide) :=
  ⟨by unfold Surface.SideLeTwo; decide⟩

/-- The square cut by a diagonal, with its triangulation into two faces. -/
def squareTriangulation :
    Surface.IdealTriangulation (Surface.IdealRealization squareSide) (Fin 2) (Fin 5) :=
  Surface.IdealTriangulation.ofSide squareSide (by decide) Fact.out

/-- The two faces of the square in the upper half-plane, for `t > 0`: the face `0` is the ideal
triangle with vertices `∞, -1, 0` and the face `1` the ideal triangle with vertices `∞, 0, t`. -/
noncomputable def squareFace (t : ℝ) (ht : 0 < t) (f : Fin 2) (y : Surface.idealTriangle) : ℍ :=
  if f = 0 then ⟨idealPoint (-1) 0 y, idealPoint_im_pos (by norm_num) y.2⟩
  else ⟨idealPoint 0 t y, idealPoint_im_pos ht y.2⟩

/-- The two faces of the square agree in the upper half-plane along the diagonal. -/
theorem squareFace_eq_of_sideGlued (t : ℝ) (ht : 0 < t)
    (p q : (_ : Fin 2) × Surface.idealTriangle) (h : Surface.SideGlued squareSide p q) :
    squareFace t ht p.1 p.2 = squareFace t ht q.1 q.2 := by
  have key : ∀ (f f' : Fin 2) (k l : Fin 3), (f, k) ≠ (f', l) → squareSide f k = squareSide f' l →
      (f = 0 ∧ k = 2 ∧ f' = 1 ∧ l = 0) ∨ (f = 1 ∧ k = 0 ∧ f' = 0 ∧ l = 2) := by decide
  have hglue : ∀ y y' : Surface.idealTriangle, (y : Fin 3 → ℝ) 1 = 0 → (y' : Fin 3 → ℝ) 2 = 0 →
      (y' : Fin 3 → ℝ) 0 = (y : Fin 3 → ℝ) 0 → (y' : Fin 3 → ℝ) 1 = (y : Fin 3 → ℝ) 2 →
      squareFace t ht 0 y = squareFace t ht 1 y' := by
    intro y y' e1 e2 e3 e4
    apply UpperHalfPlane.ext
    show idealPoint (-1) 0 y = idealPoint 0 t y'
    simp [idealPoint, e1, e2, e3, e4]
  obtain ⟨f, y⟩ := p
  obtain ⟨f', y'⟩ := q
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  rcases key f f' k l hne hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact hglue y y' hp hq h1 h2
  · exact (hglue y' y hq hp h2.symm h1.symm).symm

/-- The development of the square in the upper half-plane, for `t > 0`: its two faces are sent
onto the ideal triangles with vertices `∞, -1, 0` and `∞, 0, t`. -/
noncomputable def squareDev (t : ℝ) (ht : 0 < t) : Surface.IdealRealization squareSide → ℍ :=
  Surface.IdealRealization.lift (squareFace t ht) (squareFace_eq_of_sideGlued t ht)

/-- The development of the square on its face `0`. -/
theorem squareDev_mk_zero (t : ℝ) (ht : 0 < t) (y : Surface.idealTriangle) :
    (squareDev t ht (Surface.IdealRealization.mk squareSide 0 y) : ℂ) = idealPoint (-1) 0 y :=
  rfl

/-- The development of the square is continuous. -/
theorem continuous_squareDev (t : ℝ) (ht : 0 < t) : Continuous (squareDev t ht) := by
  have hcont : ∀ (a b : ℝ), Continuous fun y : Surface.idealTriangle => idealPoint a b y := by
    intro a b
    have c : ∀ i : Fin 3, Continuous fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) i :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    unfold idealPoint
    refine Continuous.div ?_ ?_ fun y => ?_
    · refine (Complex.continuous_ofReal.comp ?_).add
        ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
      · exact (continuous_const.mul (c 1)).add (continuous_const.mul (c 2))
      · exact (c 0).add (continuous_const.mul (Real.continuous_sqrt.comp ((c 1).mul (c 2))))
    · exact Complex.continuous_ofReal.comp ((c 1).add (c 2))
    · exact_mod_cast (idealTriangle_add_pos y.2).ne'
  refine Surface.IdealRealization.continuous_lift _ fun f => continuous_of_coe _ ?_
  fin_cases f
  · exact hcont (-1) 0
  · exact hcont 0 t

/-- The development of the square is injective. -/
theorem injective_squareDev (t : ℝ) (ht : 0 < t) : Function.Injective (squareDev t ht) := by
  intro q q' hqq
  obtain ⟨f, y, rfl⟩ := Surface.IdealRealization.exists_rep q
  obtain ⟨f', y', rfl⟩ := Surface.IdealRealization.exists_rep q'
  have hcoe := congrArg (fun w : ℍ => (w : ℂ)) hqq
  have hne20 : ((0 : Fin 2), (2 : Fin 3)) ≠ ((1 : Fin 2), (0 : Fin 3)) := by decide
  fin_cases f <;> fin_cases f'
  · have : (y : Fin 3 → ℝ) = y' := idealPoint_injOn (by norm_num) y.2 y'.2 hcoe
    rw [Subtype.ext this]
  · obtain ⟨e1, e2, e3, e4⟩ := idealPoint_eq_idealPoint ht y.2 y'.2 hcoe
    exact Quot.sound ⟨2, 0, hne20, rfl, e1, e2, e3, e4⟩
  · obtain ⟨e1, e2, e3, e4⟩ := idealPoint_eq_idealPoint ht y'.2 y.2 hcoe.symm
    exact (Quot.sound ⟨2, 0, hne20, rfl, e1, e2, e3, e4⟩).symm
  · have : (y : Fin 3 → ℝ) = y' := idealPoint_injOn ht y.2 y'.2 hcoe
    rw [Subtype.ext this]

/-- The square cut by a diagonal: one surface with an ideal triangulation into two faces which,
for every `t > 0`, has a continuous and injective development in the upper half-plane onto the
two ideal triangles with vertices `∞, -1, 0` and `∞, 0, t`. -/
theorem exists_square_development :
    ∃ (S : Type) (_ : TopologicalSpace S) (T : Surface.IdealTriangulation S (Fin 2) (Fin 5)),
      T.side = ![![1, 2, 0], ![0, 3, 4]] ∧ ∀ t : ℝ, 0 < t → ∃ dev : S → ℍ, Continuous dev ∧
      Function.Injective dev ∧
      (∀ y : Surface.idealTriangle, (dev (T.faceMap 0 y) : ℂ) = idealPoint (-1) 0 y) ∧
      (∀ y : Surface.idealTriangle, (dev (T.faceMap 1 y) : ℂ) = idealPoint 0 t y) :=
  ⟨Surface.IdealRealization squareSide, inferInstance, squareTriangulation, rfl, fun t ht =>
    ⟨squareDev t ht, continuous_squareDev t ht, injective_squareDev t ht, fun _ => rfl,
      fun _ => rfl⟩⟩

end Teichmuller
