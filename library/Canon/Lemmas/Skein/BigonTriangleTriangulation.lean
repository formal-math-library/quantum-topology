/-
The strip without a point of its right edge, triangulated by one ideal triangle.
-/
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The strip without a point of its right edge as a smooth ideal triangle

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge is an ideal triangle: its
vertices are the removed point and the two ends of the strip, and its sides are the lower right
edge, the upper right edge and the left edge.  This file gives a smooth parametrisation by the
ideal triangle, with an explicit inverse.

A point of the triangle with barycentric coordinates `(u, x₁, v)` goes to the point
`(1 - 4 u v / (1 - Y²), 1/2 + Y / (1 - Y²))` of the strip, where `Y = v² - u²`.  The complex
square `(v + i u)² = Y + 2 i u v` maps the triangle onto the part `0 ≤ 2 X ≤ 1 - Y²` of the upper
half-plane, the vertex `1` to the origin and the side `u + v = 1` to the parabola
`2 X = 1 - Y²`; the second map straightens the parabola and stretches `-1 < Y < 1` to the line.
So the side `0` (where `v = 0`) goes to the lower right edge, the side `1` (where `u = 0`) to the
upper right edge and the side `2` (where `u + v = 1`) to the left edge.

## Main definitions and statements

* `Manifold.exists_basis_mfderivWithin_of_plane`: a map into an oriented surface with
  orientation-preserving plane coordinates is positively immersed where its Jacobian determinant
  in these coordinates is positive.
* `Skein.BigonTriangle.triangleHomeomorph`: the homeomorphism from the ideal triangle.
* `Skein.BigonTriangle.triangulation`: the ideal triangulation of the surface by one triangle.
* `Skein.BigonTriangle.mem_edgeSet_zero`, `mem_edgeSet_one`, `mem_edgeSet_two`: the three edges.
* `Skein.BigonTriangle.isSmooth_triangulation`: the triangulation is smooth and compatible with
  the orientation of the surface.
-/

open scoped Manifold ContDiff
open Set Surface Module

noncomputable section

namespace Manifold

/-- The inclusion of the segment `[0, 1]` into the real line preserves orientation, at the right
end point too. -/
theorem Orientation.preserves_subtypeVal_icc :
    (Orientation.icc 0 1).Preserves lineOrientation (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
  intro z
  by_cases hz : (z : ℝ) < 1
  · exact Orientation.preservesAt_subtypeVal_icc hz
  · have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
    have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = -1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rw [← Orientation.preservesAt_neg_neg_iff]
    refine Orientation.preservesAt_neg_of_basis_det_neg hn hn'
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) ?_ rfl ?_
    · show -(if (z : ℝ) < 1 then Orientation.line else -Orientation.line) = _
      rw [if_neg hz]
      exact _root_.neg_neg Orientation.line
    · rw [(hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 hz)).mfderiv]
      exact hdet.symm ▸ neg_one_lt_zero

/-- The derivative within a set of a map from a vector space to the plane `ℝ × ℝ`, viewed as a
product of two lines, is its ordinary derivative within the set. -/
theorem mfderivWithin_plane_eq_fderivWithin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : V → ℝ × ℝ) (s : Set V) (p : V) :
    mfderivWithin 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) G s p = fderivWithin ℝ G s p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderivWithin_eq_fderivWithin

/-- The plane `ℝ × ℝ`, each line oriented by the vector `1`, is oriented at every point by the
basis `(1, 0)`, `(0, 1)`. -/
theorem prod_realLine_toFun (q : ℝ × ℝ) :
    (Manifold3.realLine.prod Manifold3.realLine).toFun q =
      ((Basis.finTwoProd ℝ).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation := by
  have h1 : (Manifold3.realLine.prod Manifold3.realLine).toFun q =
      _root_.Orientation.prod (R := ℝ) (E := ℝ) (F := ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation :=
    rfl
  rw [h1, _root_.Orientation.prod_singleton_orientation]

/-- Let `A` be a linear equivalence which carries the orientation `o` to the orientation of a
basis `e`, up to the identification of the index types.  A family of vectors whose images under
`A` have positive determinant with respect to `e` is a basis which defines the orientation
`o`. -/
theorem exists_basis_orientation_eq_of_map_det_pos {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n m m' : ℕ} (hn : m = n) (hn' : m' = n) (hmm : m = m')
    (e : Basis (Fin n) ℝ W) (A : V ≃ₗ[ℝ] W) (o : _root_.Orientation ℝ V (Fin m))
    (hAo : _root_.Orientation.reindex ℝ W (finCongr hmm) (_root_.Orientation.map (Fin m) A o) =
      (e.reindex (finCongr hn'.symm)).orientation)
    (w : Fin n → V) (hdet : 0 < e.det fun i => A (w i)) :
    ∃ b : Basis (Fin n) ℝ V, (∀ i, b i = w i) ∧ (b.reindex (finCongr hn.symm)).orientation = o := by
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdet.ne')
  have hb : ∀ i, (Basis.mk hli hsp.ge).map A.symm i = w i := fun i => by simp
  refine ⟨(Basis.mk hli hsp.ge).map A.symm, hb, ?_⟩
  have hd' : 0 < e.det fun i => A ((Basis.mk hli hsp.ge).map A.symm i) := by
    simp only [hb]
    exact hdet
  have h1 := (reindex_map_orientation_eq_iff hn hn' hmm _ e A).2 hd'
  exact (_root_.Orientation.map (Fin m) A).injective
    ((_root_.Orientation.reindex ℝ W (finCongr hmm)).injective (h1.trans hAo.symm))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A frame of a surface read in plane coordinates.**  Let `ι` be coordinates of the oriented
surface `M` with values in the plane which preserve orientation at `g p`, for a map `g` from a
vector space which is differentiable at `p` within a set with unique derivatives.  If `ι ∘ g`
agrees on the set with a map `G` whose derivative at `p` sends two vectors `v₀`, `v₁` to vectors
of positive determinant, then the images of `v₀`, `v₁` under the differential of `g` within the
set form a basis of the tangent space which defines the orientation of `M`. -/
theorem exists_basis_mfderivWithin_of_plane (hE : finrank ℝ E = 2) {o : Orientation I M}
    {ι : M → ℝ × ℝ} {g : V → M} {s : Set V} {p : V} (hp : p ∈ s) (hs : UniqueDiffWithinAt ℝ s p)
    (hι : o.PreservesAt (Manifold3.realLine.prod Manifold3.realLine) ι (g p))
    (hιd : MDifferentiableAt I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ι (g p))
    (hg : MDifferentiableWithinAt 𝓘(ℝ, V) I g s p) {G : V → ℝ × ℝ} {D : V →L[ℝ] ℝ × ℝ}
    (hG : HasFDerivAt G D p) (heq : ∀ q ∈ s, ι (g q) = G q) (v : Fin 2 → V)
    (hdet : 0 < (D (v 0)).1 * (D (v 1)).2 - (D (v 1)).1 * (D (v 0)).2) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
      (∀ i, b i = mfderivWithin 𝓘(ℝ, V) I g s p (v i)) ∧
        (b.reindex (finCongr hE.symm)).orientation = o.toFun (g p) := by
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, V) s p := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs
  have hchain := mfderiv_comp_mfderivWithin p hιd hg huniq
  have hcomp : mfderivWithin 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ι ∘ g) s p = D := by
    rw [mfderivWithin_plane_eq_fderivWithin, ← hG.hasFDerivWithinAt.fderivWithin hs]
    exact fderivWithin_congr heq (heq p hp)
  obtain ⟨A, hA, hAo⟩ := hι
  have hAw : ∀ i, A (mfderivWithin 𝓘(ℝ, V) I g s p (v i)) = D (v i) := by
    intro i
    rw [hA, ← hcomp, hchain]
    rfl
  have hn' : finrank ℝ (ℝ × ℝ) = 2 := by simp
  let e : Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ι (g p))) := Basis.finTwoProd ℝ
  refine exists_basis_orientation_eq_of_map_det_pos (V := TangentSpace I (g p))
    (W := TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ι (g p))) hE hn' A.finrank_eq e A _ ?_ _ ?_
  · exact hAo.trans (prod_realLine_toFun _)
  · have hd : 0 < (Basis.finTwoProd ℝ).det fun i => D (v i) := by
      rw [Basis.det_apply, Matrix.det_fin_two]
      simpa [Basis.toMatrix_apply] using hdet
    exact lt_of_lt_of_eq hd (congrArg e.det (funext fun i => (hAw i).symm))

end Manifold

namespace Skein

namespace BigonTriangle

/-! ### The map from the triangle to the strip -/

/-- The real part `Y = v² - u²` of the complex square of the point `v + i u`, for the barycentric
coordinates `u = x 0` and `v = x 2`. -/
def faceSq (x : Fin 3 → ℝ) : ℝ :=
  x 2 ^ 2 - x 0 ^ 2

/-- The first coordinate of the point of the strip under a point of the triangle. -/
def faceX (x : Fin 3 → ℝ) : ℝ :=
  1 - 4 * x 0 * x 2 / (1 - faceSq x ^ 2)

/-- The second coordinate of the point of the strip under a point of the triangle. -/
def faceY (x : Fin 3 → ℝ) : ℝ :=
  1 / 2 + faceSq x / (1 - faceSq x ^ 2)

/-- The barycentric coordinates of a point of the ideal triangle add up to one. -/
theorem sum_eq_one {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) : x 0 + x 1 + x 2 = 1 := by
  have h := hx.1.2
  rwa [Fin.sum_univ_three] at h

/-- On the ideal triangle `Y² < 1`. -/
theorem one_sub_faceSq_sq_pos {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    0 < 1 - faceSq x ^ 2 := by
  have h0 := idealTriangle_nonneg hx 0
  have h2 := idealTriangle_nonneg hx 2
  have h0' := idealTriangle_lt_one hx 0
  have h2' := idealTriangle_lt_one hx 2
  have e : 1 - faceSq x ^ 2 = (1 - faceSq x) * (1 + faceSq x) := by ring
  rw [e]
  apply mul_pos <;> unfold faceSq <;> nlinarith

/-- The first coordinate lies in `[0, 1]`. -/
theorem faceX_mem {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) : faceX x ∈ Icc (0 : ℝ) 1 := by
  have h0 := idealTriangle_nonneg hx 0
  have h1 := idealTriangle_nonneg hx 1
  have h2 := idealTriangle_nonneg hx 2
  have hs := sum_eq_one hx
  have hD := one_sub_faceSq_sq_pos hx
  have hs' : x 0 + x 2 ≤ 1 := by linarith
  constructor
  · rw [faceX, sub_nonneg, div_le_one hD]
    have key : 1 - faceSq x ^ 2 - 4 * x 0 * x 2 =
        (1 - (x 0 + x 2) ^ 2) * (1 + (x 2 - x 0) ^ 2) := by
      unfold faceSq
      ring
    have h3 : 0 ≤ 1 - (x 0 + x 2) ^ 2 := by nlinarith
    have h4 : 0 ≤ (1 - (x 0 + x 2) ^ 2) * (1 + (x 2 - x 0) ^ 2) :=
      mul_nonneg h3 (by positivity)
    linarith
  · rw [faceX]
    exact sub_le_self _ (div_nonneg (by positivity) hD.le)

/-- The image of a point of the ideal triangle is not the removed point `(1, 1/2)`. -/
theorem faceY_ne_of_faceX_eq {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (h : faceX x = 1) :
    faceY x ≠ 1 / 2 := by
  have h0 := idealTriangle_nonneg hx 0
  have h2 := idealTriangle_nonneg hx 2
  have h1' := idealTriangle_lt_one hx 1
  have hs := sum_eq_one hx
  have hD := one_sub_faceSq_sq_pos hx
  intro hY
  have e1 : 4 * x 0 * x 2 / (1 - faceSq x ^ 2) = 0 := by
    rw [faceX] at h
    linarith
  have e2 : faceSq x / (1 - faceSq x ^ 2) = 0 := by
    rw [faceY] at hY
    linarith
  rw [div_eq_zero_iff] at e1 e2
  have e1' : 4 * x 0 * x 2 = 0 := e1.resolve_right hD.ne'
  have e2' : faceSq x = 0 := e2.resolve_right hD.ne'
  unfold faceSq at e2'
  have e3 : x 0 = x 2 := by nlinarith
  have e4 : x 0 = 0 := by nlinarith
  have e5 : x 2 = 0 := by rw [← e3]; exact e4
  linarith

/-! ### The inverse map -/

/-- The value of `Y` at the point of the strip with the second coordinate `y`: the solution in
`(-1, 1)` of `Y / (1 - Y²) = y - 1/2`. -/
def invSq (y : ℝ) : ℝ :=
  2 * (y - 1 / 2) / (1 + Real.sqrt (1 + 4 * (y - 1 / 2) ^ 2))

/-- The value of `2 u v` at the point `(a, y)` of the strip. -/
def invProd (a y : ℝ) : ℝ :=
  (1 - a) * (1 - invSq y ^ 2) / 2

/-- The value of `u² + v²` at the point `(a, y)` of the strip. -/
def invNorm (a y : ℝ) : ℝ :=
  Real.sqrt (invProd a y ^ 2 + invSq y ^ 2)

/-- The point of the triangle over the point `(a, y)` of the strip. -/
def ofStrip (a y : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt ((invNorm a y - invSq y) / 2),
    1 - Real.sqrt ((invNorm a y - invSq y) / 2) - Real.sqrt ((invNorm a y + invSq y) / 2),
    Real.sqrt ((invNorm a y + invSq y) / 2)]

/-- The square root in the definition of `invSq` is at least `1`. -/
theorem one_le_sqrt (w : ℝ) : 1 ≤ Real.sqrt (1 + 4 * w ^ 2) := by
  rw [Real.le_sqrt' one_pos]
  nlinarith [sq_nonneg w]

/-- The defining equation of `invSq`, first form. -/
theorem one_sub_invSq_sq (y : ℝ) :
    1 - invSq y ^ 2 = 2 / (1 + Real.sqrt (1 + 4 * (y - 1 / 2) ^ 2)) := by
  have ht := one_le_sqrt (y - 1 / 2)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * (y - 1 / 2) ^ 2 by positivity)
  set t := Real.sqrt (1 + 4 * (y - 1 / 2) ^ 2) with htdef
  have hpos : (0 : ℝ) < 1 + t := by linarith
  unfold invSq
  rw [← htdef]
  field_simp
  nlinarith

/-- On the strip `Y² < 1`. -/
theorem one_sub_invSq_sq_pos (y : ℝ) : 0 < 1 - invSq y ^ 2 := by
  rw [one_sub_invSq_sq]
  have ht := one_le_sqrt (y - 1 / 2)
  positivity

/-- The defining equation of `invSq`. -/
theorem invSq_div (y : ℝ) : invSq y / (1 - invSq y ^ 2) = y - 1 / 2 := by
  have ht := one_le_sqrt (y - 1 / 2)
  rw [one_sub_invSq_sq, invSq]
  have hpos : (0 : ℝ) < 1 + Real.sqrt (1 + 4 * (y - 1 / 2) ^ 2) := by linarith
  field_simp

/-- The number `invSq y` is the only solution in `(-1, 1)` of its equation. -/
theorem invSq_eq {Y : ℝ} (hY : 0 < 1 - Y ^ 2) : invSq (1 / 2 + Y / (1 - Y ^ 2)) = Y := by
  have e : 1 + 4 * (1 / 2 + Y / (1 - Y ^ 2) - 1 / 2) ^ 2 = ((1 + Y ^ 2) / (1 - Y ^ 2)) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ (1 + Y ^ 2) / (1 - Y ^ 2) := by positivity
  rw [invSq, e, Real.sqrt_sq hnn]
  field_simp
  ring

/-- The sign of `invSq y` is the sign of `y - 1/2`. -/
theorem invSq_neg {y : ℝ} (h : y < 1 / 2) : invSq y < 0 := by
  have ht := one_le_sqrt (y - 1 / 2)
  unfold invSq
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- The sign of `invSq y` is the sign of `y - 1/2`. -/
theorem invSq_pos {y : ℝ} (h : 1 / 2 < y) : 0 < invSq y := by
  have ht := one_le_sqrt (y - 1 / 2)
  unfold invSq
  exact div_pos (by linarith) (by linarith)

/-- The number `2 u v` is non-negative on the strip. -/
theorem invProd_nonneg {a : ℝ} (ha : a ≤ 1) (y : ℝ) : 0 ≤ invProd a y := by
  have h := one_sub_invSq_sq_pos y
  unfold invProd
  have : 0 ≤ 1 - a := by linarith
  positivity

/-- The square of `invNorm`. -/
theorem invNorm_sq (a y : ℝ) : invNorm a y ^ 2 = invProd a y ^ 2 + invSq y ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `|Y| ≤ u² + v²`. -/
theorem abs_invSq_le_invNorm (a y : ℝ) : |invSq y| ≤ invNorm a y := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (invProd a y)])

/-- The coordinate `u` of the inverse. -/
theorem ofStrip_zero (a y : ℝ) :
    ofStrip a y 0 = Real.sqrt ((invNorm a y - invSq y) / 2) :=
  rfl

/-- The coordinate `v` of the inverse. -/
theorem ofStrip_two (a y : ℝ) :
    ofStrip a y 2 = Real.sqrt ((invNorm a y + invSq y) / 2) :=
  rfl

/-- The middle coordinate of the inverse. -/
theorem ofStrip_one (a y : ℝ) : ofStrip a y 1 = 1 - ofStrip a y 0 - ofStrip a y 2 :=
  rfl

/-- The square of the coordinate `u` of the inverse. -/
theorem ofStrip_zero_sq (a y : ℝ) : ofStrip a y 0 ^ 2 = (invNorm a y - invSq y) / 2 := by
  rw [ofStrip_zero]
  exact Real.sq_sqrt (by linarith [abs_invSq_le_invNorm a y, le_abs_self (invSq y)])

/-- The square of the coordinate `v` of the inverse. -/
theorem ofStrip_two_sq (a y : ℝ) : ofStrip a y 2 ^ 2 = (invNorm a y + invSq y) / 2 := by
  rw [ofStrip_two]
  exact Real.sq_sqrt (by linarith [abs_invSq_le_invNorm a y, neg_abs_le (invSq y)])

/-- The coordinates `u` and `v` of the inverse are non-negative. -/
theorem ofStrip_zero_nonneg (a y : ℝ) : 0 ≤ ofStrip a y 0 :=
  Real.sqrt_nonneg _

/-- The coordinates `u` and `v` of the inverse are non-negative. -/
theorem ofStrip_two_nonneg (a y : ℝ) : 0 ≤ ofStrip a y 2 :=
  Real.sqrt_nonneg _

/-- The product `2 u v` of the coordinates of the inverse. -/
theorem ofStrip_zero_mul_two {a : ℝ} (ha : a ≤ 1) (y : ℝ) :
    2 * (ofStrip a y 0 * ofStrip a y 2) = invProd a y := by
  have h1 : (2 * (ofStrip a y 0 * ofStrip a y 2)) ^ 2 = invProd a y ^ 2 := by
    rw [mul_pow, mul_pow, ofStrip_zero_sq, ofStrip_two_sq]
    have := invNorm_sq a y
    nlinarith
  have h2 : 0 ≤ 2 * (ofStrip a y 0 * ofStrip a y 2) :=
    mul_nonneg zero_le_two (mul_nonneg (ofStrip_zero_nonneg a y) (ofStrip_two_nonneg a y))
  exact (sq_eq_sq₀ h2 (invProd_nonneg ha y)).1 h1

/-- The number `Y` of the inverse. -/
theorem faceSq_ofStrip (a y : ℝ) : faceSq (ofStrip a y) = invSq y := by
  rw [faceSq, ofStrip_zero_sq, ofStrip_two_sq]
  ring

/-- The first coordinate of the image of the inverse. -/
theorem faceX_ofStrip {a : ℝ} (ha : a ≤ 1) (y : ℝ) : faceX (ofStrip a y) = a := by
  have h := one_sub_invSq_sq_pos y
  have e : 4 * ofStrip a y 0 * ofStrip a y 2 = 2 * invProd a y := by
    rw [← ofStrip_zero_mul_two ha y]
    ring
  rw [faceX, faceSq_ofStrip, e, invProd]
  field_simp
  ring

/-- The second coordinate of the image of the inverse. -/
theorem faceY_ofStrip (a y : ℝ) : faceY (ofStrip a y) = y := by
  rw [faceY, faceSq_ofStrip, invSq_div]
  ring

/-- The square of the sum `u + v` of the coordinates of the inverse. -/
theorem ofStrip_add_sq {a : ℝ} (ha : a ≤ 1) (y : ℝ) :
    (ofStrip a y 0 + ofStrip a y 2) ^ 2 = invNorm a y + invProd a y := by
  have e := ofStrip_zero_mul_two ha y
  have e0 := ofStrip_zero_sq a y
  have e2 := ofStrip_two_sq a y
  nlinarith

/-- The sum `u + v` of the coordinates of the inverse is at most `1`. -/
theorem ofStrip_add_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (y : ℝ) :
    ofStrip a y 0 + ofStrip a y 2 ≤ 1 := by
  have h := one_sub_invSq_sq_pos y
  have hX := invProd_nonneg ha y
  have hX1 : invProd a y ≤ (1 - invSq y ^ 2) / 2 := by
    unfold invProd
    have : (1 - a) * (1 - invSq y ^ 2) ≤ 1 * (1 - invSq y ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h.le
    linarith
  have hρ : invNorm a y ≤ 1 - invProd a y := by
    rw [invNorm]
    apply Real.sqrt_le_iff.2
    constructor
    · nlinarith
    · nlinarith
  have hsq := ofStrip_add_sq ha y
  have h0 := ofStrip_zero_nonneg a y
  have h2 := ofStrip_two_nonneg a y
  nlinarith

/-- The inverse map has its values in the ideal triangle, away from the removed point. -/
theorem ofStrip_mem {a y : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (h : a = 1 → y ≠ 1 / 2) :
    ofStrip a y ∈ idealTriangle := by
  have h0 := ofStrip_zero_nonneg a y
  have h2 := ofStrip_two_nonneg a y
  have hle := ofStrip_add_le ha0 ha y
  have hD := one_sub_invSq_sq_pos y
  have e0 := ofStrip_zero_sq a y
  have e2 := ofStrip_two_sq a y
  have hab := abs_invSq_le_invNorm a y
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact h0
    · show 0 ≤ ofStrip a y 1
      rw [ofStrip_one]
      linarith
    · exact h2
  · rw [Fin.sum_univ_three, ofStrip_one]
    ring
  · fin_cases i
    · show ofStrip a y 0 ≠ 1
      intro e
      have hv : ofStrip a y 2 = 0 := by linarith
      rw [e] at e0
      rw [hv] at e2
      have : invSq y = -1 := by nlinarith
      rw [this] at hD
      norm_num at hD
    · show ofStrip a y 1 ≠ 1
      rw [ofStrip_one]
      intro e
      have hu : ofStrip a y 0 = 0 := by linarith
      have hv : ofStrip a y 2 = 0 := by linarith
      rw [hu] at e0
      rw [hv] at e2
      have hY : invSq y = 0 := by nlinarith
      have hρ : invNorm a y = 0 := by nlinarith
      have hX : invProd a y = 0 := by
        have := invNorm_sq a y
        rw [hρ, hY] at this
        nlinarith
      have ha1 : a = 1 := by
        unfold invProd at hX
        rw [hY] at hX
        norm_num at hX
        linarith
      have hy := invSq_div y
      rw [hY] at hy
      norm_num at hy
      exact h ha1 (by linarith)
    · show ofStrip a y 2 ≠ 1
      intro e
      have hu : ofStrip a y 0 = 0 := by linarith
      rw [e] at e2
      rw [hu] at e0
      have : invSq y = 1 := by nlinarith
      rw [this] at hD
      norm_num at hD

/-- The inverse map undoes the map from the triangle. -/
theorem ofStrip_face {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    ofStrip (faceX x) (faceY x) = x := by
  have h0 := idealTriangle_nonneg hx 0
  have h2 := idealTriangle_nonneg hx 2
  have hs := sum_eq_one hx
  have hD := one_sub_faceSq_sq_pos hx
  have hY : invSq (faceY x) = faceSq x := invSq_eq hD
  have hX : invProd (faceX x) (faceY x) = 2 * (x 0 * x 2) := by
    rw [invProd, hY, faceX]
    field_simp
    ring
  have hρ : invNorm (faceX x) (faceY x) = x 0 ^ 2 + x 2 ^ 2 := by
    rw [invNorm, hX, hY]
    have e : (2 * (x 0 * x 2)) ^ 2 + faceSq x ^ 2 = (x 0 ^ 2 + x 2 ^ 2) ^ 2 := by
      unfold faceSq
      ring
    rw [e]
    exact Real.sqrt_sq (by positivity)
  have hu : ofStrip (faceX x) (faceY x) 0 = x 0 := by
    rw [ofStrip_zero, hρ, hY]
    have e : (x 0 ^ 2 + x 2 ^ 2 - faceSq x) / 2 = x 0 ^ 2 := by
      unfold faceSq
      ring
    rw [e]
    exact Real.sqrt_sq h0
  have hv : ofStrip (faceX x) (faceY x) 2 = x 2 := by
    rw [ofStrip_two, hρ, hY]
    have e : (x 0 ^ 2 + x 2 ^ 2 + faceSq x) / 2 = x 2 ^ 2 := by
      unfold faceSq
      ring
    rw [e]
    exact Real.sqrt_sq h2
  funext i
  fin_cases i
  · exact hu
  · show ofStrip (faceX x) (faceY x) 1 = x 1
    rw [ofStrip_one, hu, hv]
    linarith
  · exact hv

/-! ### The homeomorphism -/

/-- The map from the ideal triangle onto the strip without the point `(1, 1/2)`. -/
def toFace (x : idealTriangle) : surface :=
  ⟨(⟨faceX x, faceX_mem x.2⟩, faceY x),
    (mem_surface_iff _).2 fun h => faceY_ne_of_faceX_eq x.2 h⟩

/-- The inverse map, from the strip without the point `(1, 1/2)` onto the ideal triangle. -/
def ofFace (z : surface) : idealTriangle :=
  ⟨ofStrip ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) (z : Icc (0 : ℝ) 1 × ℝ).2,
    ofStrip_mem (z : Icc (0 : ℝ) 1 × ℝ).1.2.1 (z : Icc (0 : ℝ) 1 × ℝ).1.2.2
      ((mem_surface_iff _).1 z.2)⟩

/-- The map from the triangle is continuous. -/
theorem continuous_toFace : Continuous toFace := by
  have hc : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hS : Continuous fun x : idealTriangle => faceSq x := ((hc 2).pow 2).sub ((hc 0).pow 2)
  have hD : Continuous fun x : idealTriangle => 1 - faceSq x ^ 2 :=
    continuous_const.sub (hS.pow 2)
  have hne : ∀ x : idealTriangle, 1 - faceSq x ^ 2 ≠ 0 := fun x =>
    (one_sub_faceSq_sq_pos x.2).ne'
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
  · exact continuous_const.sub (((continuous_const.mul (hc 0)).mul (hc 2)).div hD hne)
  · exact continuous_const.add (hS.div hD hne)

/-- The inverse map is continuous in the two coordinates of the strip. -/
theorem continuous_ofStrip (i : Fin 3) : Continuous fun p : ℝ × ℝ => ofStrip p.1 p.2 i := by
  have hne : ∀ p : ℝ × ℝ, 1 + Real.sqrt (1 + 4 * (p.2 - 1 / 2) ^ 2) ≠ 0 := fun p => by
    have := Real.sqrt_nonneg (1 + 4 * (p.2 - 1 / 2) ^ 2)
    linarith
  have hY : Continuous fun p : ℝ × ℝ => invSq p.2 := by
    unfold invSq
    exact (continuous_const.mul (continuous_snd.sub continuous_const)).div
      (continuous_const.add (Real.continuous_sqrt.comp
        (continuous_const.add
          (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2)))))
      hne
  have hX : Continuous fun p : ℝ × ℝ => invProd p.1 p.2 := by
    unfold invProd
    exact (((continuous_const.sub continuous_fst).mul (continuous_const.sub (hY.pow 2))).div_const
      2)
  have hρ : Continuous fun p : ℝ × ℝ => invNorm p.1 p.2 := by
    unfold invNorm
    exact Real.continuous_sqrt.comp ((hX.pow 2).add (hY.pow 2))
  have h0 : Continuous fun p : ℝ × ℝ => ofStrip p.1 p.2 0 :=
    Real.continuous_sqrt.comp ((hρ.sub hY).div_const 2)
  have h2 : Continuous fun p : ℝ × ℝ => ofStrip p.1 p.2 2 :=
    Real.continuous_sqrt.comp ((hρ.add hY).div_const 2)
  fin_cases i
  · exact h0
  · exact (continuous_const.sub h0).sub h2
  · exact h2

/-- The inverse map is continuous. -/
theorem continuous_ofFace : Continuous ofFace := by
  have hz : Continuous fun z : surface =>
      (((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ), (z : Icc (0 : ℝ) 1 × ℝ).2) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact Continuous.subtype_mk (continuous_pi fun i => (continuous_ofStrip i).comp hz) _

/-- The ideal triangle is homeomorphic to the strip without the point `(1, 1/2)`. -/
def triangleHomeomorph : idealTriangle ≃ₜ surface where
  toFun := toFace
  invFun := ofFace
  left_inv x := Subtype.ext (ofStrip_face x.2)
  right_inv z := Subtype.ext (Prod.ext
    (Subtype.ext (faceX_ofStrip (z : Icc (0 : ℝ) 1 × ℝ).1.2.2 _)) (faceY_ofStrip _ _))
  continuous_toFun := continuous_toFace
  continuous_invFun := continuous_ofFace

/-! ### The triangulation by one ideal triangle -/

/-- The strip without the point `(1, 1/2)` of its right edge, triangulated by a single ideal
triangle: the vertex `1` is the removed point and the vertices `0` and `2` are the lower and the
upper end of the strip; the side `0` is the lower right edge, the side `1` the upper right edge
and the side `2` the left edge. -/
def triangulation : Surface.IdealTriangulation surface Unit (Fin 3) where
  side := fun _ k => k
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two p q r hpq hqr := Or.inl (Prod.ext rfl hpq)
  toHomeomorph :=
    IdealRealization.homeomorphOfIsQuotientMap (fun p => triangleHomeomorph p.2)
      (triangleHomeomorph.isQuotientMap.comp
        (Topology.IsQuotientMap.of_inverse (f := Sigma.mk ()) continuous_sigmaMk
          (continuous_sigma fun _ => continuous_id) fun _ => rfl))
      (fun p q => by
        constructor
        · intro h
          exact Or.inl (Sigma.ext rfl (heq_of_eq (triangleHomeomorph.injective h)))
        · rintro (rfl | h)
          · rfl
          · exact absurd h (not_sideGlued_of_injective
              (fun a b hab => Prod.ext rfl hab) p q))

/-- The face map of the triangulation of the strip without a point. -/
theorem triangulation_faceMap (x : idealTriangle) : triangulation.faceMap () x = toFace x :=
  rfl

/-- A point of the surface lies on the edge `k` when the coordinate `k + 2` of the point of the
triangle over it vanishes. -/
theorem mem_edgeSet_of_ofFace {z : surface} {k : Fin 3}
    (h : (ofFace z : Fin 3 → ℝ) (k + 2) = 0) : z ∈ triangulation.edgeSet k :=
  ⟨(), k, ofFace z, rfl, h, triangleHomeomorph.apply_symm_apply z⟩

/-- The points of the lower right edge lie on the edge `0`. -/
theorem mem_edgeSet_zero {z : surface} (h1 : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1)
    (h2 : (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2) : z ∈ triangulation.edgeSet 0 := by
  refine mem_edgeSet_of_ofFace ?_
  show ofStrip _ _ 2 = 0
  rw [h1, ofStrip_two, invNorm]
  have hX : invProd 1 (z : Icc (0 : ℝ) 1 × ℝ).2 = 0 := by simp [invProd]
  have hY := invSq_neg h2
  rw [hX, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hY, neg_add_cancel,
    zero_div, Real.sqrt_zero]

/-- The points of the upper right edge lie on the edge `1`. -/
theorem mem_edgeSet_one {z : surface} (h1 : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1)
    (h2 : 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2) : z ∈ triangulation.edgeSet 1 := by
  refine mem_edgeSet_of_ofFace ?_
  show ofStrip _ _ 0 = 0
  rw [h1, ofStrip_zero, invNorm]
  have hX : invProd 1 (z : Icc (0 : ℝ) 1 × ℝ).2 = 0 := by simp [invProd]
  have hY := invSq_pos h2
  rw [hX, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_pos hY, sub_self,
    zero_div, Real.sqrt_zero]

/-- The points of the left edge lie on the edge `2`. -/
theorem mem_edgeSet_two {z : surface} (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0) :
    z ∈ triangulation.edgeSet 2 := by
  refine mem_edgeSet_of_ofFace ?_
  show ofStrip _ _ 1 = 0
  rw [h, ofStrip_one]
  set y := (z : Icc (0 : ℝ) 1 × ℝ).2
  have hD := one_sub_invSq_sq_pos y
  have hX : invProd 0 y = (1 - invSq y ^ 2) / 2 := by
    unfold invProd
    ring
  have hρ : invNorm 0 y = (1 + invSq y ^ 2) / 2 := by
    rw [invNorm, hX]
    have e : ((1 - invSq y ^ 2) / 2) ^ 2 + invSq y ^ 2 = ((1 + invSq y ^ 2) / 2) ^ 2 := by ring
    rw [e]
    exact Real.sqrt_sq (by positivity)
  have hsq := ofStrip_add_sq zero_le_one y
  rw [hρ, hX] at hsq
  have h0 := ofStrip_zero_nonneg 0 y
  have h2 := ofStrip_two_nonneg 0 y
  have h1 : ofStrip 0 y 0 + ofStrip 0 y 2 = 1 := by nlinarith
  linarith

/-! ### The coordinates of the surface -/

/-- The two coordinates of a point of the surface. -/
def coords (z : surface) : ℝ × ℝ :=
  (((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ), (z : Icc (0 : ℝ) 1 × ℝ).2)

/-- The coordinates of the surface are smooth. -/
theorem contMDiff_coords :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ coords :=
  (contMDiff_subtypeVal_Icc.prodMap contMDiff_id).comp contMDiff_subtype_val

/-- The coordinates of the surface preserve orientation, for the orientation of the plane as a
product of two lines. -/
theorem preserves_coords :
    orientation.Preserves (Manifold3.realLine.prod Manifold3.realLine) coords := by
  intro z
  have h1 : Bigon.orientation.Preserves (Manifold3.realLine.prod Manifold3.realLine)
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap Manifold.Orientation.preserves_subtypeVal_icc
      (fun t => Manifold.Orientation.preservesAt_id _ t)
      ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  exact Manifold.Orientation.PreservesAt.comp (h1 _)
    (Bigon.orientation.restrictOpens_preserves surface z)
    ((((contMDiff_subtypeVal_Icc (n := 1)).prodMap contMDiff_id).mdifferentiable one_ne_zero) _)
    (((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) _)

/-! ### The face read in the plane -/

/-- The derivatives of the two coordinates of the map from the triangle to the strip, in terms
of those of the functions `Y` and `N = 4 u v`: their Jacobian determinant on two vectors is
`(1 + Y²) / (1 - Y²)³` times the Jacobian determinant of `Y` and `N`. -/
theorem exists_hasFDerivAt_face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Yf Nf : E → ℝ} {Y' N' : E →L[ℝ] ℝ} {p : E} (hY : HasFDerivAt Yf Y' p)
    (hN : HasFDerivAt Nf N' p) (h : 1 - Yf p ^ 2 ≠ 0) :
    ∃ DX DY : E →L[ℝ] ℝ,
      HasFDerivAt (fun q => 1 - Nf q / (1 - Yf q ^ 2)) DX p ∧
      HasFDerivAt (fun q => 1 / 2 + Yf q / (1 - Yf q ^ 2)) DY p ∧
      ∀ a b : E, DX a * DY b - DX b * DY a =
        (1 + Yf p ^ 2) / (1 - Yf p ^ 2) ^ 3 * (N' b * Y' a - N' a * Y' b) := by
  have hD := (hY.pow 2).const_sub 1
  have hDinv := (hasDerivAt_inv h).comp_hasFDerivAt p hD
  have hX := (hN.fun_mul hDinv).const_sub 1
  have hYY := (hY.fun_mul hDinv).const_add (1 / 2)
  refine ⟨_, _, hX.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_),
    hYY.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_), fun a b => ?_⟩
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]
  · simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp
    ring

/-- The two coordinates of the image of a point of the triangle, read in the plane through
`Surface.planeToTriangle`. -/
def planeCoords (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (faceX (planeToTriangle p), faceY (planeToTriangle p))

/-- The function `Y` in plane coordinates. -/
theorem faceSq_planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) :
    faceSq (planeToTriangle p) = p 1 ^ 2 - (1 - p 0 - p 1) ^ 2 := by
  rw [faceSq, planeToTriangle_apply_zero, planeToTriangle_apply_two]

/-- The coordinates of the image in plane coordinates. -/
theorem planeCoords_eq (p : EuclideanSpace ℝ (Fin 2)) :
    planeCoords p =
      (1 - 4 * (1 - p 0 - p 1) * p 1 / (1 - (p 1 ^ 2 - (1 - p 0 - p 1) ^ 2) ^ 2),
        1 / 2 + (p 1 ^ 2 - (1 - p 0 - p 1) ^ 2) / (1 - (p 1 ^ 2 - (1 - p 0 - p 1) ^ 2) ^ 2)) := by
  rw [planeCoords, faceX, faceY, faceSq_planeToTriangle, planeToTriangle_apply_zero,
    planeToTriangle_apply_two]

/-- The map from the triangle to the strip, read in the plane, is differentiable where
`Y² ≠ 1`, and there its Jacobian determinant is `8 (1 + Y²) (u² + v²) / (1 - Y²)³`. -/
theorem exists_hasFDerivAt_planeCoords {p : EuclideanSpace ℝ (Fin 2)}
    (h : 1 - faceSq (planeToTriangle p) ^ 2 ≠ 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ, HasFDerivAt planeCoords D p ∧
      (D (EuclideanSpace.single 0 1)).1 * (D (EuclideanSpace.single 1 1)).2 -
          (D (EuclideanSpace.single 1 1)).1 * (D (EuclideanSpace.single 0 1)).2 =
        8 * (1 + faceSq (planeToTriangle p) ^ 2) * ((1 - p 0 - p 1) ^ 2 + p 1 ^ 2) /
          (1 - faceSq (planeToTriangle p) ^ 2) ^ 3 := by
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := PiLp.hasFDerivAt_apply 2 p 0
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := PiLp.hasFDerivAt_apply 2 p 1
  have hU := (h0.const_sub 1).sub h1
  have hY := (h1.pow 2).sub (hU.pow 2)
  have hN := (hU.const_mul 4).fun_mul h1
  rw [faceSq_planeToTriangle] at h ⊢
  obtain ⟨DX, DY, hDX, hDY, hdet⟩ := exists_hasFDerivAt_face hY hN h
  refine ⟨DX.prod DY, (hDX.prodMk hDY).congr_of_eventuallyEq
    (Filter.Eventually.of_forall planeCoords_eq), ?_⟩
  rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply, hdet]
  simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]
  simp
  field_simp
  ring

/-- The coordinates of the image, read in the plane, are smooth where `Y² ≠ 1`. -/
theorem contDiffAt_planeCoords {p : EuclideanSpace ℝ (Fin 2)}
    (h : 1 - faceSq (planeToTriangle p) ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => faceX (planeToTriangle q)) p ∧
      ContDiffAt ℝ ∞ (fun q => faceY (planeToTriangle q)) p := by
  rw [faceSq_planeToTriangle] at h
  have hD : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) => 1 - (q 1 ^ 2 - (1 - q 0 - q 1) ^ 2) ^ 2) p := by
    fun_prop
  constructor
  · simp only [faceX, faceSq_planeToTriangle, planeToTriangle_apply_zero,
      planeToTriangle_apply_two]
    exact contDiffAt_const.sub (ContDiffAt.div (by fun_prop) hD h)
  · simp only [faceY, faceSq_planeToTriangle]
    exact contDiffAt_const.add (ContDiffAt.div (by fun_prop) hD h)

/-- The face of the triangulation read in the plane through `Surface.planeToTriangle`. -/
def planeFace (p : EuclideanSpace ℝ (Fin 2)) : surface :=
  toSurface (projIcc (0 : ℝ) 1 zero_le_one (faceX (planeToTriangle p)), faceY (planeToTriangle p))

/-- The point of the strip under a point of the plane triangle minus its vertices. -/
theorem stripPoint_eq {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    ((projIcc (0 : ℝ) 1 zero_le_one (faceX (planeToTriangle p)), faceY (planeToTriangle p)) :
        Icc (0 : ℝ) 1 × ℝ) = (toFace ⟨planeToTriangle p, hp⟩ : Icc (0 : ℝ) 1 × ℝ) :=
  Prod.ext (projIcc_of_mem zero_le_one (faceX_mem hp)) rfl

/-- The face read in the plane, at a point of the plane triangle minus its vertices. -/
theorem planeFace_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeFace p = triangulation.faceMap () ⟨planeToTriangle p, hp⟩ := by
  apply Subtype.ext
  rw [planeFace, stripPoint_eq hp, triangulation_faceMap]
  exact coe_toSurface (toFace ⟨planeToTriangle p, hp⟩).2

/-- The coordinates of the face read in the plane. -/
theorem coords_planeFace {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    coords (planeFace p) = planeCoords p := by
  rw [planeFace_of_mem hp]
  rfl

/-- The face of the triangulation, read in the plane, is smooth on the plane triangle minus its
vertices, sides included. -/
theorem contMDiffOn_planeFace :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ planeFace
      (planeToTriangle ⁻¹' idealTriangle) := by
  have hX : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => faceX (planeToTriangle q))
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp =>
    (contDiffAt_planeCoords (one_sub_faceSq_sq_pos hp).ne').1.contDiffWithinAt
  have hY : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => faceY (planeToTriangle q))
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp =>
    (contDiffAt_planeCoords (one_sub_faceSq_sq_pos hp).ne').2.contDiffWithinAt
  refine contMDiffOn_toSurface_comp
    ((contMDiffOn_projIcc.comp hX.contMDiffOn fun p hp => faceX_mem hp).prodMk hY.contMDiffOn)
    fun p hp => ?_
  rw [stripPoint_eq hp]
  exact (toFace ⟨planeToTriangle p, hp⟩).2

/-- At every point of the plane triangle minus its vertices, the differential of the face, read
in the plane, sends the standard basis of the plane to a basis of the tangent space which
defines the orientation of the surface: the face is immersed and positively oriented. -/
theorem exists_basis_mfderivWithin_planeFace
    (hE : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (planeFace p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        planeFace (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr hE.symm)).orientation = orientation.toFun (planeFace p) := by
  have hD := one_sub_faceSq_sq_pos hp
  obtain ⟨D, hDf, hdet⟩ := exists_hasFDerivAt_planeCoords hD.ne'
  have hne : (1 - p 0 - p 1) ^ 2 + p 1 ^ 2 ≠ 0 := by
    intro h0
    have hu : 1 - p 0 - p 1 = 0 := by nlinarith [sq_nonneg (1 - p 0 - p 1), sq_nonneg (p 1)]
    have hv : p 1 = 0 := by nlinarith [sq_nonneg (1 - p 0 - p 1), sq_nonneg (p 1)]
    have h1 : planeToTriangle p 1 = 1 := by
      rw [planeToTriangle_apply_one]
      linarith
    exact hp.2 1 h1
  refine Manifold.exists_basis_mfderivWithin_of_plane hE (ι := coords) (g := planeFace)
    (s := planeToTriangle ⁻¹' idealTriangle) (p := p) hp
    (uniqueDiffOn_planeTriangle p hp) (preserves_coords _)
    ((contMDiff_coords (planeFace p)).mdifferentiableAt (by simp))
    ((contMDiffOn_planeFace p hp).mdifferentiableWithinAt (by simp)) hDf
    (fun q hq => coords_planeFace hq) (fun i => EuclideanSpace.single i (1 : ℝ)) ?_
  rw [hdet]
  have h3 : 0 < (1 - p 0 - p 1) ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
  positivity

/-- **The strip without a point of its right edge is a smooth ideal triangle.**  The
triangulation of the strip without the point `(1, 1/2)` by one ideal triangle is smooth and
compatible with the orientation of the strip: the lower right edge, the upper right edge and the
left edge follow each other counterclockwise. -/
theorem isSmooth_triangulation :
    triangulation.IsSmooth ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) orientation := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by simp
  refine ⟨hE, fun f => ⟨planeFace, fun p hp => planeFace_of_mem hp, contMDiffOn_planeFace,
    fun p hp => exists_basis_mfderivWithin_planeFace hE hp⟩⟩

end BigonTriangle

end Skein
