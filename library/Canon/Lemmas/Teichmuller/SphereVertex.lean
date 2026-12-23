/-
The sphere with three punctures as a quotient of the upper half-plane: the development, the
points at infinity of the two tiles, their common sides and the developed faces.
-/
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Lemmas.Teichmuller.DevelopedFaces

/-!
# The tiles of the sphere with three punctures, their vertices and their sides

The sphere with three punctures is covered by the upper half-plane, and its two faces by the two
tiles of the fundamental quadrilateral of the level two group: the ideal triangles with vertices
`0, 1, ∞` and `-1, 0, ∞`, parametrised by `Hyperbolic.Pleated.tileChart`.

The covering transformations are the matrices of the level two group, so the identity of the
upper half-plane is a developing map of a hyperbolic structure on the sphere with three
punctures: its complete structure.

The chart of a tile is the Klein parametrisation of an ideal triangle: the point with barycentric
coordinates `y` is the point of the positive definite quadratic form `∑ yᵢ (Pᵢ.2 X - Pᵢ.1 Y)²`,
where the vectors `Pᵢ` stand for the three points at infinity of the tile.  A matrix of the level
two group moves the tile to the triangle of the images of the three vectors.

Two points of the two triangles that are glued in the sphere with three punctures lie on sides
of the tiles that a matrix of the level two group carries to each other: the identity for the
sides on the imaginary axis, the translation by `2` for the vertical sides of the quadrilateral,
and the matrix `z ↦ z / (2 z + 1)` for its two half-circles.  The charts of the two tiles agree
at the two points after the second has been moved by this matrix.

Hence along each of the three edges the tile of one face and a translate of the tile of the other
face lie on the two sides of a common geodesic: the two tiles themselves along the imaginary axis,
the tiles `0, 1, ∞` and `1, 2, ∞` along the vertical line over `1`, and the tiles `0, 1, ∞` and
`0, 1, 1 / 2` along the half-circle over the segment from `0` to `1`.  In each case the four
points at infinity have the cross-ratio `1`: once the first triangle is moved to the standard
ideal triangle, the second one is the ideal triangle with vertices `0`, `1`, `∞`.

## Main statements

* `Teichmuller.isDevelopment_sphereProj`, `Teichmuller.surjective_sphereProj`: the complete
  hyperbolic structure of the sphere with three punctures.
* `Teichmuller.coe_tileChart`: the chart of a tile as a complex number.
* `Teichmuller.coe_tileChart_eq_kleinTri`, `Teichmuller.coe_smul_tileChart`: the tiles and their
  translates as triangles of quadratic forms.
* `Teichmuller.coord_eq_of_mk_eq`: the coordinates of two glued points of two sides.
* `Teichmuller.tileChart_eq_of_mk_eq_axis`, `Teichmuller.tileChart_eq_of_mk_eq_vertical`,
  `Teichmuller.tileChart_eq_of_mk_eq_halfCircle`: the charts of the two tiles at glued points.
* `Teichmuller.isFaceLift_tileChart`, `Teichmuller.isFaceLift_smul_tileChart`: the tiles and
  their translates are lifts of the faces.
* `Teichmuller.developedFaces_sphereProj`: every lifted face is an ideal triangle, and two lifted
  faces that meet along an edge are in the relative position of the shear parameter `1`.
-/

open Topology Filter UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

open Hyperbolic Hyperbolic.Pleated Surface
open FareySet.Modular (sanov translation translation_mem)

/-! ### The development -/

/-- The upper half-plane, with the identity as developing map, is a hyperbolic structure on the
sphere with three punctures: the covering transformations are the matrices of the level two
group, which act as matrices of `SL(2, ℝ)`. -/
theorem isDevelopment_sphereProj :
    IsDevelopment (sphereProj : ℍ → IdealRealization sphereSide) (id : ℍ → ℍ) := by
  refine ⟨isCoveringMap_sphereProj, continuous_id,
    fun a => ⟨Set.univ, Filter.univ_mem, Function.injective_id.injOn⟩, fun a b hab => ?_⟩
  obtain ⟨γ, hγ⟩ := sphereProj_eq_iff.1 hab
  refine ⟨Homeomorph.smul (γ⁻¹ : sanov),
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ((γ⁻¹ : sanov) : SL(2, ℤ)), ?_, ?_, ?_⟩
  · change (γ⁻¹ : sanov) • a = b
    rw [← hγ, inv_smul_smul]
  · intro c
    exact sphereProj_eq_iff.2 ⟨γ⁻¹, rfl⟩
  · intro c
    rfl

/-- Every point of the sphere with three punctures is the image of a point of the upper
half-plane. -/
theorem surjective_sphereProj :
    Function.Surjective (sphereProj : ℍ → IdealRealization sphereSide) :=
  isQuotientMap_sphereProjFun.surjective

/-! ### The points at infinity -/

/-- The point of the chart of a tile, as a complex number. -/
theorem coe_tileChart (i : Fin 2) (a : idealTriangle) :
    ((tileChart i a : ℍ) : ℂ) =
      (((a.1 1 - (i : ℕ) * (a.1 0 + a.1 1) : ℝ) : ℂ) +
          ((√(a.1 0 * a.1 1 + a.1 1 * a.1 2 + a.1 2 * a.1 0) : ℝ) : ℂ) * Complex.I) /
        ((a.1 0 + a.1 1 : ℝ) : ℂ) := by
  have hD : (a.1 0 + a.1 1 : ℝ) ≠ 0 := (add_pos_of_mem_idealTriangle a.2).ne'
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    change (tileChart i a).re = _
    simp only [tileChart_re, triangleChart, UpperHalfSpace.mk_z, Complex.ofReal_re, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
      add_zero, sub_self]
    field_simp
  · rw [Complex.div_ofReal_im]
    change (tileChart i a).im = _
    simp only [tileChart_im, triangleChart, UpperHalfSpace.mk_t, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add,
      add_zero]


/-- The abscissa of a point of the chart of a tile, in barycentric coordinates. -/
theorem tileChart_re_eq (i : Fin 2) (a : idealTriangle) :
    (tileChart i a).re = a.1 1 / (a.1 0 + a.1 1) - (i : ℕ) := by
  simp only [tileChart_re, triangleChart, UpperHalfSpace.mk_z, Complex.ofReal_re]

/-- The height of a point of the chart of a tile, in barycentric coordinates. -/
theorem tileChart_im_eq (i : Fin 2) (a : idealTriangle) :
    (tileChart i a).im =
      √(a.1 0 * a.1 1 + a.1 1 * a.1 2 + a.1 2 * a.1 0) / (a.1 0 + a.1 1) := by
  simp only [tileChart_im, triangleChart, UpperHalfSpace.mk_t]

/-- The vectors of the points at infinity of the two tiles, `0, 1, ∞` for the tile `0` and
`-1, 0, ∞` for the tile `1`: the point `p` of the real line is the point of the vector `(p, 1)`,
and `∞` is the point of the vector `(1, 0)`. -/
def tileVec : Fin 2 → Fin 3 → ℝ × ℝ :=
  ![![(0, 1), (1, 1), (1, 0)], ![(-1, 1), (0, 1), (1, 0)]]

/-- The three points at infinity of a tile follow each other counterclockwise. -/
theorem vecDet3_tileVec (f : Fin 2) (k : Fin 3) :
    0 < vecDet3 (tileVec f k) (tileVec f (k + 1)) (tileVec f (k + 2)) := by
  refine vecDet3_cyclic (P := tileVec) (fun p => ?_) f k
  fin_cases p <;> simp [vecDet3, vecDet, tileVec]

/-- The chart of a tile is the Klein parametrisation of the ideal triangle of its three points at
infinity, read from any of the three. -/
theorem coe_tileChart_eq_kleinTri (f : Fin 2) (k : Fin 3) (y : idealTriangle) :
    ((tileChart f y : ℍ) : ℂ) =
      kleinTri (tileVec f k) (tileVec f (k + 1)) (tileVec f (k + 2))
        (y.1 k) (y.1 (k + 1)) (y.1 (k + 2)) := by
  have h0 : ((tileChart f y : ℍ) : ℂ) =
      kleinTri (tileVec f 0) (tileVec f 1) (tileVec f 2) (y.1 0) (y.1 1) (y.1 2) := by
    have hd := add_pos_of_mem_idealTriangle y.2
    apply Complex.ext
    · change (tileChart f y).re = _
      rw [tileChart_re_eq]
      fin_cases f
      · simp [kleinTri, kleinPoint, tileVec]
      · simp [kleinTri, kleinPoint, tileVec]
        field_simp
        ring
    · change (tileChart f y).im = _
      rw [tileChart_im_eq]
      fin_cases f <;> simp [kleinTri, kleinPoint, tileVec] <;> congr 2 <;> ring
  fin_cases k
  · exact h0
  · rw [h0, kleinTri_rotate]
    rfl
  · rw [h0, kleinTri_rotate, kleinTri_rotate]
    rfl

/-- The image of a vector under a matrix with integer entries, seen as a real matrix. -/
theorem mobVec_map (γ : SL(2, ℤ)) (V : ℝ × ℝ) :
    mobVec (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) V =
      ((γ 0 0 : ℝ) * V.1 + (γ 0 1 : ℝ) * V.2, (γ 1 0 : ℝ) * V.1 + (γ 1 1 : ℝ) * V.2) :=
  rfl

/-- A matrix with integer entries moves a tile to the triangle of the images of its three
vectors. -/
theorem coe_smul_tileChart (γ : SL(2, ℤ)) (f : Fin 2) (k : Fin 3) (y : idealTriangle) :
    ((γ • tileChart f y : ℍ) : ℂ) =
      kleinTri (mobVec (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) (tileVec f k))
        (mobVec (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) (tileVec f (k + 1)))
        (mobVec (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) (tileVec f (k + 2)))
        (y.1 k) (y.1 (k + 1)) (y.1 (k + 2)) := by
  obtain ⟨h1, h2, h3⟩ := vecDet3_ne_zero (vecDet3_tileVec f k)
  have hs := idealTriangle_sum y.2 k
  exact smul_kleinTri (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) h1 h2 h3
    (idealTriangle_nonneg y.2 k) (idealTriangle_nonneg y.2 (k + 1))
    (idealTriangle_nonneg y.2 (k + 2))
    (by have := idealTriangle_lt_one y.2 (k + 2); linarith)
    (by have := idealTriangle_lt_one y.2 k; linarith)
    (by have := idealTriangle_lt_one y.2 (k + 1); linarith) (coe_tileChart_eq_kleinTri f k y)

/-! ### The common sides -/

/-- Two points of two different sides of the triangles that are the same point of the glued space
correspond under the bijection of the sides that exchanges their ends.  The side opposite to the
vertex `j` is the side `j + 1`. -/
theorem coord_eq_of_mk_eq {F E : Type*} {side : F → Fin 3 → E} (hs : SideLeTwo side) {f g : F}
    {j j' : Fin 3} (hne : (f, j) ≠ (g, j')) {x y : idealTriangle} (hx : x.1 j = 0)
    (hy : y.1 j' = 0) (h : IdealRealization.mk side f x = IdealRealization.mk side g y) :
    y.1 (j' + 1) = x.1 (j + 2) ∧ y.1 (j' + 2) = x.1 (j + 1) := by
  have hj : ∀ i : Fin 3, i + 1 + 2 = i := by decide
  have hj1 : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
  have hx' : x.1 (j + 1 + 2) = 0 := by rw [hj]; exact hx
  have hy' : y.1 (j' + 1 + 2) = 0 := by rw [hj]; exact hy
  rcases (IdealRealization.mk_eq_mk_iff hs).1 h with
    ⟨rfl, rfl⟩ | ⟨k, l, hkl, hl, hxk, hyl, h1, h2⟩
  · have e : j + 1 = j' + 1 := side_unique x.2 hx' hy'
    exact absurd (by rw [add_right_cancel e]) hne
  · obtain rfl : k = j + 1 := side_unique x.2 hxk hx'
    obtain rfl : l = j' + 1 := side_unique y.2 hyl hy'
    exact ⟨by rw [← hj1]; exact h1, by rw [← hj1]; exact h2⟩

/-- Along the imaginary axis the charts of the two tiles agree at the points that are glued. -/
theorem tileChart_eq_of_mk_eq_axis {x y : idealTriangle} (hx : x.1 1 = 0) (hy : y.1 0 = 0)
    (h : IdealRealization.mk sphereSide 0 x = IdealRealization.mk sphereSide 1 y) :
    tileChart 0 x = tileChart 1 y := by
  obtain ⟨h1, h2⟩ := coord_eq_of_mk_eq sideLeTwo_sphereSide (by decide) hx hy h
  have h1' : y.1 1 = x.1 0 := h1
  have h2' : y.1 2 = x.1 2 := h2
  have hd := add_pos_of_mem_idealTriangle x.2
  rw [hx, add_zero] at hd
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (tileChart 0 x).re = (tileChart 1 y).re
    rw [tileChart_re_eq, tileChart_re_eq, hx, hy, h1']
    simp [hd.ne']
  · show (tileChart 0 x).im = (tileChart 1 y).im
    rw [tileChart_im_eq, tileChart_im_eq, hx, hy, h1', h2']
    simp [mul_comm]

/-- Along the vertical sides of the fundamental quadrilateral the chart of the tile `0` is the
chart of the tile `1` moved by the translation by `2`, at the points that are glued. -/
theorem tileChart_eq_of_mk_eq_vertical {x y : idealTriangle} (hx : x.1 0 = 0) (hy : y.1 1 = 0)
    (h : IdealRealization.mk sphereSide 0 x = IdealRealization.mk sphereSide 1 y) :
    tileChart 0 x = translation • tileChart 1 y := by
  obtain ⟨h1, h2⟩ := coord_eq_of_mk_eq sideLeTwo_sphereSide (by decide) hx hy h
  have h1' : y.1 2 = x.1 2 := h1
  have h2' : y.1 0 = x.1 1 := h2
  have hd := add_pos_of_mem_idealTriangle x.2
  rw [hx, zero_add] at hd
  obtain ⟨e1, e2⟩ := translation_zpow_smul 1 (tileChart 1 y)
  rw [zpow_one] at e1 e2
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (tileChart 0 x).re = (translation • tileChart 1 y).re
    rw [e1, tileChart_re_eq, tileChart_re_eq, hx, hy, h2']
    simp [hd.ne']
    norm_num
  · show (tileChart 0 x).im = (translation • tileChart 1 y).im
    rw [e2, tileChart_im_eq, tileChart_im_eq, hx, hy, h1', h2']
    simp [mul_comm]

/-- Along the half-circles of the fundamental quadrilateral the chart of the tile `0` is the
chart of the tile `1` moved by the matrix `z ↦ z / (2 z + 1)`, at the points that are glued. -/
theorem tileChart_eq_of_mk_eq_halfCircle {x y : idealTriangle} (hx : x.1 2 = 0)
    (hy : y.1 2 = 0)
    (h : IdealRealization.mk sphereSide 0 x = IdealRealization.mk sphereSide 1 y) :
    tileChart 0 x = parabolicZero • tileChart 1 y := by
  obtain ⟨h1, h2⟩ := coord_eq_of_mk_eq sideLeTwo_sphereSide (by decide) hx hy h
  have h1' : y.1 0 = x.1 1 := h1
  have h2' : y.1 1 = x.1 0 := h2
  have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := idealTriangle_sum x.2 0
  have hd : x.1 0 + x.1 1 = 1 := by linarith
  have n0 := idealTriangle_nonneg x.2 0
  have n1 := idealTriangle_nonneg x.2 1
  have hre : (tileChart 1 y).re = -x.1 1 := by
    rw [tileChart_re_eq, h1', h2', add_comm, hd]
    simp
    linarith
  have him : (tileChart 1 y).im = √(x.1 0 * x.1 1) := by
    rw [tileChart_im_eq, hy, h1', h2', add_comm (x.1 1), hd]
    simp [mul_comm]
  have hsq : √(x.1 0 * x.1 1) ^ 2 = x.1 0 * x.1 1 := Real.sq_sqrt (mul_nonneg n0 n1)
  have hden : ((2 : ℝ) * -x.1 1 + 1) ^ 2 + (2 * √(x.1 0 * x.1 1)) ^ 2 = 1 := by
    rw [mul_pow, hsq]
    have : x.1 0 = 1 - x.1 1 := by linarith
    rw [this]
    ring
  have h00 : parabolicZero 0 0 = 1 := rfl
  have h01 : parabolicZero 0 1 = 0 := rfl
  have h10 : parabolicZero 1 0 = 2 := rfl
  have h11 : parabolicZero 1 1 = 1 := rfl
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (tileChart 0 x).re = (parabolicZero • tileChart 1 y).re
    rw [Pleated.re_smul, h00, h01, h10, h11, hre, him]
    push_cast
    rw [hden, tileChart_re_eq, hd, hsq]
    have : x.1 0 = 1 - x.1 1 := by linarith
    rw [this]
    simp
    ring
  · show (tileChart 0 x).im = (parabolicZero • tileChart 1 y).im
    rw [Pleated.im_smul, h10, h11, hre, him]
    push_cast
    rw [hden, tileChart_im_eq, hx, hd]
    simp

/-! ### Lifts of the faces -/

/-- The chart of a tile, moved by a matrix of the level two group, is a lift of the
corresponding face of the sphere with three punctures. -/
theorem isFaceLift_smul_tileChart (γ : SL(2, ℤ)) (hγ : γ ∈ sanov) (f : Fin 2) :
    IsFaceLift sphereTriangulation sphereProj f (fun y => γ • tileChart f y) := by
  refine ⟨(continuous_const_smul (⟨γ, hγ⟩ : sanov)).comp (continuous_tileChart f), fun y => ?_⟩
  show sphereProjFun ((⟨γ, hγ⟩ : sanov) • tileChart f y) = IdealRealization.mk sphereSide f y
  rw [sphereProjFun_smul, sphereProjFun_tileChart]

/-- The chart of a tile is a lift of the corresponding face of the sphere with three
punctures. -/
theorem isFaceLift_tileChart (f : Fin 2) :
    IsFaceLift sphereTriangulation sphereProj f (tileChart f) :=
  ⟨continuous_tileChart f, fun y => sphereProjFun_tileChart f y⟩

/-! ### The developed faces -/

/-- Let the side `k` of the face `f` and the side `k'` of the face `f'` be glued in the sphere
with three punctures, and let a matrix `γ` of the level two group carry the side of the tile of
`f'` to the side of the tile of `f`.  If the translate of the tile of `f'` is the triangle of the
two vectors of the common side and of a third vector `R`, and if the cross-ratio of the four
vectors is `1`, then the tile of `f` and the translate of the tile of `f'` are two lifted faces
with a common point on the side, and when the first one is moved to the standard ideal triangle,
read from the corner `k`, the second one becomes the ideal triangle with vertices `0, 1, ∞`. -/
theorem exists_adjacent_tile {f f' : Fin 2} {k k' : Fin 3} (hne : (f, k) ≠ (f', k'))
    (hs : sphereSide f k = sphereSide f' k') (γ : SL(2, ℤ)) (hγ : γ ∈ sanov)
    (hagree : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      IdealRealization.mk sphereSide f y = IdealRealization.mk sphereSide f' y' →
        tileChart f y = γ • tileChart f' y')
    {R : ℝ × ℝ} (h' : 0 < vecDet3 (tileVec f (k + 1)) (tileVec f k) R)
    (hR : ∀ y : idealTriangle, ((γ • tileChart f' y : ℍ) : ℂ) =
      kleinTri (tileVec f (k + 1)) (tileVec f k) R (y.1 k') (y.1 (k' + 1)) (y.1 (k' + 2)))
    (hx : -(vecDet (tileVec f (k + 1)) (tileVec f (k + 2)) * vecDet (tileVec f k) R) /
      (vecDet (tileVec f (k + 2)) (tileVec f k) * vecDet R (tileVec f (k + 1))) = 1) :
    ∃ (J' : idealTriangle → ℍ) (y y' : idealTriangle),
      IsFaceLift sphereTriangulation sphereProj f' J' ∧ (y : Fin 3 → ℝ) (k + 2) = 0 ∧
      (y' : Fin 3 → ℝ) (k' + 2) = 0 ∧
      sphereTriangulation.faceMap f y = sphereTriangulation.faceMap f' y' ∧
      tileChart f y = J' y' ∧
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • id (tileChart f y)) k ∧
        Set.range (fun y => g • id (J' y)) = shearedTriangle 1 := by
  have hm : sideAt k (1 / 2) ∈ idealTriangle := sideAt_mem k (by norm_num) (by norm_num)
  have hm' : sideAt k' (1 / 2) ∈ idealTriangle := sideAt_mem k' (by norm_num) (by norm_num)
  have hg : SideGlued sphereSide ⟨f, ⟨_, hm⟩⟩ ⟨f', ⟨_, hm'⟩⟩ := by
    refine ⟨k, k', hne, hs, sideAt_add_two k _, sideAt_add_two k' _, ?_, ?_⟩
    · change sideAt k' (1 / 2) k' = sideAt k (1 / 2) (k + 1)
      rw [sideAt_self, sideAt_add_one]
      norm_num
    · change sideAt k' (1 / 2) (k' + 1) = sideAt k (1 / 2) k
      rw [sideAt_self, sideAt_add_one]
      norm_num
  have hmk : IdealRealization.mk sphereSide f ⟨_, hm⟩ =
      IdealRealization.mk sphereSide f' ⟨_, hm'⟩ := Quot.sound hg
  refine ⟨fun y => γ • tileChart f' y, ⟨_, hm⟩, ⟨_, hm'⟩, isFaceLift_smul_tileChart γ hγ f',
    sideAt_add_two k _, sideAt_add_two k' _, hmk,
    hagree _ _ (sideAt_add_two k _) (sideAt_add_two k' _) hmk,
    triNorm _ _ _ (vecDet3_tileVec f k),
    isStandardFace_triNorm_smul (vecDet3_tileVec f k) (coe_tileChart_eq_kleinTri f k), ?_⟩
  rw [← hx]
  exact range_triNorm_smul_adjacent (vecDet3_tileVec f k) h' hR

/-- **The faces of the sphere with three punctures in the upper half-plane.**  For the complete
hyperbolic structure of the sphere with three punctures glued from two ideal triangles, with the
identity of the upper half-plane as developing map, every lifted face is an ideal triangle, and
two lifted faces that meet along an edge are in the relative position of the shear parameter
`1`: these are the two conditions on the lifted faces in the definition of the shear
parameters, for the weights `1, 1, 1`. -/
theorem developedFaces_sphereProj :
    (∀ (f : Fin 2) (J : idealTriangle → ℍ), IsFaceLift sphereTriangulation sphereProj f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • id (J y)) 0) ∧
    ∀ (f f' : Fin 2) (k k' : Fin 3), (f, k) ≠ (f', k') →
      sphereTriangulation.side f k = sphereTriangulation.side f' k' →
      ∀ J J' : idealTriangle → ℍ, IsFaceLift sphereTriangulation sphereProj f J →
        IsFaceLift sphereTriangulation sphereProj f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
          (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          sphereTriangulation.faceMap f y = sphereTriangulation.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • id (J y)) k ∧
          Set.range (fun y => g • id (J' y)) =
            shearedTriangle ((fun _ : Fin 3 => (1 : ℝ)) (sphereTriangulation.side f k)) := by
  refine developedFaces_of_lifts (x := fun _ => 1) isDevelopment_sphereProj tileChart
    isFaceLift_tileChart
    (fun f => ⟨_, isStandardFace_triNorm_smul (vecDet3_tileVec f 0)
      (coe_tileChart_eq_kleinTri f 0)⟩) ?_
  intro f f' k k' hne hs
  have key : ∀ (f f' : Fin 2) (k k' : Fin 3), (f, k) ≠ (f', k') →
      sphereSide f k = sphereSide f' k' →
        (f = 0 ∧ f' = 1 ∨ f = 1 ∧ f' = 0) ∧ (k = 2 ∧ k' = 1 ∨ k = 1 ∧ k' = 2 ∨ k = 0 ∧ k' = 0) := by
    decide
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := key f f' k k' hne hs
  · refine exists_adjacent_tile hne hs 1 (one_mem _)
      (fun y y' hy hy' h => by rw [one_smul]; exact tileChart_eq_of_mk_eq_axis hy hy' h)
      (R := (-1, 1)) ?_ (fun y => ?_) ?_
    · simp [vecDet3, vecDet, tileVec]
    · rw [coe_smul_tileChart 1 1 1 y]
      unfold kleinTri
      congr 1 <;> simp [mobVec, tileVec]
    · simp [vecDet, tileVec]
  · refine exists_adjacent_tile hne hs translation translation_mem
      (fun y y' hy hy' h => tileChart_eq_of_mk_eq_vertical hy hy' h)
      (R := (2, 1)) ?_ (fun y => ?_) ?_
    · simp [vecDet3, vecDet, tileVec]
    · rw [coe_smul_tileChart translation 1 2 y]
      simp only [mobVec_map]
      unfold kleinTri
      congr 1 <;> simp [tileVec, translation] <;> ring
    · simp [vecDet, tileVec]
      norm_num
  · refine exists_adjacent_tile hne hs parabolicZero parabolicZero_mem
      (fun y y' hy hy' h => tileChart_eq_of_mk_eq_halfCircle hy hy' h)
      (R := (1, 2)) ?_ (fun y => ?_) ?_
    · simp [vecDet3, vecDet, tileVec]
    · rw [coe_smul_tileChart parabolicZero 1 0 y]
      simp only [mobVec_map]
      unfold kleinTri
      congr 1 <;> simp [tileVec, parabolicZero] <;> ring
    · simp [vecDet, tileVec]
      norm_num
  · refine exists_adjacent_tile hne hs translation⁻¹ (inv_mem translation_mem)
      (fun y y' hy hy' h => by
        rw [tileChart_eq_of_mk_eq_vertical hy' hy h.symm, inv_smul_smul])
      (R := (-2, 1)) ?_ (fun y => ?_) ?_
    · simp [vecDet3, vecDet, tileVec]
    · rw [coe_smul_tileChart translation⁻¹ 0 1 y]
      simp only [mobVec_map, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      unfold kleinTri
      congr 1 <;> simp [tileVec, translation] <;> ring
    · simp [vecDet, tileVec]
      norm_num
  · refine exists_adjacent_tile hne hs 1 (one_mem _)
      (fun y y' hy hy' h => by
        rw [one_smul]
        exact (tileChart_eq_of_mk_eq_axis hy' hy h.symm).symm)
      (R := (1, 1)) ?_ (fun y => ?_) ?_
    · simp [vecDet3, vecDet, tileVec]
    · rw [coe_smul_tileChart 1 0 2 y]
      unfold kleinTri
      congr 1 <;> simp [mobVec, tileVec]
    · simp [vecDet, tileVec]
  · refine exists_adjacent_tile hne hs parabolicZero⁻¹ (inv_mem parabolicZero_mem)
      (fun y y' hy hy' h => by
        rw [tileChart_eq_of_mk_eq_halfCircle hy' hy h.symm, inv_smul_smul])
      (R := (1, -2)) ?_ (fun y => ?_) ?_
    · simp [vecDet3, vecDet, tileVec]
    · rw [coe_smul_tileChart parabolicZero⁻¹ 0 0 y]
      simp only [mobVec_map, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      unfold kleinTri
      congr 1 <;> simp [tileVec, parabolicZero] <;> ring
    · simp [vecDet, tileVec]
      norm_num

end Teichmuller
