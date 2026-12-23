/-
The algebra of face sums, pair sums and Gram determinant of six lengths.
-/
import Canon.Lemmas.SixJ.Height

/-!
# Six lengths and the quadratic of the saddle point

For six lengths the polynomial `∏ (z - T) + z ∏ (Q - z)` of their face sums `T` and pair sums `Q`
is a quadratic whose discriminant is `-16` times the Gram determinant.  Its root in the upper half
plane sees each edge under the exterior angle of the tetrahedron there.
-/

noncomputable section

open Complex
open scoped Real

namespace SixJ

variable {R : Type*}

/-- The four face sums of six lengths. -/
def faceSum [Add R] (l : Fin 6 → R) : Fin 4 → R :=
  ![l 0 + l 1 + l 2, l 0 + l 4 + l 5, l 3 + l 1 + l 5, l 3 + l 4 + l 2]

/-- The three sums of two pairs of opposite lengths. -/
def pairSum [Add R] (l : Fin 6 → R) : Fin 3 → R :=
  ![l 0 + l 1 + l 3 + l 4, l 0 + l 2 + l 3 + l 5, l 1 + l 2 + l 4 + l 5]

/-- The leading coefficient of the quadratic of the saddle point. -/
def quadA [CommRing R] (l : Fin 6 → R) : R :=
  let T := faceSum l
  let Q := pairSum l
  T 0 * T 1 + T 0 * T 2 + T 0 * T 3 + T 1 * T 2 + T 1 * T 3 + T 2 * T 3 -
    (Q 0 * Q 1 + Q 0 * Q 2 + Q 1 * Q 2)

/-- The middle coefficient of the quadratic of the saddle point. -/
def quadB [CommRing R] (l : Fin 6 → R) : R :=
  let T := faceSum l
  let Q := pairSum l
  Q 0 * Q 1 * Q 2 - (T 0 * T 1 * T 2 + T 0 * T 1 * T 3 + T 0 * T 2 * T 3 + T 1 * T 2 * T 3)

/-- The quadratic of the saddle point. -/
def quad [CommRing R] (l : Fin 6 → R) (z : R) : R :=
  quadA l * z ^ 2 + quadB l * z + ∏ a, faceSum l a

/-- Twice the inner product of the edges `0` and `2`, by the law of cosines; likewise below. -/
def twiceDotUX [CommRing R] (l : Fin 6 → R) : R := l 2 ^ 2 + l 0 ^ 2 - l 1 ^ 2

/-- Twice the inner product of the edges `0` and `4`. -/
def twiceDotUY [CommRing R] (l : Fin 6 → R) : R := l 4 ^ 2 + l 0 ^ 2 - l 5 ^ 2

/-- Twice the inner product of the edges `2` and `4`. -/
def twiceDotXY [CommRing R] (l : Fin 6 → R) : R := l 2 ^ 2 + l 4 ^ 2 - l 3 ^ 2

/-- Four times the cosine term of the dihedral angle at the edge `0`. -/
def edgeDot [CommRing R] (l : Fin 6 → R) : R :=
  2 * l 0 ^ 2 * twiceDotXY l - twiceDotUX l * twiceDotUY l

/-- Eight times the Gram determinant of the three edges at a vertex. -/
def gramDet [CommRing R] (l : Fin 6 → R) : R :=
  l 0 ^ 2 * (8 * l 2 ^ 2 * l 4 ^ 2 - 2 * twiceDotXY l ^ 2) -
    twiceDotUX l * (2 * twiceDotUX l * l 4 ^ 2 - twiceDotXY l * twiceDotUY l) +
    twiceDotUY l * (twiceDotUX l * twiceDotXY l - 2 * l 2 ^ 2 * twiceDotUY l)

/-- The renumberings of the edges by the vertex permutations that bring the edge `e` to `0`. -/
def edgeRelabel : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], ![3, 4, 2, 0, 1, 5],
    ![4, 5, 0, 1, 2, 3], ![5, 3, 1, 2, 0, 4]]

variable [CommRing R] (l : Fin 6 → R)

theorem sum_faceSum : ∑ a, faceSum l a = ∑ b, pairSum l b := by
  simp [faceSum, pairSum, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

theorem quad_faceSum (a : Fin 4) :
    quad l (faceSum l a) = faceSum l a * ∏ b, (pairSum l b - faceSum l a) := by
  fin_cases a <;>
    simp [quad, quadA, quadB, faceSum, pairSum, Fin.prod_univ_four, Fin.prod_univ_three] <;> ring

theorem quad_pairSum (b : Fin 3) :
    quad l (pairSum l b) = ∏ a, (pairSum l b - faceSum l a) := by
  fin_cases b <;>
    simp [quad, quadA, quadB, faceSum, pairSum, Fin.prod_univ_four] <;> ring

theorem two_mul_discriminant :
    2 * (quadB l ^ 2 - 4 * quadA l * ∏ a, faceSum l a) = -(4 * gramDet l) := by
  simp [quadA, quadB, gramDet, twiceDotUX, twiceDotUY, twiceDotXY, faceSum, pairSum,
    Fin.prod_univ_four]
  ring

theorem quadA_edgeRelabel (e : Fin 6) : quadA (l ∘ edgeRelabel e) = quadA l := by
  fin_cases e <;> simp [quadA, faceSum, pairSum, edgeRelabel] <;> ring

theorem quadB_edgeRelabel (e : Fin 6) : quadB (l ∘ edgeRelabel e) = quadB l := by
  fin_cases e <;> simp [quadB, faceSum, pairSum, edgeRelabel] <;> ring

theorem gramDet_edgeRelabel (e : Fin 6) : gramDet (l ∘ edgeRelabel e) = gramDet l := by
  fin_cases e <;> simp [gramDet, twiceDotUX, twiceDotUY, twiceDotXY, edgeRelabel] <;> ring

/-- A root of the quadratic sees the edge `0` under the angle of `-N + i l₀ √G`. -/
theorem edge_identity {K : Type*} [Field K] [CharZero K] (l : Fin 6 → K) {z j : K}
    (hA : quadA l ≠ 0) (hz : 2 * quadA l * z + quadB l = 4 * j) (hj : 8 * j ^ 2 = -gramDet l) :
    (z - faceSum l 0) * (z - faceSum l 1) *
        ((pairSum l 0 - faceSum l 2) * (pairSum l 1 - faceSum l 2) *
          ((pairSum l 0 - faceSum l 3) * (pairSum l 1 - faceSum l 3))) =
      (-edgeDot l + 4 * l 0 * j) * ((pairSum l 0 - z) * (pairSum l 1 - z)) := by
  have hq : quad l z = 0 := by
    refine (mul_eq_zero.1 (show (8 * quadA l) * quad l z = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) hA)
    simp only [quad]
    linear_combination (2 * (2 * quadA l * z + quadB l + 4 * j)) * hz + 4 * hj -
        two_mul_discriminant l
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hA) hA) ?_
  set α := (pairSum l 0 - faceSum l 2) * (pairSum l 1 - faceSum l 2) *
    ((pairSum l 0 - faceSum l 3) * (pairSum l 1 - faceSum l 3)) - (-edgeDot l + 4 * l 0 * j)
  set β := -(faceSum l 0 + faceSum l 1) * ((pairSum l 0 - faceSum l 2) * (pairSum l 1 -
      faceSum l 2) *
    ((pairSum l 0 - faceSum l 3) * (pairSum l 1 - faceSum l 3))) +
    (pairSum l 0 + pairSum l 1) * (-edgeDot l + 4 * l 0 * j)
  simp only [quad] at hq
  linear_combination (norm := skip) (2 * quadA l * α) * hq +
    (β * quadA l - α * quadB l) * hz +
    (2 * l 0 * ((pairSum l 0 + pairSum l 1) * quadA l + quadB l)) * hj
  simp only [α, β, quadA, quadB, gramDet, edgeDot, twiceDotUX, twiceDotUY, twiceDotXY, faceSum,
    pairSum, Fin.prod_univ_four, Matrix.cons_val]
  ring

end SixJ
