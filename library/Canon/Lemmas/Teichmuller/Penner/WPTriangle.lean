/-
The local identities behind the two-form in logarithms of lambda lengths.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Twist against length in one ideal triangle

A decorated ideal triangle of the hyperbolic plane is given by three vectors of the plane, and
the lambda length of a side is the absolute value of the determinant of its two vectors. Here
`l`, `r`, `r'` are the vectors of a triangle in positive order, `δl`, `δr`, `δr'` are variations
of them, and `A` is a traceless matrix, the generator of a translation that moves the vectors on
one side of its axis. Along a geodesic crossing the sides `(l, r)` and `(l, r')` the two-form
`∑ d log a ∧ d log b` of the triangle, evaluated on the infinitesimal motion of the left vertex
by `A` and on the variation, is the difference of the logarithmic derivatives of the two frames
paired with `A`.
-/

namespace Teichmuller.Penner

open Matrix

variable {K : Type*} [Field K]

/-- The determinant of two plane vectors written out. -/
theorem det_pair (u v : Fin 2 → K) : det (of ![u, v]) = u 0 * v 1 - u 1 * v 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- The image of a plane vector under a two-by-two matrix, written out. -/
theorem mulVec_pair (A : Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K) (i : Fin 2) :
    (A *ᵥ u) i = A i 0 * u 0 + A i 1 * u 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The trace of a traceless `A` against the logarithmic derivative of the frame `(l, r)` whose
variation is `(δl, δr)`. -/
def framePairing (A : Matrix (Fin 2) (Fin 2) K) (l r δl δr : Fin 2 → K) : K :=
  (det (of ![A *ᵥ δl, r]) + det (of ![l, A *ᵥ δr])) / det (of ![l, r])

/-- Twist paired with a variation in a triangle whose left vertex is kept by the geodesic. -/
theorem twist_pairing_keep_left {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    {l r r' : Fin 2 → K} (δl δr δr' : Fin 2 → K) (h : det (of ![l, r]) ≠ 0)
    (h' : det (of ![l, r']) ≠ 0) (hc : det (of ![r, r']) ≠ 0) :
    det (of ![A *ᵥ l, r]) / det (of ![l, r]) *
          ((det (of ![δr, r']) + det (of ![r, δr'])) / det (of ![r, r']) -
            (det (of ![δl, r']) + det (of ![l, δr'])) / det (of ![l, r'])) +
        det (of ![A *ᵥ l, r']) / det (of ![l, r']) *
          ((det (of ![δl, r]) + det (of ![l, δr])) / det (of ![l, r]) -
            (det (of ![δr, r']) + det (of ![r, δr'])) / det (of ![r, r'])) =
      framePairing A l r' δl δr' - framePairing A l r δl δr := by
  unfold framePairing
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  field_simp
  simp only [det_pair, mulVec_pair, hA']
  ring

/-- Twist paired with a variation in a triangle whose right vertex is kept by the geodesic. -/
theorem twist_pairing_keep_right {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    {l l' r : Fin 2 → K} (δl δl' δr : Fin 2 → K) (h : det (of ![l, r]) ≠ 0)
    (h' : det (of ![l', r]) ≠ 0) (hc : det (of ![l', l]) ≠ 0) :
    det (of ![A *ᵥ l, r]) / det (of ![l, r]) *
          ((det (of ![δl', r]) + det (of ![l', δr])) / det (of ![l', r]) -
            (det (of ![δl', l]) + det (of ![l', δl])) / det (of ![l', l])) +
        det (of ![A *ᵥ l', r]) / det (of ![l', r]) *
          ((det (of ![δl', l]) + det (of ![l', δl])) / det (of ![l', l]) -
            (det (of ![δl, r]) + det (of ![l, δr])) / det (of ![l, r])) =
      framePairing A l' r δl' δr - framePairing A l r δl δr := by
  unfold framePairing
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  field_simp
  simp only [det_pair, mulVec_pair, hA']
  ring

/-- An edge whose two vertices both move by a traceless matrix keeps its lambda length to
first order. -/
theorem det_mulVec_add_det_mulVec {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    (u v : Fin 2 → K) : det (of ![A *ᵥ u, v]) + det (of ![u, A *ᵥ v]) = 0 := by
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  simp only [det_pair, mulVec_pair, hA']
  ring

/-- The Ptolemy flip: if the logarithmic differentials of the sides `a`, `b`, `c`, `d` of a
quadrilateral and of its diagonals `e`, `e'` satisfy `e + e' = s (a + c) + (1 - s) (b + d)`,
then the two pairs of triangles carry the same two-form. -/
theorem flip_twoForm {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ω : V →ₗ[R] V →ₗ[R] W} (hω : ∀ v, ω v v = 0)
    (s : R) {a b c d e e' : V} (he : e + e' = s • (a + c) + (1 - s) • (b + d)) :
    ω b c + ω c e' + ω e' b + (ω e' d + ω d a + ω a e') =
      ω a b + ω b e + ω e a + (ω e c + ω c d + ω d e) := by
  have hsw : ∀ x y, ω x y = -ω y x := fun x y => by
    have h := hω (x + y)
    simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have he' : e' = s • (a + c) + (1 - s) • (b + d) - e := eq_sub_of_add_eq' he
  subst he'
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hω, smul_add, smul_zero, sub_smul, one_smul]
  rw [hsw a e, hsw b e, hsw c e, hsw d e, hsw c b, hsw d a, hsw d b, hsw c a]
  module

end Teichmuller.Penner
