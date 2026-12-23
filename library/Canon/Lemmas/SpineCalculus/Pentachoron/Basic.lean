/-
The boundary of the 4-simplex as five tetrahedra with glued sides, mapped to the 3-sphere.
-/
import Canon.Lemmas.SpineCalculus.DoubledSphere

/-!
# The boundary of the 4-simplex

The tetrahedron `i` of the boundary of the 4-simplex omits the vertex `i` of `0, …, 4` and has the
others in increasing order; the face `(p, q)`, `p < q`, omits two vertices and is shared by the
tetrahedra `p` and `q`.  In the sphere made of two tetrahedra the tetrahedron `4` is the first
one, and the four others cone the second from its barycentre, the image of the vertex `4`.

## Main definitions

* `SpineCalculus.Pentachoron.side`, `perm`: the gluing.
* `SpineCalculus.Pentachoron.weights i x`: the five weights of a point of the tetrahedron `i`.
* `SpineCalculus.Pentachoron.toSphere i x`: its image in the sphere.
-/

noncomputable section

open TuraevViro

namespace SpineCalculus.Pentachoron

open DoubledSphere (S3)

/-- A face: the two vertices that it omits, in increasing order. -/
abbrev Pair : Type := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- The place of the vertex `v ≠ i` in the tetrahedron which omits `i`. -/
def place (i v : Fin 5) : Fin 4 :=
  ⟨min (if v.1 < i.1 then v.1 else v.1 - 1) 3, by omega⟩

theorem succAbove_place : ∀ i v : Fin 5, v ≠ i → i.succAbove (place i v) = v := by
  decide

/-- The two sides of each face. -/
def side : Pair × Bool ≃ Fin 5 × Fin 4 where
  toFun x := if x.2 then (x.1.1.2, place x.1.1.2 x.1.1.1) else (x.1.1.1, place x.1.1.1 x.1.1.2)
  invFun y := if h : y.1 < y.1.succAbove y.2 then (⟨(y.1, y.1.succAbove y.2), h⟩, false)
    else (⟨(y.1.succAbove y.2, y.1), lt_of_le_of_ne (not_lt.1 h) (y.1.succAbove_ne y.2)⟩, true)
  left_inv := by decide
  right_inv := by decide

/-- The gluing of a face keeps the five labels of the vertices and exchanges the two omitted. -/
def perm (f : Pair) : Equiv.Perm (Fin 4) where
  toFun b := place f.1.2 (Equiv.swap f.1.1 f.1.2 (f.1.1.succAbove b))
  invFun b := place f.1.1 (Equiv.swap f.1.1 f.1.2 (f.1.2.succAbove b))
  left_inv := by revert f; decide
  right_inv := by revert f; decide

theorem perm_apex : ∀ f : Pair, perm f (side (f, false)).2 = (side (f, true)).2 := by
  decide

/-- A vertex other than the omitted one keeps its label across a face. -/
theorem succAbove_perm : ∀ (f : Pair) (b : Fin 4), b ≠ (side (f, false)).2 →
    (side (f, true)).1.succAbove (perm f b) = (side (f, false)).1.succAbove b := by
  decide

/-- The weights of the five vertices at a point of the tetrahedron `i`. -/
def weights (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) : Fin 5 → ℝ :=
  Fin.insertNth i 0 x.1

theorem weights_self (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) : weights i x i = 0 :=
  Fin.insertNth_apply_same ..

theorem weights_succAbove (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    weights i x (i.succAbove k) = x.1 k :=
  Fin.insertNth_apply_succAbove ..

theorem weights_nonneg (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) (v : Fin 5) : 0 ≤ weights i x v := by
  rcases eq_or_ne v i with rfl | h
  · rw [weights_self]
  · rw [← succAbove_place i v h, weights_succAbove]
    exact x.2.1 _

theorem sum_weights (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) : ∑ v, weights i x v = 1 := by
  rw [Fin.sum_univ_succAbove _ i, weights_self, zero_add]
  simp only [weights_succAbove]
  exact x.2.2

/-- The point of the tetrahedron coned from its barycentre, the vertex `4` being the barycentre. -/
def coned (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun a => weights i x a.castSucc + weights i x 4 / 4, fun a => by
    have := weights_nonneg i x a.castSucc
    have := weights_nonneg i x 4
    positivity, by
    have h : ∑ a : Fin 4, weights i x a.castSucc + weights i x 4 = 1 :=
      (Fin.sum_univ_castSucc (weights i x)).symm.trans (sum_weights i x)
    simp [Finset.sum_add_distrib]
    linarith⟩

/-- The image of a point of the tetrahedron `i` in the sphere. -/
def toSphere (i : Fin 5) (x : stdSimplex ℝ (Fin 4)) : S3 :=
  DoubledSphere.toSphere (decide (i ≠ 4)) (coned i x)

end SpineCalculus.Pentachoron

end
