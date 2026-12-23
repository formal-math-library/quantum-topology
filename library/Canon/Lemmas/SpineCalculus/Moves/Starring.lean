/-
Starring a linked triangulation at a point.
-/
import Canon.Lemmas.SpineCalculus.Moves.Pieces

/-!
# Starring at a point

Starring a triangulation at a point cuts every tetrahedron that contains the point into the cones
from it over the sides not containing it. One predicate covers the starrings of tetrahedra, faces
and edges, in or off the link.

## Main definitions

* `SpineCalculus.centreSubst`: coordinates in a cone from a point, in those of the tetrahedron.
* `SpineCalculus.LinkedTriangulation.IsStarring`: one linked triangulation is another starred at
  a point.
-/

noncomputable section

open TuraevViro Finset

namespace SpineCalculus

/-- The coordinates in a tetrahedron of the point with coordinates `x` in the simplex in which the
point `y` takes the place of the vertex `i`. -/
def centreSubst (i : Fin 4) (y x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (if c = i then 0 else (x : Fin 4 → ℝ) c) + (x : Fin 4 → ℝ) i * (y : Fin 4 → ℝ) c,
    fun c => add_nonneg (by split_ifs; exacts [le_rfl, x.2.1 c]) (mul_nonneg (x.2.1 i) (y.2.1 c)),
    by
      have h : ∀ c, (if c = i then (0 : ℝ) else (x : Fin 4 → ℝ) c) =
          (x : Fin 4 → ℝ) c - if c = i then (x : Fin 4 → ℝ) c else 0 := fun c => by
        split_ifs <;> simp
      have hx : ∑ c, (x : Fin 4 → ℝ) c = 1 := x.2.2
      have hy : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
      simp only [sum_add_distrib, ← mul_sum, h, sum_sub_distrib, sum_ite_eq', mem_univ, if_true,
        hx, hy]
      ring⟩

/-- The coordinates of `centreSubst`. -/
theorem centreSubst_apply (i : Fin 4) (y x : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    (centreSubst i y x : Fin 4 → ℝ) c =
      (if c = i then 0 else (x : Fin 4 → ℝ) c) + (x : Fin 4 → ℝ) i * (y : Fin 4 → ℝ) c :=
  rfl

variable {M : Type*} [TopologicalSpace M]

namespace LinkedTriangulation

variable (X : LinkedTriangulation M) (p : M)

/-- A tetrahedron of `X` starred at `p`: a tetrahedron without `p`, or one of the cones from `p`
in a tetrahedron that contains it. -/
def IsStarPiece (φ : stdSimplex ℝ (Fin 4) → M) : Prop :=
  ∃ t, (φ = tetMap X.quasiRegular t ∧ ∀ y, tetMap X.quasiRegular t y ≠ p) ∨
    ∃ y i, tetMap X.quasiRegular t y = p ∧ (y : Fin 4 → ℝ) i ≠ 0 ∧
      φ = tetMap X.quasiRegular t ∘ centreSubst i y

/-- The linked triangulation `Y` is `X` starred at the point `p`, with the same link. -/
def IsStarring (Y : LinkedTriangulation M) : Prop :=
  Y.carrier = X.carrier ∧ ∀ z, ∃ φ, X.IsStarPiece p φ ∧ Y.IsPiece z φ

end LinkedTriangulation

end SpineCalculus

end
