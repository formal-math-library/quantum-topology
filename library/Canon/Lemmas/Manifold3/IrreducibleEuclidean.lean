/-
Alexander's theorem: bicollared 2-spheres in Euclidean 3-space and in the 3-sphere bound 3-balls.
-/
import Canon.Lemmas.Schoenflies.Bounded
import Canon.Lemmas.Schoenflies.Transfer

/-!
# Alexander's theorem in `ℝ³` and in `S³`

Every 2-sphere with a bicollar in `ℝ³` bounds a 3-ball, and likewise in `S³`.  The first is the
three-dimensional case of the generalized Schoenflies theorem
`Schoenflies.exists_ball_of_bicollar`; the second follows by stereographic projection from a
point off the collar (`Manifold3.exists_ball_of_bicollar_sphere_of_euclidean`).

The statements are written out in terms of Mathlib alone.  A bicollared 2-sphere of a space `M`
is the image of `S² × {0}` under an open embedding `c : S² × ℝ → M`, and it bounds a ball when
there is an embedding of the closed unit ball of `ℝ³` into `M` which carries the open unit ball
onto an open set and the unit sphere onto the given sphere.  So the two results say that `ℝ³` and
`S³` are irreducible.

## Main results

* `Manifold3.exists_ball_of_bicollar_euclidean`: Alexander's theorem in `ℝ³`.
* `Manifold3.exists_ball_of_bicollar_sphere`: Alexander's theorem in `S³`.
-/

open Set Metric Topology

namespace Manifold3

/-- Euclidean 3-space has dimension greater than one. -/
theorem one_lt_rank_euclidean : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- **Alexander's theorem.**  Every bicollared 2-sphere in `ℝ³` bounds a 3-ball: if
`c : S² × ℝ → ℝ³` is an open embedding, then there is an embedding of the closed unit ball into
`ℝ³` which carries the open unit ball onto an open set and the unit sphere onto `c (S² × {0})`.
In other words, `ℝ³` is irreducible. -/
theorem exists_ball_of_bicollar_euclidean
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
      IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) :=
  Schoenflies.exists_ball_of_bicollar one_lt_rank_euclidean hc

/-- **Alexander's theorem in the 3-sphere.**  Every bicollared 2-sphere in `S³` bounds a 3-ball:
the collar misses a point, and the complement of a point is a copy of `ℝ³` by stereographic
projection.  In other words, `S³` is irreducible. -/
theorem exists_ball_of_bicollar_sphere
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) :=
  exists_ball_of_bicollar_sphere_of_euclidean (fun _ h => exists_ball_of_bicollar_euclidean h)
    c hc

end Manifold3
