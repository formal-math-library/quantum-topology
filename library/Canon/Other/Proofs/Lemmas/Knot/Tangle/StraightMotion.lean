import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Events

/-!
# Motions that are straight near the ends

In a straight motion every arc runs vertically with constant velocity near its ends, at all
times, and these end pieces meet nothing in the projection.
-/

noncomputable section

open Set

namespace Canon.Tangle.Motion

variable {n m : ℕ} {T : Tangle n m}

/-- The arcs of the motion are vertical near their ends, with the constant velocities `v` at all
times, and the end pieces of width `η` meet nothing in the projection. -/
structure IsStraight (H : T.Motion) (η : ℝ) (v : Fin T.numArcs × Fin 2 → ℝ) : Prop where
  pos : 0 < η
  lt : η < 1 / 4
  velocity_ne : ∀ e, v e ≠ 0
  curve_eq : ∀ i (b : Fin 2) (u t : ℝ), |t - ((b : ℕ) : ℝ)| < η →
    H.curve (.inl i) (u, t) = tangleBoundaryPoint (T.endpoint (i, b)) +
      EuclideanSpace.single 2 (v (i, b) * (t - ((b : ℕ) : ℝ)))
  eq_of_plane_eq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1,
    |t - ((b : ℕ) : ℝ)| < η → ∀ c, ∀ t' ∈ T.domain c,
      H.plane c (u, t') = H.plane (.inl i) (u, t) → c = .inl i ∧ t' = t

end Canon.Tangle.Motion
