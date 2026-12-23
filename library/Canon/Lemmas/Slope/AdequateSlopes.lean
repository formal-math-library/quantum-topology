/-
Cluster points of the degrees of the coloured Jones polynomials of adequate diagrams.
-/
import Canon.Lemmas.Slope.ClusterSlopes
import Canon.Lemmas.LinkPoly.ColoredJonesAdequate

/-!
# Cluster points of the degrees for adequate diagrams

For a `B`-adequate diagram the highest power of `q` in the coloured Jones polynomials is
`c₊ / 2 * n ^ 2` up to a term linear in `n`, so the sequence `4 δ(n) / n ^ 2` has the single
cluster point `2 c₊`; for an `A`-adequate diagram the lowest power gives the single cluster point
`-2 c₋`.
-/

namespace Slope

open Filter Topology Diagram LinkPoly

/-- For a `B`-adequate diagram with `c₊` positive crossings, `2 c₊` is the only cluster point of
`4 δ(n) / n ^ 2`, where `δ(n)` is the highest power of `q` in the coloured Jones polynomial of
colour `n`. -/
theorem clusterSlopes_maxQDegree_of_isBAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hB : D.IsBAdequate) :
    (clusterSlopes fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ)) =
      {2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ)} := by
  obtain ⟨-, C, hC⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).2.1 hB
  have := clusterSlopes_of_quadratic_growth
    (d := fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ))
    (A := ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ) / 2)
    (C := (C : ℝ)) (fun n hn => by
      have h := (Rat.cast_le (K := ℝ)).mpr (hC n hn)
      push_cast at h
      exact h)
  rw [this]
  congr 1
  ring

/-- For an `A`-adequate diagram with `c₋` negative crossings, `-2 c₋` is the only cluster point
of `4 δ*(n) / n ^ 2`, where `δ*(n)` is the lowest power of `q` in the coloured Jones polynomial of
colour `n`. -/
theorem clusterSlopes_minQDegree_of_isAAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hA : D.IsAAdequate) :
    (clusterSlopes fun n => ((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ)) =
      {-2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ)} := by
  obtain ⟨-, C, hC⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).1 hA
  have := clusterSlopes_of_quadratic_growth
    (d := fun n => ((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ))
    (A := -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ) / 2)
    (C := (C : ℝ)) (fun n hn => by
      have h := (Rat.cast_le (K := ℝ)).mpr (hC n hn)
      push_cast at h
      rw [show ((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) -
        -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ) / 2 *
          (n : ℝ) ^ 2 = ((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) +
        ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ) / 2 *
          (n : ℝ) ^ 2 by ring]
      exact h)
  rw [this]
  congr 1
  ring

end Slope
