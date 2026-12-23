import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.SmallDiagramUnknot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateSlopes
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance

/-!
# Jones slopes of knots with semi-adequate diagrams

An `A`-adequate diagram of a knot has `-2c₋` as the only slope of the lowest degree and a
`B`-adequate one `2c₊` as that of the highest degree. If one diagram of the knot is adequate then
every diagram has these slopes, and for a non-trivial knot they differ by twice the number of
crossings, which is positive.
-/

namespace Canon

open Filter Topology

namespace LinkDiagram

variable {D D₀ : LinkDiagram}

/-- A diagram of a non-trivial knot has crossings. -/
theorem Represents.numCrossings_pos {L : Link} (hD : D.Represents L) (hK : L.IsKnot)
    (hL : ¬ L.IsUnknot) : 0 < D.numCrossings :=
  Nat.pos_of_ne_zero fun h => hL <|
    (UnorientedDiagram.Represents.of_linkDiagram hD
      (UnorientedDiagram.isIso_refl _)).isUnknot_of_numCrossings_le_one
        (hD.isKnotDiagram_iff.2 hK) (by rw [h]; exact Nat.zero_le 1)

/-- For an `A`-adequate knot diagram `4 j*(n) / n²` tends to `-2 c₋`. -/
theorem tendsto_reducedMinDegree_of_isAAdequate (hD : D.IsKnotDiagram) (hA : D.IsAAdequate) :
    Tendsto (fun n : ℕ ↦ ((4 * D.reducedColoredJonesMinDegree n / (n : ℚ) ^ 2 : ℚ) : ℝ))
      atTop (𝓝 ((-2 * D.numNegative : ℚ) : ℝ)) := by
  obtain ⟨b, c, h⟩ : ∃ b c : ℚ, ∀ n : ℕ, 1 ≤ n → D.reducedColoredJonesMinDegree n =
      -(D.numNegative : ℚ) / 2 * (n : ℚ) ^ 2 + b * n + c :=
    ⟨((D.numCrossings : ℚ) - D.stateCircles ∅) / 2 + 1 / 2,
      ((D.stateCircles ∅ : ℚ) - D.numPositive) / 2 - 1 / 2, fun n hn => by
      rw [reducedColoredJonesMinDegree_eq D hn, minQDegree_coloredJones_of_isAAdequate hA hn]
      ring⟩
  have hlim := tendsto_four_mul_div_sq_of_linear (δ := D.reducedColoredJonesMinDegree)
    (q := -(D.numNegative : ℚ) / 2) (C := |b| + |c|) ?_
  · convert hlim using 2
    push_cast
    ring
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  rw [h n hn, show ∀ u v w : ℚ, u + v + w - u = v + w from fun u v w => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, add_mul]
  gcongr
  exact le_mul_of_one_le_right (abs_nonneg _) h1

/-- For a `B`-adequate knot diagram `4 j(n) / n²` tends to `2 c₊`. -/
theorem tendsto_reducedMaxDegree_of_isBAdequate (hD : D.IsKnotDiagram) (hB : D.IsBAdequate) :
    Tendsto (fun n : ℕ ↦ ((4 * D.reducedColoredJonesMaxDegree n / (n : ℚ) ^ 2 : ℚ) : ℝ))
      atTop (𝓝 ((2 * D.numPositive : ℚ) : ℝ)) := by
  obtain ⟨b, c, h⟩ : ∃ b c : ℚ, ∀ n : ℕ, 1 ≤ n → D.reducedColoredJonesMaxDegree n =
      (D.numPositive : ℚ) / 2 * (n : ℚ) ^ 2 + b * n + c :=
    ⟨((D.stateCircles Finset.univ : ℚ) - D.numCrossings) / 2 - 1 / 2,
      ((D.numNegative : ℚ) - D.stateCircles Finset.univ) / 2 + 1 / 2, fun n hn => by
      rw [reducedColoredJonesMaxDegree_eq D hn, maxQDegree_coloredJones_of_isBAdequate hB hn]
      ring⟩
  have hlim := tendsto_four_mul_div_sq_of_linear (δ := D.reducedColoredJonesMaxDegree)
    (q := (D.numPositive : ℚ) / 2) (C := |b| + |c|) ?_
  · convert hlim using 2
    push_cast
    ring
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  rw [h n hn, show ∀ u v w : ℚ, u + v + w - u = v + w from fun u v w => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, add_mul]
  gcongr
  exact le_mul_of_one_le_right (abs_nonneg _) h1

/-- Two diagrams of one knot have the same reduced extreme degrees. -/
theorem Represents.reducedDegrees_eq {K : Knot} (hD : D.Represents K.1)
    (hD₀ : D₀.Represents K.1) :
    D.reducedColoredJonesMaxDegree = D₀.reducedColoredJonesMaxDegree ∧
      D.reducedColoredJonesMinDegree = D₀.reducedColoredJonesMinDegree := by
  have h : ∀ n : ℤ, D.coloredJones n = D₀.coloredJones n :=
    coloredJones_eq_of_isIsotopic hD hD₀ (Link.isIsotopic_refl _) (hD.isKnotDiagram_iff.2 K.2)
  constructor <;> funext n
  · simp [reducedColoredJonesMaxDegree, h]
  · simp [reducedColoredJonesMinDegree, h]

/-- If one diagram of a non-trivial knot is adequate, then every diagram has two slopes in all,
the integers `2c₊` and `-2c₋` of the adequate one, and shifting the colour changes neither set. -/
theorem Represents.slopes_of_isAdequate {K : Knot} (hK : ¬ K.1.IsUnknot)
    (hD : D.Represents K.1) (hD₀ : D₀.Represents K.1) (had : D₀.IsAdequate) :
    (2 * D₀.numPositive : ℤ) ≠ -2 * D₀.numNegative ∧
      degreeSlopes D.reducedColoredJonesMaxDegree = {((2 * D₀.numPositive : ℤ) : ℝ)} ∧
      degreeSlopes D.reducedColoredJonesMinDegree = {((-2 * D₀.numNegative : ℤ) : ℝ)} ∧
      degreeSlopes (fun n ↦ D.reducedColoredJonesMaxDegree (n + 1)) =
        degreeSlopes D.reducedColoredJonesMaxDegree ∧
      degreeSlopes (fun n ↦ D.reducedColoredJonesMinDegree (n + 1)) =
        degreeSlopes D.reducedColoredJonesMinDegree := by
  have hk : D₀.IsKnotDiagram := hD₀.isKnotDiagram_iff.2 K.2
  refine ⟨?_, ?_, ?_, degreeSlopes_shift _, degreeSlopes_shift _⟩
  · have := hD₀.numCrossings_pos K.2 hK
    have := D₀.numPositive_add_numNegative
    omega
  · rw [(hD.reducedDegrees_eq hD₀).1,
      degreeSlopes_eq_singleton (tendsto_reducedMaxDegree_of_isBAdequate hk had.2)]
    push_cast
    rfl
  · rw [(hD.reducedDegrees_eq hD₀).2,
      degreeSlopes_eq_singleton (tendsto_reducedMinDegree_of_isAAdequate hk had.1)]
    push_cast
    rfl

end LinkDiagram

end Canon
