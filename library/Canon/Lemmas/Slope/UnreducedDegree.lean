/-
Cluster points of the degrees of the coloured Jones polynomials with the value `[n]` on the unknot.
-/
import Canon.Lemmas.Slope.ClusterSlopes
import Canon.Lemmas.LinkPoly.ColoredJonesAdequate
import Canon.Lemmas.LinkPoly.ColoredJonesRatio

/-!
# Degrees of the coloured Jones polynomials with the value `[n]` on the unknot

The coloured Jones polynomial `LinkPoly.coloredJones D o n` has the value `[n]` on the round
circle, and the reduced polynomial `LinkPoly.coloredJonesRatio D o n` is its quotient by `[n]`.
The highest powers of `q` in the two differ by `(n - 1) / 2` and the lowest by `-(n - 1) / 2`,
terms linear in the colour, so the two sequences of degrees have the same cluster points after
division by `n ^ 2 / 4`.

## Main results

* `Slope.coloredJones_ne_zero_of_numComponents_eq_one`: the coloured Jones polynomials of a
  planar diagram of a knot do not vanish.
* `Slope.clusterSlopes_maxQDegree_coloredJones`, `Slope.clusterSlopes_minQDegree_coloredJones`:
  the cluster points of the degrees are those of the degrees of the reduced polynomials.
* `Slope.clusterSlopes_maxQDegree_coloredJones_roundCircle`,
  `Slope.clusterSlopes_minQDegree_coloredJones_roundCircle`: the round circle has the single
  cluster point `0`.
* `Slope.exists_abs_maxQDegree_coloredJones_sub_le`,
  `Slope.exists_abs_minQDegree_coloredJones_add_le`: for a `B`-adequate diagram the highest
  power of `q` is `c₊ / 2 * n ^ 2` up to a term linear in `n`, and for an `A`-adequate diagram
  the lowest power is `-c₋ / 2 * n ^ 2` up to such a term.
* `Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate`: the highest power of `q` for a
  `B`-adequate diagram of a knot.
* `Slope.clusterSlopes_maxQDegree_coloredJones_of_isBAdequate`,
  `Slope.clusterSlopes_minQDegree_coloredJones_of_isAAdequate`: the cluster points `2 c₊` and
  `-2 c₋`.
-/

namespace Slope

open Filter Topology Diagram LinkPoly

/-- No coloured Jones polynomial of a planar diagram with one component vanishes. -/
theorem coloredJones_ne_zero_of_numComponents_eq_one {D : PD} (o : D.Orientation)
    (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) {n : ℕ} (hn : 1 ≤ n) :
    coloredJones D o n ≠ 0 :=
  (coloredJonesRatio_ne_zero_iff D o hn).1
    (((qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).2.2 h1).1 n hn)

/-- If no coloured Jones polynomial of `(D, o)` vanishes, the highest powers of `q` in these
polynomials and in the reduced ones have the same cluster points after division by `n ^ 2 / 4`:
they differ by `(n - 1) / 2`. -/
theorem clusterSlopes_maxQDegree_coloredJones (D : PD) (o : D.Orientation)
    (h : ∀ n : ℕ, 1 ≤ n → coloredJones D o n ≠ 0) :
    (clusterSlopes fun n => ((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ)) =
      clusterSlopes fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) := by
  refine clusterSlopes_congr_of_linear (C := 1 / 2) fun n hn => ?_
  rw [maxQDegree_coloredJonesRatio D o hn (h n hn)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- If no coloured Jones polynomial of `(D, o)` vanishes, the lowest powers of `q` in these
polynomials and in the reduced ones have the same cluster points after division by `n ^ 2 / 4`:
they differ by `(n - 1) / 2`. -/
theorem clusterSlopes_minQDegree_coloredJones (D : PD) (o : D.Orientation)
    (h : ∀ n : ℕ, 1 ≤ n → coloredJones D o n ≠ 0) :
    (clusterSlopes fun n => ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ)) =
      clusterSlopes fun n => ((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) := by
  refine clusterSlopes_congr_of_linear (C := 1 / 2) fun n hn => ?_
  rw [minQDegree_coloredJonesRatio D o hn (h n hn)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- The highest power of `q` in the coloured Jones polynomial `[n]` of the round circle is
`(n - 1) / 2` and the lowest is `-(n - 1) / 2`, for `n ≥ 1`. -/
theorem qDegree_coloredJones_roundCircle (o : roundCircle.Orientation) {n : ℕ} (hn : 1 ≤ n) :
    maxQDegree (toRatFunc (coloredJones roundCircle o n)) = ((n : ℚ) - 1) / 2 ∧
      minQDegree (toRatFunc (coloredJones roundCircle o n)) = -((n : ℚ) - 1) / 2 := by
  rw [coloredJones_roundCircle]
  exact (qDegree_toRatFunc_sum_range_T n hn).2

/-- The round circle: the highest powers of `q` in the polynomials `[n]` are `(n - 1) / 2`, and
`0` is the only cluster point of `4 δ(n) / n ^ 2`. -/
theorem clusterSlopes_maxQDegree_coloredJones_roundCircle (o : roundCircle.Orientation) :
    (clusterSlopes fun n => ((maxQDegree (toRatFunc (coloredJones roundCircle o n)) : ℚ) : ℝ)) =
      {0} := by
  have := clusterSlopes_of_quadratic_growth
    (d := fun n => ((maxQDegree (toRatFunc (coloredJones roundCircle o n)) : ℚ) : ℝ))
    (A := 0) (C := 1 / 2) (fun n hn => by
      rw [(qDegree_coloredJones_roundCircle o hn).1]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      rw [abs_le]
      constructor <;> linarith)
  simpa using this

/-- The round circle: the lowest powers of `q` in the polynomials `[n]` are `-(n - 1) / 2`, and
`0` is the only cluster point of `4 δ*(n) / n ^ 2`. -/
theorem clusterSlopes_minQDegree_coloredJones_roundCircle (o : roundCircle.Orientation) :
    (clusterSlopes fun n => ((minQDegree (toRatFunc (coloredJones roundCircle o n)) : ℚ) : ℝ)) =
      {0} := by
  have := clusterSlopes_of_quadratic_growth
    (d := fun n => ((minQDegree (toRatFunc (coloredJones roundCircle o n)) : ℚ) : ℝ))
    (A := 0) (C := 1 / 2) (fun n hn => by
      rw [(qDegree_coloredJones_roundCircle o hn).2]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      rw [abs_le]
      constructor <;> linarith)
  simpa using this

/-- For a `B`-adequate diagram with `c₊` positive crossings, the highest power of `q` in the
coloured Jones polynomial of colour `n` differs from `c₊ / 2 * n ^ 2` by at most a constant times
`n`. -/
theorem exists_abs_maxQDegree_coloredJones_sub_le (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hB : D.IsBAdequate) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) -
        ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ) / 2 *
          (n : ℝ) ^ 2| ≤ C * n := by
  obtain ⟨h0, C, hC⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).2.1 hB
  refine ⟨(C : ℝ) + 1 / 2, fun n hn => ?_⟩
  have hne : coloredJones D o n ≠ 0 := (coloredJonesRatio_ne_zero_iff D o hn).1 (h0 n hn)
  have h := (Rat.cast_le (K := ℝ)).mpr (hC n hn)
  rw [maxQDegree_coloredJonesRatio D o hn hne] at h
  push_cast at h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- For an `A`-adequate diagram with `c₋` negative crossings, the lowest power of `q` in the
coloured Jones polynomial of colour `n` differs from `-c₋ / 2 * n ^ 2` by at most a constant
times `n`. -/
theorem exists_abs_minQDegree_coloredJones_add_le (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hA : D.IsAAdequate) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) +
        ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ) / 2 *
          (n : ℝ) ^ 2| ≤ C * n := by
  obtain ⟨h0, C, hC⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).1 hA
  refine ⟨(C : ℝ) + 1 / 2, fun n hn => ?_⟩
  have hne : coloredJones D o n ≠ 0 := (coloredJonesRatio_ne_zero_iff D o hn).1 (h0 n hn)
  have h := (Rat.cast_le (K := ℝ)).mpr (hC n hn)
  rw [minQDegree_coloredJonesRatio D o hn hne] at h
  push_cast at h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- For a planar `B`-adequate diagram of a knot with `c₊` positive and `c₋` negative crossings
and `v_B` circles in its all-`B` state, twice the highest power of `q` in the coloured Jones
polynomial of colour `n ≥ 1`, with the value `[n]` on the unknot, is
`c₊ n ^ 2 + (v_B - c) n + c₋ - v_B`, where `c` is the number of crossings. -/
theorem two_mul_maxQDegree_coloredJones_of_isBAdequate (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) (hB : D.IsBAdequate) {n : ℕ} (hn : 1 ≤ n) :
    2 * maxQDegree (toRatFunc (coloredJones D o n)) =
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) * (n : ℚ) ^ 2 +
        (((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) - D.numCrossings) * n +
        ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) -
        ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) := by
  obtain ⟨-, -, -, -, -, hmax, -⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).2.2 h1
  rw [← hmax hB n hn,
    maxQDegree_coloredJonesRatio D o hn (coloredJones_ne_zero_of_numComponents_eq_one o hD h1 hn)]
  ring

/-- For a `B`-adequate diagram with `c₊` positive crossings, `2 c₊` is the only cluster point of
`4 δ(n) / n ^ 2`, where `δ(n)` is the highest power of `q` in the coloured Jones polynomial of
colour `n` with the value `[n]` on the unknot. -/
theorem clusterSlopes_maxQDegree_coloredJones_of_isBAdequate (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (hB : D.IsBAdequate) :
    (clusterSlopes fun n => ((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ)) =
      {2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ)} := by
  obtain ⟨C, hC⟩ := exists_abs_maxQDegree_coloredJones_sub_le D o hD hB
  rw [clusterSlopes_of_quadratic_growth hC]
  congr 1
  ring

/-- For an `A`-adequate diagram with `c₋` negative crossings, `-2 c₋` is the only cluster point
of `4 δ*(n) / n ^ 2`, where `δ*(n)` is the lowest power of `q` in the coloured Jones polynomial
of colour `n` with the value `[n]` on the unknot. -/
theorem clusterSlopes_minQDegree_coloredJones_of_isAAdequate (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (hA : D.IsAAdequate) :
    (clusterSlopes fun n => ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ)) =
      {-2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ)} := by
  obtain ⟨C, hC⟩ := exists_abs_minQDegree_coloredJones_add_le D o hD hA
  have := clusterSlopes_of_quadratic_growth
    (d := fun n => ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ))
    (A := -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ) / 2)
    (C := C) (fun n hn => by
      have h := hC n hn
      rw [show ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) -
        -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ) / 2 *
          (n : ℝ) ^ 2 = ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) +
        ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ) / 2 *
          (n : ℝ) ^ 2 by ring]
      exact h)
  rw [this]
  congr 1
  ring

end Slope
