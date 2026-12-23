/-
The Jones slopes of a knot: diagrams, values of the unknot and numberings of the colours.
-/
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Slope.UnreducedDegree
import Canon.Slope.JonesSlope

/-!
# The Jones slopes of a knot

The sources take the coloured Jones polynomials with the value `1` or with the quantum integer `[n]`
on the unknot, and number the colours by the dimension or by the dimension less one.  The Jones
slopes are the same sets every time, and all diagrams of a knot have the same ones.

## Main results

* `Slope.clusterSlopes_add_one`: the numbering does not matter.
* `Slope.jonesSlopes_eq_of_conventions`, `Slope.lowerJonesSlopes_eq_of_conventions`:
  **the Jones slopes are those of the knot, in every convention.**
-/

open Filter LinkPoly
open scoped Manifold Topology

namespace Slope

/-- A shift of the index by one keeps the cluster points of `4 d(n) / n ^ 2`. -/
theorem clusterSlopes_add_one (d : ℕ → ℝ) :
    clusterSlopes (fun n => d (n + 1)) = clusterSlopes d := by
  have hr {φ : ℕ → ℕ} (hφ : StrictMono φ) :
      Tendsto (fun k => ((φ k : ℝ) / ((φ k : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
    have := ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hφ.tendsto_atTop).pow 2
    rwa [one_pow] at this
  ext x
  rw [mem_clusterSlopes_iff_exists_subseq, mem_clusterSlopes_iff_exists_subseq]
  constructor
  · rintro ⟨φ, hφ, hx⟩
    refine ⟨fun k => φ k + 1, fun a b h => Nat.succ_lt_succ (hφ h), ?_⟩
    refine ((hx.mul (hr hφ)).congr' ?_).trans_eq (by rw [mul_one])
    filter_upwards [eventually_gt_atTop 0] with k hk
    have h0 : (φ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk.trans_le (hφ.id_le k)).ne'
    push_cast
    field_simp
  · rintro ⟨φ, hφ, hx⟩
    have h1 (k : ℕ) : φ (k + 1) - 1 + 1 = φ (k + 1) :=
      Nat.sub_add_cancel ((Nat.succ_pos k).trans_le (hφ.id_le _))
    have hψ : StrictMono fun k => φ (k + 1) - 1 := fun a b h =>
      Nat.lt_of_succ_lt_succ ((h1 a).trans_lt ((hφ (Nat.succ_lt_succ h)).trans_eq (h1 b).symm))
    refine ⟨_, hψ, ?_⟩
    refine ((((tendsto_add_atTop_iff_nat 1).2 hx).mul
      ((hr hψ).inv₀ one_ne_zero)).congr' ?_).trans_eq (by rw [inv_one, mul_one])
    filter_upwards [eventually_gt_atTop 0] with k hk
    have h0 : ((φ (k + 1) - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk.trans_le (hψ.id_le k)).ne'
    have h2 : (φ (k + 1) : ℝ) = ((φ (k + 1) - 1 : ℕ) : ℝ) + 1 := by rw [← h1 k]; push_cast; simp
    rw [h1, h2]
    field_simp

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}

/-- **The upper Jones slopes are those of the knot, in every convention.**  Diagrams of isotopic
knots have the same ones; the coloured Jones polynomials may be taken with the quantum integer `[n]`
as value on the unknot, and the colours may be numbered from the trivial one on. -/
theorem jonesSlopes_eq_of_conventions (hK : K.IsotopicB K') (h : D.IsDiagramOfSphere o K)
    (h' : D'.IsDiagramOfSphere o' K') :
    jonesSlopes D o = jonesSlopes D' o' ∧
      jonesSlopes D o = {x | MapClusterPt x atTop fun n : ℕ =>
        4 * ((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) / (n : ℝ) ^ 2} ∧
      jonesSlopes D o = {x | MapClusterPt x atTop fun n : ℕ =>
        4 * ((maxQDegree (coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2} := by
  refine ⟨?_, (clusterSlopes_maxQDegree_coloredJones D o fun n hn =>
    coloredJones_ne_zero_of_numComponents_eq_one o h.isPlanar h.numComponents_eq hn).symm,
    (clusterSlopes_add_one _).symm⟩
  simp only [jonesSlopes, coloredJonesRatio, coloredJones_eq_of_isDiagramOfSphere hK h h']

/-- **The lower Jones slopes are those of the knot, in every convention.** -/
theorem lowerJonesSlopes_eq_of_conventions (hK : K.IsotopicB K')
    (h : D.IsDiagramOfSphere o K) (h' : D'.IsDiagramOfSphere o' K') :
    lowerJonesSlopes D o = lowerJonesSlopes D' o' ∧
      lowerJonesSlopes D o = {x | MapClusterPt x atTop fun n : ℕ =>
        4 * ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) / (n : ℝ) ^ 2} ∧
      lowerJonesSlopes D o = {x | MapClusterPt x atTop fun n : ℕ =>
        4 * ((minQDegree (coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2} := by
  refine ⟨?_, (clusterSlopes_minQDegree_coloredJones D o fun n hn =>
    coloredJones_ne_zero_of_numComponents_eq_one o h.isPlanar h.numComponents_eq hn).symm,
    (clusterSlopes_add_one _).symm⟩
  simp only [lowerJonesSlopes, coloredJonesRatio, coloredJones_eq_of_isDiagramOfSphere hK h h']

end Slope
