/-
The Spin^c class of the Clifford diagram with its basepoint on the positive diagonal.
-/
import Canon.Models.FloerAnalysis.CliffordSpinClass

/-!
# The class for a basepoint with positive coordinates

A trajectory through a point of the torus with `x₁ = x₃ = 0` and `x₀`, `x₂` positive keeps
`h = -(x₀ + x₂) ≤ -1`, so the two caps of the standard proof serve for such a basepoint too.

## Main results

* `FloerAnalysis.CliffordGradient.isGeneratorSpinClass_of_pos`: every class of the sphere is the
  class of the crossing for such a basepoint.
-/

open scoped Manifold ContDiff Topology
open Set Metric Real Filter Manifold

noncomputable section

namespace FloerAnalysis.CliffordGradient

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The trajectory of a point of the torus with `x₁ = x₃ = 0 < x₀, x₂` stays in `h ≤ -1`. -/
theorem slope_le_neg_one {γ : ℝ → S3} (hγ : IsMIntegralCurve γ (SphereVectorField.field V))
    (h1 : (γ 0 : E4) 1 = 0) (h3 : (γ 0 : E4) 3 = 0) (h00 : 0 < (γ 0 : E4) 0)
    (h20 : 0 < (γ 0 : E4) 2) (t : ℝ) : slope (γ t) ≤ -1 := by
  have hx1 := fun t => LinearEquation.eq_zero (continuous_coeff_one hγ) (hasDerivAt_coord_one hγ)
    h1 t
  have hx3 := fun t => LinearEquation.eq_zero (continuous_coeff_three hγ)
    (hasDerivAt_coord_three hγ) h3 t
  have hx0 : 0 < (γ t : E4) 0 := by
    have h := LinearEquation.neg_of_neg (x := fun t => -(γ t : E4) 0) (continuous_normSnd hγ)
      (fun t => (hasDerivAt_coord_zero hγ hx1 t).neg.congr_deriv (by ring))
      (t₀ := 0) (neg_lt_zero.2 h00) t
    linarith
  have hx2 : 0 < (γ t : E4) 2 := by
    have h := LinearEquation.neg_of_neg (x := fun t => -(γ t : E4) 2) (continuous_normFst hγ).neg
      (fun t => (hasDerivAt_coord_two hγ hx3 t).neg.congr_deriv (by simp only [Pi.neg_apply]; ring))
      (t₀ := 0) (neg_lt_zero.2 h20) t
    linarith
  have hs := sum_sq_of_mem_sphere_fin_four (γ t)
  rw [hx1 t, hx3 t] at hs
  rw [slope]
  nlinarith [mul_pos hx0 hx2]

/-- Every class of the sphere is the class of the crossing of the two circles for a basepoint of
the torus with `x₁ = x₃ = 0 < x₀, x₂`. -/
theorem isGeneratorSpinClass_of_pos {α β : Fin 1 → Circle → S3} (hα : range (α 0) = lowerPoints)
    (hβ : range (β 0) = upperPoints) {z : S3} (hz1 : (z : E4) 1 = 0) (hz3 : (z : E4) 3 = 0)
    (hz0 : 0 < (z : E4) 0) (hz2 : 0 < (z : E4) 2) {x : Fin 1 → S3}
    (hxl : x 0 ∈ lowerPoints) (hxu : x 0 ∈ upperPoints)
    (s : Manifold.VectorFieldClass (𝓡 3) S3) :
    HeegaardFloer.IsGeneratorSpinClass {q : S3 | normFst q ≤ normSnd q}
      {q : S3 | normSnd q ≤ normFst q} α β z x s := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hw := (SphereVectorField.contMDiff_field inner_V contDiff_V).of_le (m := 1) (by simp)
  obtain ⟨γ₀, rfl, hγ₀⟩ := exists_isMIntegralCurve_of_compactSpace hw z
  obtain ⟨γ, hx, hγ⟩ := exists_isMIntegralCurve_of_compactSpace hw (x 0)
  have hcont : Continuous fun q : S3 => slope q := by unfold slope; fun_prop
  refine ⟨SphereVectorField.field V, isCompatibleField hα hβ, {q : S3 | slope q ≤ 0},
    fun _ => {q : S3 | 7 / 10 ≤ slope q}, γ₀, fun _ => γ, isChartBall_basepointCap,
    fun _ => isChartBall_crossingCap, fun _ => ?_, fun i j h => absurd (Subsingleton.elim i j) h,
    ⟨hγ₀, rfl, ?_⟩, fun k => ⟨hγ, by rw [Subsingleton.elim k 0]; exact hx, ?_⟩, turnedField,
    isRelativeVectorField_turnedField, fun q hq => ?_, ?_⟩
  · refine disjoint_left.2 fun q (h : slope q ≤ 0) (h' : 7 / 10 ≤ slope q) => ?_
    linarith
  · refine (closure_minimal (t := {q : S3 | slope q ≤ -1})
      (range_subset_iff.2 (slope_le_neg_one hγ₀ hz1 hz3 hz0 hz2))
      (isClosed_le hcont continuous_const)).trans
      (Subset.trans (fun q (hq : slope q ≤ -1) => ?_)
        (interior_maximal (t := {q : S3 | slope q < 0}) (fun q (hq : slope q < 0) => hq.le)
          (isOpen_lt hcont continuous_const)))
    exact lt_of_le_of_lt hq (by linarith)
  · refine (closure_minimal (t := {q : S3 | 1 ≤ slope q}) (range_subset_iff.2 ?_)
      (isClosed_le continuous_const hcont)).trans (Subset.trans (fun q (hq : 1 ≤ slope q) => ?_)
        (interior_maximal (t := {q : S3 | 7 / 10 < slope q})
          (fun q (hq : 7 / 10 < slope q) => hq.le) (isOpen_lt continuous_const hcont)))
    · exact fun t => one_le_slope hγ (by rw [hx]; exact hxl)
        (by rw [hx]; exact hxu) t
    · exact lt_of_lt_of_le (by norm_num) hq
  · simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le] at hq
    exact turnedField_eq hq.1.le (by linarith [hq.2 0])
  · exact SphereVectorField.subsingleton_vectorFieldClass.elim _ _

end FloerAnalysis.CliffordGradient
