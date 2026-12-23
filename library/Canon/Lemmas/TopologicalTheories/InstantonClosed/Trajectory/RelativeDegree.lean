/-
The degree of the quotient of two gauge transformations.
-/
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge

/-!
# The degree of the quotient of two gauge transformations

* `FarTopology.InstantonClosed.gaugeDegree_star_mul`: the degree of `g⁻¹ h` is the difference of the
  degrees.
-/

open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o} (P : PerturbationFamily e) (π : P.Element)

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The gauge transformation that relates `g` to `h` carries the one to the other. -/
theorem mul_star_mul_of_mem_gaugeGroup {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (h : M → ℍ[ℝ]) :
    (fun x => g x * (star (g x) * h x)) = h :=
  funext fun x => by rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg x, one_mul]

/-- The degree of the gauge transformation that relates `g` to `h` is the difference of the
degrees. -/
theorem gaugeDegree_star_mul {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M) :
    gaugeDegree e (fun x => star (g x) * h x) = gaugeDegree e h - gaugeDegree e g := by
  have hs := mul_mem_gaugeGroup (star_mem_gaugeGroup hg) hh
  have h1 := chernSimons_gaugeTransform e (isConnection_gaugeTransform e hg isConnection_trivial) hs
  rw [← gaugeTransform_mul e hg hs, mul_star_mul_of_mem_gaugeGroup hg,
    chernSimons_gaugeTransform e isConnection_trivial hg,
    chernSimons_gaugeTransform e isConnection_trivial hh] at h1
  linarith

end FarTopology.InstantonClosed
