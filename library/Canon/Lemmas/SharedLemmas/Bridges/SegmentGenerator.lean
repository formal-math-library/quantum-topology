import Canon.Lemmas.LatticeDynamics.FlowedTerm
import Canon.Lemmas.Quantum.Lattice.PathTerms

/-!
# The generator of the spectral flow along a segment

The spectral flow along a segment `H₀ + r V` of Hamiltonians is written with the generator
`LatticeDynamics.segmentGenerator`. For `r` in the unit interval it is the official generator
`Quantum.SpectralFlow.generator` of this path, and before `0` and after `1` it stays constant.
Conversely every official generator is that of a segment at its start.
-/

open Set
open Quantum.SpectralFlow (generator generator_eq_smearedEvolution)

namespace SharedLemmas

open LatticeDynamics

variable {A : Type*} [CStarAlgebra A] (W : ℝ → ℝ) (H₀ V : A)

/-- Within the unit interval the generator along a segment of Hamiltonians is the generator of the
spectral flow of the path that runs through the segment. -/
theorem segmentGenerator_eq_generator {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    segmentGenerator W H₀ V r =
      generator W (H₀ + r • V) (derivWithin (fun s : ℝ => H₀ + s • V) (Icc 0 1) r) := by
  have hd : HasDerivWithinAt (fun s : ℝ => H₀ + s • V) V (Icc 0 1) r := by
    simpa using (((hasDerivAt_id r).smul_const V).const_add H₀).hasDerivWithinAt
  rw [hd.derivWithin (uniqueDiffOn_Icc_zero_one r hr), generator_eq_smearedEvolution,
    segmentGenerator, min_eq_left hr.2, max_eq_right hr.1]

/-- Outside the unit interval the generator along a segment is that at the nearer end. -/
theorem segmentGenerator_eq_projIcc (r : ℝ) :
    segmentGenerator W H₀ V r = segmentGenerator W H₀ V (projIcc 0 1 zero_le_one r) := by
  have hr := (projIcc (0 : ℝ) 1 zero_le_one r).2
  rw [segmentGenerator, segmentGenerator, min_eq_left hr.2, max_eq_right hr.1, coe_projIcc,
    min_comm]

/-- Every generator of a spectral flow is that of a segment at its start. -/
theorem generator_eq_segmentGenerator (H H' : A) :
    generator W H H' = segmentGenerator W H H' 0 := by
  rw [segmentGenerator, generator_eq_smearedEvolution]
  simp

end SharedLemmas
