/-
Stokes' theorem on the product of two manifolds with boundary.
-/
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Manifold.Integral
import Canon.Manifold.Orientation.Prod

/-!
# Stokes' theorem on a product

`Manifold.integral_extDeriv_prod_eq`: if Stokes' theorem holds on the compact oriented manifolds
`M` and `N`, with boundary integrals over `P` and `Q`, then the integral of `dΘ` over `M × N` is
the integral over `P × N` plus `(-1) ^ dim M` times that over `M × Q` of the pull-backs of `Θ`.
The product need not be a manifold with boundary.
`Manifold.integral_extDeriv_prod_eq_right`: the case of a closed first factor, of any dimension.
-/

open scoped Manifold ContDiff Topology
open Module Set Function ContinuousAlternatingMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [MeasurableSpace F'] [BorelSpace F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace G' Q] [IsManifold J' ∞ Q]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [T2Space P] [CompactSpace P] [T2Space Q] [CompactSpace Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l m : ℕ}

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The integral of a multiple of a form of top degree. -/
theorem integral_smul_top [T2Space M] [SigmaCompactSpace M] (o : Orientation I M)
    (hk : k = finrank ℝ E) (r : ℝ) (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    integral I o (r • α) = r • integral I o α := by
  rw [integral, integral, dif_pos hk, dif_pos hk]
  exact chartSum_smul I o r α hk (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑((chartPartition I M).1 c)) id

end Manifold
