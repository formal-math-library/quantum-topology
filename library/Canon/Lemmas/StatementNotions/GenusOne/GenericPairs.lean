/-
Functions that are not zero at the general commuting pairs.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalDomain
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalIntegral
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# Functions that are not zero at the general commuting pairs

Let `G` be a reductive group with a maximal torus `T`.  A discriminant is a class function on `G`
that is not zero at a point of `T` exactly if no root has the value one there, and only at conjugates
of points of `T`.  The components of the commuting pairs at which the discriminant of the first
point is not zero identically are the general ones, and a function on the pairs is generic if it
vanishes on none of these.

## Main results

* `StatementNotions.GenusOne.exists_isDiscriminant`: a reductive group has a discriminant.
-/

noncomputable section

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum SatakeCategory ShortProofs ShortProofs.GoodLocus
open StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- A class function that is not zero exactly at the regular points of the torus of the weights, and
only at conjugates of points of this torus. -/
structure IsDiscriminant [DecidableEq I] (φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ)
    (Δ : ClassicalFunctions G) : Prop where
  mem : Δ ∈ classFunctions ℂ (ClassicalFunctions G)
  apply_ne_zero_iff : ∀ τ, (torusPoints φ₀ τ).hom Δ ≠ 0 ↔
    ∀ i, characterValue ((rootDatum G).root i) τ ≠ 1
  exists_conj : ∀ x : Points ℂ (ClassicalFunctions G) ℂ, x.hom Δ ≠ 0 →
    ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹

/-- A function of two points vanishes on no component of the commuting pairs at whose general member
the discriminant `Δ` of the first point is not zero. -/
def IsGeneric (Δ : ClassicalFunctions G) (f : FramedRing (ClassicalFunctions G) 1) : Prop :=
  ∀ p ∈ (relationIdeal (ClassicalFunctions G) 1).minimalPrimes,
    (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom Δ ∉ p → f ∉ p

variable (G) in
/-- The classical group is reductive. -/
theorem isReductive_classicalFunctions : IsReductive ℂ (ClassicalFunctions G) := by
  have := finiteType_classicalFunctions G
  exact isReductive_of_isActSemisimple (SurfaceRelations.isActSemisimple_of_hasStableComplements
    (hasStableComplements_classicalFunctions G))

/-- **A reductive group has a discriminant.** -/
theorem exists_isDiscriminant [DecidableEq I]
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (F : RootDecomposition φ₀ (rootDatum G)) : ∃ Δ, IsDiscriminant φ₀ Δ := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨Δ, h, h', h''⟩ := exists_discriminant F (isReductive_classicalFunctions G)
  exact ⟨Δ, h, h', h''⟩

end StatementNotions.GenusOne

end
