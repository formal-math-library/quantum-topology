import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.ValuationSubring
import Canon.Lemmas.Port.Notions.CharacterVariety.Representation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group
import Canon.Lemmas.Port.Manifold.Torus.Surface
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus

/-!
# The slope of regular trace at an ideal point

The traces on a peripheral torus group form a trace function with values in the function field
of the curve of characters. So when one of them has a pole at an ideal point, the peripheral
elements of regular trace are the powers of one primitive class.
-/

open scoped MatrixGroups

namespace Port.CharacterVariety

/-- The fundamental group of a space homeomorphic to the torus is free abelian of rank two. -/
theorem nonempty_fundamentalGroup_torus {X : Type*} [TopologicalSpace X] (h : X ≃ₜ Torus)
    (x : X) : Nonempty (FundamentalGroup X x ≃* Multiplicative (ℤ × ℤ)) := by
  let φ : FlatTorus.Space 2 ≃ₜ X := circleProdHomeomorph.trans h.symm
  have hp := (FiniteGauge.TorusCover.isQuotientCoveringMap_proj (d := 2)).homeomorph_comp φ
  obtain ⟨e, he⟩ := hp.surjective x
  have : SimplyConnectedSpace (FiniteGauge.TorusCover.Total 2) :=
    inferInstanceAs (SimplyConnectedSpace (Fin 2 → ℝ))
  exact ⟨((hp.fundamentalGroupEquiv ⟨e, he⟩).trans (MulEquiv.opOp _).symm).trans
    (LinearEquiv.piFinTwo ℤ fun _ => ℤ).toAddEquiv.toMultiplicative⟩

end Port.CharacterVariety
