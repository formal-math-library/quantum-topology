/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactSheaves
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffinePerfect
import Canon.Models.FurtherTheory.QCAffine.Spectra

/-!
# Affine derived schemes are perfect

Quasi-coherent sheaves are defined by simplicial algebras over every commutative ring and by dg
algebras over one that contains the rational numbers, and each definition has its perfect stacks,
`DerivedGeometry.Prestack.IsPerfectQC` and `DerivedGeometry.Prestack.IsPerfectArtinStack`.  Affine
derived schemes are perfect in both senses.

## Main results

* `SharedLemmasB.PerfectStackModels.isPerfectQC_and_isPerfectArtinStack_spec`: spectra of simplicial
  algebras are perfect in both senses.
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.FurtherTheory
  FurtherTheory.QCAffine

namespace SharedLemmasB.PerfectStackModels

attribute [local instance] DivisionRing.toRatAlgebra in
/-- Over a field of characteristic zero the spectrum of a simplicial algebra is perfect in both
models. -/
theorem isPerfectQC_and_isPerfectArtinStack_spec {k : Type u} [Field k] [CharZero k]
    (B : SimplicialObject (CommAlgCat.{u} k)) :
    IsPerfectQC (specOf B) ∧ IsPerfectArtinStack (specOf B) :=
  ⟨isPerfectQC_iff.2 ⟨SatakeTheory.RankOne.DerivedGeometry.Prestack.hasAffineDiagonal_spec _,
      compactlyGenerated_qc (isEquivalence_qcEvaluation_spec B)⟩,
    SatakeTheory.RankOne.DerivedGeometry.Prestack.isPerfectArtinStack_spec _⟩

end SharedLemmasB.PerfectStackModels
