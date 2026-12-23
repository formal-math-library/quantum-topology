import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.OutputNodes
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstFrames

/-!
# Chains with a frame at a tuple

Chains of modifications without square roots over an operation without order, with a frame of their
first bundle on the disc, whose points come from a tuple over an algebra.

## Main definitions

* `MainEquivalence.TupleChain`: these chains.
* `MainEquivalence.TupleChain.Hom`: their maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.Hecke
  SatakeTheory
open LanglandsStatement.FactorisationOperation (Label)

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (H : Type u) [CommRing H] [HopfAlgebra k H] {ρ : FactorisationOperation.{u + 1}}
  (hρ : IsParallel ρ) {R : CommAlgCat.{u} k} (y : Label ρ → (testScheme R ⟶ X))

/-- A chain over an operation without order with a frame, at a tuple over an algebra. -/
structure TupleChain where
  /-- The chain. -/
  chain : ChainPoint.{u, u + 1} X (hopfGroup k H)
  operation_eq : chain.operation = ρ
  /-- The frame. -/
  frame : FirstFrame chain ((congrArg IsParallel operation_eq).mpr hρ).isHecke
  /-- The map of the parameters. -/
  map : R ⟶ chain.algebra
  points_eq : ∀ j, chain.points (labelsAt operation_eq j) = testHom map ≫ y j

namespace TupleChain

variable {H hρ y}

theorem isParallel (A : TupleChain H hρ y) : IsParallel A.chain.operation :=
  (congrArg IsParallel A.operation_eq).mpr hρ

/-- A map of chains that keeps the operation, the frame and the parameters. -/
structure Hom (A B : TupleChain H hρ y) where
  /-- The map of chains. -/
  hom : ChainPoint.Hom A.chain B.chain
  operation_eq : hom.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)
  frame_eq : pushFirstFrame hom A.isParallel B.isParallel.isHecke A.frame = B.frame
  map_eq : A.map ≫ hom.map = B.map

end TupleChain

end MainEquivalence

end
