import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.LabelUnits
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSigns

/-!
# Outer parts of standard chains

A chain with roots over the output of an operation is the outer part of a standard chain if a chain
glued by a cocharacter at equations of the labels of its steps maps to it.

## Main definition

* `MainEquivalence.IsStandardEnd`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral SSet
  HopfAlgebra SatakeTheory SatakeTheory.LocalHecke LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (Label Reaches colour)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {ρ : FactorisationOperation.{u + 1}}

/-- The outer parts of standard chains of type `κ`. -/
def IsStandardEnd (T : BorelTorus k H Λ) (κ : Λ →+ ℤ) (e : Fin ρ.src.index.card → Label ρ → ℤ)
    (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j) (v : (localFibre hL (outputPart ρ)).obj) : Prop :=
  ∃ (R : CommAlgCat.{u} k) (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) (z : LabelFunctions hx)
    (m : ChainPoint.Hom ((z.units e he).chain T κ) v.1.chain),
      m.operation = toOutputPart ρ ≫ eqToHom v.2.symm ∧
      ∀ i (n : ChainNode ρ), n.support = {i} → n.punctured = ∅ →
        graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n}

end MainEquivalence

end
