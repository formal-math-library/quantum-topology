import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.PowerSeriesDisc
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignGenerators

/-!
# The diagram of the sign of an exchange of steps of a cocharacter

At a point of a curve over a field with a derivation along which a coordinate has derivative one,
two copies of the step of a cocharacter move apart on the disc of power series: one stays and the
other one moves by the Taylor map.  They make the diagram of the sign of their exchange, and its
parity is that of the pairing of the cocharacter with `2ρ`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.SignGenerators.discDiagram`: the diagram.

## Main results

* `SatakeTheory.SpacedSteps.exists_signGenerators`: generators for its chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral PowerSeries LaurentSeries

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

namespace SpacedSteps

variable {L : Type u} [Field L] [CharZero L] [Algebra k L] {p : ChartedPoint (CommAlgCat.of k L) X}
  {D : Derivation k L L} (hD : D p.value = 1)

/-- **Generators for two copies of a step that move apart**, with turns that are joined to the
identity. -/
theorem exists_signGenerators : ∃ m : ℤ, (2 : ℤ) ∣ m - l T.twoRho ∧
    ∃ G : SignGenerators p T l (isPair_discLift hD) (discLift_eval D) (discRestrict k L)
      (isUnit_discLift hD) m, ∀ a, IsJoinedToId (RunGenerators.hom hH (G.apart.turn a)) := by
  obtain ⟨m, hm, key⟩ := exists_isRunPushed_turn.{u, u + 1} (X := X) hH T l
  obtain ⟨G⟩ := nonempty_signGenerators (p := p) (T := T) (l := l) (isPair_discLift hD)
    (discLift_eval D) (discRestrict k L) (isUnit_discLift hD) m hH (Field.toIsField L)
      (discRestrict_injective k L) (exists_scalars_turnUnits hH T l (key p) (isUnit_discLift hD))
  exact ⟨m, hm, G, fun a => isJoinedToId_turn hH T l (key p) (Field.toIsField L⸨X⸩)
    (hasValue_turnUnits p (isUnit_discLift hD) a) (G.apart.turn a) (G.apart.turn_scalar a)⟩

variable {hH T l hD} in
/-- The chains at which the sign of the exchange of two copies of a step is seen. -/
def SignGenerators.discDiagram {m : ℤ} (G : SignGenerators p T l (isPair_discLift hD)
      (discLift_eval D) (discRestrict k L) (isUnit_discLift hD) m) (hm : (2 : ℤ) ∣ m - l T.twoRho)
    (hG : ∀ a, IsJoinedToId (RunGenerators.hom hH (G.apart.turn a))) :
    SignDiagram k H X (l T.twoRho) :=
  G.diagram hH (Field.toIsField L) (Field.toIsField L⸨X⸩)
    (mem_nonZeroDivisors_of_ne_zero (M₀ := L⟦X⟧) X_ne_zero) (discEval_surjective k L)
    (ker_discEval k L) (isLocalization_discRestrict k L) hm hG

end SpacedSteps

end SatakeTheory
