import Canon.Lemmas.MainEquivalence.Families.UniversalReadings
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes

/-!
# Transport of chains to an output

Let all positions of an arrow of Hecke actions go to one output.  For a connected reductive group
transport of chains over this arrow to those at its end is universally left adjointable.

## Main results

* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_toOutput`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  InfinityCat SSet LanglandsTheory LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {D : Type (u + 1)} [Category.{0} D]
  {Ψ : D ⥤ HeckeActionOperad.{u + 1}} {σ : ComposableArrows D 1}
  {o : Fin (toFinPtd.obj (Ψ.obj (σ.obj 1))).card}

include hH in
/-- **Transport of chains to the output of an arrow** is universally left adjointable, if all
positions go to this output. -/
theorem isUniversallyLeftAdjointable_toOutput (hρ : IsInitial (outputOperation toFinPtd σ 0 o)) :
    DerivedGeometry.Prestack.IsUniversallyLeftAdjointable (deRhamMap (operationTransport
      (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
          ((Operation.along Ψ toFinPtd).map (hρ.to (outputOperation toFinPtd σ 1 o))))) := by
  have e : hρ.to (outputOperation toFinPtd σ 1 o) = (SubOperation.toOperation (π := Ψ ⋙ toFinPtd)
      σ).map (pushHom (π := Ψ ⋙ toFinPtd) (σ := σ) o) := hρ.hom_ext _ _
  rw [e]
  exact isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG (σ ⋙ Ψ) o

end SatakeTheory.MainEquivalence

end
