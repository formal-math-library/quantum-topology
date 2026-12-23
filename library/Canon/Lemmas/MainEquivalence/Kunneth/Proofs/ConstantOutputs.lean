import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush

/-!
# Maps to the inputs and outputs of points with a datum

Points with a datum over the algebras move with the points below.  So the maps from the points over
the operation at an output to those at its inputs and at the output are base changes of such maps
for the points below.

## Main results

* `MainEquivalence.IsAlgebraDatum.exists_isOperationMap`
* `MainEquivalence.IsAlgebraDatum.exists_outputMaps`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory SatakeTheory
open DerivedGeometry.Prestack (Hom.points IsUniversallyLeftAdjointable)
open LanglandsTheory.Sections (positionOperation)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') {hW : SSet.leftFibrations (lift ω a)}
  (hM : SSet.leftFibrations (lift ω' a')) (hg : IsAlgebraDatum g a)

include hg in
/-- **Points with a datum over the algebras** move with the points below, as a base change. -/
theorem IsAlgebraDatum.exists_isOperationMap {ρ σ : Operation π} {f : ρ ⟶ σ}
    {h : operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW σ} (hh : IsOperationMap hW f h) :
    ∃ h' : operationPrestack ω' a' hM ρ ⟶ operationPrestack ω' a' hM σ, IsOperationMap hM f h' ∧
      IsPullback (Hom.points (operationPrestackMap hω ha hW hM ρ)) (Hom.points h') (Hom.points h)
        (Hom.points (operationPrestackMap hω ha hW hM σ)) := by
  obtain ⟨L, hLω, hLa, h₀, h₁⟩ := hh
  obtain ⟨h', L', -, e⟩ := exists_constantPrestackTransport hω ha hW hM hLω hLa h₀ h₁
    (hg.isConstantAlong L _ hLa)
  exact ⟨h', ⟨L', e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩, e.2.2.2.2⟩

variable {Y Z : O} {f : Y ⟶ Z} {c : Fin (π.obj Z).card}

include hg in
/-- **The maps to the inputs and the output** of points with a datum over the algebras are base
changes of those of the points below. -/
theorem IsAlgebraDatum.exists_outputMaps [CharZero k]
    (hU : HasAdjointablePush hW (toOutputPosition f c)) :
    ∃ N : OutputMaps hM f c,
      (∃ q : outputPrestack hW f c ⟶ positionPrestack hW (ComposableArrows.mk₀ Z) c,
        IsUniversallyLeftAdjointable q ∧
          IsPullback (Hom.points (operationPrestackMap hω ha hW hM (operationAtOutput f c)))
            (Hom.points N.toOutput) (Hom.points q) (Hom.points (operationPrestackMap hω ha hW hM
              (positionOperation (ComposableArrows.mk₀ Z) c)))) ∧
        ∀ i, ∃ p : outputPrestack hW f c ⟶ positionPrestack hW (ComposableArrows.mk₀ Y) (N.input i),
          IsPullback (Hom.points (operationPrestackMap hω ha hW hM (operationAtOutput f c)))
            (Hom.points (N.toInput i)) (Hom.points p) (Hom.points (operationPrestackMap hω ha hW hM
              (positionOperation (ComposableArrows.mk₀ Y) (N.input i)))) := by
  obtain ⟨q, L, hL₁, hL₂, hL₃, hL₄, hq⟩ := hU
  obtain ⟨P, rfl⟩ := SatakeTheory.exists_outputMaps hW f ⟨L, hL₁, hL₂, hL₃, hL₄⟩
  obtain ⟨q', hq', hsq⟩ := hg.exists_isOperationMap hω ha hM P.isOperationMap_toOutput
  choose p hp hsp using fun i => hg.exists_isOperationMap hω ha hM (P.isOperationMap_toInput i)
  exact ⟨⟨P.card, P.input, P.strictMono, P.mem_range, p, hp, q', hq'⟩, ⟨_, hq, hsq⟩,
    fun i => ⟨_, hsp i⟩⟩

end MainEquivalence

end
