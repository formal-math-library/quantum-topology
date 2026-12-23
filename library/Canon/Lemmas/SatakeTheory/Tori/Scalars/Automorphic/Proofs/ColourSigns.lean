import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.KeptSigns

/-!
# Signs at the colours when scalars are colours

The maps of the spaces over operations whose scalars are colours keep the changes of sign at the
colours of Hecke kind, as the middle operations have the same colours of this kind.

## Main results

* `SatakeTheory.ColourPoints.exists_colourSign`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.Sections LanglandsSpectral
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {κ : ColourScalarOperation.{u}}

section Roots

variable {r : Fin κ.tgt.points.index.card} (h : κ.rootSlot = .colour r)

include h

namespace ColourScalarOperation

/-- A colour of the operator is one where the scalars are colours. -/
lemma root_mem_range : ((KeptOperation.toKept labelPositions).obj κ).root ∈
    Set.range (algebraEmbedding.toFun ((KeptOperation.toKept labelPositions).obj κ).tgt) :=
  ⟨Fin.castAdd _ r, (show slotPosition (ScalarReading.slot κ.rootSlot) = _ by
    rw [h]
    rfl).symm.trans (root_eq κ).symm⟩

/-- It is one of the middle operation. -/
lemma root_middleOperation_mem_range : (middleOperation.obj κ).root ∈
    Set.range (algebraEmbedding.toFun (middleOperation.obj κ).tgt) :=
  ⟨Fin.castAdd _ r, (show slotPosition (besideSlot (F := scalarsAsColours)
    (ScalarReading.slot κ.rootSlot)) = _ by
      rw [h]
      rfl).symm.trans (SatakeTheory.root_middleOperation κ).symm⟩

/-- It is one with a further label. -/
lemma root_furtherLabel_mem_range :
    ((KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd).obj κ).root ∈
      Set.range (algebraEmbedding.toFun (furtherLabel.obj κ.tgt)) :=
  ⟨Fin.castAdd 0 r, (show slotPosition (FurtherLabel.slot κ.rootSlot) = _ by
    rw [h]
    rfl).symm.trans (labelPositions_root κ).symm⟩

end ColourScalarOperation

end Roots

section Carries

variable {a : Fin κ.src.points.index.card} (ha : (κ.src.points.colour a).isHecke = true)

include ha

/-- The middle operation has the colours of the one whose scalars are colours. -/
theorem carries_middleToColours : Carries (middleToColours.app κ) a a :=
  ⟨Fin.castAdd 0 a, Fin.castAdd _ a, rfl, rfl,
    (congrArg FactorisationColour.isHecke (WithBase.colour_left a)).trans ha, WithBase.index_left a⟩

/-- It has those of the operation with a further label. -/
theorem carries_middleToLabel (h : κ.IsNoScalar) :
    Carries (ColourScalarOperation.middleToLabel h) a a :=
  ⟨Fin.castAdd 0 a, Fin.castAdd 0 a, rfl, rfl,
    (congrArg FactorisationColour.isHecke (WithBase.colour_left a)).trans ha, rfl⟩

end Carries

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} (c : ColourPoints χ hχ)

include hH in
/-- **The changes of sign at the colours are kept** when scalars become colours. -/
theorem ColourPoints.exists_colourSign {r : Fin κ.tgt.points.index.card}
    (h : κ.rootSlot = .colour r) {a : Fin κ.src.points.index.card}
    (ha : (κ.src.points.colour a).isHecke = true)
    {e : (operationPoints (globalOperations χ hχ)
      ((KeptOperation.toKept labelPositions).obj κ)) _⦋1⦌} {R : (DGAlgebra k) _⦋0⦌}
    (hR : (operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _).app _ e =
      (DGAlgebra k).σ 0 R) {c₀ : HeckeChain χ hχ}
    (hc : (dgPointChains χ hχ).app _ ((pullback.snd _ (globalOperations χ hχ)).app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ a c₀)) :
    ∃ c₁, (dgPointChains χ hχ).app _
        ((changeAt c.map c.map_operation κ ≫ pullback.snd _ _).app _ e) =
      ComposableArrows.mk₁ (colourSign χ hχ a c₁) := by
  have hκ : κ.IsNoScalar := fun _ hi => nomatch h.symm.trans hi
  obtain ⟨_, _, _, hy, ⟨hω, hβ, h₀, h₁⟩, hω', hβ', h₀', h₁'⟩ := c.exists_paths hκ
  rw [← h₁']
  exact exists_colourSign_of_paths ((leftFibrations_chains hH).2 L χ hχ)
    (objectsCorrespond_middle hH χ hχ κ).1 (ColourScalarOperation.root_mem_range h)
    (ColourScalarOperation.root_middleOperation_mem_range h)
    (ColourScalarOperation.root_furtherLabel_mem_range h) (carries_middleToColours ha)
    (carries_middleToLabel ha hκ) hω hβ h₁ hω' hβ' (h₀'.trans h₀.symm) hR hc

end SatakeTheory

end
