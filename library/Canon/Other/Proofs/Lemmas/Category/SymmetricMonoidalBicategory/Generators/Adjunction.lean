import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Adjunction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Coherence

/-!
# Units and counits compatible with squares

Given squares at the sentences of a presented bicategory, the unit of an adjunction there is
compatible exactly when the counit is: either amounts to the square at the right adjoint being the
mate of the square at the left adjoint.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free.Components

open CategoryTheory Bicategory SymmetricMonoidalComputad ArrowPair

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {H K : SymmetricMonoidalHomomorphism P.Free C}
  {D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f)}

namespace IsSquareCompatible

variable {a b : P.Free} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)

/-- The counit of an adjunction is compatible when its unit is. -/
theorem counit_of_unit [D.IsSquareCompatible σ adj.unit] :
    D.IsSquareCompatible σ adj.counit := by
  have hu : IsCompatiblePair (((D.pairData σ).mapId a).inv ≫ (D.pairData σ).map₂ adj.unit ≫
      ((D.pairData σ).mapComp f g).hom) := inferInstance
  have hc : IsCompatiblePair (((D.pairData σ).mapComp g f).inv ≫ (D.pairData σ).map₂ adj.counit ≫
      ((D.pairData σ).mapId b).hom) :=
    ⟨BicatSquare.counit_of_mateEquiv (BicatSquare.inv_eq_mateEquiv
      (H.toPseudofunctor.mapAdjunction adj) (K.toPseudofunctor.mapAdjunction adj)
      (D.sentenceSquare σ f) (D.sentenceSquare σ g) hu.commutes)⟩
  rw [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at hc
  exact ⟨hc⟩

/-- The unit of an adjunction is compatible when its counit is. -/
theorem unit_of_counit [D.IsSquareCompatible σ adj.counit] :
    D.IsSquareCompatible σ adj.unit := by
  have hc : IsCompatiblePair (((D.pairData σ).mapComp g f).inv ≫ (D.pairData σ).map₂ adj.counit ≫
      ((D.pairData σ).mapId b).hom) := inferInstance
  have hu : IsCompatiblePair (((D.pairData σ).mapId a).inv ≫ (D.pairData σ).map₂ adj.unit ≫
      ((D.pairData σ).mapComp f g).hom) :=
    ⟨BicatSquare.unit_of_mateEquiv (BicatSquare.inv_eq_mateEquiv_of_counit
      (H.toPseudofunctor.mapAdjunction adj) (K.toPseudofunctor.mapAdjunction adj)
      (D.sentenceSquare σ f) (D.sentenceSquare σ g) hc.commutes)⟩
  rw [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at hu
  exact ⟨hu⟩

end IsSquareCompatible

end Canon.SymmetricMonoidalPresentation.Free.Components
