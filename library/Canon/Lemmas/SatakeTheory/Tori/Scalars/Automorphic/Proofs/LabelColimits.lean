import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.OutputPushes
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.UnaryColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.Operators
import Canon.Lemmas.SatakeTheory.Tori.Scalars.GlueColimits

/-!
# A further label and colimits

Transport of objects of the automorphic family along an operator each of whose outputs has exactly
one input preserves small colimits.  So does transport to the operators with a further label of the
module.

## Main results

* `SatakeTheory.preservesSmallColimits_of_unary`: operators whose outputs have one input.
* `SatakeTheory.preservesSmallColimits_toFurtherLabel`: a further label of the module.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- Every position stays where a further label is added. -/
lemma slotMap_toFurtherLabel {X : HeckeActionOperad.{u + 1}} (s : Slot X) :
    slotMap (toFurtherLabel.app X) s = some (FurtherLabel.slot s) := by
  rcases s with a | i | _ <;> rfl

/-- Every position has one input where a further label is added. -/
lemma positionMap_toFurtherLabel {X : HeckeActionOperad.{u + 1}} {p : Fin X.positions}
    {q : Fin (furtherLabel.obj X).positions} :
    InfinityCat.positionMap toFinPtd (toFurtherLabel.app X) p = some q ↔
      p = Fin.cast (FurtherLabel.positions_eq X) q := by
  refine (positionsMap_eq_some (toFurtherLabel.app X)).trans ?_
  rw [slotMap_toFurtherLabel, FurtherLabel.slot_eq, Option.some_inj]
  exact (FurtherLabel.slot_injective.eq_iff).trans slot_injective.eq_iff

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

include hH

/-- **Transport along an operator whose outputs have one input each** preserves small colimits. -/
theorem preservesSmallColimits_of_unary {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z}
    (hi : ∀ c, ∃ i, ∀ i', InfinityCat.positionMap toFinPtd f i' = some c ↔ i' = i)
    {F : (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Z)}
    (hF : IsAssociatedFunctor (globalAutomorphicFamily.proj χ hχ) (nerve.edgeMk f) F) :
    SSet.PreservesSmallColimits.{u} F := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  have := innerFibration_globalProjection hH χ hχ
  have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Z)
  have he := isEquivalence_toFullFibre (isClosedUnderEquivalences_globalAutomorphic χ hχ)
    (ComposableArrows.mk₀ Y) hp
  have := he.1
  have := he.2.1
  refine preservesSmallColimits_of_isEquivalence_comp he ?_
  refine preservesSmallColimits_of_carries_of_unary (leftFibrations_globalOperations χ hχ hG)
    (fun c => hasOutputPush_of_transport _ _ (isPullback_globalChains χ hχ)
      (ModuleFibre.leftFibrations_globalPoints hG)
      (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG _ _)) hi hA
    (Hecke.isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG)
    (isClosedUnderEquivalences_globalAutomorphic χ hχ) (a' := (sectionsInto _ _).ι) ?_
    (fun i => ?_) (carries_comp hF _)
  · exact (Category.assoc _ _ _).symm.trans
      ((Subcomplex.lift_ι _ _ =≫ _).trans (Subcomplex.lift_ι _ _))
  · have : Quasicategory (tupleFibre (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) := quasicategory_fibre _ _
    have he' := LevelFibre.isEquivalence_toFibre (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y) hp
    have := he'.1
    have := MarkedPair.quasicategory_sectionsOver hp.1
      (Sections.positionBase (globalOperations χ hχ) (globalAlgebras χ hχ)
        (ComposableArrows.mk₀ Y) i)
    refine PresentableObj.preservesSmallColimits_comp
      (FurtherNotions.preservesSmallColimits_of_comp_isEquivalence he' ?_)
      (preservesSmallColimits_restriction_vertexBase _ _ _ _ _)
    rw [← toFullFibre_fibreMap]
    exact PresentableObj.preservesSmallColimits_comp he.preservesSmallColimits
      (preservesSmallColimits_globalAutomorphicFamily_ι hH χ hχ _)

/-- **Transport to the operators with a further label preserves small colimits.** -/
theorem preservesSmallColimits_toFurtherLabel
    {T : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ (globalAutomorphicFamily χ hχ : SSet)}
    (hT : IsTransportOf (globalAutomorphicFamily.proj χ hχ) toFurtherLabel
      (globalAutomorphicFamily.proj χ hχ) (𝟙 _) T) (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap furtherLabel) T hT.comp_eq s) := by
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective s
  have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ)
    (nerveEquiv.symm (furtherLabel.obj Y))
  have hv : (nerveMap furtherLabel).app (op ⦋0⦌) (nerveEquiv.symm Y) =
    nerveEquiv.symm (furtherLabel.obj Y) := ComposableArrows.ext₀ rfl
  obtain ⟨b, hb⟩ : ∃ b : (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) :
      SSet.{u + 1}) ⟶ fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (furtherLabel.obj Y)), b ≫ (fibre _ _).ι = (fibre _ _).ι ≫ T :=
    hv ▸ ⟨fibreMapOver (nerveMap furtherLabel) T hT.comp_eq (nerveEquiv.symm Y),
      Subcomplex.lift_ι _ _⟩
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hA
    (nerve.edgeMk (toFurtherLabel.app Y))
  refine preservesSmallColimits_fibre_congr hv.symm (hb.trans (Subcomplex.lift_ι _ _).symm)
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (hT.areNaturallyEquivalent_fibre hA Y hF (a := 𝟙 _) rfl hb)).2 ?_)
  rw [Category.id_comp]
  exact preservesSmallColimits_of_unary hH (fun c => ⟨_, fun _ => positionMap_toFurtherLabel⟩) hF

end SatakeTheory

end
