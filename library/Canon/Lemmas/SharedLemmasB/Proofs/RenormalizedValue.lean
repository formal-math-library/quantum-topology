/-
Renormalised values of ribbon graphs by expressions and by sliced diagrams agree.
-/
import Canon.Bridge.Proofs.CGP.SlicedValue
import Canon.Lemmas.SharedLemmasB.Proofs.SlicedExpression
import Canon.Lemmas.CGP.RenormalizedUnique

/-!
# Renormalised values by expressions and by sliced diagrams

The renormalised invariant of a closed ribbon graph is the value of the modified trace on the graph
cut open at an edge with a colour in the ideal.  `RibbonDiagramB.IsRenormalizedValue` cuts an
expression in elementary graphs, `Canon.IsRenormalizedValue` a sliced diagram, and
`CGP.IsRenormalizedValue` a ribbon graph of the cube, through an expression that presents it.  All
three have the same values.

## Main results

* `SharedLemmasB.isRenormalizedValue_iff_sliced`: expressions and sliced diagrams, in every ribbon
  category and for every right trace on an ideal.
* `SharedLemmasB.isRenormalizedValue_cube_iff`: ribbon graphs of the cube coloured by weight modules.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace SharedLemmasB

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Canon.RenormalizedInvariant (couponColour)

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {k : Type w} [CommRing k] [Preadditive C] [Linear k C]
  {I : ObjectProperty C}

/-- **The renormalised values of a closed expression are those of its sliced diagrams.** -/
theorem isRenormalizedValue_iff_sliced (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (RibbonCategory.twist X).hom)
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} (ht : ModifiedTrace.IsRightTrace θ I t)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    {d : ClosedRibbonGraphDiagram C} (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced L) :
    RibbonDiagramB.IsRenormalizedValue θ I t L x ↔
      Canon.IsRenormalizedValue k I (fun P hP => t ⟨P, hP⟩) d x := by
  refine ⟨fun hx => isRenormalizedValue_of_sliced θ hθ hx hd, ?_⟩
  rintro ⟨V, hV, T', hcut, rfl⟩
  obtain ⟨T, hT⟩ := exists_sliced_eq T'
  refine ⟨ht, V, hV, T, sliced_eq_iff.1 ?_, ?_⟩
  · exact (sliced_closure T T' hT).trans (Eq.trans (Quotient.sound hcut) hd)
  · have h := evaluation_map_sliced θ hθ T
    rw [← hT] at h
    have h' : T'.eval (_root_.id : C → C) couponColour ≫ (ρ_ V).hom ≫ 𝟙 V =
        ((ρ_ V).hom ≫ 𝟙 V) ≫ eval θ T := h
    refine congrArg (t ⟨V, hV⟩) ?_
    show eval θ T = (ρ_ V).inv ≫ T'.eval (_root_.id : C → C) couponColour ≫ (ρ_ V).hom
    exact eq_inv_comp_comp_hom (ρ_ V) h'

end Ribbon

section Cube

open QuantumGroup UnrolledSl2 CGP

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [r.AtLeastTwo]

/-- **The renormalised invariant of a ribbon graph of the cube is that of its sliced diagrams.** -/
theorem isRenormalizedValue_cube_iff
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) {d : ClosedRibbonGraphDiagram (WeightModuleB r)}
    (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {x : ℂ} :
    CGP.IsRenormalizedValue r Λ x ↔
      Canon.IsRenormalizedValue ℂ (isProjective (WeightModuleB r)) (fun P hP => t ⟨P, hP⟩) d x := by
  refine Iff.trans ?_
    (isRenormalizedValue_iff_sliced (WeightModuleB.twist r) (fun _ => rfl) ht.1 hd)
  constructor
  · rintro ⟨-, t', ht', E', hE', hr, V, hV, T, hT, rfl⟩
    obtain rfl := ht'.eq ht
    have e := isotopicB_of_isPresentedBy (Relation.EqvGen.refl _) hE' hE
    exact ⟨hr, V, hV, T, hT.trans e, rfl⟩
  · exact fun hx => ⟨Nat.AtLeastTwo.prop, t, ht, E, hE, hx⟩

end Cube

end SharedLemmasB

end
