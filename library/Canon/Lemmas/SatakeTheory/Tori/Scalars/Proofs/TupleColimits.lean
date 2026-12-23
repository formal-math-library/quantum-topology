import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.VertexRestriction

/-!
# Modules over a tuple have small colimits

The modules on the points over a tuple of operators are coCartesian sections of the modules over dg
algebras, so they have small colimits.  They are the fibre of the family of modules on the points
over operations.

## Main results

* `SatakeTheory.isCocomplete_vertexSections`: sections over a tuple.
* `SatakeTheory.isCocomplete_tupleFibre`: the fibre of the family.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair DerivedGeometry LanglandsSpectral

namespace SatakeTheory

/-- **Sections at one member of a family have colimits** if its fibres have them and transports keep
them. -/
theorem hasColimitsOfShape_sectionsOver_familyAt {X S T K L : SSet.{u}} [Quasicategory S]
    {p : X ⟶ S ⊗ T} (hp : IsCoCartesianFibration p) (t : T _⦋0⦌)
    (hcol : ∀ s, HasColimitsOfShape L (fibre (familyAt p t) s : SSet.{u}))
    (hF : ∀ {s s' : S _⦋0⦌} (f : Edge s s'), ∃ F, IsAssociatedFunctor (familyAt p t) f F ∧
      PreservesColimitsOfShape L F)
    {v : K ⟶ S} {v' : K ⟶ S ⊗ T} (hv : v' = v ≫ lift (𝟙 S) (SSet.const t)) :
    HasColimitsOfShape L (sectionsOver p v') := by
  subst hv
  obtain ⟨F, _, -⟩ := exists_isIso_sectionsOver_of_isPullback (isPullback_familyAt p t) hp v
  exact (hasColimitsOfShape_sectionsOver (hp.of_isPullback (isPullback_familyAt p t)) hcol hF
    v).of_iso (asIso F)

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k)
  (σ₀ : ComposableArrows O 0)

/-- **Modules on the points over a tuple have small colimits.** -/
theorem isCocomplete_vertexSections :
    SSet.IsCocomplete.{u} (vertexSections ω β (moduleFamilyProj k) σ₀) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_sectionsOver hp.1 (vertexBase ω β σ₀)
  refine FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun L hL =>
    hasColimitsOfShape_sectionsOver_familyAt hp (NFin.pt.{u + 1} 1)
      (fun s => hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory s hL) (fun f => ?_)
      (LanglandsTheory.vertexBase_eq ω β σ₀)
  obtain ⟨F, hF, hFc, -⟩ := LanglandsTheory.exists_moduleTransport f
  exact ⟨F, hF, hFc L hL⟩

/-- **The fibres of the family of modules on the points over operations have small colimits.** -/
theorem isCocomplete_tupleFibre
    [InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))] :
    SSet.IsCocomplete.{u} (tupleFibre ω β (moduleFamilyProj k) σ₀) := by
  have : Quasicategory (tupleFibre ω β (moduleFamilyProj k) σ₀) := quasicategory_fibre _ _
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact FurtherTheory.hasSmallColimits_of_isEquivalence
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β (moduleFamilyProj k) σ₀
      (isCoCartesianFibration_moduleFamilyProj k)) (isCocomplete_vertexSections ω β σ₀)

end SatakeTheory
