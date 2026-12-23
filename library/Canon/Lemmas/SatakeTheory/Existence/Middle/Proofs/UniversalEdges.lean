import Canon.Lemmas.LanglandsTheory.Family.GlobalFromLifts
import Canon.Lemmas.LanglandsTheory.Family.InitialEdgeOfBoxes
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills
import Canon.Lemmas.LanglandsTheory.Family.Proofs.InitialFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Family.UniversalComparison
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft

/-!
# Edges with universal values

CoCartesian edges of families of sheaves are those with universal values, where sheaves have
universal pushes.

## Main results

* `SatakeTheory.fillsHornsOverEdge_of_isUniversalEdge`: edges with universal values fill horns.
* `SatakeTheory.isUniversalEdge_of_isCoCartesianEdge`: coCartesian edges have universal values.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory DerivedGeometry InfinityCat
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}

/-- **Edges with universal values fill horns** over their images. -/
theorem fillsHornsOverEdge_of_isUniversalEdge (hW : leftFibrations (lift ω β))
    {e : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌}
    (he : IsUniversalEdge ω β (moduleFamilyProj k) e) :
    FillsHornsOverEdge (correspondenceFamily.proj ω β (moduleFamilyProj k)) e := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  exact fillsHornsOverEdge_of_isInitialEdge hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (isInitialEdge_of_isBoxInitial hW hp hpart e fun c =>
      isBoxInitial_of_isUniversalValue hW e.2.2 c (he c))

/-- Sheaves on the points of a left fibration are an inner fibration over the operators. -/
theorem innerFibration_correspondenceFamily (hW : leftFibrations (lift ω β)) :
    InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  exact innerFibration_proj_of_leftFibration _ _ hW (isCoCartesianFibration_moduleFamilyProj k)
    (hasPartitionExtensions_moduleFamilyProj k)

/-- **CoCartesian edges of sheaves have universal values** where sheaves have universal pushes. -/
theorem isUniversalEdge_of_isCoCartesianEdge (hW : leftFibrations (lift ω β))
    {e : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌}
    (hU : HasUniversalPushes ω β (moduleFamilyProj k) e.1)
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β (moduleFamilyProj k)) e) :
    IsUniversalEdge ω β (moduleFamilyProj k) e := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨s, hs, h₁, hu⟩ := exists_edge_isUniversalValue hp hW
    (hasPartitionExtensions_moduleFamilyProj k) hU
    ((correspondenceFamily ω β (moduleFamilyProj k)).δ 1 e) rfl
  let e' : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌ := ⟨e.1, s, hs⟩
  have hu' : IsUniversalEdge ω β (moduleFamilyProj k) e' := fun c => hu c (𝟙 _) fun i => ⟨i, rfl⟩
  have hmem : ∀ z : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌,
      z ∈ (InfinityCat.fullSubcomplex _ Set.univ).obj (op ⦋1⦌) := fun _ _ => Set.mem_univ _
  have := innerFibration_correspondenceFamily hW
  exact isUniversalEdge_of_locallyCoCartesian hp.1
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem InnerFibration.mem⟩
    (e := ⟨e, hmem e⟩) (e' := ⟨e', hmem e'⟩)
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
      (fillsHornsOverEdge_fullSubcomplex he.fillsHornsOverEdge))
    (fillsHornsOverEdge_fullSubcomplex (fillsHornsOverEdge_of_isUniversalEdge hW hu')) rfl
    (Subtype.ext h₁) hu'

end SatakeTheory

end
