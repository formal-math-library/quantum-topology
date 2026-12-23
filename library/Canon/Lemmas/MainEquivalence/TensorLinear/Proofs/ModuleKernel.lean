import Canon.Lemmas.LanglandsTheory.SpectralFibration.ModuleTransport
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection
import Canon.Lemmas.MainEquivalence.TensorLinear.EquivalentSections
import Canon.Lemmas.MainEquivalence.TensorLinear.ModuleSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModulePoints
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SheafSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SheavesWithoutTuple

/-!
# Sheaves on local systems as kernels

A quasi-coherent sheaf on the prestack of local systems gives a section of the family of sheaves on
spectral spaces over the operators of Hecke actions: at the module it is the sheaf, pulled back to
local systems with tuples, and at the other colours it is the unit.

## Main results

* `SatakeTheory.MainEquivalence.exists_moduleKernel`: the section.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  Opposite DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory.FamilyTransform
  LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K M : SSet.{u + 1}} (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
  (hP : HasModuleOutput (P ≫ dgPointTuples X W))

/-- The local systems of a family of spectral points with the module as output, as dg points. -/
def moduleSystemPoints : K ⟶ Prestack.dgPoints (localSystems X W) :=
  dgPointFamily (moduleSystem P hP) _ (moduleSystem_proj P hP)

/-- They keep the dg algebras. -/
theorem moduleSystemPoints_algebra :
    moduleSystemPoints P hP ≫ Prestack.dgPoints.algebra (localSystems X W) =
      P ≫ pullback.snd _ _ :=
  dgPointFamily_algebra _ _ _

/-- They are natural in the family. -/
theorem moduleSystemPoints_comp (c : M ⟶ K) (h : HasModuleOutput ((c ≫ P) ≫ dgPointTuples X W)) :
    moduleSystemPoints (c ≫ P) h = c ≫ moduleSystemPoints P hP := by
  refine dgPoints_hom_ext ?_ ?_
  · rw [Category.assoc]
    exact (dgPointFamily_points _ _ _).trans ((moduleSystem_comp P hP c h).trans
      (congrArg (c ≫ ·) (dgPointFamily_points _ _ _)).symm)
  · rw [Category.assoc, moduleSystemPoints_algebra, moduleSystemPoints_algebra, Category.assoc]

/-- Over the identity of the module without labels they are the points themselves. -/
theorem moduleSystemPoints_identityPoints
    (h : HasModuleOutput ((pullback.snd _ _ : identityPoints X W ⟶ _) ≫ dgPointTuples X W)) :
    moduleSystemPoints _ h = identityPointsToDgPoints X W := by
  refine dgPoints_hom_ext ?_ ?_
  · refine (dgPointFamily_points _ _ _).trans (Eq.trans ?_
      ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)).symm)
    rw [← toLocalSystem_zero]
    exact restrictToCurve_left_congr (Category.assoc _ _ _).symm _ _ _ _ rfl
  · rw [moduleSystemPoints_algebra, identityPointsToDgPoints_algebra]

/-- Points over parts of operations with the module as output have module output. -/
theorem hasModuleOutput_sidePart (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    HasModuleOutput (((sidePart outputSide (pullback.fst (nerveMap (UniversalPart.toOperation _))
      (dgOperations X W)) 0).ι ≫ pullback.snd _ _) ≫ dgPointTuples X W) := fun v => by
  rw [operation_eq (f := (sidePart outputSide (pullback.fst _ (dgOperations X W)) 0).ι ≫
    pullback.fst _ _ ≫ nerveMap (UniversalPart.toOperation _)) (by rw [pullback.condition]; rfl) v]
  exact (slot_eq_module_iff _).2 (by_contra fun h =>
    absurd (((vertex_mem_fullSubcomplex_iff v.1).1 v.2).symm.trans (if_neg h)) (by decide))

variable [CharZero k]

/-- **A sheaf on local systems as a kernel**: at the module it is the sheaf, elsewhere the unit. -/
theorem exists_moduleKernel (A : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (s : universalPoints (dgOperations X W) ⟶ moduleFamily k)
      (hs : s ≫ moduleFamilyProj k = universalPoints.base _ (dgAlgebrasOf X W))
      (hc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (s.app (op ⦋1⦌) e)),
      (sidePart outputSide (pullback.fst _ (dgOperations X W)) 1).ι ≫ s =
        (sidePart outputSide (pullback.fst _ (dgOperations X W)) 1).ι ≫
          universalPoints.base _ (dgAlgebrasOf X W) ≫ UnitPower.section_ k ∧
      AreNaturallyEquivalentOver (spectralFamily.proj X W)
        (SSet.const ((sectionOfParts _ (dgAlgebrasOf X W) s hs fun e _ => hc e).app _
          (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))) : Δ[0] ⟶ _)
        (SSet.const ((spectralFamily.fromSheaves X W).app _ A).1) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := hm.1.1
  have hq := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have : InnerFibration (correspondenceFamily.proj (dgOperations X W) (dgAlgebrasOf X W)
    (moduleFamilyProj k)) := hq.1
  have hP := hasModuleOutput_sidePart X W
  obtain ⟨s, hs, hc, h₁, h⟩ := exists_sectionAtModule hm (UnitPower.section_comp_proj k)
    (fun e => UnitPower.isCoCartesianEdge_section e) (pullback.fst _ (dgOperations X W))
    (pullback.snd _ _ ≫ dgAlgebrasOf X W) (a := moduleSystemPoints _ hP ≫ Prestack.sectionMap _ A)
    (by
      rw [Category.assoc, Prestack.sectionMap_proj, comp_lift, moduleSystemPoints_algebra,
        comp_lift]
      rfl) fun e => Prestack.isCoCartesianEdge_sectionMap A _
  refine ⟨s, hs, hc, h₁, CatTransfer.areNaturallyEquivalentOver_symm hq ?_⟩
  obtain ⟨j, hj⟩ := exists_lift_ofParts (dgOperations X W) 0
  refine areNaturallyEquivalentOver_of_sections
    (isCorrespondenceSection_sectionsToSimplex eq_moduleRoot _ _ _ _ _
      (identityPointsToDgPoints_algebra X W) A)
    (isCorrespondenceSection_ofParts _ _ s hs (fun e _ => hc e) _) ?_
  have hI : HasModuleOutput ((pullback.snd _ _ : identityPoints X W ⟶ _) ≫ dgPointTuples X W) :=
    labelPoints.hasModuleOutput X W 0
  have e : j ≫ moduleSystemPoints _ hP =
      partPoints.toIdentity eq_moduleRoot (dgOperations X W) 0 ≫ identityPointsToDgPoints X W := by
    rw [← moduleSystemPoints_identityPoints hI, ← moduleSystemPoints_comp _ hP _ (hP.comp _),
      ← moduleSystemPoints_comp _ hI _ (hI.comp _)]
    congr 1
    rw [reassoc_of% hj]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have h' := h (j := j) (q := pullback.fst _ _) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) hj).trans (pullback.lift_fst _ _ _)))
  rw [← Category.assoc, e, Prestack.sectionMap_eq_qcohFamily, reassoc_of% hj] at h'
  exact (congrArg (AreNaturallyEquivalentOver _ · _) (sectionsToSimplex_vertex _ _ _ _ _ A)).mpr h'

end SatakeTheory.MainEquivalence
