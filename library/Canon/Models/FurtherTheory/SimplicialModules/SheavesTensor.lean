import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.TensorColimits
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Models.FurtherTheory.SimplicialModules.Generated
import Canon.Models.FurtherTheory.SimplicialModules.SheavesStable

/-!
# Tensor products of quasi-coherent sheaves preserve colimits

Colimits of sheaves on a prestack are taken point by point, and so are tensor products.  As the
tensor product of modules over a simplicial algebra preserves small colimits in each variable, that
of quasi-coherent sheaves does so as well.

## Main results

* `FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_qc`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple
  FoundationalLemmas.MonoidalTensor

namespace FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k]

/-- Tensor products of modules over a simplicial algebra preserve small colimits in each
variable. -/
theorem preservesColimitsInEachVariable_familyFibreProj
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (hA : IsSymmetricMonoidal (familyFibreProj (simplicialModuleFamilyProj k) A))
    {T : _} (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct
      ⟨_, familyFibreProj (simplicialModuleFamilyProj k) A, hA⟩ T) :
    PreservesColimitsInEachVariable.{u} T := by
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member A
  let D : SSet.QCat.{u + 1} := ⟨(underlying (algebraModulesProj A) : SSet.{u + 1}), hqc⟩
  exact preservesColimitsInEachVariable_algebraModules A hA
      (isCocomplete_totalQuasiIsos_localisation (D := D)
        (isLocalizationAt_nerveMap_fibreResolution_comp A hl)) hT

/-- **Tensor products of quasi-coherent sheaves preserve small colimits in each variable**, on any
prestack. -/
theorem preservesColimitsInEachVariable_qc (Y : Prestack k) (hY : IsSymmetricMonoidal (qcProj Y))
    {T : _} (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, qcProj Y, hY⟩ T) :
    PreservesColimitsInEachVariable.{u} T := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qcProj Y, hY⟩
  have hQ := (isStableCategory_qc Y).quasicategory
  have hp := isCoCartesianFamily_simplicialModuleFamilyProj k
  have key : ∀ K : (QC Y : SSet.{u + 1}) _⦋0⦌,
      PreservesSmallColimits.{u} (lift (𝟙 (QC Y : SSet.{u + 1})) (SSet.const K) ≫ T) := by
    intro K
    refine (preservesSmallColimits_iff _).2 fun J hJ d x hd => ?_
    have hdx : ι₁ ≫ d = SSet.const x := hd.1
    refine (isColimitCocone_qc_iff Y hJ _ _ (ι₁_comp_comp_eq_const _ hdx)).2 fun y => ?_
    have hy := (isColimitCocone_qc_iff Y hJ _ _ hdx).1 hd y
    let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨_, familyFibreProj (simplicialModuleFamilyProj k) ((simplicialPointsOf.algebra Y).app _ y),
        hp.2 _⟩
    have hE : SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor C D (qcEvaluation Y y) :=
      isSymMonFunctor_qcEvaluation hp Y y
    obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct D
    let E := fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt 1)
    have e : AreNaturallyEquivalent (E ≫ lift (𝟙 _) (SSet.const (E.app _ K)) ≫ T')
        ((lift (𝟙 (QC Y : SSet.{u + 1})) (SSet.const K) ≫ T) ≫ E) := by
      have h := Operators.areNaturallyEquivalent_lift_comp_tensor hE hT hT' (𝟙 _) (SSet.const K)
      rw [Category.id_comp, const_comp] at h
      rw [comp_lift_assoc, Category.comp_id, comp_const]
      exact h
    have hD := D.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory (underlying D.proj : SSet.{u + 1}) := quasicategory_fibre _ _
    have h := (preservesSmallColimits_iff _).1
      ((preservesColimitsInEachVariable_familyFibreProj _ _ hT').1 (E.app _ K)) J hJ _ _ hy
    have h' := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hdx).1 (by
      rw [← Category.assoc]
      exact h)
    rw [← Category.assoc] at h'
    exact h'
  refine ⟨key, fun K => ?_⟩
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (Operators.areNaturallyEquivalent_tensor_comm hT _ _)).1 (key K)

/-- The same holds in the monoidal infinity-category of sheaves. -/
theorem preservesColimitsInEachVariable_associativeMonoidal_qc (Y : Prestack k) {P : _}
    (hP : IsMonoidalProduct (associativeMonoidal (qcProj Y)) P) :
    PreservesColimitsInEachVariable.{u} P := by
  have hY := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qcProj Y, hY⟩
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct C
  have := (isDeltaMonoidal_associativeMonoidal (qcProj Y)).isCoCartesianFibration.1
  have := hY.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u + 1}
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying (qcProj Y)
  let U := associativeUnderlying (qcProj Y)
  have hU := isEquivalence_of_isIso U
  have h : AreNaturallyEquivalent P ((U ⊗ₘ U) ≫ T ≫ inv U) :=
    areNaturallyEquivalent_of_isMonoidalProduct hP hT.isMonoidalProduct
  have h' := h.comp_right U
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h'
  exact ModuleAlong.preservesColimitsInEachVariable_of_comp hU hU.preservesSmallColimits
    hU.preservesSmallColimits (preservesColimitsInEachVariable_qc Y hY hT) h'

end FurtherTheory.SimplicialModules
