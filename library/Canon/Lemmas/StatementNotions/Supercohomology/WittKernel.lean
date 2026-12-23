import Canon.Lemmas.ComplementaryLemmas.SuperFusion.SmallModels
import Canon.Lemmas.SharedLemmasB.SuperWittGroup
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CondensedContext
import Canon.Lemmas.StatementNotions.Supercohomology.PointGroup
import Canon.Lemmas.TensorCat.WittGroup.CyclicKernel
import Canon.Lemmas.TensorCat.WittGroup.SuperKernel

/-!
# Supercohomology of the point and the Witt space

A non-degenerate braided fusion category `C` gives a point `C ⊠ sVect` of the Witt space over super
vector spaces that fermion parity fixes.  Supercohomology of the point consists of the Witt classes
for which this point lies in the component of `sVect`.

## Main definitions

* `StatementNotions.wittClassesOverSVect`: these Witt classes.

## Main results

* `StatementNotions.nonempty_addEquiv_wittClassesOverSVect`: they are supercohomology of the point.
-/

open CategoryTheory Opposite HigherFusion TensorCat TensorCat.IsSuperWittEquivalent WittContext
open ComplementaryLemmas.SuperFusion (smallSuper)
open ShortProofs.HigherFusion.WittVertices (toContextUnit)

namespace StatementNotions

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj SuperBraidedFusionCat.category
  SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive
  SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- The class of super vector spaces is neutral. -/
theorem superClass_smallSuper : (smallSuper ℂ).superClass = 1 := by
  have h1 := (exists_isBraidedEquivalent_superBraidedFusionCat
    (smallSuper ℂ).essImage_embedding).choose_spec
  have := SuperVec.isFusion ℂ
  have : (smallSuper ℂ).embedding.IsEquivalence := { }
  have h2 : IsBraidedEquivalent ℂ (SuperVec ℂ).1 (smallSuper ℂ).carrier :=
    ⟨(smallSuper ℂ).embedding, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  have hf : (𝟭 (SuperVec ℂ).1).essImage = mugerCenter (SuperVec ℂ).1 := by
    ext X
    exact ⟨fun _ => (mugerCenter_iff (SuperVec ℂ).1).2 fun Y =>
      SymmetricCategory.symmetry X Y, fun _ => Functor.obj_mem_essImage (𝟭 _) X⟩
  have hV : IsRelativeCenter ℂ (𝟭 (SuperVec ℂ).1) := exists_relativeCenter_superVec ℂ
  exact SuperBraidedFusionCat.superClass_eq_one (hV.of_isBraidedEquivalent (h2.trans h1.symm) hf
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter _).le)

variable {X : WittContext.{0, 0} ℂ 0} {P : SuperBraidedFusionCat.{0, 0} ℂ} in
/-- A context is in the component of super vector spaces exactly when its class is neutral. -/
theorem component_eq_iff (h : IsBraidedEquivalent ℂ P.Obj (endUnit X).carrier) :
    component X = component (Delooping.context (smallSuper ℂ)) ↔
      (PresentedGroup.of P : SuperWittGroup.{0, 0} ℂ) = 1 := by
  have h1 : (endUnit X).superClass = SuperBraidedFusionCat.superClass P :=
    SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent
      ((exists_isBraidedEquivalent_superBraidedFusionCat
        (endUnit X).essImage_embedding).choose_spec.trans h.symm)
  have h2 : (endUnit (Delooping.context (smallSuper ℂ))).superClass = 1 :=
    (SVectNondegenerate.superClass_eq_of_hom (toContextUnit _)).symm.trans superClass_smallSuper
  rw [← superClassOfComponent_bijective.1.eq_iff]
  refine (Eq.congr h1 h2).trans ?_
  rw [← (SharedLemmasB.superWittGroupEquiv ℂ).map_eq_one_iff, SharedLemmasB.superWittGroupEquiv_of]

/-- The subgroup of the Witt group of the non-degenerate braided fusion categories `C` for which
`C ⊠ sVect` lies in the component of `sVect` in the Witt space over super vector spaces. -/
noncomputable def wittClassesOverSVect : Subgroup (WittGroup.{0, 0} ℂ) :=
  (exists_hom_superWitt ℂ).choose.ker.copy
    {x | ∃ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ)
      (X : WittContext.{0, 0} ℂ 0), WittGroup.mk C = x ∧ IsSuperization ℂ C.Obj P.emb ∧
        IsBraidedEquivalent ℂ P.Obj (endUnit X).carrier ∧
        component X = component (Delooping.context (smallSuper ℂ))} <| by
    have hS := (exists_hom_superWitt ℂ).choose_spec
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨C, P, X, rfl, hP, hX, h⟩
      exact (hS C P hP).trans ((component_eq_iff hX).1 h)
    · obtain ⟨C, rfl⟩ := WittGroup.mk_surjective x
      obtain ⟨P, hP⟩ := exists_superBraidedFusionCat_isSuperization C
      obtain ⟨B, hB⟩ := SVectNondegenerate.exists_isBraidedEquivalent
        (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter P)
      have := (toContextUnit B).equivalence.1
      have := (toContextUnit B).equivalence.2.1
      have := (toContextUnit B).equivalence.2.2
      have hX : IsBraidedEquivalent ℂ P.Obj (endUnit (Delooping.context B)).carrier :=
        hB.symm.trans ⟨(toContextUnit B).functor, inferInstance,
          IsTensorFunctor.of_isEquivalence _, inferInstance⟩
      exact ⟨C, P, _, rfl, hP, hX, (component_eq_iff hX).2 ((hS C P hP).symm.trans hx)⟩

/-- **Supercohomology of the point** is the part of the Witt group that lies over the component of
`sVect` in the Witt space over super vector spaces. -/
theorem nonempty_addEquiv_wittClassesOverSVect :
    Nonempty (supercohomologyFour.obj (op (classifyingSuperspace .point)) ≃+
      Additive wittClassesOverSVect) := by
  obtain ⟨K, hK, hc, hcard, -⟩ := exists_subgroup_isCyclic_card_sixteen.{0, 0} _
    (fun _ => NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided)
    (fun _ => map_of_eq_one_iff_mem_zpowers _ (exists_hom_superWitt ℂ).choose_spec)
  obtain rfl : wittClassesOverSVect = K := by
    refine (Subgroup.copy_eq _ _ _).trans ?_
    ext x
    obtain ⟨C, rfl⟩ := WittGroup.mk_surjective x
    exact (hK C).symm
  have : IsAddCyclic (supercohomologyFour.obj (op (classifyingSuperspace .point))) :=
    ⟨_, fun x => (FurtherProofs.EmergentFermions.exists_zsmul_twistClass x).imp
      fun _ h => h.symm⟩
  exact ⟨addEquivOfAddCyclicCardEq (FurtherProofs.EmergentFermions.card_point.trans hcard.symm)⟩

end StatementNotions
