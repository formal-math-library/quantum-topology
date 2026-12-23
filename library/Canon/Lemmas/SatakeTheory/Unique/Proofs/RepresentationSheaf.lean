import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.WeightLines
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.TorsorSections
import Canon.Lemmas.DerivedGeometry.QCohUniversalPoints
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# Sheaves of representations on a classifying stack

Sheaves on a classifying stack are the coCartesian sections of modules over the resolutions of the
trivial torsors, restricted along dg points lifting these torsors.  So a symmetric monoidal functor
carries complexes of representations to sheaves with their families of modules.

## Main results

* `SatakeTheory.exists_sectionsSheaf`: the functor, for given dg points lifting the trivial torsors.
* `SatakeTheory.exists_isRepresentationClass`: a complex of representations has a class.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Frame DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  LanglandsSpectral.LineBundleMaps

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- The family of modules of a section over the trivial torsors. -/
def vertexModules (σ : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌) :
    nerve (TrivialTorsors k H) ⟶ moduleFamily k :=
  (homVertexEquiv _ _).symm σ.1.1.1

/-- Equivalent sections have equivalent families of modules. -/
theorem areNaturallyEquivalentOver_vertexModules
    {u v : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶
      (underlying (sectionsProj k H) : SSet.{u + 1})} (h : AreNaturallyEquivalent u v)
    (σ : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (vertexModules (u.app _ σ))
      (vertexModules (v.app _ σ)) := by
  have := innerFibration_moduleFamilyProj k
  let m : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶
      (ihom (nerve (TrivialTorsors k H))).obj (moduleFamily k) :=
    (underlying (sectionsProj k H)).ι ≫ (sections k H).ι ≫ fst _ _
  have hm : m ≫ (ihom (nerve (TrivialTorsors k H))).map (moduleFamilyProj k) =
      SSet.const ((MonoidalClosed.curry (resolutionsMap k H ▷ NFin.{u + 1})).app _
        (NFin.pt.{u + 1} 1)) := by
    rw [Category.assoc, Category.assoc, coCartesianSections_ι_fst_comp, ← const_comp,
      ← fibre_ι_comp]
    rfl
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 _) (SSet.const σ))
    (FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_uncurry m _ hm h)
  have key : ∀ w : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶
      (underlying (sectionsProj k H) : SSet.{u + 1}),
      lift (𝟙 _) (SSet.const σ) ≫ MonoidalClosed.uncurry (w ≫ m) = vertexModules (w.app _ σ) :=
    fun w => (homVertexEquiv_symm_app_eq_lift_comp_uncurry (w ≫ m) σ).symm
  rwa [key, key] at e

/-- The restriction of a sheaf along dg points has its modules. -/
theorem vertexModules_restrict {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hR : s ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1} =
      resolutionsMap k H ▷ NFin.{u + 1}) (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    {σ : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌}
    (hσ : σ.1 = (coCartesianSectionsRestrictTo (moduleFamilyProj k) s hR).app _ x.1) :
    vertexModules σ = s ≫ sectionMap Z x := by
  have h := congrArg (· ≫ fst _ _) (coCartesianSectionsRestrictTo_ι (q := moduleFamilyProj k) s hR)
  simp only [Category.assoc, whiskerRight_fst] at h
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x.1
  refine (congrArg (fun y : (sections k H : SSet.{u + 1}) _⦋0⦌ =>
    (homVertexEquiv _ _).symm y.1.1) hσ).trans ((congrArg (homVertexEquiv _ _).symm h').trans
      (homVertexEquiv_symm_pre_app s _))

/-- Restriction of sheaves along dg points lifting the trivial torsors has these resolutions. -/
theorem IsResolvedLift.restrict_eq {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    s ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1} = resolutionsMap k H ▷ NFin.{u + 1} := by
  rw [← comp_whiskerRight, hs.1]
  rfl

/-- **Restriction to the trivial torsors has a symmetric monoidal inverse.** -/
theorem exists_sectionsInverse (hη : IsClassifyingStack k H η)
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    ∃ G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1}),
      IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G ∧ InfinityCat.IsEquivalence G ∧
        AreNaturallyEquivalentOver (sectionsProj k H)
          (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _) := by
  have hT : InfinityCat.IsEquivalence (toAnimated k) := isEquivalence_toAnimated k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have : Quasicategory (classifyingPoints k H).left := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨X, q, j, hq, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  have hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict q (c.cone.hom ▷ NFin.{u + 1} ≫ 𝟙 _) c.inclusion.left) := by
    let : Algebra ℚ k := DivisionRing.toRatAlgebra
    intro c
    rw [Category.comp_id]
    exact isEquivalence_restrict_descentCone hT (fun R S φ hφ X hX hX' =>
      (sections_clauses_of_conerve hX hφ hX').2.2.2.1) hq.1 hj hw c
  have hS : IsCoCartesianFibration (sectionsProj k H) := hM.isCoCartesianFibration_familiesProj
  have hQ : IsCoCartesianFibration (qcohProj Z) := hM.isCoCartesianFibration_familiesProj
  obtain ⟨-, -, G, hG, hGc, hRG, hGR⟩ := CatTransfer.exists_inverse_preserving hQ hS
    (isEquivalenceOver_coCartesianSectionsRestrictTo hM s hs.restrict_eq
      (isEquivalence_restrict_universalPoints hT hM hq.1 hj hw hdesc hη s
        hs.areNaturallyEquivalent))
  have := hS.1
  have := hQ.1
  have := quasicategory_of_innerFibration (sectionsProj k H)
  have := quasicategory_of_innerFibration (qcohProj Z)
  exact ⟨G, ⟨hG, hGc⟩, ⟨inferInstance, inferInstance, _, hGR.areNaturallyEquivalent.symm,
    hRG.areNaturallyEquivalent.symm⟩, hGR⟩

/-- The inverse of restriction gives sheaves with the modules of the sections. -/
theorem areNaturallyEquivalentOver_sectionMap_inverse
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
    {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}
    (hG : G ≫ qcohProj Z = sectionsProj k H)
    (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
      (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _))
    (σ : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (s ≫ sectionMap Z ((fibreMap G hG (NFin.pt.{u + 1} 1)).app _ σ)) (vertexModules σ) := by
  have hp : (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) ≫
      sectionsProj k H = sectionsProj k H := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ hG)
    exact congrArg (G ≫ ·) (coCartesianSectionsRestrictTo_proj _ _)
  have e := areNaturallyEquivalentOver_vertexModules
    (hGR.fibreMap (hF := hp) (hG := Category.id_comp _) (NFin.pt.{u + 1} 1)) σ
  rw [vertexModules_restrict hs.restrict_eq ((fibreMap G hG (NFin.pt.{u + 1} 1)).app _ σ) rfl] at e
  exact e

/-- **Sheaves from sections over the trivial torsors**, symmetric monoidally, with the modules of
the sections at given dg points lifting the torsors. -/
theorem exists_sectionsSheaf (hη : IsClassifyingStack k H η)
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    ∃ (G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1}))
      (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G),
      ∀ σ : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌,
        AreNaturallyEquivalentOver (moduleFamilyProj k)
          (s ≫ sectionMap Z ((fibreMap G hG.1 (NFin.pt.{u + 1} 1)).app _ σ)) (vertexModules σ) := by
  obtain ⟨G, hG, -, hGR⟩ := exists_sectionsInverse hη hs
  exact ⟨G, hG, areNaturallyEquivalentOver_sectionMap_inverse hs hG.1 hGR⟩

open ComoduleTuple in
/-- The section of a complex has the modules of the complex. -/
theorem vertexModules_toSections (M : ComoduleComplex k H) :
    vertexModules ((fibreMap (toSections k H) (toSections_proj k H) (NFin.pt.{u + 1} 1)).app _
      (objectVertex M)) = torsorModules (single M) := by
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (toSections k H ≫ (sections k H).ι ≫ fst _ _)
    (objectVertex M).1).trans ?_
  rw [uncurry_toSections]
  rfl

open ComoduleTuple in
/-- **Classes of complexes of representations exist**, the trivial representation has the class one
and tensor products have product classes. -/
theorem exists_isRepresentationClass (hη : IsClassifyingStack k H η) :
    ∃ c : ComoduleComplex k H → SheafClasses Z, (∀ M, IsRepresentationClass η M (c M)) ∧
      (∀ T, Nonempty (tensorPoint ![] ≅ ComoduleTuple.point T) → c T = 1) ∧
        ∀ M N T, Nonempty (tensorPoint ![M, N] ≅ ComoduleTuple.point T) → c T = c M * c N := by
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGs⟩ := exists_sectionsSheaf hη hs
  let E : ComoduleComplex k H → (QCoh Z : SSet.{u + 1}) _⦋0⦌ := fun M =>
    (fibreMap G hG.1 (NFin.pt.{u + 1} 1)).app _
      ((fibreMap (toSections k H) (toSections_proj k H) (NFin.pt.{u + 1} 1)).app _ (objectVertex M))
  have hE : IsSymMonFunctor (ComoduleTuple.proj k H) (qcohProj Z) (toSections k H ≫ G) :=
    ⟨by rw [Category.assoc, hG.1, toSections_proj],
      fun e he => hG.2 _ ((isSymMonFunctor_toSections k H).2 e he)⟩
  refine ⟨fun M => sheafClass (E M), fun M => ⟨s, E M, hs, rfl, ?_⟩, fun T ⟨i⟩ => ?_,
    fun M N T ⟨i⟩ => ?_⟩
  · rw [← vertexModules_toSections]
    exact hGs _
  · refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (Operators.nonempty_iso_unit_of_isTensorOf
      (C := PerfectStacks.qcohTensorCategory Z (isSymmetricMonoidal_qcoh Z)) ?_
      (Operators.underlyingColour
        (C := PerfectStacks.qcohTensorCategory Z (isSymmetricMonoidal_qcoh Z)) (E T)).2)
    exact (congrArg (fun v => IsTensorOf (qcohProj Z) v (E T).1) (funext fun j => j.elim0)).mp
      (isTensorOf_app_of_iso hE i)
  · refine sheafClass_eq_mul_iff.2 ((Operators.isTensorOf_pair_iff
      (C := PerfectStacks.qcohTensorCategory Z (isSymmetricMonoidal_qcoh Z))
      (x := E M) (y := E N) (t := E T)).1 ?_)
    refine (congrArg (fun v => IsTensorOf (qcohProj Z) v (E T).1) (funext fun j => ?_)).mp
      (isTensorOf_app_of_iso hE i)
    fin_cases j <;> rfl

end SatakeTheory

end
