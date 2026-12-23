import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Sheaves on a classifying stack and their modules at the trivial torsors

A sheaf on a prestack universal among maps from a prestack to derived stacks is determined by the
family of its modules at dg points lifting the source.  So a complex of representations has one
class of sheaves on the classifying stack.

## Main results

* `SatakeTheory.sheafClass_eq_of_isResolvedLift`: sheaves are determined by their modules.
* `SatakeTheory.IsRepresentationClass.unique`: a complex of representations has at most one class.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Frame DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  LanglandsSpectral.LineBundleMaps

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable (k) in
/-- The families of single modules are the dg points of a derived stack. -/
theorem exists_familyStack :
    ∃ S : Prestack k, IsDerivedStack S.obj ∧
      ∃ (Φ : singleModuleFamilies k ⟶ (dgPoints S : SSet.{u + 1}))
        (r : (dgPoints S : SSet.{u + 1}) ⟶ singleModuleFamilies k),
        Φ ≫ dgPoints.algebra S = familiesProj k ∧ r ≫ familiesProj k = dgPoints.algebra S ∧
          AreNaturallyEquivalentOver (familiesProj k) (𝟙 _) (Φ ≫ r) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨S, hS, Φ, hΦ, hΦp⟩ := exists_singleModuleStack (isEquivalence_toAnimated k)
    fun R S φ hφ X hX hR => (sections_clauses_of_conerve hX hφ hR).2.2.2.1
  let S' : Prestack k := ⟨S, hS.1⟩
  have hp : SSet.leftFibrations (familiesProj k) :=
    leftFibrations_markedFamiliesProj (isCoCartesianFibration_moduleFamilyProj k)
      (singlePosition k) Δ[0]
  have sq := isPullback_dgPoints S'
  have ha : SSet.leftFibrations (dgPoints.algebra S') :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq S'.property
  have := hp.innerFibration
  have := ha.innerFibration
  have := S'.property.innerFibration
  let Φ' : singleModuleFamilies k ⟶ (dgPoints S' : SSet.{u + 1}) := sq.lift Φ (familiesProj k) hΦp
  have hΦ' : Φ' ≫ pointOf S' = Φ := sq.lift_fst _ _ _
  have hΦ'p : Φ' ≫ dgPoints.algebra S' = familiesProj k := sq.lift_snd _ _ _
  obtain ⟨-, r, hr, h₁, -⟩ := InfinityCat.IsEquivalence.isEquivalenceOver
    (InfinityCat.IsEquivalence.of_comp_right (isEquivalence_pointOf S') (hΦ'.symm ▸ hΦ))
    (leftFibrations.isCoCartesianFibration hp) (leftFibrations.isCoCartesianFibration ha) hΦ'p
  exact ⟨S', hS, Φ', r, hΦ'p, hr, h₁⟩

variable {X : Over (animatedAlgebras k : SSet.{u + 1})} {Z : Prestack k} {η : X ⟶ Z.obj}
  {D : X.left ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
  {s : X.left ⟶ (dgPoints Z : SSet.{u + 1})}

/-- Families of modules over dg points come from maps to the stack of families. -/
theorem exists_dgPointsMap_of_family {S : Prestack k}
    {Φ : singleModuleFamilies k ⟶ (dgPoints S : SSet.{u + 1})}
    (hΦ : Φ ≫ dgPoints.algebra S = familiesProj k)
    (h : (dgPoints Z : SSet.{u + 1}) ⟶ singleModuleFamilies k)
    (hh : h ≫ familiesProj k = dgPoints.algebra Z) :
    ∃ ψ : Z ⟶ S, AreNaturallyEquivalentOver (dgPoints.algebra S) (dgPointsMap ψ) (h ≫ Φ) := by
  have := animatedAlgebras.quasicategory k
  let g : Over.mk (pointOf Z ≫ Z.proj) ⟶ Z.obj := Over.homMk (pointOf Z) rfl
  have hw : (h ≫ Φ ≫ pointOf S) ≫ S.proj = pointOf Z ≫ Z.proj := by
    rw [Category.assoc, Category.assoc, show pointOf S ≫ S.proj = dgPoints.algebra S ≫ toAnimated k
      from (isPullback_dgPoints S).w, ← Category.assoc Φ, hΦ, ← Category.assoc, hh]
    exact (isPullback_dgPoints Z).w.symm
  obtain ⟨z, hz⟩ := (SSet.isLocalAlong_of_isEquivalence g (isEquivalence_pointOf Z)
    S.property).exists_comp_areNaturallyEquivalentOver S.property
      (Over.homMk (h ≫ Φ ≫ pointOf S) hw)
  refine ⟨ObjectProperty.homMk z, areNaturallyEquivalentOver_toDGPoints
    (by rw [Category.assoc, hΦ, hh, dgPointsMap_algebra]) ?_⟩
  rw [dgPointsMap_pointOf, Category.assoc]
  exact hz

/-- **Sheaves are determined by their modules at dg points lifting a source** of a universal map to
derived stacks. -/
theorem sheafClass_eq_of_isResolvedLift (hη : SSet.IsUniversalMapTo IsDerivedStack η)
    (hs : IsResolvedLift D η.left s) {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (e : AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap Z x)
      (s ≫ sectionMap Z y)) :
    sheafClass x = sheafClass y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  obtain ⟨h, hh, rfl⟩ := exists_sectionSheaf_eq x
  obtain ⟨h', hh', rfl⟩ := exists_sectionSheaf_eq y
  rw [sectionMap_sectionSheaf, sectionMap_sectionSheaf, ← Category.assoc, ← Category.assoc] at e
  obtain ⟨S, hS, Φ, r, hΦ, hr, h₁⟩ := exists_familyStack k
  obtain ⟨ψ, hψ⟩ := exists_dgPointsMap_of_family hΦ h hh
  obtain ⟨ψ', hψ'⟩ := exists_dgPointsMap_of_family hΦ h' hh'
  have hcp := leftFibrations.isCoCartesianFibration (leftFibrations_markedFamiliesProj
    (isCoCartesianFibration_moduleFamilyProj k) (singlePosition k) Δ[0])
  have hca := leftFibrations.isCoCartesianFibration
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints S)
      S.property)
  have : InnerFibration (familiesProj k) := hcp.1
  have : InnerFibration (dgPoints.algebra S) := hca.1
  have e₁ : AreNaturallyEquivalentOver (dgPoints.algebra S) (s ≫ dgPointsMap ψ)
      (s ≫ dgPointsMap ψ') := by
    refine CatTransfer.areNaturallyEquivalentOver_trans hca
      (CatTransfer.areNaturallyEquivalentOver_comp_left s hψ)
      (CatTransfer.areNaturallyEquivalentOver_trans hca ?_
        (CatTransfer.areNaturallyEquivalentOver_symm hca
          (CatTransfer.areNaturallyEquivalentOver_comp_left s hψ')))
    rw [← Category.assoc, ← Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_right Φ hΦ
      (areNaturallyEquivalentOver_of_moduleValue e)
  have e₂ : AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ') :=
    (hη.2.2 S.obj S.property hS).areNaturallyEquivalentOver S.property (f := ψ.hom) (f' := ψ'.hom)
      (((hs.comp_right ψ).areNaturallyEquivalentOver_iff (hs.comp_right ψ')).2 e₁)
  have e₃ : AreNaturallyEquivalentOver (dgPoints.algebra S) (dgPointsMap ψ) (dgPointsMap ψ') :=
    areNaturallyEquivalentOver_toDGPoints (by rw [dgPointsMap_algebra, dgPointsMap_algebra]) (by
      rw [dgPointsMap_pointOf, dgPointsMap_pointOf]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left _ e₂)
  have e₄ : AreNaturallyEquivalentOver (dgPoints.algebra S) (h ≫ Φ) (h' ≫ Φ) :=
    CatTransfer.areNaturallyEquivalentOver_trans hca
      (CatTransfer.areNaturallyEquivalentOver_symm hca hψ)
      (CatTransfer.areNaturallyEquivalentOver_trans hca e₃ hψ')
  have e₅ : ∀ g : (dgPoints Z : SSet.{u + 1}) ⟶ singleModuleFamilies k,
      AreNaturallyEquivalentOver (familiesProj k) g ((g ≫ Φ) ≫ r) := fun g => by
    rw [Category.assoc]
    exact (Category.comp_id g) ▸ CatTransfer.areNaturallyEquivalentOver_comp_left g h₁
  exact sheafClass_sectionSheaf_eq (CatTransfer.areNaturallyEquivalentOver_trans hcp (e₅ h)
    (CatTransfer.areNaturallyEquivalentOver_trans hcp
      (CatTransfer.areNaturallyEquivalentOver_comp_right r hr e₄)
      (CatTransfer.areNaturallyEquivalentOver_symm hcp (e₅ h'))))

/-- **A complex of representations has one class** of sheaves on the classifying stack. -/
theorem IsRepresentationClass.unique {H : Type u} [CommRing H] [HopfAlgebra k H]
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) {M : ComoduleComplex k H}
    {c c' : SheafClasses Z} (h : IsRepresentationClass η M c) (h' : IsRepresentationClass η M c') :
    c = c' := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have : InnerFibration Z.proj := Z.2.innerFibration
  obtain ⟨s, x, hs, rfl, hx⟩ := h
  obtain ⟨s', x', hs', rfl, hx'⟩ := h'
  have e : AreNaturallyEquivalentOver (dgPoints.algebra Z) s s' :=
    (hs.areNaturallyEquivalentOver_iff hs').1 (CatTransfer.areNaturallyEquivalentOver_rfl _)
  refine sheafClass_eq_of_isResolvedLift hη hs (CatTransfer.areNaturallyEquivalentOver_trans hq hx
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq hx')
      (CatTransfer.areNaturallyEquivalentOver_symm hq
        (e.comp_of_comm (sectionMap Z x') (singlePosition k) (sectionMap_proj x')))))

end SatakeTheory

end
