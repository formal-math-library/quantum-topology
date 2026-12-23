import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.TrivialCoaction
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.SheafSections
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RestrictedModules
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLifts
import Canon.Lemmas.SatakeTheory.Unique.SingleFamilies

/-!
# The classes of sheaves of representations

A complex of representations of an affine group scheme `G` has a family of modules over the
resolutions of the trivial torsors.  A class of sheaves on a prestack under the classifying prestack
of `G` is that of the complex if its sheaf has this family at dg points lifting the trivial torsors.
Classes of representations are compatible with homomorphisms of groups.

## Main definitions

* `SatakeTheory.IsRepresentationClass η M c`: the class `c` is that of `M`.

## Main results

* `SatakeTheory.IsRepresentationClass.pullbackClass`: pullback along an induced map is restriction.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Frame DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  LanglandsSpectral.LineBundleMaps

namespace SatakeTheory

section Section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The modules of the sheaf of a family. -/
theorem sectionMap_sectionSheaf (h : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k)
    (hh : h ≫ familiesProj k = dgPoints.algebra Y) :
    sectionMap Y (sectionSheaf h hh) = h ≫ moduleValue k := by
  let t := stdSimplex.isTerminalObj₀.from (dgPoints Y : SSet.{u + 1})
  have e : lift (𝟙 _) (SSet.const (sectionSheaf h hh)) =
      lift (𝟙 _) t ≫ (dgPoints Y : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm (sectionSheaf h hh) := by
    rw [lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, comp_const]
  rw [sectionMap_eq_qcohFamily, e, Category.assoc, whiskerLeft_sectionSheaf, lift_fst_assoc,
    Category.id_comp]

/-- The modules of a sheaf lie over the algebras. -/
theorem sectionMap_proj (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sectionMap Y x ≫ moduleFamilyProj k = dgPoints.algebra Y ≫ singlePosition k := by
  obtain ⟨h, hh, rfl⟩ := exists_sectionSheaf_eq x
  rw [sectionMap_sectionSheaf, Category.assoc, moduleValue_proj, ← Category.assoc, hh]

/-- The modules of a pullback. -/
theorem sectionMap_pullback {Y' : Prestack k} (f : Y' ⟶ Y) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sectionMap Y' ((underlyingPullback f).app _ x) = dgPointsMap f ≫ sectionMap Y x := by
  obtain ⟨h, hh, rfl⟩ := exists_sectionSheaf_eq x
  rw [underlyingPullback_sectionSheaf, sectionMap_sectionSheaf, sectionMap_sectionSheaf,
    Category.assoc]

/-- Sheaves of one class have equivalent modules. -/
theorem areNaturallyEquivalentOver_sectionMap {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x = sheafClass y) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (sectionMap Y x) (sectionMap Y y) := by
  have := innerFibration_moduleFamilyProj k
  obtain ⟨a, ha, rfl⟩ := exists_sectionSheaf_eq x
  obtain ⟨b, hb, rfl⟩ := exists_sectionSheaf_eq y
  rw [sectionMap_sectionSheaf, sectionMap_sectionSheaf]
  exact (areNaturallyEquivalentOver_of_sheafClass_eq h).comp_of_comm (moduleValue k)
    (singlePosition k) moduleValue_proj

/-- Sheaves with equivalent modules have one class. -/
theorem sheafClass_eq_of_sectionMap {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (sectionMap Y x) (sectionMap Y y)) :
    sheafClass x = sheafClass y := by
  obtain ⟨a, ha, rfl⟩ := exists_sectionSheaf_eq x
  obtain ⟨b, hb, rfl⟩ := exists_sectionSheaf_eq y
  rw [sectionMap_sectionSheaf, sectionMap_sectionSheaf] at h
  exact sheafClass_sectionSheaf_eq (areNaturallyEquivalentOver_of_moduleValue h)

end Section

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {Z Z' : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {η' : classifyingPoints k H' ⟶ Z'.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- A class of sheaves on a prestack under the classifying prestack of a group *is that of* a
complex of representations if its sheaf has the family of modules of the complex at dg points
lifting the trivial torsors. -/
def IsRepresentationClass (η : classifyingPoints k H ⟶ Z.obj) (M : ComoduleComplex k H)
    (c : SheafClasses Z) : Prop :=
  ∃ (s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}))
    (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌), IsResolvedLift (nerveMap (toBase k H)) η.left s ∧
      sheafClass x = c ∧ AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap Z x)
        (torsorModules (ComoduleTuple.single M))

/-- **Pullback of the class of a complex along an induced map** is the class of its restriction. -/
theorem IsRepresentationClass.pullbackClass {π : H →ₐc[k] H'} {f : Z' ⟶ Z}
    (hf : IsInducedClassifyingMap π η' η f) {M : ComoduleComplex k H} {c : SheafClasses Z}
    (h : IsRepresentationClass η M c) :
    IsRepresentationClass η' (M.restrict π) (pullbackClass f c) := by
  have := innerFibration_moduleFamilyProj k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  obtain ⟨s, x, hs, rfl, hx⟩ := h
  obtain ⟨s', hs'⟩ : ∃ s' : nerve (TrivialTorsors k H') ⟶ (dgPoints Z' : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H')) η'.left s' := exists_isResolvedLift (Over.w η')
  refine ⟨s', (underlyingPullback f).app _ x, hs', (pullbackClass_sheafClass f x).symm, ?_⟩
  have e : AreNaturallyEquivalentOver (dgPoints.algebra Z) (s' ≫ dgPointsMap f)
      (nerveMap (torsorsAlong π) ≫ s) :=
    ((hs'.comp_right f).areNaturallyEquivalentOver_iff
      (hs.comp_left (nerveMap (torsorsAlong π)))).1 hf
  rw [sectionMap_pullback, ← Category.assoc]
  refine CatTransfer.areNaturallyEquivalentOver_trans hq (e.comp_of_comm (sectionMap Z x)
    (singlePosition k) (sectionMap_proj x)) ?_
  rw [Category.assoc]
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ hx)
    (areNaturallyEquivalentOver_torsorModules π (ComoduleTuple.single M))

end SatakeTheory

end
