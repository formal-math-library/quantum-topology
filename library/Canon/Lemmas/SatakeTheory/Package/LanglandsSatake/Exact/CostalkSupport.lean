import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SectionTriangle
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.GeneralAdjunctionHolonomic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicSupport

/-!
# Costalks outside the support

A module vanishing on an open restricts to zero there, so its costalks at the points of the open
are zero.

## Main results

* `LanglandsSatake.supportOutside_single_of_isZeroOn`
* `LanglandsSatake.isZero_holPull_of_isZeroOn`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace Opposite
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

section

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A module zero on the opens inside `W` restricts to zero on `W`. -/
theorem isZero_restrictModules_of_isZeroOn {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {W : X.left.Opens} (h : IsZeroOn M W) :
    IsZero ((restrictModules W (differentialOperatorSheaf X)).obj M) := by
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => ?_)
  refine @Subsingleton.elim _ (h ((openImage W).obj V.unop) ?_) _ _
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- A module restricting to zero on an open vanishes on it. -/
theorem isZeroOn_of_isZero_restrictModules {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {W : X.left.Opens}
    (h : IsZero ((restrictModules W (differentialOperatorSheaf X)).obj M)) : IsZeroOn M W := by
  intro V hV
  let V' : Opens ((Opens.toTopCat X.left.toTopCat).obj W) :=
    (Opens.map (Opens.inclusion' W)).obj V
  have hV' : (openImage W).obj V' = V := TopologicalSpace.Opens.ext <|
    Set.image_preimage_eq_of_subset fun p hp => ⟨⟨p, hV hp⟩, rfl⟩
  rw [← hV']
  refine subsingleton_of_forall_eq 0 fun s => ?_
  exact congrArg (fun g : (restrictModules W (differentialOperatorSheaf X)).obj M ⟶ _ =>
    (g.val.app (Opposite.op V')).hom s) (h.eq_of_src (𝟙 _) 0)

/-- A module zero on an open, in degree zero, vanishes there as a complex. -/
theorem supportOutside_single_of_isZeroOn
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {W : X.left.Opens}
    [HasDerivedCategory.{w'}
      (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X)))]
    (h : IsZeroOn M W) :
    supportOutside W (differentialOperatorSheaf X)
      ((DerivedCategory.singleFunctor _ 0).obj M) :=
  ((DerivedCategory.singleFunctor _ 0).map_isZero (isZero_restrictModules_of_isZeroOn h)).of_iso
    (((restrictModules W (differentialOperatorSheaf X)).mapDerivedCategorySingleFunctor 0).app M)

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X : SmoothVariety k}

omit [IsAlgClosed k] in
/-- **Costalks vanish outside the support.** -/
theorem isZero_holPull_of_isZeroOn {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (K : Hol.{w} X) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    {W : X.obj.left.Opens} (h : IsZeroOn M W) (x : point ⟶ X) (hx : pointImage x ∈ W) :
    IsZero ((P.holPull x).obj K) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X.obj)))
  obtain ⟨x', hx'⟩ := exists_lift_openInclusion x hx
  obtain ⟨c⟩ := (P.nonempty_holPullComp x' (openInclusion X W)).map fun a => a.app K
  subst hx'
  refine IsZero.of_iso ((P.holPull x').map_isZero ?_) c.symm
  exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff X W K.property).2
      ((supportOutside W _).prop_of_iso e.symm (supportOutside_single_of_isZeroOn h)))

end SatakePackage.LanglandsSatake
