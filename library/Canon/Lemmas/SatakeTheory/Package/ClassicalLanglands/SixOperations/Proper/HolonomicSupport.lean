import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualityHolonomic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BaseChangeClosedInputs.Vanishing

/-!
# The left adjoint to a support in the family of holonomic complexes

Among holonomic complexes on a smooth variety, those killed by the extraordinary inverse image to
an open subscheme are those vanishing on it; with biduality their inclusion has a left adjoint.

## Main results

* `ClassicalLanglands.ProperComparison.isZero_shriekPullback_openInclusion_iff`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.exists_holSupport_leftAdjoint`
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace

noncomputable section

namespace SatakePackage.ClassicalLanglands.ProperComparison

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- `f^!` to an open subscheme kills exactly the holonomic complexes vanishing on it. -/
theorem isZero_shriekPullback_openInclusion_iff (X : SmoothVariety k) (U : X.obj.left.Opens)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj)))]
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    (hM : holonomicComplexes X.obj M) :
    IsZero ((shriekPullback (openInclusion X U).hom).obj M) ↔
      supportOutside U (differentialOperatorSheaf X.obj) M := by
  let j := (openInclusion X U).hom
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  let U' : Opens X.obj.left.toTopCat := U
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U' (differentialOperatorSheaf X.obj))) := by assumption
  refine ⟨fun h => ?_, fun h =>
    isZero_shriekPullback_of_isZero_restrict j (V := U') (fun x => x.2) h⟩
  obtain ⟨⟨-, b, hb⟩, -⟩ := hM
  suffices key : ∀ (V : X.obj.left.Opens) [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X.obj)))],
      j.left.opensRange = V → supportOutside V (differentialOperatorSheaf X.obj) M from
    key U U.opensRange_ι
  intro V _ hV
  subst hV
  exact isZero_restrict_of_isZero_shriekPullback j b hb h

namespace HolonomicPreservation

variable (P : HolonomicPreservation.{w} k)

/-- With biduality, the inclusion of the holonomic complexes vanishing on an open has a left
adjoint. -/
theorem exists_holSupport_leftAdjoint
    (biduality : ∀ X : SmoothVariety k, 𝟭 (Hol.{w} X) ≅ (P.holDual X).rightOp ⋙ P.holDual X)
    (X : SmoothVariety k) (U : X.obj.left.Opens) :
    ∃ L : Hol.{w} X ⥤ (P.holPull (openInclusion X U)).kernel.FullSubcategory,
      Nonempty (L ⊣ (P.holPull (openInclusion X U)).kernel.ι) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj)))
  have := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : AlgebraicGeometry.IsNoetherian X.obj.left := {}
  have : X.obj.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.obj.hom]
    infer_instance⟩
  have he : (P.holPull (openInclusion X U)).kernel =
      (supportOutside U (differentialOperatorSheaf X.obj)).inverseImage
        (holonomicComplexes X.obj).ι := by
    ext M
    exact ⟨fun h => (isZero_shriekPullback_openInclusion_iff X U M.property).1
        ((holonomicComplexes _).ι.map_isZero h),
      fun h => IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        ((isZero_shriekPullback_openInclusion_iff X U M.property).2 h)⟩
  rw [he]
  exact exists_leftAdjoint_supportOutside_holonomic U
    (TopologicalSpace.NoetherianSpace.isCompact (U : Set X.obj.left)) (P.holDual X)
    (fun _ => ⟨Iso.refl _⟩) (biduality X)

end HolonomicPreservation

end SatakePackage.ClassicalLanglands.ProperComparison
