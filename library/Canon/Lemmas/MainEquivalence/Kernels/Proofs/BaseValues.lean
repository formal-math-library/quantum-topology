import Canon.Lemmas.MainEquivalence.Kernels.BasePoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Colimits
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedKernels

/-!
# Functors with kernels at the base point

A sheaf `S` on pairs of points of the affine Grassmannian `Gr` gives a functor of sheaves on
`Gr × Z`, for a prestack `Z` of parameters.  Its value at the base point of `Gr` is the pairing with
the fibre of `S` there.

## Main results

* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_prodSnd`: pairings exist.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_baseSection_iso`: the value at the base point.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral HopfAlgebra SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Forgetting the first of two points of the affine Grassmannian, with parameters. -/
theorem leftFibrations_timesMap_last (Z : ClassicalPrestack k) : SSet.leftFibrations
    (Prestack.Hom.points (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))) :=
  ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_timesMap
    (leftFibrations_framedRestrict _ finSuccEquiv_symm_comp_some) Z)

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H)

include hH

/-- Forgetting the first of two points of the affine Grassmannian, with parameters, has universal
left adjoints. -/
theorem isUniversallyLeftAdjointable_timesMap_last (Z : ClassicalPrestack k) :
    IsUniversallyLeftAdjointable (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z)) :=
  isUniversallyLeftAdjointable_timesMap
    (isUniversallyLeftAdjointable_framedRestrict hH _ finSuccEquiv_symm_comp_some 0)
    (leftFibrations_framedRestrict _ finSuccEquiv_symm_comp_some) Z

/-- **Forgetting a point** of the affine Grassmannian, with parameters, has universal left
adjoints. -/
theorem isUniversallyLeftAdjointable_prodSnd (Z : ClassicalPrestack k) :
    IsUniversallyLeftAdjointable (deRhamMap (prodSnd (framedChains k H 1) Z)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_timesMap_last hH Z).of_isPullback
    (leftFibrations_timesMap_last Z) (isPullback_deRhamMap_pairWithBase Z)

/-- **The value at the base point** of a functor with a kernel `S`, at a sheaf `A`, is a functor of
the fibre of `S` there, with `A` as its kernel. -/
theorem HasKernel.nonempty_baseSection_iso {Z : ClassicalPrestack k}
    {S : sheafColours (framedChains k H 2).deRham}
    {Φ : sheafColours ((framedChains k H 1).prod Z).deRham ⥤
      sheafColours ((framedChains k H 1).prod Z).deRham}
    (hΦ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z))
      (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))
      ((colourPullback (deRhamMap (prodFst _ Z))).obj S) Φ)
    {A : sheafColours ((framedChains k H 1).prod Z).deRham}
    {Ω : sheafColours ((framedChains k H 1).prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΩ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z)) A Ω) :
    Nonempty ((colourPullback (deRhamMap (baseSection k H Z))).obj (Φ.obj A) ≅
      Ω.obj ((colourPullback (deRhamMap (prodFst _ Z))).obj
        ((colourPullback (deRhamMap (pairWithBase k H))).obj S))) := by
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (𝟙 _) (isUniversallyLeftAdjointable_prodSnd hH Z)
    ((colourPullback (deRhamMap (timesMap (pairWithBase k H) Z))).obj
      ((colourPullback (deRhamMap (prodFst _ Z))).obj S))
  obtain ⟨i⟩ := hΦ.nonempty_iso_pullback hΨ (isUniversallyLeftAdjointable_timesMap_last hH Z)
    (leftFibrations_timesMap_last Z) (x := 𝟙 _) (isPullback_deRhamMap_pairWithBase Z)
    ((deRhamMap_pairWithBase_first Z).trans (Category.comp_id _).symm) (Iso.refl _)
  obtain ⟨j⟩ := hΨ.nonempty_obj_iso (A := A) (by rwa [colourPullback_id_obj])
  exact ⟨i.app A ≪≫ Ψ.mapIso (eqToIso (colourPullback_id_obj A)) ≪≫ j ≪≫
    Ω.mapIso (eqToIso (colourPullback_obj_eq (deRhamMap_timesMap _ Z) S))⟩

end SatakeTheory.MainEquivalence

end
