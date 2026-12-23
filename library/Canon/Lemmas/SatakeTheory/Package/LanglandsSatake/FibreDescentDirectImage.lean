import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.DirectImageSmoothLowest
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.FibreDescent

/-!
# Descent along a connected smooth affine family by the direct image

For the projection `p : Z → X` from the product with the spectrum of a smooth domain `K` with a
rational point, of relative dimension `d`, a quasi-coherent D-module is the cohomology in degree
`-d` of the direct image of its inverse image, naturally; so the inverse image is fully faithful on
quasi-coherent D-modules.

## Main results

* `LanglandsSatake.bijective_map_transferPullback`
* `LanglandsSatake.nonempty_lowest_directImage_transferPullback_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory ClassicalLanglands

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (p : Z ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d p.left]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : Z.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback p.left q X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include d ε q hq in
/-- **The inverse image along the projection from a connected smooth affine family is fully
faithful into the inverse images of quasi-coherent modules.** -/
theorem bijective_map_transferPullback
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    Function.Bijective fun g : N ⟶ M => (transferBimodule p).sheafTensorOnSheaves.map g := by
  have gen : ∀ {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}
      {G : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf X)} (adj : F ⊣ G),
      IsIso (adj.unit.app M) → Function.Bijective fun g : N ⟶ M => F.map g := fun {F G} adj _ => by
    have h : (fun g : N ⟶ M => F.map g) =
        fun g => (adj.homEquiv _ _).symm (g ≫ adj.unit.app M) :=
      funext fun g => by simp [Adjunction.homEquiv_counit]
    rw [h]
    exact (adj.homEquiv _ _).symm.bijective.comp (asIso (adj.unit.app M)).homToEquiv.bijective
  exact gen _ (isIso_unit_app_of_isPullback p ε q hq hM d)

variable [IsAlgClosed k]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

include ε q hq in
/-- **A quasi-coherent module is the lowest cohomology of the direct image of its inverse
image**, naturally. -/
theorem nonempty_lowest_directImage_transferPullback_iso :
    Nonempty ((isQuasicoherentDModule X).ι ⋙ (transferBimodule p).sheafTensorOnSheaves ⋙
      singleFunctor _ 0 ⋙ directImage p ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) (-(d : ℤ)) ≅
      (isQuasicoherentDModule X).ι) := by
  obtain ⟨e⟩ := nonempty_lowest_directImage_iso p d
  let η := Functor.whiskerLeft (isQuasicoherentDModule X).ι
    (transferBimodule p).sheafTensorAdjunction.unit
  have : IsIso η := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ η fun M => ?_
    exact isIso_unit_app_of_isPullback p ε q hq M.property d
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ e) ≪≫ (asIso η).symm ≪≫
    Functor.rightUnitor _⟩

end SatakePackage.LanglandsSatake

end
