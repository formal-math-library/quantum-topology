import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedKernels
import Canon.Lemmas.MainEquivalence.Kernels.PointPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedIntegrals

/-!
# Pairings with a kernel at a family of loops

A crystal on pairs of points of the affine Grassmannian is the kernel of a functor of crystals.  If
the first point is the class of a loop of a family, it is a crystal in the second one.  Its pairing
with a crystal `W` is the value at `W` of the functor, at these loops.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_withPoint_iso`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral HopfAlgebra AlgebraicGeometry
  SatakeTheory.OneLabel LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Y : ClassicalPrestack k}
  (v : LoopFamily H Y) {S : sheafColours (framedChains k H 2).deRham}
  {W : sheafColours (framedChains k H 1).deRham}
  {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  {F : sheafColours ((framedChains k H 1).prod Y).deRham ⥤ sheafColours Y.deRham}

include hH

/-- **Pairings with a kernel at a family of loops** are the values at these loops of the functor
with this kernel, also for products with a crystal on the parameters. -/
theorem HasKernel.nonempty_withPoint_iso
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(0 : Fin 2)])) S Φ)
    (hF : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Y))
      ((colourPullback (deRhamMap (prodFst _ Y))).obj W) F) (N : sheafColours Y.deRham) :
    Nonempty (F.obj ((colourPullback (deRhamMap (prodSnd _ Y))).obj N ⊗
      (colourPullback (deRhamMap v.withPoint)).obj S) ≅
        N ⊗ (colourPullback (deRhamMap v.point)).obj (Φ.obj W)) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have hm := isUniversallyLeftAdjointable_framedSnd hH Y
  have w₀ : deRhamMap v.withPoint ≫ deRhamMap (framedRestrict k H ![(0 : Fin 2)]) =
      deRhamMap (prodSnd _ Y) ≫ deRhamMap v.point := by
    rw [deRhamMap_comp_eq, deRhamMap_comp_eq, v.withPoint_comp_fst]
  have w₁ : deRhamMap v.withPoint ≫ deRhamMap (framedRestrict k H ![(1 : Fin 2)]) =
      deRhamMap (prodFst _ Y) ≫ 𝟙 _ := by
    rw [deRhamMap_comp_eq, v.withPoint_comp_snd, Category.comp_id]
  let K := (colourPullback (deRhamMap v.withPoint)).obj S
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (deRhamMap (prodFst _ Y)) hm K
  obtain ⟨p⟩ := hΦ.nonempty_iso_pullback hΨ
    (isUniversallyLeftAdjointable_framedRestrict hH _ (finSuccEquiv'_symm_comp_some 1) 0)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_framedRestrict _ (finSuccEquiv'_symm_comp_some 1)))
    (ClassicalPrestack.isPullback_points_deRhamMap v.isPullback_withPoint w₀) w₁ (Iso.refl _)
  obtain ⟨l⟩ := hF.nonempty_tensorLeft_iso hm (c := deRhamMap (prodSnd _ Y)) (c' := 𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm) N
  obtain ⟨ζ, hζ⟩ := hF
  obtain ⟨ξ, hξ⟩ := hΨ
  let i : (colourPullback (𝟙 _)).obj K ⊗ (colourPullback (deRhamMap (prodFst _ Y))).obj W ≅
      (colourPullback (deRhamMap (prodFst _ Y))).obj W ⊗ K :=
    whiskerRightIso (eqToIso (colourPullback_id_obj K)) _ ≪≫ β_ _ _
  obtain ⟨d, hd⟩ := (hζ K _).2 (i.hom ≫ ξ.app W)
  replace hd : ζ.app K ≫ _ = _ := hd
  have : IsIso d :=
    (hζ K).isIso_of_comp (hd ▸ (Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 (hξ W))
  exact ⟨l.app K ≪≫ (eqToIso (colourPullback_id_obj N) ⊗ᵢ (asIso d ≪≫
    Ψ.mapIso (eqToIso (colourPullback_id_obj W).symm) ≪≫ (p.app W).symm))⟩

end SatakeTheory.MainEquivalence

end
