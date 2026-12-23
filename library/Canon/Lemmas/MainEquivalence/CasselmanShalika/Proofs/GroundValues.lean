import Canon.Lemmas.MainEquivalence.CasselmanShalika.GroundPairs
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ConvolutionFunctors
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedKernels

/-!
# Values at a loop of functors with kernels

A kernel on pairs of points of the affine Grassmannian gives functors of crystals.  The value of
such a functor at a loop over the ground field is the pairing with the kernel at this loop.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.exists_loopValue_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral HopfAlgebra
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap toFinal)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The value at a loop of a functor with a kernel** is the pairing with the kernel at this
loop. -/
theorem HasKernel.exists_loopValue_iso (hH : IsReductive k H) {i : Fin 2}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    {K : sheafColours (framedChains k H 2).deRham}
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![i])) (deRhamMap (framedRestrict k H ![i.rev]))
      K Φ) (g : LoopGroup k H (CommAlgCat.of k k)) :
    ∃ Ψ, HasKernel (𝟙 _) (deRhamMap (toFinal _))
        ((colourPullback (deRhamMap (groundPair g i))).obj K) Ψ ∧
      ∀ W, Nonempty (loopValue (Φ.obj W) g ≅ Ψ.obj W) := by
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (𝟙 _) (isUniversallyLeftAdjointable_toFinal hH)
    ((colourPullback (deRhamMap (groundPair g i))).obj K)
  have w : deRhamMap (groundPair g i) ≫ deRhamMap (framedRestrict k H ![i.rev]) =
      deRhamMap (toFinal _) ≫ deRhamMap (LoopFamily.ofGround g).point := by
    rw [LanglandsTheory.deRhamMap_comp_eq, LanglandsTheory.deRhamMap_comp_eq,
      groundPair_framedRestrict_rev]
  have w' : deRhamMap (groundPair g i) ≫ deRhamMap (framedRestrict k H ![i]) = 𝟙 _ ≫ 𝟙 _ := by
    rw [LanglandsTheory.deRhamMap_comp_eq, groundPair_framedRestrict_self, Category.comp_id]
    rfl
  obtain ⟨j⟩ := hΦ.nonempty_iso_pullback hΨ (isUniversallyLeftAdjointable_framedRestrict_rev hH i)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_framedRestrict (k := k) (H := H) _ (finSuccEquiv'_symm_comp_some i)))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_groundPair g i) w) w' (Iso.refl _)
  exact ⟨Ψ, hΨ, fun W => ⟨j.app W ≪≫ Ψ.mapIso (eqToIso (colourPullback_id_obj W))⟩⟩

end SatakeTheory.MainEquivalence

end
