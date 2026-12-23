import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BaseValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# The homology of pairings

A crystal `A` on the product of the affine Grassmannian `Gr` with a prestack `Z` pairs crystals on
`Gr` to crystals on `Z`.  The cohomology of the pairing on a smooth chart of `Z` is a homological
functor of crystals on `Gr`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isHomological_pairing`: the functor.
* `SatakeTheory.MainEquivalence.isZero_homology_of_pairing`: it vanishes where the pairing does.
-/

noncomputable section

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry LanglandsSpectral HopfAlgebra
  SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartModule)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Crystals with pairing zero** have no homology. -/
theorem isZero_homology_of_pairing {Z : ClassicalPrestack k} (z : Z.obj)
    [Algebra.Smooth k (Z.p.obj z)] {A : sheafColours ((framedChains k H 1).prod Z).deRham}
    {Ω : sheafColours ((framedChains k H 1).prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΩ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z)) A Ω)
    {G : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham) ⥤ AddCommGrpCat.{u}}
    {W : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham)}
    (hG : ∀ B : StableHomotopy (isStableCategory_qcoh Z.deRham),
      Nonempty (Ω.obj ((colourPullback (deRhamMap (prodFst _ Z))).obj
        ((toSheafColours _).obj W)) ≅ (toSheafColours _).obj B) →
      ∀ m : ℤ, IsZero (G.obj (W⟦m⟧)) ↔ IsZero ((chartModule z).obj (B⟦m⟧)))
    {Ψ : sheafColours ((framedChains k H 1).prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z))
      ((colourPullback (deRhamMap (prodFst _ Z))).obj ((toSheafColours _).obj W)) Ψ)
    (h : IsZero (Ψ.obj A)) (m : ℤ) : IsZero (G.obj (W⟦m⟧)) := by
  obtain ⟨e⟩ := hΨ.nonempty_obj_iso (A := A) (Ψ := Ω) (by rwa [colourPullback_id_obj])
  let J : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤ sheafColours Z.deRham :=
    toSheafColours Z.deRham
  have : J.IsEquivalence := Operators.isEquivalence_underlyingToColours (sheafTensor Z.deRham)
  let i := J.objObjPreimageIso (Ω.obj ((colourPullback (deRhamMap (prodFst _ Z))).obj
    ((toSheafColours _).obj W)))
  exact (hG _ ⟨i.symm⟩ m).2 ((shiftFunctor _ m ⋙ chartModule z).map_isZero
    (IsZero.of_full_of_faithful_of_isZero J _ (h.of_iso (i ≪≫ e.symm))))

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H)

include hH

/-- **The homology of a pairing** on a smooth chart is a homological functor. -/
theorem exists_isHomological_pairing {Z : ClassicalPrestack k} (z : Z.obj)
    [Algebra.Smooth k (Z.p.obj z)] {A : sheafColours ((framedChains k H 1).prod Z).deRham}
    {Ω : sheafColours ((framedChains k H 1).prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΩ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z)) A Ω) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham) ⥤ AddCommGrpCat.{u})
      (_ : G.IsHomological), ∀ (W : StableHomotopy (isStableCategory_qcoh _))
        (B : StableHomotopy (isStableCategory_qcoh Z.deRham)),
        Nonempty (Ω.obj ((colourPullback (deRhamMap (prodFst _ Z))).obj
          ((toSheafColours _).obj W)) ≅ (toSheafColours _).obj B) →
        ∀ m : ℤ, IsZero (G.obj (W⟦m⟧)) ↔ IsZero ((chartModule z).obj (B⟦m⟧)) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := hΩ.exists_preservesSmallColimits
    (isUniversallyLeftAdjointable_prodSnd hH Z)
  let D := isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham
  let f := deRhamMap (prodFst (framedChains k H 1) Z)
  let P : StableHomotopy D ⥤ StableHomotopy (isStableCategory_qcoh Z.deRham) :=
    StableHomotopy.map _ _ F
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := D)
    (hD := isStableCategory_qcoh Z.deRham) (F := F) hF
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (framedChains k H 1).deRham) (hD := D)
    (F := Prestack.underlyingPullback f)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  let U := forget₂ (ModuleCat (differentialOperators k (Z.p.obj z))) AddCommGrpCat.{u}
  have : (chartModule z ⋙ U).IsHomological :=
    ⟨fun T hT => ((chartModule z).map_distinguished_exact T hT).map U⟩
  refine ⟨(hoPull f ⋙ P) ⋙ chartModule z ⋙ U, inferInstance, fun W B ⟨i⟩ m => ?_⟩
  let J : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤ sheafColours Z.deRham :=
    toSheafColours Z.deRham
  have : J.IsEquivalence := Operators.isEquivalence_underlyingToColours (sheafTensor Z.deRham)
  let c := Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)
  have j : P.obj ((hoPull f).obj W) ≅ B :=
    J.preimageIso ((e.app ((hoPull f).obj W)).symm ≪≫ Ω.mapIso (c.symm.app W) ≪≫ i)
  let s : (hoPull f ⋙ P).obj (W⟦m⟧) ≅ B⟦m⟧ :=
    ((hoPull f ⋙ P).commShiftIso m).app W ≪≫ (shiftFunctor _ m).mapIso j
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ((chartModule z ⋙ U).mapIso s).isZero_iff.trans
    ⟨AddCommGrpCat.subsingleton_of_isZero, fun h => ?_⟩
  exact @AddCommGrpCat.isZero_of_subsingleton ((chartModule z ⋙ U).obj (B⟦m⟧)) h

end SatakeTheory.MainEquivalence

end
