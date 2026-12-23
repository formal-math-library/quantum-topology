import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.FaithfulPullback

/-!
# Crystals on the tuples among the sheaves on the spread prestack

For the classifying stack of a connected reductive group, pullback from the tuples of points to the
spread prestack is fully faithful: by the projection formula, pushforward of pullbacks keeps the
supports of sheaves.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_fullyFaithful_reductive`.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry InfinityCat.Operators
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}

/-- **Pullback to the spread prestack of a reductive group** is fully faithful. -/
theorem nonempty_fullyFaithful_reductive (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B)) {J : Type u}
    [Finite J] [Nonempty J] : Nonempty (sheafPullback (spreadProj X B J)).FullyFaithful := by
  have := Fintype.ofFinite J
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨-, w, -⟩ := LanglandsTheory.exists_trivialLocalSystem X η
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨_, ⟨a⟩⟩ := exists_pushforward_spreadProj (X := X) (J := J) hη hH hq
  have : (sheafPullback (spreadProj X B J)).IsLeftAdjoint :=
    a.homotopyCategoryAdjunction.isLeftAdjoint
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback (spreadProj X B J))
  have hs : (prod.lift (toPoint _ ≫ w) (𝟙 _) ≫ restrictToTuple X B J) ≫ spreadProj X B J = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg _ (restrictToTuple_comp_spreadProj X B J)).trans
      (prod.lift_snd _ _))
  let κ : toSheafColours (tuplesDeRham X J) ⋙
      LanglandsSpectral.colourPullback (spreadProj X B J) ≅
        sheafPullback (spreadProj X B J) ⋙ toSheafColours (spreadPrestack X B J) :=
    underlyingToColoursIso (Prestack.isSymmetricMonoidalFunctor_pullback hq _)
  have : ∀ Y : Prestack k, (toSheafColours Y).IsEquivalence := fun Y =>
    isEquivalence_underlyingToColours _
  have := isLeftAdjoint_of_transport adj κ
  let adj' := Adjunction.ofIsLeftAdjoint (LanglandsSpectral.colourPullback (spreadProj X B J))
  have h := isIso_unit_spreadProj hη.2.1 (splitsInvariants_classifyingStack hH hη) hs adj
    fun r N hN => by
      obtain ⟨φ, -⟩ := exists_iso_of_universal_counit adj' _
        (bijective_transport_counit adj κ ((sheafPullback (spreadProj X B J)).obj N))
      have := isIso_projectionMapRight_reductive hη hH hL adj' (𝟙_ _) ((toSheafColours _).obj N)
      refine (isZero_sheafPullback_subprestackMap_iff (subprestack.preimage_closed
        (cutOut_constantOn r).deRhamSet_open_closed _) _).1 (isZero_sheafPullback_tensor _ _
          (φ ≪≫ (Functor.mapIso _ ((λ_ _) ≪≫ κ.app N)).symm ≪≫
            (asIso (adj'.projectionMapRight (𝟙_ _) ((toSheafColours _).obj N))).symm)
          ((isZero_sheafPullback_subprestackMap_iff _ N).2 hN))
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact ⟨adj.fullyFaithfulLOfIsIsoUnit⟩

end SatakeTheory.CoarseFunctor
