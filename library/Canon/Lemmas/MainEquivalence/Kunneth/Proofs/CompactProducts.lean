import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CoverCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ConstantSheaves
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.DetectedUnit

/-!
# The Künneth formula for sheaves

Let `T` be a prestack with a perfect cover and universal left adjoints to pullback from the point,
and let a compact sheaf `U` on `T` map to a sheaf `N` in degree zero only.  The maps between the
exterior products of `U` with a compact sheaf on any prestack `W` and of `N` with a sheaf on `W` are
sums of exterior products in one way, and the maps from `U` to `N` that occur do not depend on `W`.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `MainEquivalence.exists_scalars_unit`: endomorphisms of the structure sheaf of the point.
* `MainEquivalence.exists_bijective_exteriorSum`: the Künneth formula.
-/

universe u

open CategoryTheory Function MonoidalCategory InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh in
variable (hm) in
/-- The unit over the point has the ground field as endomorphisms and no maps to its other
shifts. -/
theorem exists_scalars_unit :
    (∃ ρ : k →+* End (𝟙_ (ColoursQCoh hm (point k))), Bijective ρ) ∧
      MapsInDegreeZero (𝟙_ (ColoursQCoh hm (point k))) (𝟙_ _) := by
  obtain ⟨O, hO, _, ⟨ρ, hρ⟩, -, -, hsh⟩ := exists_scalars_structureSheaf_point hm
  let E := hoToColours hm (point k)
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm (point k))
  let : E.CommShift ℤ := (chosenColours hm (point k)).commShift
  have : E.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := hO ▸ nonempty_objColour_iso_unit
    (C := qcohMonoidal hm (point k)) ((isUnitVertex_structureSheaf (point k)).isUnitObject
      (isSymmetricMonoidal_qcohProj hm (point k)))
  have hE := Functor.FullyFaithful.ofFullyFaithful E
  obtain ⟨σ, hσ⟩ := Tori.exists_ringHom_map E e ρ
  refine ⟨⟨σ, (congrArg Bijective (funext hσ)).mpr
    ((e.homCongr e).bijective.comp ((hE.map_bijective O O).comp hρ))⟩, fun n hn f => ?_⟩
  let i : E.obj (O⟦n⟧) ≅ (𝟙_ _)⟦n⟧ := (E.commShiftIso n).app O ≪≫ (shiftFunctor _ n).mapIso e
  have h : hE.preimage (e.hom ≫ f ≫ i.inv) = 0 :=
    (cancel_epi ((shiftFunctorZero _ ℤ).hom.app O)).1
      ((hsh 0 n (Ne.symm hn) _).trans Limits.comp_zero.symm)
  have h' := congrArg E.map h
  rw [hE.map_preimage, E.map_zero] at h'
  rw [← cancel_epi e.hom, ← cancel_mono i.inv, Category.assoc, h']
  simp

/-- **Künneth formula**: if a compact sheaf `U` on a prestack `T` with a perfect cover maps to `N`
in degree zero only, maps between exterior products of `U` with compact sheaves and of `N` are sums
of exterior products in one way. -/
theorem exists_bijective_exteriorSum {Y T : Prestack k} {q : Y ⟶ T} (hq : IsPerfectCover q)
    (hT : IsUniversallyLeftAdjointable (toPoint T)) {U N : ColoursQCoh hm T}
    (hU : factorsFiniteSums.{u} _ U) (hUN : MapsInDegreeZero U N) :
    ∃ (I : Type (u + 1)) (f : I → (U ⟶ N)), ∀ {W Z : Prestack k}
      [LocallySmall.{u} (ColoursQCoh hm W)] {w : Z ⟶ W} {p : Z ⟶ T}, IsIso (prod.lift w p) →
        ∀ K : ColoursQCoh hm W, factorsFiniteSums.{u} _ K → ∀ L, Bijective (imageSum
          (pullbackColourMap hm w ⋙ tensorLeft ((pullbackColourMap hm p).obj N))
            (fun i => (pullbackColourMap hm p).map (f i) ▷ (pullbackColourMap hm w).obj K) L) := by
  obtain ⟨⟨ρ, hρ⟩, hsh⟩ := exists_scalars_unit hm
  let S := pullbackColourMap hm (toPoint T)
  have hO : factorsFiniteSums.{u} _ (𝟙_ (ColoursQCoh hm (point k))) :=
    factorsFiniteSums_of_exactPairing (isPerfectArtinStack_pointPrestack k) (𝟙_ _) (𝟙_ _)
  have hN : MapsInDegreeZero U ((S ⋙ tensorLeft N).obj (𝟙_ _)) := fun n hn g => by
    let e : N ⊗ S.obj (𝟙_ _) ≅ N := whiskerLeftIso N (Functor.Monoidal.εIso S).symm ≪≫ ρ_ N
    exact (cancel_mono ((shiftFunctor _ n).map e.hom)).1
      ((hUN n hn _).trans Limits.zero_comp.symm)
  obtain ⟨I, f, hf⟩ := exists_bijective_imageSum (Θ := S ⋙ tensorLeft N) hρ hO hU hsh hN
    exists_isColimit_unitShifts
  refine ⟨I, fun i => f i ≫ N ◁ Functor.OplaxMonoidal.η S ≫ (ρ_ N).hom,
    fun {W Z _ w p} hZ K hK L => ?_⟩
  obtain ⟨e, he⟩ := exists_exchange_point (hm := hm) hT hZ
  have := isLeftAdjoint_pullback_tensorRight (toPoint W) K
  let adj := Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint W) ⋙ tensorRight K)
  have hθ (V) : Bijective fun φ : V ⟶ _ =>
      (pullbackColourMap hm (toPoint W)).map φ ▷ K ≫ adj.counit.app L :=
    (congrArg Bijective (funext fun φ => adj.homEquiv_counit _ _ φ)).mp
      (adj.homEquiv V L).symm.bijective
  exact bijective_exteriorSum e (hf _) (hθ _)
    (bijective_tensorArrow_of_isPerfectCover hq hZ hK (he hθ) N U)

end MainEquivalence
