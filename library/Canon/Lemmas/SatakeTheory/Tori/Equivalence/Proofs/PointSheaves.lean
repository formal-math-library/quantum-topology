import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.DerivedPointTriangle
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TestPushforwards

/-!
# Sheaves at points

The pushforward of the ground field along a rational point of a perfect stack is one of the
pushforwards from smooth algebras that generate the sheaves on it.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.2.

## Main results

* `SatakeTheory.Tori.isEquivalence_toPoint_ground`: the spectrum of the ground ring is the point.
* `SatakeTheory.Tori.exists_pointSheaf`: the sheaf at a point.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityFoundations
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open MonoidalCategory InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra hasShiftColours

/-- **The spectrum of the ground ring is the point.** -/
theorem isEquivalence_toPoint_ground (k : Type u) [CommRing k] :
    InfinityCat.IsEquivalence (Hom.points (toPoint (Prestack.Spec
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)))))) := by
  have := animatedAlgebras.quasicategory k
  exact SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Prestack.Spec _).2
    (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _) _
    ((Category.comp_id _).trans rfl) (AffineOpenPoints.isStronglyInitial_identityPoint _)
    ((congrArg IsStronglyInitial (Prestack.Spec.proj_identityPoint _)).mpr
      (isStronglyInitial_ofAlgebraFunctor_ground k))

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The sheaf at a point** of a perfect stack is the pushforward from the ground field. -/
theorem exists_pointSheaf {Y : Prestack k} (hY : IsPerfectArtinStack Y) (w : point k ⟶ Y) :
    ∃ (f : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) ⟶ Y)
      (S : ColoursQCoh hq _ ⥤ ColoursQCoh hq Y) (_ : pullbackColourMap hq f ⊣ S)
      (y : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
      (θ : (hoPullback w).obj (hoObj y) ⟶ Tori.unitSheaf (point k)),
      Nonempty ((hoToColours hq _).obj (hoObj y) ≅ (S.obj (𝟙_ _))⟦(0 : ℤ)⟧) ∧
      ∀ N, Function.Bijective fun φ : N ⟶ hoObj y => (hoPullback w).map φ ≫ θ := by
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  let t := toPoint (Prestack.Spec A)
  have hQ := fun Z : Prestack k => quasicategory_qcoh Z
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have ht : (hoPullback t).IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_of_isEquivalence t (isEquivalence_toPoint_ground k))
  -- the pushforward
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange (t ≫ w) (hQ _) (hQ _)
    (isPerfectArtinStack_spec A) hY
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq Y)
    (D := qcohMonoidal hq (Prestack.Spec A)) (isSymMonFunctor_pullback hq (t ≫ w)) adj
  let adjS := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (t ≫ w))
  have : (hoToColours hq Y).IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := hoToColours hq Y)
    ((pullbackColourMap hq (t ≫ w)).rightAdjoint.obj (𝟙_ _)⟦(0 : ℤ)⟧)
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨v, hv, hu⟩ := exists_couniversal_of_colours adjS e
  rw [hoPullback_comp] at hu
  obtain ⟨u, hu⟩ := hu
  -- its couniversal morphism comes from the point
  let _ : HasShift (hoFunctor.obj (QCoh (Prestack.Spec A) : SSet.{u + 1})) ℤ := hasShift_hoQCoh hq _
  obtain ⟨i⟩ := (isShift_iff (suspensionHoQCoh hq (Prestack.Spec A))
    (isStableCategory_underlyingSSet_qcohMonoidal hq _) 0 _ _).1 hv
  let i' : (hoPullback t).obj (Tori.unitSheaf (point k)) ≅ hoObj v :=
    eqToIso (hoPullback_obj_unitSheaf t) ≪≫ ((shiftFunctorZero _ ℤ).app _).symm ≪≫ i
  obtain ⟨θ, hθ⟩ := (hoPullback t).map_surjective (u ≫ i'.inv)
  have h : (hoPullback t).map θ ≫ i'.hom = u := by
    rw [hθ, Category.assoc, i'.inv_hom_id, Category.comp_id]
  refine ⟨t ≫ w, _, adjS, y, θ, ⟨e⟩, fun N => ?_⟩
  have hb : Function.Bijective fun ψ : (hoPullback w).obj N ⟶ Tori.unitSheaf (point k) =>
      (hoPullback t).map ψ ≫ i'.hom :=
    i'.homToEquiv.bijective.comp ⟨(hoPullback t).map_injective, (hoPullback t).map_surjective⟩
  refine (Function.Bijective.of_comp_iff' hb _).1 ((congrArg Function.Bijective
    (funext fun φ => ?_)).mp (hu N))
  exact ((congrArg (· ≫ i'.hom) ((hoPullback t).map_comp _ θ)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))).symm

end SatakeTheory.Tori

end
