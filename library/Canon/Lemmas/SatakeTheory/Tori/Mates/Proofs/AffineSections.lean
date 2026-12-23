import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantPullback
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.AffineDetermined

/-!
# Pushforwards of structure sheaves of affine schemes

## Main results

* `SatakeTheory.subsingleton_unit_shift_hom_unit`
* `SatakeTheory.subsingleton_unit_shift_hom_pushforward`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsSpectral.RankOne
  LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {U W : Prestack k}

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh hasShiftColours
  commShiftPullback

/-- **Functions on an affine scheme are in degree zero.** -/
theorem subsingleton_unit_shift_hom_unit {z : U.points _⦋0⦌} (hz : IsStronglyInitial z)
    {A : CommAlgCat.{u} k} (hA : U.proj.app _ z =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
    {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((𝟙_ (ColoursQCoh hq U))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hq U)) := by
  obtain ⟨a, ha, haA⟩ := Tori.exists_dgPoint_of_isStronglyInitial hz hA
  let E := hoToColours hq U
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq U)
  let : E.CommShift ℤ := (chosenColours hq U).commShift
  let O : hoFunctor.obj (underlyingSSet (qcohMonoidal hq U)) := hoObj (structureSheaf U)
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := nonempty_objColour_iso_unit
    (C := qcohMonoidal hq U) ((isUnitVertex_structureSheaf U).isUnitObject
      (isSymmetricMonoidal_qcohProj hq U))
  have hO : Subsingleton (O⟦n⟧ ⟶ O⟦(0 : ℤ)⟧) := by
    let i₁ : HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ := hasShift_hoQCoh hq U
    let i₂ : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) := preadditive_hoQCoh hq U
    have i₃ := additive_shift_hoQCoh hq U
    have hU : HasUnitValue haA (hoObj (structureSheaf U)) :=
      ⟨eqToIso (congrArg SSet.hoObj (pointValue_structureSheaf haA)) ≪≫ unitShiftZeroIso⟩
    have h := @eq_zero_of_shifts_of_iso _ _ _ _ _ _ i₁ i₂ i₃ (suspensionHoQCoh hq U) haA ha _ hU
      (fun _ hn => subsingleton_homologyModule_resolvedObj A hn) n 0 hn
    exact ⟨fun f g => (h f).trans (h g).symm⟩
  have : Subsingleton (E.obj (O⟦n⟧) ⟶ E.obj (O⟦(0 : ℤ)⟧)) :=
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm.subsingleton
  exact (((E.commShiftIso n).app O ≪≫ (shiftFunctor _ n).mapIso e).homCongr
    (E.mapIso ((shiftFunctorZero _ ℤ).app O) ≪≫ e)).subsingleton_congr.1 this

/-- **Pushforwards of structure sheaves of affine schemes** have global sections in degree zero. -/
theorem subsingleton_unit_shift_hom_pushforward {z : U.points _⦋0⦌} (hz : IsStronglyInitial z)
    {A : CommAlgCat.{u} k} (hA : U.proj.app _ z =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
    {f : U ⟶ W} {S : ColoursQCoh hq U ⥤ ColoursQCoh hq W} (adj : pullbackColourMap hq f ⊣ S)
    {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((𝟙_ (ColoursQCoh hq W))⟦n⟧ ⟶ S.obj (𝟙_ (ColoursQCoh hq U))) := by
  have := subsingleton_unit_shift_hom_unit (hq := hq) hz hA hn
  let P := pullbackColourMap hq f
  have : Subsingleton (P.obj ((𝟙_ _)⟦n⟧) ⟶ 𝟙_ _) := (((P.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso P).symm).homCongr
      (Iso.refl _)).subsingleton_congr.2 this
  exact (adj.homEquiv _ _).symm.subsingleton

end SatakeTheory

end
