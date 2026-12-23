import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.IndProper.FunctorUnionSheaves
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.OpenPush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColocalTensor

/-!
# Push-forward from open parts in the monoidal homotopy categories

Restriction of sheaves to an open part with compact units has a fully faithful right adjoint that
satisfies the projection formula.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `MainEquivalence.exists_openPush`: push-forward.
* `MainEquivalence.range_dgPointsMap_subprestackMap`: the dg points over an open part.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet InfinityCat InfinityFoundations
  InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory

noncomputable section

namespace MainEquivalence

/-- The dg points over an open part. -/
theorem range_dgPointsMap_subprestackMap {k : Type u} [CommRing k] (Y : Prestack k)
    {P : Set (Y.points _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) :
    Subcomplex.range (dgPointsMap (subprestackMap Y hP)) =
      InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) {c | c.1.1 ∈ P} :=
  range_of_isPullback (isPullback_dgPointsMap (subprestackMap Y hP)) (U := P) (Subfunctor.range_ι _)

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U V : Prestack k}

/-- **Push-forward along an open immersion** with compact units is fully faithful and satisfies the
projection formula. -/
theorem exists_openPush {j : U ⟶ V} [Mono (dgPointsMap j)] (hj : leftFibrations (dgPointsMap j))
    (h : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V)
      (dgPointsMap j)) :
    ∃ (G : ColoursQCoh hm U ⥤ ColoursQCoh hm V) (adj : pullbackColourMap hm j ⊣ G),
      (∀ A B, IsIso (adj.projectionMapRight A B)) ∧ ∀ A, IsIso (adj.counit.app A) := by
  obtain ⟨G, adj, hG⟩ := exists_projection_of_hasCompactUnits hj h
  refine ⟨G, adj, hG, ?_⟩
  obtain ⟨R, a, _, _⟩ := SatakeTheory.MainEquivalence.exists_rightAdjoint_of_mono j hj
    (exists_pushforward_of_hasCompactUnits j hj h).1
  let LU := hoToColours hm U
  let LV := hoToColours hm V
  have : LU.IsEquivalence := isEquivalence_underlyingToColours _
  have : LV.IsEquivalence := isEquivalence_underlyingToColours _
  let Φ := HoCat.functor (underlyingFunctor (C := qcohMonoidal hm V) (D := qcohMonoidal hm U)
    (isSymMonFunctor_pullback hm j))
  let a : Φ ⊣ R := a
  let i : (LV.inv ⋙ Φ) ⋙ LU ≅ pullbackColourMap hm j :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft LV.inv
      (underlyingToColoursIso (C := qcohMonoidal hm V) (D := qcohMonoidal hm U)
        (isSymMonFunctor_pullback hm j)).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight LV.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  let a' := ((LV.asEquivalence.symm.toAdjunction.comp a).comp
    LU.asEquivalence.toAdjunction).ofNatIsoLeft i
  have ff : (LU.asEquivalence.inverse ⋙ R ⋙ LV.asEquivalence.functor).FullyFaithful :=
    LU.asEquivalence.fullyFaithfulInverse.comp (Functor.FullyFaithful.comp
      (G := LV.asEquivalence.functor) (.ofFullyFaithful R) LV.asEquivalence.fullyFaithfulFunctor)
  have ff' : G.FullyFaithful := ff.ofIso (a'.rightAdjointUniq adj)
  have := ff'.full
  have := ff'.faithful
  exact fun A => inferInstance

end MainEquivalence

end
