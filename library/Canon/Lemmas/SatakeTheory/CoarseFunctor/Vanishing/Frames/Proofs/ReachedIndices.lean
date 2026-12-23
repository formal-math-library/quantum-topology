import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# Prestacks over families of indices

Let a prestack `Y` lie over the de Rham prestack of a functor of indices, and let maps of functors
reach all indices.  A sheaf on `Y` is zero if its pullbacks to the changes of the base along these
maps are zero.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_of_pullbackColourMap_reached`: the statement.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
  LanglandsSpectral.RankOne LanglandsTheory Opposite InfinityCat.Operators SatakeTheory.Tori
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp pullbackColourMap Spec qcohHo
  exists_triangulated_qcohHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : CommAlgCat.{u} k ⥤ Type u}
  {b : Y ⟶ (functorDeRham k).obj N} {A : Type*} {N' : A → CommAlgCat.{u} k ⥤ Type u}
  {g : ∀ a, N' a ⟶ N} {Y' : A → Prestack k} {y : ∀ a, Y' a ⟶ Y}
  {b' : ∀ a, Y' a ⟶ (functorDeRham k).obj (N' a)}
  (sq : ∀ a, IsPullback (Prestack.Hom.points (y a)) (Prestack.Hom.points (b' a))
    (Prestack.Hom.points b) (Prestack.Hom.points ((functorDeRham k).map (g a))))
  (hg : ∀ (R : CommAlgCat.{u} k) (n : N.obj R), ∃ a z, (g a).app R z = n)

include sq hg

/-- **Families that reach all indices detect zero sheaves.** -/
theorem isZero_of_reached {M : qcohHo.obj (op Y)}
    (hM : ∀ a, IsZero ((sheafPullback (y a)).obj M)) : IsZero M := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  suffices IsIso (0 : M ⟶ M) by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]
  refine Prestack.isIso_of_forall_pullback_spec hm 0 fun R t => ?_
  obtain ⟨R', ξ, hξ⟩ := Prestack.exists_element_functorDeRham (t ≫ b)
  obtain ⟨a, z, hz⟩ := hg R'.obj ξ
  obtain ⟨p, hp⟩ := hξ (g a) z hz
  have w : Prestack.Hom.points t ≫ Prestack.Hom.points b =
      Prestack.Hom.points p ≫ Prestack.Hom.points ((functorDeRham k).map (g a)) :=
    congrArg Prestack.Hom.points hp.symm
  let l : Spec R ⟶ Y' a := ObjectProperty.homMk (Over.homMk ((sq a).lift _ _ w)
    ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj (y a)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((sq a).lift_fst _ _ w)).trans
        (Prestack.Hom.points_proj t)))))
  have hl : l ≫ y a = t :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((sq a).lift_fst _ _ w))
  have hz : IsZero ((sheafPullback t).obj M) := by
    rw [← hl, sheafPullback_comp]
    exact (sheafPullback l).map_isZero (hM a)
  exact isIso_of_source_target_iso_zero _ hz.isoZero hz.isoZero

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Families that reach all indices detect zero sheaves, in monoidal homotopy categories. -/
theorem isZero_of_pullbackColourMap_reached {M : ColoursQCoh hm Y}
    (hM : ∀ a, IsZero ((pullbackColourMap hm (y a)).obj M)) : IsZero M := by
  let K := hoToColours hm Y
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  refine (isZero_obj_of_isEquivalence K (isZero_of_reached sq hg fun a => ?_)).of_iso
    (K.objObjPreimageIso M).symm
  let K' := hoToColours hm (Y' a)
  have : K'.IsEquivalence := isEquivalence_underlyingToColours _
  exact .of_full_of_faithful_of_isZero K' _ ((hM a).of_iso
    ((Tori.hoToColoursSquare hm (y a)).app _ ≪≫
      (pullbackColourMap hm _).mapIso (K.objObjPreimageIso M)))

end SatakeTheory.CoarseFunctor
