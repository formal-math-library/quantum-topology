import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.PrestackClasses

/-!
# Kept universal arrows along a strict product

If `φ : Y ⟶ S` is universally left adjointable and `W` has the sheaves of the fibre product of
`φ` with a map `g` by strict projections `p` and `q`, every sheaf on `Y` has a universal arrow for
pullback along `φ` which pullback along `p` carries to a universal arrow for pullback along `q`.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_of_isKeptUniversal`: kept arrows along the product.
* `LanglandsSpectral.exists_kept_universal`: existence out of the unit.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [CharZero k] {S Y Y' W : Prestack k}

/-- Universality of a pushed arrow is unchanged by a further square of equivalences. -/
theorem isUniversalArrowTo_comp_square {C D C' D' C'' D'' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] [Category* C''] [Category* D''] {G : D ⥤ C} {G' : D' ⥤ C'}
    {G'' : D'' ⥤ C''} {v : C ⥤ C'} {u : D ⥤ D'} {v'' : C ⥤ C''} {u'' : D ⥤ D''} {K : C' ⥤ C''}
    {U : D' ⥤ D''} [K.IsEquivalence] [U.IsEquivalence] (e : G ⋙ v = u ⋙ G')
    (e' : G' ⋙ K = U ⋙ G'') (hv : v ⋙ K = v'') (hu : u ⋙ U = u'') (e'' : G ⋙ v'' = u'' ⋙ G'')
    {M : C} {N : D} (η : M ⟶ G.obj N)
    (h : G'.IsUniversalArrowTo (v.map η ≫ eqToHom (Functor.congr_obj e N))) :
    G''.IsUniversalArrowTo (v''.map η ≫ eqToHom (Functor.congr_obj e'' N)) := by
  subst hv hu
  have h' := (Functor.IsUniversalArrowTo.map_equivalence_congr_iff e' _).2 h
  simpa [Functor.map_comp, eqToHom_map] using h'

/-- **A kept universal arrow along a strict product**: pullback along `p` carries a universal
arrow for pullback along `φ` which the base change along `g` keeps to one for pullback along `q`. -/
theorem isUniversalArrowTo_of_isKeptUniversal {φ : Y ⟶ S} {g : Y' ⟶ S} {p : W ⟶ Y} {q : W ⟶ Y'}
    {tW : W ⟶ S} (hp : p ≫ φ = tW) (hq : q ≫ g = tW)
    [(sheafPullback (fibreProduct.lift p q (hp.trans hq.symm))).IsEquivalence]
    {M : hoFunctor.obj (QCoh Y : SSet.{u + 1})} {v : hoFunctor.obj (QCoh S : SSet.{u + 1})}
    {η : M ⟶ (hoPullback φ).obj v}
    (hk : IsKeptUniversal (fibreProduct.toPathReplacement_proj φ g).symm η) :
    (hoPullback q).IsUniversalArrowTo ((hoPullback p).map η ≫
      eqToHom ((hoPullback_obj_base hp v).trans (hoPullback_obj_base hq v).symm)) := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hinc : g ≫ 𝟙 S = 𝟙 Y' ≫ g := (Category.comp_id g).trans (Category.id_comp g).symm
  let κ := fibreProduct.lift p q (hp.trans hq.symm)
  have := isEquivalence_qcohHo_map_incl g
  have hfst : pathReplacement.incl g ≫ pathReplacement.proj g = g :=
    fibreProduct.lift_fst g (𝟙 Y') hinc
  have hκ' : κ ≫ fibreProduct.toPathReplacement φ g = q ≫ pathReplacement.incl g := by
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·)
        (fibreProduct.toPathReplacement_fst φ g)).trans ((fibreProduct.lift_fst_assoc p q _ _).trans
          ((hp.trans hq.symm).trans ((congrArg (q ≫ ·) hfst).symm.trans
            (Category.assoc _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·)
        (fibreProduct.toPathReplacement_snd φ g)).trans ((fibreProduct.lift_snd p q _).trans
          ((Category.comp_id q).symm.trans ((congrArg (q ≫ ·)
            (fibreProduct.lift_snd g (𝟙 Y') hinc)).symm.trans (Category.assoc _ _ _).symm))))
    · refine ((Category.assoc _ _ _).trans ((congrArg (κ.hom.left ≫ ·)
        (fibreProduct.toPathReplacement_path φ g)).trans (fibreProduct.lift_path p q _))).trans ?_
      refine (congrArg (fun a : W ⟶ S => a.hom.left ≫ _) (hp.trans hq.symm)).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (q.hom.left ≫ ·)
        (fibreProduct.lift_path g (𝟙 Y') hinc)).trans (Category.assoc _ _ _).symm)).symm
  exact isUniversalArrowTo_comp_square (K := sheafPullback κ)
    (U := sheafPullback (pathReplacement.incl g))
    (sheafPullback_square (fibreProduct.toPathReplacement_proj φ g).symm)
    (sheafPullback_square hκ')
    ((sheafPullback_comp κ _).symm.trans (congrArg sheafPullback (fibreProduct.lift_fst p q _)))
    ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback hfst))
    (sheafPullback_square (hp.trans hq.symm)) η hk

/-- **A universal arrow kept by a strict product.** -/
theorem exists_kept_universal {φ : Y ⟶ S} (hφ : IsUniversallyLeftAdjointable φ) {g : Y' ⟶ S}
    {p : W ⟶ Y} {q : W ⟶ Y'} {tW : W ⟶ S} (hp : p ≫ φ = tW) (hq : q ≫ g = tW)
    [(sheafPullback (fibreProduct.lift p q (hp.trans hq.symm))).IsEquivalence] :
    ∃ (v : hoFunctor.obj (QCoh S : SSet.{u + 1})) (η : unitSheaf Y ⟶ (hoPullback φ).obj v),
      (hoPullback φ).IsUniversalArrowTo η ∧ (hoPullback q).IsUniversalArrowTo
        ((hoPullback p).map η ≫
          eqToHom ((hoPullback_obj_base hp v).trans (hoPullback_obj_base hq v).symm)) := by
  obtain ⟨v, η, hη, hk⟩ :=
    hφ.exists_isKeptUniversal (isEquivalence_toAnimated k) (unitSheaf Y)
  exact ⟨v, η, hη, isUniversalArrowTo_of_isKeptUniversal hp hq (hk Y' g)⟩

end SatakeTheory.RankOne.LanglandsSpectral
