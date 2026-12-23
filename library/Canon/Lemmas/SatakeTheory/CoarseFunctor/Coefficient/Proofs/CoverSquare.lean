import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorDescent
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Exterior products along a cover

Let `Z` be a product of prestacks `W` and `T` with projections `w` and `p`, and let `q : Y ⟶ T` be a
universally left adjointable map.  Pullback along `q` and along the product of `W` with `q` form a
monoidal square with the pullbacks to `Z` and to the product of `W` with `Y`.  This square keeps
universal arrows tensored with sheaves.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_coverSquare`: the square.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral LanglandsSpectral.RankOne
  MonoidalCategory SSet

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}
  {q : Y ⟶ T}

variable (hm) in
/-- **The square of a cover** keeps universal arrows tensored with sheaves. -/
theorem exists_coverSquare (hZ : IsIso (prod.lift w p)) (hq : IsUniversallyLeftAdjointable q)
    (hq' : leftFibrations (Hom.points q)) :
    ∃ (a : prod W Y ⟶ Z) (s : pullbackColourMap hm q ⋙ pullbackColourMap hm (prod.snd W Y) ≅
      pullbackColourMap hm p ⋙ pullbackColourMap hm a), NatTrans.IsMonoidal s.hom ∧
        a ≫ w = prod.fst W Y ∧ ∀ (K : ColoursQCoh hm Z) {P R}
          {η : P ⟶ (pullbackColourMap hm q).obj R}, (pullbackColourMap hm q).IsUniversalArrowTo η →
            (pullbackColourMap hm a).IsUniversalArrowTo
              ((pullbackColourMap hm (prod.snd W Y)).map η ▷ (pullbackColourMap hm a).obj K ≫
                (squareTensor s K).hom.app R) := by
  have : IsIso (Hom.points (prod.lift w p)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (prod.lift w p)))
  let a := prod.map (𝟙 W) q ≫ inv (prod.lift w p)
  have hinv : inv (prod.lift w p) ≫ p = prod.snd W T :=
    (IsIso.inv_comp_eq _).2 (prod.lift_snd w p).symm
  have hinv' : inv (prod.lift w p) ≫ w = prod.fst W T :=
    (IsIso.inv_comp_eq _).2 (prod.lift_fst w p).symm
  have h : prod.snd W Y ≫ q = a ≫ p :=
    (prod.map_snd (𝟙 W) q).symm.trans ((congrArg (prod.map (𝟙 W) q ≫ ·) hinv.symm).trans
      (Category.assoc _ _ _).symm)
  have hp : Hom.points (prod.lift w p) ≫ Hom.points (prod.snd W T) = Hom.points p :=
    congrArg Hom.points (prod.lift_snd w p)
  have ha : Hom.points a ≫ Hom.points (prod.lift w p) = Hom.points (prod.map (𝟙 W) q) :=
    congrArg Hom.points ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))
  have sq : IsPullback (Hom.points (prod.snd W Y)) (Hom.points a) (Hom.points q) (Hom.points p) :=
    (Tori.isPullback_prodMap_id W q).flip.of_iso (Iso.refl _) (Iso.refl _)
      (asIso (Hom.points (prod.lift w p))).symm (Iso.refl _) (by simp) (by simp [← ha]) (by simp)
      (by simp [← hp])
  obtain ⟨s, hs, he⟩ := exists_colourPullback_square h
  refine ⟨a, s, hs, ?_, fun K {P R η} hη => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (prod.map (𝟙 W) q ≫ ·) hinv').trans
      ((prod.map_fst _ _).trans (Category.comp_id _)))
  · have h := isUniversalArrowTo_pullback_tensor hq hq' sq (fun A => ⟨_, he A⟩) hη K
    rw [squareTensor_hom_app, ← Category.assoc, ← comp_whiskerRight]
    exact h

end SatakeTheory.CoarseFunctor
