import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Ran.Enlargements

/-!
# Squares of functors of points times a prestack

The product of a prestack with the de Rham prestacks of a pullback square of functors of points is
a pullback square.

## Main results

* `MainEquivalence.isPullback_timesDeRham`.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] (S : Prestack k)

/-- The product of the identity with a map is its base change. -/
theorem isPullback_prodSnd {A B : Prestack k} (f : A ⟶ B) :
    IsPullback (Prestack.Hom.points (Prestack.prod.snd S A))
      (Prestack.Hom.points (Prestack.prod.map (𝟙 S) f)) (Prestack.Hom.points f)
      (Prestack.Hom.points (Prestack.prod.snd S B)) := by
  refine IsPullback.of_bot (v₂₁ := Prestack.Hom.points (Prestack.prod.fst S B)) (h₃₁ := S.proj)
    (v₂₂ := B.proj) ?_ (pullback.lift_snd _ _ _).symm
    (IsPullback.of_hasPullback S.proj B.proj).flip
  rw [Prestack.Hom.points_proj f]
  refine (congrArg (fun w => IsPullback (Prestack.Hom.points (Prestack.prod.snd S A)) w A.proj
    S.proj) ?_).mp (IsPullback.of_hasPullback S.proj A.proj).flip
  exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm

/-- **Products with pullback squares** of functors of points are pullback squares. -/
theorem isPullback_timesDeRham {F₁ F₂ F₃ F₄ : CommAlgCat.{u} k ⥤ Type u} {f : F₁ ⟶ F₂}
    {g : F₁ ⟶ F₃} {h : F₂ ⟶ F₄} {i : F₃ ⟶ F₄} (sq : IsPullback f g h i) :
    IsPullback (Prestack.Hom.points ((timesDeRham S).map f))
      (Prestack.Hom.points ((timesDeRham S).map g)) (Prestack.Hom.points ((timesDeRham S).map h))
      (Prestack.Hom.points ((timesDeRham S).map i)) := by
  refine IsPullback.of_right ?_ (congrArg Prestack.Hom.points
    (((timesDeRham S).map_comp _ _).symm.trans
      ((congrArg (timesDeRham S).map sq.w).trans ((timesDeRham S).map_comp _ _))) :)
    (isPullback_prodSnd S ((functorDeRham k).map h))
  have h₁ := (isPullback_prodSnd S ((functorDeRham k).map g)).paste_horiz
    (Prestack.isPullback_functorDeRham sq)
  exact (congrArg₂ (fun a b => IsPullback a _ _ b)
    (isPullback_prodSnd S ((functorDeRham k).map f)).w
    (isPullback_prodSnd S ((functorDeRham k).map i)).w).mp h₁

end MainEquivalence

end
