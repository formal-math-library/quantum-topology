import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Models.NerveSquare

/-!
# Pullback squares in the nerve of a large category

Two triangles of the nerve of any category form a pullback square of the nerve exactly when their
four arrows form a pullback square of the category.

## Main results

* `ComplementaryLemmas.NerveSquares.isPullbackSquare_iff`.
-/

universe u v

open CategoryTheory MonoidalCategory Simplicial SSet SSet.NerveSquare Opposite

namespace ComplementaryLemmas.NerveSquares

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- The nerve of a category is that of the same category with its objects and arrows lifted to a
common universe. -/
noncomputable def asSmallIso : nerve (AsSmall.{0} C) ≅ nerve C :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun F := F ⋙ AsSmall.down
      invFun F := F ⋙ AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ => rfl

/-- This isomorphism on the triangle of two composable arrows. -/
theorem asSmallIso_hom_app_mk₂ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (asSmallIso C).hom.app (op ⦋2⦌) (ComposableArrows.mk₂ (AsSmall.up.map f) (AsSmall.up.map g)) =
      ComposableArrows.mk₂ f g :=
  ComposableArrows.ext₂_of_arrow rfl rfl

/-- A triangle of the nerve consists of the two arrows that it composes. -/
theorem simplex_eq {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (t : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk h)) :
    t.simplex = ComposableArrows.mk₂ f g := by
  have h₂ := t.d₂
  have h₀ := t.d₀
  obtain ⟨_, _, _, f', g', e⟩ := ComposableArrows.mk₂_surjective t.simplex
  rw [e, nerve.δ₂_mk₂_eq] at h₂
  rw [e, nerve.δ₀_mk₂_eq] at h₀
  rw [e]
  exact ComposableArrows.ext₂_of_arrow
    (congrArg (fun F : ComposableArrows C 1 => Arrow.mk (F.map' 0 1)) h₂)
    (congrArg (fun F : ComposableArrows C 1 => Arrow.mk (F.map' 0 1)) h₀)

/-- **Two triangles of the nerve of a category form a pullback square** exactly when their arrows
do. -/
theorem isPullbackSquare_iff {x y z w : C} {a : x ⟶ y} {f : y ⟶ w} {b : x ⟶ z} {g : z ⟶ w}
    {h : x ⟶ w} (t : Edge.CompStruct (nerve.edgeMk a) (nerve.edgeMk f) (nerve.edgeMk h))
    (t' : Edge.CompStruct (nerve.edgeMk b) (nerve.edgeMk g) (nerve.edgeMk h)) :
    IsPullbackSquare t t' ↔ IsPullback a b f g := by
  have e : b ≫ g = a ≫ f := ((nerve.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩).trans
    ((nerve.nonempty_compStruct_iff _ _ _).1 ⟨t⟩).symm
  let U : C ⥤ AsSmall.{0} C := AsSmall.equiv.functor
  have e' : U.map b ≫ U.map g = U.map a ≫ U.map f := congrArg U.map e
  have hF := InfinityCat.isEquivalence_of_isIso (asSmallIso C).hom
  refine (isPullbackSquare_congr ?_ ?_).trans ((hF.isPullbackSquare_comp_iff
    (squareMap _ _ _ _ e')).trans ((isPullbackSquare_squareMap_iff e').trans
      ((IsPullback.map_iff U e).trans ⟨IsPullback.flip, IsPullback.flip⟩)))
  · exact (simplex_eq t).trans ((asSmallIso_hom_app_mk₂ a f).symm.trans
      (congrArg ((asSmallIso C).hom.app (op ⦋2⦌)) (simplex_lower_squareMap e').symm))
  · exact (simplex_eq t').trans ((asSmallIso_hom_app_mk₂ b g).symm.trans
      (congrArg ((asSmallIso C).hom.app (op ⦋2⦌)) (simplex_upper_squareMap e').symm))

end ComplementaryLemmas.NerveSquares
