import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelChains

/-!
# Maps into pullbacks of prestacks in groupoids

Points, maps of points and families of points of a pullback of prestacks in groupoids are given by
their two parts.

## Main results

* `SatakeTheory.MainEquivalence.exists_lift_of_isPullback`,
  `SatakeTheory.MainEquivalence.ext_of_isPullback`: families of points.
* `SatakeTheory.MainEquivalence.exists_hom_of_isPullback`: maps of points.
-/

noncomputable section

universe u

open CategoryTheory Limits InfinityCat Simplicial Opposite SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (pointsMap)

namespace SatakeTheory.MainEquivalence

/-- Equal arrows are equal as simplices. -/
private theorem mk₁_eq_of_arrow {C : Type*} [Category* C] {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : Arrow.mk f = Arrow.mk g) : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g :=
  congrArg (fun α : Arrow C => ComposableArrows.mk₁ α.hom) h

variable {k : Type u} [CommRing k] {X Y P Q W : ClassicalPrestack k}
  {b : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {t : Q.toBasedCategory ⥤ᵇ X.toBasedCategory} {a : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (sq : IsPullback (pointsMap t) (pointsMap a) (pointsMap b) (pointsMap s))

include sq

/-- Maps into a pullback of prestacks in groupoids. -/
theorem exists_lift_of_isPullback {u : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {v : W.toBasedCategory ⥤ᵇ P.toBasedCategory} (h : u.comp b = v.comp s) :
    ∃ l : W.toBasedCategory ⥤ᵇ Q.toBasedCategory, l.comp t = u ∧ l.comp a = v := by
  let c := sq.lift (pointsMap u) (pointsMap v) (congrArg pointsMap h)
  have hc := nerveMap_functorOfNerveMap c
  have h₁ : functorOfNerveMap c ⋙ t.toFunctor = u.toFunctor := NerveCone.nerveMap_injective
    ((congrArg (· ≫ pointsMap t) hc).trans (sq.lift_fst _ _ _))
  have h₂ : functorOfNerveMap c ⋙ a.toFunctor = v.toFunctor := NerveCone.nerveMap_injective
    ((congrArg (· ≫ pointsMap a) hc).trans (sq.lift_snd _ _ _))
  exact ⟨⟨functorOfNerveMap c, (congrArg (functorOfNerveMap c ⋙ ·) t.w).symm.trans
    ((congrArg (· ⋙ X.p) h₁).trans u.w)⟩, based_ext h₁, based_ext h₂⟩

/-- Maps into a pullback of prestacks in groupoids are determined by their two parts. -/
theorem ext_of_isPullback {l l' : W.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (h₁ : l.comp t = l'.comp t) (h₂ : l.comp a = l'.comp a) : l = l' :=
  based_ext (NerveCone.nerveMap_injective
    (sq.hom_ext (congrArg pointsMap h₁) (congrArg pointsMap h₂)))

/-- Points of a pullback of prestacks in groupoids are determined by their two parts. -/
theorem obj_ext_of_isPullback {x y : Q.obj} (h₁ : t.obj x = t.obj y) (h₂ : a.obj x = a.obj y) :
    x = y := by
  have sq₀ := sq.map ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj (op ⦋0⦌))
  let F := ComposableArrows.mk₀ x
  let G := ComposableArrows.mk₀ y
  have h := Types.ext_of_isPullback sq₀ (x₁ := F) (y₁ := G)
    (ComposableArrows.ext₀ (F := F ⋙ t.toFunctor) (G := G ⋙ t.toFunctor) h₁)
    (ComposableArrows.ext₀ (F := F ⋙ a.toFunctor) (G := G ⋙ a.toFunctor) h₂)
  exact congrArg (fun F : ComposableArrows Q.obj 0 => F.obj 0) h

/-- **Maps between the points** of a pullback of prestacks in groupoids. -/
theorem exists_hom_of_isPullback {x y : Q.obj} {p : t.obj x ⟶ t.obj y} {q : a.obj x ⟶ a.obj y}
    (h : Arrow.mk (b.map p) = Arrow.mk (s.map q)) : ∃ m : x ⟶ y, t.map m = p ∧ a.map m = q := by
  have sq₁ := sq.map ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj (op ⦋1⦌))
  obtain ⟨w, h₁, h₂⟩ := Types.exists_of_isPullback sq₁ (ComposableArrows.mk₁ p)
    (ComposableArrows.mk₁ q) (by
      have e₁ : ComposableArrows.mk₁ p ⋙ b.toFunctor = ComposableArrows.mk₁ (b.map p) :=
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      have e₂ : ComposableArrows.mk₁ q ⋙ s.toFunctor = ComposableArrows.mk₁ (s.map q) :=
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact e₁.trans ((mk₁_eq_of_arrow h).trans e₂.symm))
  obtain ⟨x', y', m, rfl⟩ := ComposableArrows.mk₁_surjective w
  obtain rfl : x' = x := obj_ext_of_isPullback sq
    (congrArg (fun F : ComposableArrows X.obj 1 => F.obj 0) h₁)
    (congrArg (fun F : ComposableArrows P.obj 1 => F.obj 0) h₂)
  obtain rfl : y' = y := obj_ext_of_isPullback sq
    (congrArg (fun F : ComposableArrows X.obj 1 => F.obj 1) h₁)
    (congrArg (fun F : ComposableArrows P.obj 1 => F.obj 1) h₂)
  exact ⟨m, (Arrow.mk_inj _ _).1 (congrArg (fun F : ComposableArrows X.obj 1 => Arrow.mk F.hom) h₁),
    (Arrow.mk_inj _ _).1 (congrArg (fun F : ComposableArrows P.obj 1 => Arrow.mk F.hom) h₂)⟩

end SatakeTheory.MainEquivalence

end
