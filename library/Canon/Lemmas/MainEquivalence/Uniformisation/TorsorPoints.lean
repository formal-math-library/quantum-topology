import Canon.ClassicalLanglands.TorsorMap

/-!
# Torsors with a point

A torsor with a point over a map of bases receives a map from the trivial torsor, and such maps are
determined by the image of the unit. Any two points over the same point of the base differ by a
unique point of the group.

## Main definitions and results

* `AlgebraicGeometry.SchemeTorsor.ofPoint`: the map of the trivial torsor.
* `AlgebraicGeometry.SchemeTorsor.eq_of_unit_comp_eq`: it is determined at the unit.
* `AlgebraicGeometry.SchemeTorsor.exists_lift_comp_act_eq`: the difference of two points.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} (P : SchemeTorsor G Y)

/-- Two points of a torsor over the same point of the base differ by a point of the group. -/
theorem exists_lift_comp_act_eq {r s : Y' ⟶ P.tot} (h : r ≫ P.proj = s ≫ P.proj) :
    ∃ g : Y' ⟶ G, lift r g ≫ P.act = s :=
  ⟨P.isPullback.lift s r h.symm ≫ snd _ _, by
    rw [show lift r (P.isPullback.lift s r h.symm ≫ snd _ _) = P.isPullback.lift s r h.symm from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
    exact P.isPullback.lift_fst _ _ _⟩

/-- The difference of two points is unique. -/
theorem eq_of_lift_comp_act_eq {r : Y' ⟶ P.tot} {g g' : Y' ⟶ G}
    (h : lift r g ≫ P.act = lift r g' ≫ P.act) : g = g' := by
  have h' : lift r g = lift r g' := P.isPullback.hom_ext h (by simp)
  simpa using congrArg (· ≫ snd _ _) h'

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom] {f : Y' ⟶ Y} (r : Y' ⟶ P.tot)
  (hr : r ≫ P.proj = f)

/-- The map of the trivial torsor to a torsor with a point. -/
def ofPoint : MapOver f (trivial G Y') P where
  hom := lift (fst Y' G ≫ r) (snd Y' G) ≫ P.act
  isPullback := by
    subst hr
    exact (isPullback_map_fst r G).paste_horiz P.isPullback
  act_hom := by
    have h : lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫
        lift (fst Y' G ≫ r) (snd Y' G) ≫ P.act =
      lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ r) (snd Y' G) ≫ P.act) (snd (Y' ⊗ G) G) ≫ P.act := by
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd]
      rw [P.action.act_mul]
      simp
    exact h

/-- The unit of the trivial torsor goes to the point. -/
theorem unit_ofPoint : lift (𝟙 Y') 1 ≫ (P.ofPoint r hr).hom = r := by
  have h : lift (𝟙 Y') 1 ≫ lift (fst Y' G ≫ r) (snd Y' G) ≫ P.act = r := by
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp]
    exact P.action.act_one_point r
  exact h

/-- Maps out of the trivial torsor that agree at the unit are equal. -/
theorem eq_of_unit_comp_eq {f' : Y' ⟶ Y} {m : MapOver f (trivial G Y') P}
    {m' : MapOver f' (trivial G Y') P} (h : lift (𝟙 Y') 1 ≫ m.hom = lift (𝟙 Y') 1 ≫ m'.hom) :
    m.hom = m'.hom := by
  have key (q : Y' ⊗ G ⟶ P.tot)
      (hq : lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫ q =
        lift (fst (Y' ⊗ G) G ≫ q) (snd (Y' ⊗ G) G) ≫ P.act) :
      q = lift (fst Y' G ≫ lift (𝟙 Y') 1 ≫ q) (snd Y' G) ≫ P.act := by
    have h1 : lift (fst Y' G ≫ lift (𝟙 Y') 1) (snd Y' G) ≫
        lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) =
        𝟙 (Y' ⊗ G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]
    have h2 := congrArg (lift (fst Y' G ≫ lift (𝟙 Y') 1) (snd Y' G) ≫ ·) hq
    rw [reassoc_of% h1] at h2
    refine h2.trans ?_
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
  exact (key m.hom m.act_hom).trans ((congrArg (fun z : Y' ⟶ P.tot =>
    lift (fst Y' G ≫ z) (snd Y' G) ≫ P.act) h).trans (key m'.hom m'.act_hom).symm)

end AlgebraicGeometry.SchemeTorsor

end
