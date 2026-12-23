import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.TowerFibres

/-!
# Maps given on all late stages of a tower

Maps of the parts of the stages over two bases that commute with the links from some stage on give
a map of the parts of the colimit, and this map is determined by them.

## Main definitions

* `StableMappingClass.GroupCompletion.Tower.lateStageMap`: the map of the colimit.

## Main results

* `StableMappingClass.GroupCompletion.Tower.ι_lateStageMap`,
  `StableMappingClass.GroupCompletion.Tower.fibre_hom_ext`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace StableMappingClass.GroupCompletion.Tower

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (T : Tower Z) (hZ : HasExtensions Z)
  (n : SimplexCategoryᵒᵖ) {A A' : SSet.{u}} {a : A ⟶ Z.obj n} {a' : A' ⟶ Z.obj n} (N : ℕ)

/-- Maps out of the part of the colimit agree when they agree on all late stages. -/
theorem fibre_hom_ext {Y : SSet.{u}} {g g' : (T.fibreCocone hZ n a).pt ⟶ Y}
    (h : ∀ j, (T.fibreCocone hZ n a).ι.app (N + j) ≫ g =
      (T.fibreCocone hZ n a).ι.app (N + j) ≫ g') : g = g' := by
  refine (T.isColimitFibreCocone hZ n a).hom_ext fun i => ?_
  rw [← (T.fibreCocone hZ n a).w (homOfLE (Nat.le_add_left i N)), Category.assoc, Category.assoc,
    h i]

variable (φ : ∀ j, (T.fibreSequence hZ n a).obj (N + j) ⟶ (T.fibreSequence hZ n a').obj (N + j))
  (hφ : ∀ j, (T.fibreSequence hZ n a).map
      (homOfLE (Nat.le_add_right (N + j) 1) : N + j ⟶ N + (j + 1)) ≫ φ (j + 1) =
    φ j ≫ (T.fibreSequence hZ n a').map
      (homOfLE (Nat.le_add_right (N + j) 1) : N + j ⟶ N + (j + 1)))

include hφ in
/-- The maps on the late stages give compatible maps to the colimit. -/
theorem lateStage_w {i j : ℕ} (u : N + i ⟶ N + j) :
    (T.fibreSequence hZ n a).map u ≫ φ j ≫ (T.fibreCocone hZ n a').ι.app (N + j) =
      φ i ≫ (T.fibreCocone hZ n a').ι.app (N + i) := by
  induction j, (Nat.add_le_add_iff_left.1 (leOfHom u) : i ≤ j) using Nat.le_induction with
  | base => rw [Subsingleton.elim u (𝟙 _), CategoryTheory.Functor.map_id, Category.id_comp]
  | succ j hij ih =>
    rw [show u = homOfLE (Nat.add_le_add_left hij N) ≫
        (homOfLE (Nat.le_add_right (N + j) 1) : N + j ⟶ N + (j + 1)) from Subsingleton.elim _ _,
      Functor.map_comp_assoc, reassoc_of% hφ j, (T.fibreCocone hZ n a').w]
    exact ih _

/-- The map of the colimit given on late stages. -/
def lateStageMap : (T.fibreCocone hZ n a).pt ⟶ (T.fibreCocone hZ n a').pt :=
  (T.isColimitFibreCocone hZ n a).desc
    { pt := (T.fibreCocone hZ n a').pt
      ι :=
        { app := fun i => (T.fibreSequence hZ n a).map (homOfLE (Nat.le_add_left i N)) ≫
            φ i ≫ (T.fibreCocone hZ n a').ι.app (N + i)
          naturality := fun i j u => by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id, ← T.lateStage_w hZ n N φ hφ
              (homOfLE (Nat.add_le_add_left (leOfHom u) N)), ← Functor.map_comp_assoc,
              ← Functor.map_comp_assoc]
            rfl } }

/-- On a late stage the map is the given one. -/
theorem ι_lateStageMap (j : ℕ) :
    (T.fibreCocone hZ n a).ι.app (N + j) ≫ T.lateStageMap hZ n N φ hφ =
      φ j ≫ (T.fibreCocone hZ n a').ι.app (N + j) :=
  ((T.isColimitFibreCocone hZ n a).fac _ (N + j)).trans
    (T.lateStage_w hZ n N φ hφ (homOfLE (Nat.le_add_left (N + j) N)))

end StableMappingClass.GroupCompletion.Tower
