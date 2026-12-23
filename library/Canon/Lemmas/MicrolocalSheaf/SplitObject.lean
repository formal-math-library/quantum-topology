import Canon.Lemmas.MicrolocalSheaf.LineSheaves
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Complexes with zero differentials

Their cohomology sheaves are their terms; on the line this gives objects with prescribed stalks of
cohomology.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite Set

noncomputable section

namespace MicrolocalSheaf

section General

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The complex with the sheaf `F n` in degree `n` and zero differentials. -/
def splitObject (F : ℤ → TopCat.Sheaf (ModuleCat.{u} k) X) :
    DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  DerivedCategory.Q.obj { X := F, d := fun _ _ => 0 }

/-- The stalks of the cohomology of a split object are those of its terms. -/
theorem nonempty_stalkHomology_splitObject (F : ℤ → TopCat.Sheaf (ModuleCat.{u} k) X) (y : X)
    (i : ℤ) : Nonempty (((DerivedCategory.homologyFunctor _ i).obj (splitObject F)).presheaf.stalk y ≅
      (F i).presheaf.stalk y) := by
  let K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ := { X := F, d := fun _ _ => 0 }
  have h : K.homology i ≅ F i :=
    (ShortComplex.HomologyData.ofZeros (K.sc i) rfl rfl).left.homologyIso
  exact ⟨(TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ y).mapIso
    ((DerivedCategory.homologyFunctorFactors _ i).app K ≪≫ h)⟩

end General

variable {k : Type} [Ring k] [Nontrivial k]

/-- The stalk of `k_{a}` vanishes exactly away from `a`. -/
theorem isZero_stalk_lineSheaf_point_iff (a y : ℝ) :
    IsZero ((lineSheaf k {a}).presheaf.stalk y) ↔ y ≠ a := by
  constructor
  · rintro h rfl
    have := ModuleCat.subsingleton_of_isZero h
    obtain ⟨W, hW, iU, iV, e⟩ := (lineSheaf k {y}).presheaf.germ_eq y (U := ⊤) (V := ⊤) trivial
      trivial (lineSection {y} ⊤ 1) (lineSection {y} ⊤ 0) (Subsingleton.elim _ _)
    refine one_ne_zero (α := k) ?_
    exact congrArg (fun g => lineValue {y} g ⟨⟨y, rfl⟩, hW⟩) e
  · intro hne
    rw [ModuleCat.isZero_iff_subsingleton]
    suffices ∀ g : (lineSheaf k {a}).presheaf.stalk y, g = 0 from
      ⟨fun g g' => (this g).trans (this g').symm⟩
    intro g
    obtain ⟨U, hyU, s, rfl⟩ := (lineSheaf k {a}).presheaf.exists_germ_eq g
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 U.2 y hyU
    have hpos : 0 < min δ |y - a| := lt_min hδ (abs_pos.2 (sub_ne_zero.2 hne))
    let W : Opens (TopCat.of ℝ) := ⟨Metric.ball y (min δ |y - a|), Metric.isOpen_ball⟩
    have hWU : W ≤ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub
    rw [← (lineSheaf k {a}).presheaf.germ_res_apply (homOfLE hWU) y (Metric.mem_ball_self hpos) s]
    obtain ⟨c, hc⟩ := exists_eq_lineSection ordConnected_singleton
      (convex_ball y (min δ |y - a|)).ordConnected
      ((lineSheaf k {a}).obj.map (homOfLE hWU).op s)
    refine (congrArg _ (hc.trans (lineSection_eq_zero _ _ _ fun z hz hzW => ?_))).trans (map_zero _)
    rw [mem_singleton_iff.1 hz] at hzW
    have := Metric.mem_ball.1 hzW
    rw [Real.dist_eq, abs_sub_comm] at this
    linarith [min_le_right δ |y - a|]

end MicrolocalSheaf
