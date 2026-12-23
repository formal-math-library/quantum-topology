/-
Image classes on the cusp of the figure-eight knot.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCuspTorus
import Canon.Lemmas.SpineCalculus.Peripheral.Torus
import Canon.Lemmas.ThreeDIndex.MoveWitness
import Canon.Lemmas.TuraevViro.IdealGluedSpaceHausdorff
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Image classes on the cusp of the figure-eight knot

The truncation surface of the figure-eight triangulation is one torus, so every peripheral class is
the image of exactly one class.  Hence the longitude, which bounds in the knot exterior, is not the
image of zero: the classes are compared in the homology of the boundary, not of the manifold.

## Main results

* `TuraevViro.GluedTetrahedra.IndexExamples.existsUnique_isImageClass_figureEight`.
* `TuraevViro.GluedTetrahedra.IndexExamples.isImageClass_figureEight_iff`.
* `TuraevViro.GluedTetrahedra.IndexExamples.not_isImageClass_longitude_zero`.
-/

noncomputable section

open Topology

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples MoveWitness

/-- The truncation surface of the figure-eight triangulation is an embedded torus. -/
theorem exists_torus_truncationSurface_figureEight :
    ∃ e : Fin 1 → Circle × Circle → GluedSpace figureEightSide figureEightPerm fun _ _ => True,
      (∀ i, IsEmbedding (e i)) ∧
        Pairwise (Function.onFun Disjoint fun i => Set.range (e i)) ∧
        ⋃ i, Set.range (e i) = figureEight.truncationSurface := by
  let g : Circle × Circle ≃ₜ figureEight.truncationSurface :=
    ((AddCircle.homeomorphCircle (by norm_num : (4 : ℝ) ≠ 0)).prodCongr
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0))).symm.trans
        FigureEightTorus.torusHomeo.symm
  refine ⟨fun _ => Subtype.val ∘ g, fun _ => IsEmbedding.subtypeVal.comp g.isEmbedding,
    Subsingleton.pairwise, ?_⟩
  rw [Set.iUnion_const, Set.range_comp, g.surjective.range_eq, Set.image_univ,
    Subtype.range_coe]

/-- **Every class of a triangulation with the same truncation surface is the image of exactly one
class of the figure-eight triangulation.** -/
theorem existsUnique_isImageClass_figureEight
    {T : GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => True)}
    (hT : T.IsOrientedIdeal) (hS : T.truncationSurface = figureEight.truncationSurface)
    (x : T.PeripheralHomology) :
    ∃! x', T.IsImageClass (Homeomorph.refl _) figureEight x x' := by
  have : T2Space (GluedSpace figureEightSide figureEightPerm fun _ _ => True) :=
    GluedSpace.t2Space_of_forall_ideal fun _ _ => trivial
  obtain ⟨e, he, hd, hu⟩ := exists_torus_truncationSurface_figureEight
  exact SpineCalculus.existsUnique_isImageClass_refl hT isTorusCusped_figureEight hS rfl he hd hu x

/-- **On the figure-eight triangulation the identity carries each class to itself and to no
other.** -/
theorem isImageClass_figureEight_iff (x x' : figureEight.PeripheralHomology) :
    figureEight.IsImageClass (Homeomorph.refl _) figureEight x x' ↔ x = x' := by
  obtain ⟨y, -, hy⟩ :=
    existsUnique_isImageClass_figureEight isTorusCusped_figureEight.1 rfl x
  have hself : figureEight.IsImageClass (Homeomorph.refl _) figureEight x x := by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨φ, φ, rfl, rfl, 0, zero_mem _, by simp⟩
  exact ⟨fun h => (hy x hself).trans (hy x' h).symm, fun h => h ▸ hself⟩

/-- The longitude of the figure-eight cusp is not the image of zero, although it bounds in the
knot exterior. -/
theorem not_isImageClass_longitude_zero :
    ¬figureEight.IsImageClass (Homeomorph.refl _) figureEight
      (QuotientAddGroup.mk ⟨_, meridianFlux_mem.2⟩ : figureEight.PeripheralHomology) 0 := by
  rw [isImageClass_figureEight_iff, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    mem_peripheralBoundaries_iff _ meridianFlux_mem.2]
  decide +kernel

end TuraevViro.GluedTetrahedra.IndexExamples

end
