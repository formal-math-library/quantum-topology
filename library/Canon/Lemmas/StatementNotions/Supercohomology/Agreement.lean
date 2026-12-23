import Canon.Lemmas.StatementNotions.Supercohomology.Homotopy
import Canon.Lemmas.StatementNotions.Supercohomology.PointGroup
import Canon.Lemmas.TensorCat.VecG.InvertibleClasses
import Canon.Lemmas.TensorCat.WittGroup.CyclicKernel
import Canon.Lemmas.TensorCat.WittGroup.SuperKernel
import Canon.TensorCat.SuperVec

/-!
# Supercohomology and the Witt group

The homotopy groups of the superspace `Σ⁴SH` are those of the component of `sVect` in the Witt
space over super vector spaces.  Homotopy fixed points of fermion parity on that Witt space are
non-degenerate braided fusion categories, so those on the component of `sVect` are the elements of
the Witt group that become trivial over `sVect`.  They are the classes of maps of superspaces from
the point to `Σ⁴SH`.

## Main results

* `StatementNotions.exists_homotopy_two`, `StatementNotions.exists_homotopy_three`,
  `StatementNotions.exists_homotopy_four`: the homotopy groups.
* `StatementNotions.nonempty_point_addEquiv_ker`: the classes of the point.
-/

open CategoryTheory Opposite HigherFusion TensorCat SSet

namespace StatementNotions

open Supersimplex

/-- The second homotopy group of `Σ⁴SH` is `ℤ/2`. -/
theorem exists_homotopy_two : ∃ e : supercohomologySpace.X.PtSimplex 2 base → ZMod 2,
    e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f + e g :=
  ⟨fun f => (simplexCocycle f.map).majorana 0 1 2, fun a =>
    have ⟨_, hx, h⟩ := exists_isPointed_majorana a
    have ⟨f, hf⟩ := exists_ptSimplex hx
    ⟨f, (congrArg (fun x => x.majorana 0 1 2) hf).trans h⟩, nonempty_mulStruct_two_iff⟩

/-- The third homotopy group of `Σ⁴SH` is the group of invertible super vector spaces. -/
theorem exists_homotopy_three :
    ∃ e : supercohomologySpace.X.PtSimplex 3 base → InvertibleClasses (SuperVec ℂ).1,
      e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f * e g := by
  let a : Multiplicative (ZMod 2) ≃* InvertibleClasses (SuperVec ℂ).1 :=
    VecG.invertibleClassesEquiv ℂ _
  refine ⟨fun f => a (.ofAdd ((simplexCocycle f.map).fermion 0 1 2 3)),
    a.surjective.comp fun b => ?_, fun f g fg i => (nonempty_mulStruct_three_iff f g fg i).trans ?_⟩
  · obtain ⟨x, hx, h⟩ := exists_isPointed_fermion b.toAdd
    obtain ⟨f, rfl⟩ := exists_ptSimplex hx
    exact ⟨f, congrArg Multiplicative.ofAdd h⟩
  · rw [← map_mul, a.injective.eq_iff]
    exact Iff.rfl

/-- The fourth homotopy group of `Σ⁴SH` is `ℂˣ`. -/
theorem exists_homotopy_four : ∃ e : supercohomologySpace.X.PtSimplex 4 base → ℂˣ,
    e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f * e g :=
  ⟨fun f => (simplexCocycle f.map).phase 0 1 2 3 4, fun a =>
    have ⟨_, hx, h⟩ := exists_isPointed_phase a
    have ⟨f, hf⟩ := exists_ptSimplex hx
    ⟨f, (congrArg (fun x => x.phase 0 1 2 3 4) hf).trans h⟩, nonempty_mulStruct_four_iff⟩

/-- The supercohomology group of the point is cyclic. -/
theorem isAddCyclic_point :
    IsAddCyclic (supercohomologyFour.obj (op (classifyingSuperspace .point))) :=
  ⟨_, fun x => (FurtherProofs.EmergentFermions.exists_zsmul_twistClass x).imp fun _ h => h.symm⟩

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion

variable (f : WittGroup.{0, 0} ℂ →* SuperWittGroup.{0, 0} ℂ)
  (hf : ∀ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ),
    IsSuperization ℂ C.Obj P.emb → f (.mk C) = PresentedGroup.of P)

include hf

/-- **The supercohomology group of the point is the kernel of the map `[C] ↦ [C ⊠ sVect]`** from the
Witt group to the super Witt group. -/
theorem nonempty_point_addEquiv_ker :
    Nonempty (supercohomologyFour.obj (op (classifyingSuperspace .point)) ≃+ Additive f.ker) := by
  obtain ⟨K, hK, hc, hcard, -⟩ := exists_subgroup_isCyclic_card_sixteen.{0, 0}
    (fun C : NondegenerateBraidedFusionCat.{0, 0} ℂ => f (WittGroup.mk C) = 1)
    (fun _ => NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided)
    (fun _ => map_of_eq_one_iff_mem_zpowers f hf)
  obtain rfl : f.ker = K := by
    ext x
    obtain ⟨C, rfl⟩ := WittGroup.mk_surjective x
    rw [MonoidHom.mem_ker, hK]
  have := isAddCyclic_point
  exact ⟨addEquivOfAddCyclicCardEq (FurtherProofs.EmergentFermions.card_point.trans hcard.symm)⟩

end StatementNotions
