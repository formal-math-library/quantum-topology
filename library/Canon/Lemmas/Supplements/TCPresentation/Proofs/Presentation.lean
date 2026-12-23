/-
The 3-category of finite tensor categories exists and is labelled by these.
-/
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.BicategoryCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.TensorPart.Presentation
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.FunctorCells
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.BimoduleMorphisms

/-!
# The 3-category of finite tensor categories and its labels

Over a perfect field, the finite tensor categories, the finite bimodule categories, their functors
and the transformations of these label the part of the Morita category of finitely cocomplete linear
categories on the finite tensor categories.  Hence this part has symmetric monoidal completions.

## Main results

* `Supplements.WritesStrings.isLabelling`: the labelling.
* `Supplements.exists_isTC`: the 3-category of finite tensor categories exists.
* `Supplements.isSymmetricMonoidalComplete_of_isTC`: it is symmetric monoidal and complete.
-/

universe w

open CategoryTheory HigherCat HigherCat.Bridge TensorCat
open BraidedDualizability.BrTensModel.Small (UTrans)
open ComparisonTheorems.TCPresentation
open Canon.GammaSpace Canon.MultiSimplicialSpace

namespace Supplements

namespace WritesStrings

variable {k : Type w} [Field k] [PerfectField k]
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)
  {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)} (hU : WritesStrings ι U)

include hU

/-- Every cell of the part on the finite tensor categories has a label, and the transformations
label each 3-morphism once. -/
theorem isExhaustive : (hU.cellImages hι).IsExhaustive := by
  refine ⟨fun z => ?_, fun C D => ⟨fun z => ?_, fun M N => ⟨fun z => ?_, fun F G =>
    ⟨hU.bijective_transformation hι F G, fun t => hU.isWeakEquivalence_component hι F G t⟩⟩⟩⟩
  · obtain ⟨z, rfl⟩ := z.mk_surjective
    exact exists_π₀_mk_obj_eq hι hU.writesLevels z
  · obtain ⟨z, rfl⟩ := z.mk_surjective
    exact hU.exists_bimodule hι C D z
  · obtain ⟨z, rfl⟩ := z.mk_surjective
    exact hU.exists_functor hι z

/-- The finite tensor categories, the finite bimodule categories, their functors and the
transformations of these label the part on the finite tensor categories. -/
theorem isLabelling :
    IsLabelling (normalMoritaCellData k) (tensorPartTrans hι hU.writesLevels) where
  hasFibrantEnds := by
    have hπ := RexOp.isSymmetricMonoidal_rowsProj k
    have h := hasCellLifts_rows (keepsAlgebras hπ
      (fun l => RexOp.isCoCartesianEdge_rows_map (toZero l).op) le_rfl
      (fun _ _ => hasGoodRelativeTensorProducts_rexProj k) _) hπ hι
    exact .of_isComponentInclusion (isComponentInclusion_tensorPart ι (1 : ℕ))
      (fun c => h.hasFibrantEnds c) _
  isExhaustive := hU.isExhaustive hι
  joinsEnds := π₀_mk_ends_eq hι hU.writesLevels

end WritesStrings

/-- The 3-category of finite tensor categories over a perfect field exists. -/
theorem exists_isTC (k : Type w) [Field k] [PerfectField k] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3, IsTC k A := by
  obtain ⟨Y, ι, hι⟩ := exists_isAlgRowsEmbedding k
  obtain ⟨U, hU⟩ := exists_writesStrings hι
  exact exists_isTC_of_isLabelling hι (hU.isLabelling hι)
    (fun C D M y hy => mem_range_of_bimoduleAlgebra hι hU.writesLevels hy)
    (fun C y hy => mem_range_of_tensorAlgebra hι hU.writesLevels hy)

open CobordismLurie.AnyUniverse in
/-- A functor from `Γ` whose lift is weakly equivalent to a symmetric monoidal complete `n`-fold
Segal space is one. -/
theorem isSymmetricMonoidalComplete_of_lift {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{2} n}
    (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{2, 0} ⟶ C)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (ha : ∀ m K, HigherCat.IsWeakEquivalence ((a.app m).app K))
    (h : IsSymmetricMonoidalComplete C) : IsSymmetricMonoidalComplete A := by
  have kL m K : SSet.KanComplex (SSet.uliftFunctor.{2}.obj ((A.obj m).obj K)) :=
    have := kA m K; CobordismGeneral.Localisation.kanComplex_ulift.{2} _
  have kC m K : SSet.KanComplex ((C.obj m).obj K) := (h.2 m).2.1 K.unop
  exact isSymmetricMonoidalComplete_liftGamma_iff.1
    ⟨(HigherCat.isSymmetricMonoidal_iff_of_levelwise a kL kC ha).2 h.1, fun m =>
      (isCompleteNFoldSegal_iff_of_levelwise (a.app m) (kL m) (kC m) (ha m)).2 (h.2 m)⟩

/-- The 3-category of finite tensor categories over a perfect field is symmetric monoidal, and its
values are complete 3-fold Segal spaces. -/
theorem isSymmetricMonoidalComplete_of_isTC {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsTC k A) :
    IsSymmetricMonoidalComplete A := by
  obtain ⟨kA, Y, B, C, ι, i, j, f, a, ⟨hι, -⟩, hj, -, ha⟩ := hA
  obtain ⟨U, hU⟩ := exists_writesStrings hι
  exact isSymmetricMonoidalComplete_of_lift a kA ha
    (isSymmetricMonoidalComplete_tensorPart hι (hU.isLabelling hι)
      (fun C D M y hy => mem_range_of_bimoduleAlgebra hι hU.writesLevels hy)
      (fun C y hy => mem_range_of_tensorAlgebra hι hU.writesLevels hy) j hj)

end Supplements
