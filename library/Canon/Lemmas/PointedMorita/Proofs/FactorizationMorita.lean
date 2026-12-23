import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Bridge.Proofs.PointedMorita.FlagCompletion
import Canon.Lemmas.PointedMorita.Proofs.CopiesExistence
import Canon.Lemmas.PointedMorita.Proofs.EuclideanComposites
import Canon.Lemmas.PointedMorita.Proofs.FlagSpaces
import Canon.Lemmas.PointedMorita.Proofs.OneCopyComposites
import Canon.Lemmas.PointedMorita.Proofs.OneCopyGrids

/-!
# The pointed Morita category is the Morita category of factorization algebras

The pointed Morita category of a symmetric monoidal `(∞, 1 + m)`-category `S` is built from
composite algebras in the pointed objects of `S`.  A second model is the Morita category of
factorization algebras on `ℝⁿ`.  We show that the two are the same for `n ≥ 1`, if `S` has small
sifted colimits that are preserved by the tensor product.

The composite algebras are the factorization algebras on `ℝⁿ` that are constructible for families of
parallel hyperplanes in all directions.  Those that are constructible for flags of hyperplanes form
a part of them with the same completion.

## Main results

* `HigherCat.PointedPresentation.isFactorizationMorita`,
  `HigherCat.IsPointedMoritaGamma.isFactorizationMorita`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace HigherCat

section Flags

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)

theorem PointedPresentation.kanComplex_algebras (k : SegalGamma)
    (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((P.algebras.obj k).obj K) :=
  Bridge.kanComplex_of_isAlgRows (fun l => (P.isPointedObjects l).1) P.isAlgRows k K

/-- The pointed Morita category is the Morita category of factorization algebras if the composite
algebras that belong to flags are the factorization algebras that are constructible for flags. -/
theorem PointedPresentation.isFactorizationMorita_of_flagPart
    (h : CobordismProgram.AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙
        Functor.uncurry.obj (P.algebras ⋙ liftablePart (flagDegeneracy n)))
      (factorizationSpaces P.proj {T | IsLowerSet T} (P.isRowPresentation.1 _))) :
    IsFactorizationMorita P.proj (P.isRowPresentation.1 _) B := by
  refine ⟨P.algebras ⋙ liftablePart (flagDegeneracy n), Functor.whiskerLeft P.algebras
    (Functor.whiskerRight (liftablePartι (flagDegeneracy n)) (underlyingSegal (n + 1 + m))) ≫
      P.completion, h, fun k K => ?_, fun k => ?_⟩
  · have := P.kanComplex_algebras k K
    exact kanComplex_componentsSubcomplex _
  · exact (P.isCompletion k).comp_liftablePartι (P.kanComplex_algebras k) n

end Flags

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)}

/-- The composite algebras are the factorization algebras on `ℝⁿ` that are constructible for
hyperplanes. -/
theorem PointedPresentation.areWeaklyEquivalent_algebras (P : PointedPresentation S n B)
    (hn : 1 ≤ n) (hP : P.HasSiftedColimits) :
    CobordismProgram.AreWeaklyEquivalent
      ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj P.algebras)
      (factorizationSpaces P.proj (Set.range ({·})) (P.isRowPresentation.1 _)) := by
  obtain ⟨hπ, Y₀, -, -, -, hY₀, -⟩ := P.isRowPresentation
  have ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) (Limits.pullback.snd _ _)
    (Limits.pullback.fst _ (NDelta.cut.{u + 1} n)) := .of_hasPullback _ _
  exact P.areWeaklyEquivalent_factorizationSpaces_of_copies hn
    (fun X r => isEquivalence_factorizationCategories_of_colimits hn _ hπ
      hP.isGood (fun _ => Bridge.isCoCartesianEdge_map_toZero hπ hY₀ _) r X)
    (fun X => P.onGrids_mem_gridAlgebras ht fun c hc =>
      P.exists_euclideanAlgebra hP Set.mem_range_self ht hc)
    (fun X _ hA => P.exists_onGrids_of_mem hA) (P.isEquivalence_restrictToGrids_one hP _)

/-- The composite algebras that belong to flags are the factorization algebras on `ℝⁿ` that are
constructible for flags of hyperplanes. -/
theorem PointedPresentation.areWeaklyEquivalent_flagAlgebras (P : PointedPresentation S n B)
    (hn : 1 ≤ n) (hP : P.HasSiftedColimits) :
    CobordismProgram.AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙
        Functor.uncurry.obj (P.algebras ⋙ liftablePart (flagDegeneracy n)))
      (factorizationSpaces P.proj {T | IsLowerSet T} (P.isRowPresentation.1 _)) :=
  areWeaklyEquivalent_flagPart _ (P.areWeaklyEquivalent_algebras hn hP)

/-- **The pointed Morita category is the Morita category of factorization algebras** with values in
the rows from which it is built. -/
theorem PointedPresentation.isFactorizationMorita (P : PointedPresentation S n B) (hn : 1 ≤ n)
    (hP : P.HasSiftedColimits) : IsFactorizationMorita P.proj (P.isRowPresentation.1 _) B :=
  P.isFactorizationMorita_of_flagPart (P.areWeaklyEquivalent_flagAlgebras hn hP)

/-- **The pointed Morita category of `S` is the Morita category of factorization algebras** on `ℝⁿ`
with values in `S`, for `n ≥ 1`, if `S` has small sifted colimits that are preserved by the tensor
product. -/
theorem IsPointedMoritaGamma.isFactorizationMorita (h : IsPointedMoritaGamma S n B) (hn : 1 ≤ n)
    (hS : h.presentation.HasSiftedColimits) :
    IsFactorizationMorita h.presentation.proj (h.presentation.isRowPresentation.1 _) B :=
  h.presentation.isFactorizationMorita hn hS

end HigherCat
