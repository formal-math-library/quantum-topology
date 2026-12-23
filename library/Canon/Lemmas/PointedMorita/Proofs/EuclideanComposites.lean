import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.PointedMorita.Proofs.CellExtension
import Canon.Lemmas.PointedMorita.Proofs.CellularValues
import Canon.Lemmas.PointedMorita.Proofs.CompositeKanExtension
import Canon.Lemmas.PointedMorita.Proofs.RowCellValues
import Canon.Lemmas.PointedMorita.Proofs.StratifiedComposites

/-!
# Composite algebras come from constructible factorization algebras

A composite algebra over the shape of a stratification of `ℝⁿ` is an algebra on families of cells.
Its values on the families of basic cells extend to a constructible factorization algebra, and this
gives back the composite algebra on all grids, as composite algebras are determined by their values
on cellular grids.

## Main results

* `HigherCat.PointedPresentation.exists_euclideanAlgebra`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} {P : PointedPresentation S n B}
  {𝒯 : Set (Set (Fin n))} {X : Stratification n m} {D : SSet.{u + 1}} {p : D ⟶ NDelta.{u + 1} n}
  {t : D ⟶ P.pointedRows.obj (op (zeroIndex m))}

/-- **Composite algebras come from constructible factorization algebras.**  If the rows have small
sifted colimits, then every composite algebra over the shape of a stratification has the values on
grids of a factorization algebra on `ℝⁿ` that is constructible for the stratification. -/
theorem exists_euclideanAlgebra (hP : P.HasSiftedColimits) (h𝒯 : ∀ d, {d} ∈ 𝒯)
    (ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) p t)
    {M : NDelta.over.{u + 1} X.shape ⟶ D} (hM : DeltaAlg.IsComposite p X.shape M) :
    ∃ F ∈ P.euclideanAlgebras 𝒯 X (op (zeroIndex m)),
      AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
        (nerveMap Grid.toOver ≫ M ≫ t) (nerveMap (gridsFam X) ≫ F) := by
  have h := P.isPointedObjects (op (zeroIndex m))
  have hq := h.1.isCoCartesianFibration
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, _, h.1⟩
  obtain ⟨N, hN, hNM⟩ := exists_isAlgebra_of_isDeltaAlg h.1 h.2.2.2.2 ht hM.2.2.1
  obtain ⟨F, -, hA, hFN⟩ := X.exists_constructible_of_cells h𝒯 (C := P.values)
    hP.isGood h (hN CellFamily.IsBasic)
  have hF : F ∈ P.euclideanAlgebras 𝒯 X (op (zeroIndex m)) := ⟨_, hA, by
    rw [show toZero (zeroIndex m) = 𝟙 _ from hom_zeroIndex_ext _ _]
    exact (congrArg (_ ≫ ·) (P.rows.map_id _)).trans (Category.comp_id _)⟩
  obtain ⟨M', hM', hM'F⟩ := P.exists_isComposite hF ht
  have hA' : InvertsSameLabels (K := X.shape) X.cut (F ≫ P.forget.app _) := fun b c hbc h =>
    hA.2 _ _ hbc b.isOpenBox c.isOpenBox (.of_sameLabels h)
  obtain ⟨N', hN', hN'F⟩ := FactorizationHomology.exists_isAlgebra_cells (C := C)
    (h.isOperadMap_of_comp hA.1.1) (.of_forget h P.values.isSymmetricMonoidal hA') X.strictMono_cut
  have e {N : nerve (CellFamily.{u + 1} X.shape) ⟶ C.total}
      (hN : CellFamily.IsAlgebra C.proj (nerveMap (ObjectProperty.ι ⊤) ≫ N)) :
      N ≫ C.proj = nerveMap (CellFamily.index _) :=
    congrArg (nerveMap (ObjectProperty.topEquivalence _).inverse ≫ ·) hN.comp_eq
  have : InnerFibration (P.pointedProj.app (op (zeroIndex m))) := hq.1
  refine ⟨F, hF, CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap Grid.toOver)
      (AreNaturallyEquivalentOver.comp_of_comm (hM.areNaturallyEquivalentOver_of_isCutPullback hq ht
        hM' ?_) t _ ht.w)) hM'F⟩
  exact areNaturallyEquivalentOver_cellular (X := X) (C := C) (e (hN ⊤)) (e (hN' ⊤)) hNM
    (areNaturallyEquivalentOver_gridFamily (X := X) (C := C)
      (comp_proj_of_isDeltaAlg ht hM'.2.2.1) (e (hN' ⊤)) hM'F hN'F)
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq hFN)
      (CatTransfer.areNaturallyEquivalentOver_symm hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (ObjectProperty.ιOfLE
          (BoxTuple.opensWith_mono inf_le_left))) hN'F)))

end HigherCat.PointedPresentation
