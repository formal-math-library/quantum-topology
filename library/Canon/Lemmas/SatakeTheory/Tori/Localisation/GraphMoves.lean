import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphTriples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointMoves

/-!
# Restriction of moved spectral points

A spectral point that is moved to another tuple, where the change of operation is forgotten, has the
same restrictions to families of points of the curve.

## Main results

* `SatakeTheory.IsMove.restrictToGraphs`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
  LanglandsTheory.ModuleLabels

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}} {T : Over (animatedAlgebras k)} {N : Over T.left}
  {i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj} {q q' : K ⟶ (heckeTuples X).left}
  {τ : K ⟶ T.left}

/-- The triples of a family of points go along maps of triples that forget changes of operation. -/
theorem IsTransfer.triples_comp {G : LanglandsTheory.SpectralFibration.Triples q' ⟶
      LanglandsTheory.SpectralFibration.Triples q} (hG : IsTransfer G) (h : SeesPoints i q τ)
    (h' : SeesPoints i q' τ) : h'.triples ≫ G = h.triples := by
  refine (h.eq_comp_triples (𝟙 _) ?_ ?_ ?_).trans (Category.id_comp _)
  · rw [Category.assoc, hG.point, h'.triples_point, Category.id_comp]
  · rw [Category.id_comp, Category.id_comp, Category.assoc, toHomotopy_comp, Category.assoc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hG.operations, lift_fst, startOperations, startOperations,
        whiskerRight_fst_assoc]
      refine congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h'.triples_point))
    · rw [Category.assoc, Category.assoc, hG.algebras, lift_snd,
        LanglandsTheory.SpectralFibration.tripleAlgebras, ← Category.assoc, ← toHomotopy_comp]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) h'.triples_arrow).trans
        (lift_snd _ _))
  · rw [Category.id_comp, Category.assoc, hG.ends, h'.triples_end]

/-- **Moved spectral points have the same restrictions.** -/
theorem IsMove.restrictToGraphs {w w' : K ⟶ (localSystemPoints X W).left} (m : IsMove w w')
    (hw : w ≫ (localSystemPoints X W).hom = q) (hw' : w' ≫ (localSystemPoints X W).hom = q')
    (h : SeesPoints i q τ) (h' : SeesPoints i q' τ) :
    SatakeTheory.restrictToGraphs h' (Over.homMk w' hw') =
      SatakeTheory.restrictToGraphs h (Over.homMk w hw) := by
  subst hw
  obtain ⟨G, hG, e⟩ := m.exists_transfer hw'
  refine hom_ext_adjunctMap_fst ((adjunctMap_restrictToGraphs h' _).trans
    ((congrArg (h'.triples ≫ ·) e).trans ?_))
  rw [← Category.assoc, hG.triples_comp h h']
  exact (adjunctMap_restrictToGraphs h _).symm

end SatakeTheory

end
