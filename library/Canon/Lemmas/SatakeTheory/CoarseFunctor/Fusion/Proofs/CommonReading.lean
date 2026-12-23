import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.CommonLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.FamilyReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.LabelledPoints

/-!
# Representations over colours with labels as tuples of sheaves

A tuple of points with the labels of a power of the curve, and a map from its neighbourhood to `W`,
gives points of the spaces of representations over all operations between colours with these labels.
So representations over such colours are read as tuples of sheaves on the prestack of these tuples.

## Main definitions

* `SatakeTheory.CoarseFunctor.commonPoints`: the points over the operations.
* `SatakeTheory.CoarseFunctor.readTuples`: representations as tuples of sheaves.
-/

universe u

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement AlgebraicGeometry
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The operations between colours with labels, with the labels of their output. -/
def CommonLabels.toOperation (n : ℕ) :
    InfinityCat.Operation (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙
      FactorisationOperad.toFinPtd) ⥤ LabelledOperation.{u} n where
  obj ρ := ⟨(InfinityCat.Operation.along _ _).obj ρ, ρ.tgt.mark ρ.root, ρ.tgt.cluster ρ.root⟩
  map {ρ ρ'} f := ⟨(InfinityCat.Operation.along _ _).map f, fun i =>
    f.post.2 ρ'.root ρ.root f.map_root i⟩

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The dg algebras of the points of the prestack spread over the tuples with `n + 1` labels. -/
abbrev spreadAlgebras : (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    DGAlgebra k :=
  Prestack.dgPoints.algebra _

/-- The points of a spread prestack at the operations between colours with labels. -/
def commonPoints : nerve (InfinityCat.Operation (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙
      FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      pullback (representationPoints.toAlgebras X W) (toAnimated k) :=
  nerveMap (CommonLabels.toOperation n) ▷ _ ≫ LabelledOperation.points n X W

/-- They keep the operations. -/
theorem commonPoints_toOperation :
    commonPoints X W n ≫ pullback.fst _ _ ≫ representationPoints.toOperation X W =
      fst _ _ ≫ nerveMap (InfinityCat.Operation.along _ FactorisationOperad.toFinPtd) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (LabelledOperation.points_toOperation n X W)).trans (whiskerRight_fst_assoc _ _ _))

/-- They keep the dg algebras. -/
theorem commonPoints_algebra :
    commonPoints X W n ≫ pullback.snd _ _ = snd _ _ ≫ spreadAlgebras X W n :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (LabelledOperation.points_algebra n X W)).trans (whiskerRight_snd_assoc _ _ _))

variable [CharZero k]

/-- **Representations over colours with labels as tuples of sheaves** on the spread prestack. -/
def readTuples : pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
    (representationFamily.proj X W) ⟶ constantFamily (spreadAlgebras X W n) (moduleFamilyProj k) :=
  familyReading (moduleFamilyProj k) (commonPoints X W n) (commonPoints_toOperation X W n)
    (commonPoints_algebra X W n)

end SatakeTheory.CoarseFunctor

end
