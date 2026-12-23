import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ReadingEquivalence
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.UniversalTuple
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.DiagramSheaves

/-!
# Sheaves over the Ran space with isomorphic values at a constant tuple

The prestack `W` spread over the Ran space is the colimit of those spread over the powers of the
curve.  So two quasi-coherent sheaves on it are isomorphic as soon as an isomorphism of their values
at the constant tuples comes, for each finite set of labels, from exactly one isomorphism of the
restrictions to the tuples with these labels, and these have no maps into negative shifts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.spreadTuples`: the prestacks spread over the powers of the curve.
* `SatakeTheory.CoarseFunctor.nonempty_iso_of_constantTuple`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry LanglandsSpectral LanglandsStatement AlgebraicGeometry
open DerivedGeometry.Prestack (qcohHo sheafPullback)
open InfinityCat.MarkedPair (Descends)
open InfinityCat.replacement
open LanglandsTheory.RanTuples (Labels)
open FurtherNotions (LabelSet)
open FurtherNotions.LabelSet (labelMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The prestacks spread over the powers of the curve, with the restrictions along diagonals. -/
def spreadTuples : (ULiftHom.{u + 1} LabelSet.{u})ᵒᵖ ⥤ Prestack k where
  obj I := spreadPrestack X W (Labels (ULiftHom.objDown I.unop).last)
  map f := spreadDiagonal X W (labelMap (ULiftHom.down.map f.unop))
  map_id _ := spreadDiagonal_id X W
  map_comp f f' := spreadDiagonal_comp X W (labelMap (ULiftHom.down.map f'.unop))
    (labelMap (ULiftHom.down.map f.unop))

/-- They restrict the one over the Ran space. -/
def spreadTuples.toRanSpread : spreadTuples X W ⟶ (Functor.const _).obj (ranSpread X W) where
  app I := spreadRange X W (Labels (ULiftHom.objDown I.unop).last)
  naturality _ _ f := (spreadDiagonal_spreadRange X W
    (LabelSet.surjective_labelMap (ULiftHom.down.map f.unop))).trans (Category.comp_id _).symm

/-- Sections over the points of the one over the Ran space descend to them. -/
theorem descends_spreadTuples (v : (Prestack.dgPoints (ranSpread X W) : SSet.{u + 1}) ⟶
    DGAlgebra k ⊗ NFin.{u + 1}) :
    Descends (moduleFamilyProj k) v (desc (toDgPoints (spreadTuples.toRanSpread X W))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := Prestack.quasicategory_dgPoints (ranSpread X W)
  exact FurtherNotions.descends_desc (isCoCartesianFamily_moduleFamilyProj k).1
    (LabelSet.isDiscreteLeftFibration_toRanSpread X W) (LabelSet.exists_isInitial_toRanSpread X W) v

variable {X W} [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (Prestack.QCoh T : SSet.{u + 1})) ℤ := iH T
    Nonempty (InfinityFoundations.SuspensionIso (Prestack.QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (Prestack.QCoh T : SSet.{u + 1})) (1 : ℤ))))

include hψ in
/-- **Sheaves over the Ran space with isomorphic values at a constant tuple** are isomorphic, if
this isomorphism comes from a unique map of the restrictions to the tuples with each set of labels,
and these have no maps into negative shifts. -/
theorem nonempty_iso_of_constantTuple {B : Prestack k} (β : B ⟶ spreadPrestack X W (Labels.{u} 0))
    {M M' : qcohHo.obj (op (ranSpread X W))} (φ : Arrow (qcohHo.obj (op B)))
    (h : ∀ b : ℕ, ∃ ψ, Arrow.mk ψ = φ ∧
      Tori.LiftsUniquely (K := (sheafPullback (spreadRange X W (Labels.{u} b))).obj M)
        (L := (sheafPullback (spreadRange X W (Labels.{u} b))).obj M')
        (sheafPullback (β ≫ spreadDiagonal X W fun _ : Labels.{u} b => default)) ψ) :
    Nonempty (M ≅ M') :=
  nonempty_iso_of_liftsUniquely hψ (descends_spreadTuples X W)
    (t := fun j => β ≫ spreadDiagonal X W fun _ : Labels.{u} (ULiftHom.objDown j).last => default)
    (fun _ => (Category.assoc _ _ _).trans (congrArg (β ≫ ·) (spreadDiagonal_comp X W _ _).symm)) φ
    fun j => h (ULiftHom.objDown j).last

end SatakeTheory.CoarseFunctor

end
