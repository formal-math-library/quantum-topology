import Canon.Lemmas.SatakeTheory.Tori.Fibres.CrystalColour
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourSpread

/-!
# The tuples of points of representations, as dg points

The tuples of the points of representations over an operation with one cluster of labels are dg
points of the tuples of points of the curve.  Transport keeps them.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.colourPoint`: the tuples.
* `SatakeTheory.isTransportedMap_colourPoint`: transport keeps them.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (operationPoints exists_partTransport)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

section Operation

variable {ι : Type u} {κ : FactorisationOperation.{u + 1}}
  (hκ : ∀ i j, (FactorisationOperation.colour κ).cluster i j)
  (e : (FactorisationOperation.colour κ).Label ≃ ι)

/-- **The tuples of the points of representations** over an operation with one cluster of labels, as
dg points. -/
def colourPoint : operationPoints (colourOperations X W) κ ⟶
    Prestack.dgPoints (tuplesDeRham X ι) :=
  dgPointFamily (colourTuple X W hκ e) _ (colourTuple_proj X W hκ e)

/-- They keep the dg algebras. -/
theorem colourPoint_algebra :
    colourPoint X W hκ e ≫ Prestack.dgPoints.algebra (tuplesDeRham X ι) =
      operationPoints.base (colourOperations X W) (colourAlgebras X W) κ :=
  dgPointFamily_algebra _ _ _

/-- With a Hecke colour as output they are the tuples of the points of the spread prestack. -/
theorem colourSpread_spreadProj
    (hs : (FactorisationOperation.colour κ).isHecke = true) :
    colourSpread X W hκ hs e ≫ Prestack.dgPointsMap (spreadProj X W ι) = colourPoint X W hκ e := by
  have h := seesGraph_operationTuple X W (sameCluster_besideModule hκ) (seesGraphs_besideModule hs)
    (besideLabels e)
  have hτ := spreadSystem_tuples _ _ h
  refine (Category.assoc _ _ _).trans ((congrArg (besidePoint X W ≫ ·)
    (dgPointFamily_map _ _ (spreadSystem_proj _ _ h) (spreadProj X W ι)
      ((congrArg (· ≫ _) hτ).trans h.proj))).trans (dgPoints_hom_ext ?_ ?_))
  · rw [Category.assoc, dgPointFamily_points, hτ, colourPoint, dgPointFamily_points]
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (besidePoint X W ≫ ·)
      ((dgPointFamily_algebra _ _ _).trans (spreadTuples_algebra X W (sameCluster_besideModule hκ)
        (seesGraphs_besideModule hs) (besideLabels e)).symm)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((colourSpread_algebra X W hκ hs e).trans
      (colourPoint_algebra X W hκ e).symm)

end Operation

section Transport

variable {X W} {ι : Type u} {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}
  {x y : SubOperation FactorisationOperad.toFinPtd σ} {f : x ⟶ y}
  (hx : ∀ i j, (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).cluster i j)
  (hy : ∀ i j, (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).cluster i j)
  (ex : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).Label ≃ ι)
  (ey : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).Label ≃ ι)
  (h : ∀ i, ex (FactorisationOperation.labelMap ((SubOperation.toOperation σ).map f) i) = ey i)

include h in
/-- **Transport between colours with the same labels** keeps the tuples. -/
theorem isTransportedMap_colourPoint :
    IsTransportedMap (colourAlgebras X W) f (Prestack.dgPoints.algebra (tuplesDeRham X ι))
      (colourPoint X W hx ex) (colourPoint X W hy ey) := by
  obtain ⟨t⟩ := exists_partTransport (LanglandsSpectral.leftFibrations_dgPointsOver X W) f
  refine ⟨t, fst _ _ ≫ colourPoint X W hx ex, ?_, ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans
    (dgPoints_hom_ext ?_ ?_)⟩
  · rw [Category.assoc, colourPoint_algebra]
  · rw [Category.assoc, colourPoint, colourPoint, dgPointFamily_points, dgPointFamily_points,
      target_colourTuple hx hy ex ey h t]
  · rw [Category.assoc, colourPoint_algebra, colourPoint_algebra]
    exact t.target_base.symm

end Transport

end SatakeTheory

end
