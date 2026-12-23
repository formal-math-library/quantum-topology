/-
The restriction of a diagram that is written by a collage.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Restrict
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Algebra

/-!
# The restriction of a diagram that is written by a collage

Let a diagram of the chains of elements of `[N]` be written by a collage on `[N]`.  Its restriction
along a monotone map from `[M]` to `[N]` is written by the restriction of the collage.

* `PrTensor.CellReading.restrict`: the restriction of the cells.
* `PrTensor.PointReading.restrict`: the restriction.
-/

universe u w u₁ u₂ v₁ v₂

open CategoryTheory Simplicial Published2.DuskinNerve
open ComparisonTheorems.TCPresentation hiding spine
open SSet hiding spine
open BraidedDualizability.TensModel (Collage CollagePoint)
open BraidedDualizability.TensModel.CollagePoint (cellFunctor spine)

namespace PrTensor

section

variable {k : Type w} [Field k] {M N : ℕ}

/-- The restriction of points does not depend on the set in which the indices lie. -/
theorem restrictTo_restrict {P P' Q R : Type} [Preorder P] [Preorder P'] [Preorder Q] [Preorder R]
    (B : Collage k P) (g : P' →o P) {x : Q →o P'} {y : R →o P'} {t t' : R →o Q} (ht : t' = t)
    (h : x.comp t = y) (h' : (g.comp x).comp t' = g.comp y) :
    restrictTo B t' h' = restrictTo (B.restrict g) t h := by
  subst ht h
  rfl

/-- The points of the restriction of a collage. -/
theorem pointDiagram_map (g : ⦋M⦌ ⟶ ⦋N⦌) (B : Collage k (Fin (N + 1)))
    {s s' : (chainShape.{u} M) _⦋0⦌} (e : Edge s s') :
    (pointDiagram B).map (e.map (chainShapeMap g)) =
      (pointDiagram (B.restrict g.toOrderHom)).map e :=
  restrictTo_restrict B g.toOrderHom (chainMap_map g e) _ _

end

section

variable {k : Type w} [Field k] {M N : ℕ}

/-- The restriction of a diagram that is read by a collage is read by the restriction of the
collage. -/
def CellReading.restrict {B : Collage k (Fin (N + 1))}
    {X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)} (ρ : CellReading B X) (g : ⦋M⦌ ⟶ ⦋N⦌) :
    CellReading (B.restrict g.toOrderHom) (X.comap (chainShapeMap g)) where
  size_eq s := ρ.size_eq ((chainShapeMap g).app _ s)
  cell s := ρ.cell ((chainShapeMap g).app _ s)
  isCocontinuousLinear_cell s := ρ.isCocontinuousLinear_cell ((chainShapeMap g).app _ s)
  isEquivalence_cell s := ρ.isEquivalence_cell ((chainShapeMap g).app _ s)

section

variable {B : Collage k (Fin (N + 1))} {X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)}
  (ρ : PointReading B X) (g : ⦋M⦌ ⟶ ⦋N⦌) {s s' s'' : (chainShape.{w + 2} M) _⦋0⦌}

/-- The 1-cells of the restriction of a diagram that is written by a collage restrict points. -/
def PointReading.restrictRestrictIso (e : Edge s s') :
    (ρ.toCellReading.restrict g).spine s ⋙ (totalDiagram (X.comap (chainShapeMap g))).map e ≅
      (pointDiagram (B.restrict g.toOrderHom)).map e ⋙ (ρ.toCellReading.restrict g).spine s' :=
  isoOfEq (pointDiagram_map g B e) (ρ.restrictIso (e.map (chainShapeMap g)))

/-- The reading of the 1-cells of the restriction is compatible with composition. -/
theorem PointReading.restrictRestrictIso_comp {e : Edge s s'} {f : Edge s' s''} {h : Edge s s''}
    (t : Edge.CompStruct e f h) (p : (pointDiagram (B.restrict g.toOrderHom)).obj s) :
    ((totalDiagram (X.comap (chainShapeMap g))).comp t).hom.app
        (((ρ.toCellReading.restrict g).spine s).obj p) ≫ (ρ.restrictRestrictIso g h).hom.app p =
      ((totalDiagram (X.comap (chainShapeMap g))).map f).map
          ((ρ.restrictRestrictIso g e).hom.app p) ≫
        (ρ.restrictRestrictIso g f).hom.app
            (((pointDiagram (B.restrict g.toOrderHom)).map e).obj p) ≫
          ((ρ.toCellReading.restrict g).spine s'').map
            (((pointDiagram (B.restrict g.toOrderHom)).comp t).hom.app p) := by
  have H := isoOfEq_comp ((totalDiagram X).comp (t.map (chainShapeMap g)))
    (pointDiagram_map g B e) (pointDiagram_map g B f) (pointDiagram_map g B h)
    (restrictTo_comp B _ _ (chainMap_comp (t.map (chainShapeMap g))) _)
    (restrictTo_comp (B.restrict g.toOrderHom) _ _ (chainMap_comp t) _)
    (ρ.restrictIso (e.map (chainShapeMap g))) (ρ.restrictIso (f.map (chainShapeMap g)))
    (ρ.restrictIso (h.map (chainShapeMap g))) (ρ.restrictIso_comp (t.map (chainShapeMap g)) p)
  refine Eq.trans ?_ (H.trans ?_)
  · refine congrArg₂ (· ≫ ·) ?_ ?_ <;> rfl
  · refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
    · rfl
    · rfl
    · exact congrArg (ρ.spine ((chainShapeMap g).app _ s'')).map rfl

/-- The restriction of a diagram that is written by a collage is written by the restriction of the
collage. -/
def PointReading.restrict : PointReading (B.restrict g.toOrderHom) (X.comap (chainShapeMap g)) where
  toCellReading := ρ.toCellReading.restrict g
  restrictIso e := ρ.restrictRestrictIso g e
  restrictIso_comp t p := ρ.restrictRestrictIso_comp g t p

end

end

end PrTensor
