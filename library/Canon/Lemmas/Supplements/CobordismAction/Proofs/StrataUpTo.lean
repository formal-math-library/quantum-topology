import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.CobordismSingularities.Datum

/-!
# Bordisms without singular points of high codimension

## Main definitions

* `CobordismSingularities.SingularityDatum.strataUpTo X j`: the bordisms of a datum whose strata of
  codimension greater than `j` are empty, a subdiagram.
-/

open CategoryTheory HigherBord HigherCat CobordismLow.Local

noncomputable section

namespace CobordismSingularities.SingularityDatum

variable {n k : ℕ}

/-- The bordisms of a datum whose strata of codimension greater than `j` are empty. -/
def strataUpTo (X : SingularityDatum n k) (j : ℕ) : Sub (Functor.uncurry.obj X.bord) :=
  Sub.ofMem (fun {d l} (p : X.toShape.Tuple d.1 (fun i => (d.2.unop i).len) l.unop.len) =>
      ∀ i : Fin (k + 1), j < i → ∀ β, p.1.2 i β = ∅)
    (fun f _ hp i hi β => (congrArg (GraphInf.map f.unop.toOrderHom ⁻¹' ·) (hp i hi β)).trans
      Set.preimage_empty)
    fun _ _ _ hp i hi _ => Set.subset_empty_iff.1 (Set.inter_subset_left.trans
      (Set.iUnion₂_subset fun β _ => (hp i hi β).subset))

/-- The inclusion of the shorter datum keeps the codimensions of the strata. -/
theorem mem_strataUpTo_inclusion (X : SingularityDatum n (k + 1)) {j : ℕ} {d : Index n}
    {l : SimplexCategoryᵒᵖ} {p : X.below.toShape.Tuple d.1 (fun i => (d.2.unop i).len) l.unop.len}
    (hp : (X.below.strataUpTo j).Mem (d := d) (l := l) p) :
    (X.strataUpTo j).Mem (d := d) (l := l)
      (((Functor.uncurry.map X.inclusion).app d).app l p) := by
  intro i
  induction i using Fin.lastCases with
  | last => exact fun _ β => congrFun (Fin.lastCases_last (motive := fun j => Fin _ →
      Set (X.toShape.Graph j _))) β
  | cast i =>
    intro hi β
    refine (congrFun (Fin.lastCases_castSucc (motive := fun j => Fin _ →
      Set (X.toShape.Graph j _)) i) β).trans ?_
    exact (congrArg (GraphInf.shift 1 '' ·) (hp i hi β)).trans (Set.image_empty _)

end CobordismSingularities.SingularityDatum

end
