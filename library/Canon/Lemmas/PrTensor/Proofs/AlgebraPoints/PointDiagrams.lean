/-
The diagrams of points of spaces of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.CellDiagrams

/-!
# The diagrams of points of spaces of algebras

Let `B` be a bicategory over the category of pointed finite sets.  A point of the space of chains of
maps of algebras with `n` compatible multiplications in the rows of `B` has a diagram of chains of
2-cells of `B`: its value at the identity of `⟨1⟩`.

## Main definitions and results

* `PrTensor.AlgebraPoints.pointDiagram`: the diagram of a point.
* `PrTensor.AlgebraPoints.pointDiagram_map`: it is natural in the multi-index.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial MonoidalCategory Opposite Published2.DuskinNerve
open InfinityCat HigherCat HigherCat.Bridge ComparisonTheorems.TCPresentation

namespace PrTensor.AlgebraPoints

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ} {K K' : Fin (n + 1 + 1) → SimplexCategory}
  {S S' : SSet.{max v w w'}} {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ))

/-- The length of the chains of 2-cells at a multi-index. -/
abbrev chainLength (K : Fin (n + 1 + 1) → SimplexCategory) : SimplexCategory :=
  (dropFunctor (n + 1) 1).obj K 0

/-- The diagram of a point, restricted along a map to the domain of its values. -/
def pointDiagram (e : S ⟶ chainDomain n 1 K) (y : (X.obj (op K)) _⦋0⦌) :
    Diagram S (Chains B (chainLength K)) :=
  Diagram.homEquiv.symm (e ≫ pointValue ((j.app (op K)).app _ y))

/-- The diagram of a point is natural in the multi-index. -/
theorem pointDiagram_map {e : S ⟶ chainDomain n 1 K} {e' : S' ⟶ chainDomain n 1 K'} {s : S' ⟶ S}
    {w : K' ⟶ K} (h : e' ≫ chainDomainMap w = s ≫ e) (y : (X.obj (op K)) _⦋0⦌) :
    pointDiagram j e' ((X.map w.op).app _ y) =
      Chains.reindex ((dropFunctor (n + 1) 1).map w 0) ((pointDiagram j e y).comap s) := by
  let z := (j.app (op K)).app _ y
  have hz : (j.app (op K')).app _ ((X.map w.op).app _ y) =
      (((rowsAmbient (rows B) n).obj (1 : ℕ)).map w.op).app _ z :=
    congrArg (fun f : X.obj (op K) ⟶ _ => f.app (op ⦋0⦌) y) (j.naturality w.op)
  have hv : e' ≫ pointValue ((j.app (op K')).app _ ((X.map w.op).app _ y)) =
      s ≫ (e ≫ pointValue z) ≫ (chainNerve B).map ((dropFunctor (n + 1) 1).map w 0).op := by
    refine (congrArg (fun z => e' ≫ pointValue z) hz).trans
      ((congrArg (e' ≫ ·) (pointValue_map w z)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  exact homEquiv_symm_eq_reindex hv

/-- The diagrams at the places of a restriction of a diagram of chains. -/
theorem eval_reindex_comap {T T' : SSet.{u}} {l l' : SimplexCategory} (D : Diagram T (Chains B l))
    (f : l' ⟶ l) (s : T' ⟶ T) (i : Fin (l'.len + 1)) :
    Chains.eval i (Chains.reindex f (D.comap s)) = (Chains.eval (f.toOrderHom i) D).comap s :=
  rfl

/-- The diagram of a point at a place of the chains is natural in the multi-index. -/
theorem eval_pointDiagram_map {e : S ⟶ chainDomain n 1 K} {e' : S' ⟶ chainDomain n 1 K'}
    {s : S' ⟶ S} {w : K' ⟶ K} (h : e' ≫ chainDomainMap w = s ≫ e) (y : (X.obj (op K)) _⦋0⦌)
    (i : Fin ((chainLength K').len + 1)) :
    Chains.eval i (pointDiagram j e' ((X.map w.op).app _ y)) =
      (Chains.eval (((dropFunctor (n + 1) 1).map w 0).toOrderHom i) (pointDiagram j e y)).comap s :=
  (congrArg (Chains.eval i) (pointDiagram_map j h y)).trans (eval_reindex_comap _ _ _ _)

end PrTensor.AlgebraPoints
