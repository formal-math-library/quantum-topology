/-
The entries of the values of stacked and juxtaposed diagrams of coloured strands.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Lemmas.RibbonGraph.Eval.Monoidal
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue
import Canon.Lemmas.Skein.SLnCounit.ValuesEntry

/-!
# Stacked and juxtaposed diagrams

The value of a juxtaposition of diagrams between centred boundaries is the tensor product of the
values, whatever the two diagrams are; so for coloured strands the entries multiply under
juxtaposition and are summed over the states in between under stacking.

## Main results

* `Skein.SLnCounit.entry_presentedVal_isTensor`, `Skein.SLnCounit.entry_presentedVal_isStack`:
  the entries.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open Functor.LaxMonoidal

noncomputable section

universe w' v' u' u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}
  {A B E A' B' : Boundary (VectorCat R n v)}

/-- **The entries of a juxtaposition.** -/
theorem entry_presentedVal_isTensor {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H) (hA : A.IsCentred)
    (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) {a a' b b' : List (Fin n)}
    (ha : a.length = strandCount A.evalObj.word) (hb : b.length = strandCount B.evalObj.word) :
    entry (H.presentedVal (VectorCat.isRibbon_twist v) (hA.tensor hA') (hB.tensor hB'))
        (a ++ a') (b ++ b') =
      entry (F.presentedVal (VectorCat.isRibbon_twist v) hA hB) a b *
        entry (G.presentedVal (VectorCat.isRibbon_twist v) hA' hB') a' b' := by
  rw [hT.presentedVal_eq R (VectorCat.isRibbon_twist v) hA hB hA' hB',
    entry_evalObjTensor _ _ ha hb]

/-- **The entries of a stack**, summed over the states in between. -/
theorem entry_presentedVal_isStack {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}
    (hS : F.IsStack G H) (hA : A.IsCentred) (hB : B.IsCentred) (hE : E.IsCentred)
    (a c : List (Fin n)) :
    entry (H.presentedVal (VectorCat.isRibbon_twist v) hA hE) a c =
      ∑ p, entry (F.presentedVal (VectorCat.isRibbon_twist v) hA hB) a
          (stateList v B.evalObj.word p) *
        entry (G.presentedVal (VectorCat.isRibbon_twist v) hB hE)
          (stateList v B.evalObj.word p) c := by
  rw [hS.presentedVal_eq (VectorCat.isRibbon_twist v) hA hB hE, entry_comp]

/-- The comparison of the products of lists used for rows keeps the states. -/
theorem Preserves.rowAppend : ∀ l m : List (VectorCat R n v),
    Preserves (RibbonDiagramB.tensorListAppend l m).hom
  | [], m => Preserves.inv (e := λ_ (tensorList m)) (Preserves.leftUnitor _)
  | [a], [] => Preserves.inv (e := ρ_ a) (Preserves.rightUnitor _)
  | [_], _ :: _ => Preserves.id _
  | a :: b :: l, m =>
    ((Preserves.rowAppend (b :: l) m).whiskerLeft a).comp
      (Preserves.inv (e := α_ a (tensorList (b :: l)) (tensorList m)) (Preserves.associator _ _ _))

/-- The rebracketing of a row keeps the states. -/
theorem Preserves.rowIso : ∀ X : FreeMonoidalCategory (VectorCat R n v × Bool),
    Preserves (RibbonDiagramB.rowIso X).hom
  | FreeMonoidalCategory.of _ => Preserves.id _
  | FreeMonoidalCategory.unit => Preserves.id _
  | FreeMonoidalCategory.tensor X Y =>
    (Preserves.rowAppend _ _).comp ((Preserves.rowIso X).tensorHom (Preserves.rowIso Y))

/-- The comparison of the boundary of a row with the row keeps the states. -/
theorem Preserves.rowEval (X : FreeMonoidalCategory (VectorCat R n v × Bool)) :
    Preserves (RibbonDiagramB.rowEval X).hom :=
  (Preserves.eqToHom (congrArg tensorList (RibbonDiagramB.map_ptObj_pointList_boundary X))).comp
    (Preserves.rowIso X)

/-- A boundary of a row has the strands of the row. -/
theorem strandCount_boundary (X : FreeMonoidalCategory (VectorCat R n v × Bool)) :
    strandCount (RibbonDiagramB.boundary X).evalObj.word =
      strandCount (RibbonDiagramB.obj X).word :=
  (Preserves.rowEval X).1

end Skein.SLnCounit

end
