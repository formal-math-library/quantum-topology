/-
Natural families of maps that send strings to the points of their diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Objects
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.StringCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.StringTrans

/-!
# Families of maps that write strings

A natural family of maps from the anchored strings of finite tensor categories to the `Γ`-object of
composite algebras writes strings if the images of points are the points of their strings.  Such a
family exists, it writes level diagrams, and the diagrams of the values of the images are those of
the strings.

## Main definitions and results

* `Supplements.WritesStrings`: families that write strings.
* `Supplements.exists_writesStrings`: such a family exists.
* `Supplements.WritesStrings.partDiagram_eq`: the diagrams of the images.
* `Supplements.WritesStrings.cellImages`: the images of the cells of finite tensor categories.
-/

universe w u

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge
open Canon.GammaSpace Canon.MultiSimplicialSpace
open BraidedDualizability.BrTensModel.Small (UTrans)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.StrongArrows

namespace Supplements

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}
  {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)}

variable (ι U) in
/-- A natural family of maps from the anchored strings to the `Γ`-object of composite algebras
*writes strings* if the images of points are the points of their strings. -/
def WritesStrings : Prop :=
  ∀ (K : Fin (1 + 1 + 1) → SimplexCategory)
    (x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌),
    ((ι.app (1 : ℕ)).app (op K)).app _ ((U.app (Canon.SegalGamma.mk 1, op K)).app _ x) =
      vertexPoint x.1

/-- The strings map to the composite algebras by a family that writes strings. -/
theorem exists_writesStrings (hι : IsAlgRowsEmbedding (rexProj k) ι) :
    ∃ U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y), WritesStrings ι U := by
  have hj (m : SegalGamma) (K : Fin 3 → SimplexCategory) :
      Function.Injective (((ι.app m).app (op K)).app (op ⦋0⦌)) := by
    have := (hι m K).1
    exact (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 this) (op ⦋0⦌))
  exact ⟨stringTrans ι hj fun γ K z => vertexPoint_mem_range hι z,
    fun K x => app_stringTrans ι hj (fun γ K z => vertexPoint_mem_range hι z) x⟩

namespace WritesStrings

variable (hU : WritesStrings ι U)

include hU

/-- A family that writes strings writes level diagrams. -/
theorem writesLevels : WritesLevels ι U := fun K x => by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain x.1)
  have hX := isNormal_of_comp_eq h
  have hV : V 0 = firstLevel x :=
    congrFun (congrArg Sigma.fst (Functor.congr_obj h (0 : Fin ((K 2).len + 1)))) 0
  rw [← hV]
  refine firstAlgebra_comp_firstNerve (X := X) (hX := hX) ?_
  exact (congrArg (fun y => family (StrongArrows.chainMap y)) ((hU K x).trans
    (vertexPoint_eq h hX))).trans (family_stringPoint X hX)

/-- The diagram of the values of the image of a chain of icons of strings is that of the chain. -/
theorem partDiagram_eq (hι : IsAlgRowsEmbedding (rexProj k) ι)
    {K : Fin (1 + 1 + 1) → SimplexCategory}
    (x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
    {V : Fin ((K 1).len + 1) → (Canon.moritaCondition k).Obj 1 (Fin ((K 0).len + 1))}
    {X : Fin ((K 2).len + 1) ⥤ (Canon.moritaCondition k).StringsWith V}
    (h : X ⋙ (Canon.moritaCondition k).stringIncl V = stringChain x.1)
    (hX : ∀ i, IsNormal (X.obj i)) :
    partDiagram ι (tensorPart.inclusion ι)
        (((tensorPartTrans hι hU.writesLevels).app (Canon.SegalGamma.mk 1, op K)).app _ x) =
      stringDiagramOver (chainPlaces (K 0).len) X hX :=
  cellDiagram_eq_stringDiagramOver ((congrArg (fun y => family (StrongArrows.chainMap y))
    ((hU K x).trans (vertexPoint_eq h hX))).trans (family_stringPoint X hX))

/-- The images of the cells of finite tensor categories in the part on these categories, under a
family that writes strings. -/
abbrev cellImages [PerfectField k] (hι : IsAlgRowsEmbedding (rexProj k) ι) :
    Cells (moritaLabels k) ((toGammaSpace (tensorPart ι)).level 1) :=
  (ofMorita (normalMoritaCellData k).cells.anchor).map
    (levelTrans (tensorPartTrans hι hU.writesLevels) 1)

end WritesStrings

end Supplements
