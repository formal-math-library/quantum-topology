/-
Fillings coloured in a braided category over the trivial group as coloured ribbon graphs.
-/
import Canon.Lemmas.RibbonGraph.Eval.ListObj
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Colours
import Canon.Lemmas.TensorCat.GCrossed.SelfExtension
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# The colours of a filling coloured in a braided category

The rows of a filling coloured in a braided category over the trivial group differ from the
products of the colours by a final unit factor alone.

## Main definitions

* `ShortProofs.SurgeryHQFT.rowIso`: the product of colours and the row.
* `ShortProofs.SurgeryHQFT.fillingColours`: the coloured graph of such a filling.
-/

open CategoryTheory MonoidalCategory TensorCat FieldTheoryResults.SurgeryHQFT RibbonGraphB DefectTQFT

noncomputable section

universe w w' v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A]

variable (k) in
/-- The product of a list of colours and the row of those colours over the trivial group. -/
def rowIso {ι : Type} (col : ι → A) : ∀ l : List (PUnit.{1} × ι),
    tensorList (l.map fun p => col p.2) ≅ rowObj (BraidedGCrossed.overPUnit k A) col l
  | [] => Iso.refl _
  | a :: l => tensorListCons _ _ ≪≫ whiskerLeftIso (col a.2) (rowIso col l)

variable {φ : FundamentalGroup.Concat X x ≃* PUnit.{1}}

/-- The colours of a filling coloured in a braided category, as colours of its graph. -/
def fillingColours (P : Filling (BraidedGCrossed.overPUnit k A) φ) : GraphColours P.graph A where
  colour := P.colouring.colour
  hom c :=
    eqToHom (congrArg tensorList (by simp [List.map_ofFn, Function.comp_def])) ≫
      (rowIso k P.colouring.colour _).hom ≫ P.colouring.hom c ≫
      (rowIso k P.colouring.colour _).inv ≫
      eqToHom (congrArg tensorList (by simp [List.map_ofFn, Function.comp_def]))

end ShortProofs.SurgeryHQFT

end
