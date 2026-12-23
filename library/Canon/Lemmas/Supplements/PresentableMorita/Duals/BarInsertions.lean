import Canon.Lemmas.InfinityCat.Operators.UnderlyingFamilies
import Canon.Lemmas.InfinityCat.Operators.Words
import Canon.Lemmas.Supplements.PresentableMorita.Duals.BarWords
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ObjectActions

/-!
# Insertions of small words in the bar construction

Let `Φ` be a family of algebras of shape `[2]` whose first bimodule `N` consists of presheaves on
small infinity-categories.  The bar construction has the values `N, S, …, S, L`.  A small word `w`
gives an arrow from `L` to such a value, its insertion.

## Main definitions

* `Supplements.barValues`: the values of the family, as objects of the homotopy category.
* `Supplements.IsWordInsertion`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction InfinityCat.Operators
open InfinityCat.DeltaN (barOver)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

/-- The symmetric monoidal infinity-category of a model. -/
abbrev PrLModel.monoidal (S : PrLModel) : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨S.V, S.proj, S.isSymmetricMonoidal⟩

/-- The families of objects over `Δ¹`, in its pointwise structure. -/
abbrev PrLModel.families (S : PrLModel) : SymmetricMonoidalInfinityCategory.{1} :=
  pointwise S.monoidal Δ[1]

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)
  (N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0})
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}
  (hΦ : Φ ≫ S.proj = fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1)

/-- The values of a family of algebras, in the homotopy category of families. -/
abbrev wordValues : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ ⥤
    ((truncation 2).obj S.families.total).HomotopyCategory :=
  nerveHoFunctor (pointwiseDiagram S.monoidal hΦ)

/-- The value of a family of algebras at a word, as a family. -/
abbrev wordObject (x : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ) : S.families.total _⦋0⦌ :=
  (pointwiseDiagram S.monoidal hΦ).app (op ⦋0⦌) (nerveEquiv.symm x)

/-- The last member `L` of the values of the bar construction. -/
abbrev lastMember : ((truncation 2).obj S.families.total).HomotopyCategory :=
  (wordValues hΦ).obj (moduleWords.obj (ordinal 0))

/-- The arrow `e` from `L` to a value of the bar construction is the *insertion* of the small word
`w`: it is the identity on the last member and constant with value `w` on the others. -/
structure IsWordInsertion (X : DeltaN.{1} 1) (w : CatInftyTimes.{0} _⦋1⦌)
    (e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj X))) : Prop where
  source : CatInftyTimes.proj.app _ (CatInftyTimes.{0}.δ 1 w) = NFin.pt 0
  target : CatInftyTimes.{0}.δ 0 w = N₀.app (op ⦋0⦌) (nerveEquiv.symm (op (firstWords.obj X)))
  comp_last : e ≫ (wordValues hΦ).map (lastPart X).op = 𝟙 _
  exists_comp_first : ∃ (o : S.families.total _⦋0⦌) (v : Edge o
      (wordObject hΦ (op (toTwo.obj (firstWords.obj X)))))
    (u : lastMember hΦ ⟶ HomotopyCategory.mk o),
    v.edge = (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]).app _ w ∧
      e ≫ (wordValues hΦ).map (firstPart.app X).op = u ≫ HomotopyCategory.homMk v.toTruncated

end Supplements

end
