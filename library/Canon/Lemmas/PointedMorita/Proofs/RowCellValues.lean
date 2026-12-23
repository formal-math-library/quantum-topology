import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Degeneracy
import Canon.Lemmas.PointedMorita.Proofs.CellValues
import Canon.Lemmas.PointedMorita.Proofs.GridComparison

/-!
# Values of constructible algebras on families of cells, in all rows

A symmetric monoidal `(∞, 1 + m)`-category is given by rows.  An algebra of open subsets of `ℝⁿ` in
the row at `(0, …, 0)` gives one in every row, and if it comes with pointings there, its values on
aligned families of boxes are those of an algebra on the families of cells.

## Main results

* `HigherCat.PointedPresentation.isOperadMap_rows`: maps of operads to the row at `(0, …, 0)` give
  maps of operads to all rows.
* `HigherCat.PointedPresentation.exists_isAlgebra_cells`: the values on aligned families of boxes.
-/

universe u

open CategoryTheory Opposite SSet Simplicial TopologicalSpace InfinityCat
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)

/-- **Algebras in the row at `(0, …, 0)` are algebras in every row.** -/
theorem isOperadMap_rows {O : SSet.{u}} {p : O ⟶ NFin.{u}} {A : O ⟶ P.values.total}
    (hA : IsOperadMap p P.values.proj A) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    IsOperadMap p (P.proj.app l) (A ≫ P.rows.map (toZero l.unop).op) := by
  obtain ⟨hπ, Y, -, -, -, hY, -⟩ := P.isRowPresentation
  have e : P.rows.map (toZero l.unop).op ≫ P.proj.app l = P.values.proj :=
    (P.proj.naturality (toZero l.unop).op).trans (Category.comp_id _)
  exact ⟨(Category.assoc _ _ _).trans ((congrArg (A ≫ ·) e).trans hA.1), fun x hx =>
    ⟨(congrArg (fun φ => NFin.IsInertEdge (φ.app (op ⦋1⦌) (A.app _ x))) e).mpr (hA.2 x hx).1,
      Bridge.isCoCartesianEdge_map_toZero hπ hY l.unop _ (hA.2 x hx).2⟩⟩

variable {P} {X : Stratification n m} {l : (Fin m → SimplexCategory)ᵒᵖ}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj l}
  {A : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.values.total}

/-- **The values of a constructible algebra on aligned families of boxes come from an algebra on the
families of cells**, with pointings and in every row. -/
theorem exists_isAlgebra_cells (hA : IsOperadMap (OpenFam.proj _) P.values.proj A)
    (hAX : InvertsSameLabels (K := X.shape) X.cut A)
    (hF : A ≫ P.rows.map (toZero l.unop).op = F ≫ P.forget.app l) :
    ∃ N : nerve (⊤ : ObjectProperty (CellFamily.{u} X.shape)).FullSubcategory ⟶
        P.pointedRows.obj l,
      CellFamily.IsAlgebra (P.pointedProj.app l) N ∧
        AreNaturallyEquivalentOver (P.pointedProj.app l)
          (nerveMap (ObjectProperty.lift ⊤ (cellsOfOpens X.cut) fun _ => trivial) ≫ N)
          (nerveMap (BoxTuple.opensWith BoxTuple.IsAligned).ι ≫ F) := by
  have h := P.isPointedObjects l
  obtain ⟨N, hN, e⟩ := FactorizationHomology.exists_isAlgebra_cells (C := ⟨_, _, h.1⟩)
    (h.isOperadMap_of_comp (hF ▸ P.isOperadMap_rows hA l))
    (.of_forget h (P.isRowPresentation.1 l) (hF ▸ hAX.comp _)) X.strictMono_cut
  exact ⟨nerveMap (ObjectProperty.ι ⊤) ≫ N, hN ⊤, e⟩

end HigherCat.PointedPresentation
