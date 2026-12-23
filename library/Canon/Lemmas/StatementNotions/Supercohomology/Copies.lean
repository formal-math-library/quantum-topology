import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.KanFibration
import Canon.StatementNotions.Supercohomology

/-!
# Disjoint unions of copies of a superspace
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

/-- The disjoint union of copies of a superspace `Y`, one for each element of `D`.  Fermion parity
acts on each copy. -/
def copies (D : Type) (Y : Superspace.{0}) : Superspace.{0} where
  X := discrete.obj D ⊗ Y.X
  mod :=
    { smul :=
        { app := fun n => ↾fun x => (x.2.1, smulApp BZTwo.X Y.X x.1 x.2.2)
          naturality := fun m n θ => by
            apply ConcreteCategory.hom_ext
            rintro ⟨z, d, y⟩
            exact Prod.ext rfl (map_smulApp BZTwo.X Y.X θ z y).symm }
      one_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        apply ConcreteCategory.hom_ext
        rintro ⟨-, d, y⟩
        exact Prod.ext rfl (oneApp_smulApp BZTwo.X Y.X y)
      mul_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨z, w⟩, d, y⟩
        exact Prod.ext rfl (mulApp_smulApp BZTwo.X Y.X z w y) }

namespace copies

variable {D : Type} (Y : Superspace.{0})

instance [SSet.KanComplex Y.X] : SSet.KanComplex (copies D Y).X :=
  kanComplex_tensor (discrete.obj D) Y.X

/-- The inclusion of one copy. -/
def inclusion (d : D) : Y ⟶ copies D Y where
  hom := { app := fun n => ↾fun y => ((d, y) : D × Y.X.obj n) }
  isModHom := ⟨rfl⟩

/-- The map that forgets the copy. -/
def forget : copies D Y ⟶ Y where
  hom := { app := fun n => ↾fun x : D × Y.X.obj n => x.2 }
  isModHom := ⟨rfl⟩

variable {Y} {X : Superspace.{0}} [SSet.KanComplex Y.X]

/-- The copy in which the value of a map on a simplex lies. -/
def sheet {n c : SimplexCategoryᵒᵖ} (u : (Superspace.mapSpace X (copies D Y)).obj n) (b : n ⟶ c)
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) : D :=
  (u.1.app c b p).1

theorem sheet_map {n c d : SimplexCategoryᵒᵖ} (u : (Superspace.mapSpace X (copies D Y)).obj n)
    (b : n ⟶ c) (θ : c ⟶ d) (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
    sheet u (b ≫ θ) ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).map θ p) =
      sheet u b p :=
  congrArg Prod.fst (congrArg (fun m => m p) (u.1.naturality θ b))

end copies

end StatementNotions
