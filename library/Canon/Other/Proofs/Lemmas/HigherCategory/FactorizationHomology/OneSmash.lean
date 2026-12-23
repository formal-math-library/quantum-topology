import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Restriction

/-!
# One copy of a finite pointed set

The identification `⟨1⟩ ∧ X = X` is natural, so it identifies the values of a symmetric monoidal
quasicategory over one copy of the cells of grids with those over the cells.

## Main results

* `Canon.SegalGamma.oneSmash_naturality`
* `Canon.SymmetricMonoidalQuasicategory.oneLabel`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- The identification `⟨1⟩ ∧ X = X` is natural. -/
theorem SegalGamma.oneSmash_naturality {X Y : SegalGamma} (f : X ⟶ Y) :
    SegalGamma.smash.map ((𝟙 (SegalGamma.mk 1), f) :
        (SegalGamma.mk 1, X) ⟶ (SegalGamma.mk 1, Y)) ≫ SegalGamma.oneSmash Y =
      SegalGamma.oneSmash X ≫ f := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  have hi : (finProdFinEquiv.symm i).2 = Fin.cast (Nat.one_mul _) i := Fin.ext (by
    show (i : ℕ) % X.card = i
    exact Nat.mod_eq_of_lt (i.2.trans_eq (Nat.one_mul _)))
  show (((𝟙 (SegalGamma.mk 1) : SegalGamma.mk 1 ⟶ _).toFun (finProdFinEquiv.symm i).1).bind fun a ↦
      (f.toFun (finProdFinEquiv.symm i).2).map fun b ↦ finProdFinEquiv (a, b)).bind
      (SegalGamma.oneSmash Y).toFun = f.toFun (Fin.cast (Nat.one_mul _) i)
  rw [hi]
  show ((f.toFun (Fin.cast (Nat.one_mul _) i)).map _).bind _ = _
  cases f.toFun (Fin.cast (Nat.one_mul _) i) with
  | none => rfl
  | some b =>
    refine congrArg some (Fin.ext ?_)
    show (b : ℕ) + Y.card * ((finProdFinEquiv.symm i).1 : Fin 1) = b
    simp

/-- The inverse of the identification `⟨1⟩ ∧ X ⟶ X`. -/
def SegalGamma.oneSmashInv (X : SegalGamma) :
    X ⟶ SegalGamma.smash.obj (SegalGamma.mk 1, X) :=
  ⟨fun i ↦ some (Fin.cast (Nat.one_mul _).symm i)⟩

theorem SegalGamma.oneSmash_inv (X : SegalGamma) :
    SegalGamma.oneSmash X ≫ SegalGamma.oneSmashInv X = 𝟙 _ :=
  SegalGamma.Hom.ext (funext fun _ ↦ rfl)

theorem SegalGamma.oneSmashInv_oneSmash (X : SegalGamma) :
    SegalGamma.oneSmashInv X ≫ SegalGamma.oneSmash X = 𝟙 _ :=
  SegalGamma.Hom.ext (funext fun _ ↦ rfl)

/-- The identification `⟨1⟩ ∧ X = X` of the values over grids of a symmetric monoidal
quasicategory, naturally in the grid. -/
noncomputable def SymmetricMonoidalQuasicategory.oneLabel (S : SymmetricMonoidalQuasicategory.{u})
    (n : ℕ) : (S.gridDiagram n).obj (SegalGamma.mk 1) ⟶ SegalGamma.ofSimplices n ⋙ S.diagram where
  app X := S.diagram.map (SegalGamma.oneSmash ((SegalGamma.ofSimplices n).obj X))
  naturality X Y g := by
    show S.diagram.map _ ≫ S.diagram.map _ = S.diagram.map _ ≫ S.diagram.map _
    rw [← S.diagram.map_comp, ← S.diagram.map_comp]
    exact congrArg S.diagram.map (SegalGamma.oneSmash_naturality _)

/-- The identification `⟨1⟩ ∧ X = X` is invertible. -/
instance (S : SymmetricMonoidalQuasicategory.{u}) (n : ℕ) : IsIso (S.oneLabel n) := by
  have : ∀ X, IsIso ((S.oneLabel n).app X) := fun X ↦ by
    have : IsIso (SegalGamma.oneSmash ((SegalGamma.ofSimplices n).obj X)) :=
      ⟨SegalGamma.oneSmashInv _, SegalGamma.oneSmash_inv _, SegalGamma.oneSmashInv_oneSmash _⟩
    exact Functor.map_isIso S.diagram _
  exact NatIso.isIso_of_isIso_app _

end Canon
