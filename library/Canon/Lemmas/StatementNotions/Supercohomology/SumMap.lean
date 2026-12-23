import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.KanFibration
import Canon.StatementNotions.Supercohomology

/-!
# The sum in supercohomology as a map of superspaces

The sum of two cocycles of supercohomology is a map of superspaces `Σ⁴SH × Σ⁴SH ⟶ Σ⁴SH`, and the sum
of two classes is the composite with it.

## Main definitions

* `HigherFusion.Superspace.prod`: the product of two superspaces.
* `StatementNotions.sumMap`: the sum of cocycles.

## Main results

* `StatementNotions.add_eq_mapSpacePost`: it gives the sum of classes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

universe u

namespace HigherFusion.Superspace

/-- The product of two superspaces, on which `Bℤ/2` acts diagonally. -/
noncomputable def prod (Y Z : Superspace.{u}) : Superspace.{u} where
  X := Y.X ⊗ Z.X
  mod := tensorModObj BZTwo.X Y.X Z.X

instance kanComplex_prod (Y Z : Superspace.{u}) [SSet.KanComplex Y.X] [SSet.KanComplex Z.X] :
    SSet.KanComplex (Y.prod Z).X :=
  kanComplex_tensor _ _

/-- The first projection of a product of superspaces. -/
def prodFst (Y Z : Superspace.{u}) : Y.prod Z ⟶ Y where
  hom := SemiCartesianMonoidalCategory.fst Y.X Z.X
  isModHom := isModHom_fst_tensorModObj _ _ _

/-- The second projection of a product of superspaces. -/
def prodSnd (Y Z : Superspace.{u}) : Y.prod Z ⟶ Z where
  hom := SemiCartesianMonoidalCategory.snd Y.X Z.X
  isModHom := isModHom_snd_tensorModObj _ _ _

variable {X Y Z : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]

/-- The simplex of homotopy equivariant maps to a product with given components. -/
noncomputable def pair {n : SimplexCategoryᵒᵖ} (f : (mapSpace X Y).obj n)
    (g : (mapSpace X Z).obj n) : (mapSpace X (Y.prod Z)).obj n :=
  ⟨{ app := fun c b => ↾fun p => (f.1.app c b p, g.1.app c b p)
     naturality := fun {c d} φ b => by
      ext p
      exact Prod.ext (congrArg (fun m => m p) (f.1.naturality φ b))
        (congrArg (fun m => m p) (g.1.naturality φ b)) },
    fun c b z p => Prod.ext (f.2 c b z p) (g.2 c b z p)⟩

end HigherFusion.Superspace

open HigherFusion

namespace StatementNotions

/-- The sum of cocycles, as a map of superspaces. -/
noncomputable def sumMap :
    supercohomologySpace.prod supercohomologySpace ⟶ supercohomologySpace where
  hom := { app := fun n => ↾fun x => Supersimplex.sum x.1 x.2 }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x =>
    Supersimplex.sum_translate (Supersimplex.potential z) x.1 x.2

/-- **The sum of two classes** is the composite of their maps with the sum of cocycles. -/
theorem add_eq_mapSpacePost {X : Superspace.{0}}
    (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    (SSet.π₀.mk f + SSet.π₀.mk g : supercohomologyFour.obj (op X)) =
      SSet.π₀.mk ((Superspace.mapSpacePost X sumMap).app (op ⦋0⦌) (Superspace.pair f g)) := by
  have h : (SSet.π₀.mk f + SSet.π₀.mk (matched f g) : SSet.π₀ (Superspace.mapSpace X _)) =
      SSet.π₀.mk (mapSum f (matched f g)) :=
    (existsUnique_addCommGroup X).choose_spec.1 _ _ _ fun c b p => Supersimplex.isStack_iff.2
      ⟨Supersimplex.parity_withParity _ _,
        Supersimplex.sum_eq_stack _ _ (Supersimplex.parity_withParity _ _)⟩
  rw [mk_matched] at h
  exact h.trans (congrArg (classSum (SSet.π₀.mk f)) (mk_matched f g))

end StatementNotions
