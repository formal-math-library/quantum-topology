import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Homotopic maps of superspaces on components

Homotopic maps of superspaces send a vertex to the same path component.

## Main results

* `StatementNotions.Superspace.π₀_mk_eq_of_homotopic`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

universe u

namespace StatementNotions.Superspace

variable {X Y : Superspace.{u}} [SSet.KanComplex Y.X]

/-- The value of an equivariant map at a vertex, with the unit as vertex of the universal space. -/
noncomputable def evalAt (x : X.X _⦋0⦌) : Superspace.mapSpace X Y ⟶ Y.X where
  app n := ↾fun a => a.1.app n (𝟙 n)
    (fun _ => oneApp BZTwo.{u}.X n, X.X.map (n.unop.const ⦋0⦌ 0).op x)
  naturality n m θ := by
    ext a
    let E := homotopyFixedPoints.universalSpace BZTwo.{u}.X
    let p : (E ⊗ X.X).obj n :=
      (fun _ => oneApp BZTwo.{u}.X n, X.X.map (n.unop.const ⦋0⦌ 0).op x)
    have h : (E ⊗ X.X).map θ p =
        (fun _ => oneApp BZTwo.{u}.X m, X.X.map (m.unop.const ⦋0⦌ 0).op x) := by
      refine Prod.ext (funext fun _ => map_oneApp BZTwo.{u}.X θ) ?_
      exact (X.X.map_comp_apply _ _ x).symm
    have hn := congrArg (fun f => f p) (a.1.naturality θ (𝟙 n))
    refine Eq.trans ?_ hn
    change a.1.app m (θ ≫ 𝟙 m) _ = a.1.app m (𝟙 n ≫ θ) ((E ⊗ X.X).map θ p)
    rw [h, Category.comp_id, Category.id_comp]
    rfl

/-- Homotopic maps of superspaces send a vertex to the same component. -/
theorem π₀_mk_eq_of_homotopic {f g : X ⟶ Y} (h : Superspace.Homotopic f g) (x : X.X _⦋0⦌) :
    SSet.π₀.mk (f.hom.app (op ⦋0⦌) x) = SSet.π₀.mk (g.hom.app (op ⦋0⦌) x) := by
  have e (f : X ⟶ Y) : SSet.mapπ₀ (evalAt x) (SSet.π₀.mk (Superspace.toMapSpace f)) =
      SSet.π₀.mk (f.hom.app (op ⦋0⦌) x) := by
    refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
    refine congrArg (f.hom.app (op ⦋0⦌)) ?_
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _]
    exact X.X.map_id_apply _ x
  exact (e f).symm.trans ((congrArg (SSet.mapπ₀ (evalAt x)) h).trans (e g))

end StatementNotions.Superspace
