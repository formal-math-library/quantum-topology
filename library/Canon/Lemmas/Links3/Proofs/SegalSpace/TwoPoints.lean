/-
The codiscrete simplicial space on two points.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance
import Canon.Published3.SegalSpace.Codiscrete

/-!
# The codiscrete simplicial space on two points

## Main results

* `Published3.Links.TwoPoints.iso`: the two points joined by inverse 1-morphisms of the proofs form
  the official codiscrete simplicial space on a set with two elements.
-/

open CategoryTheory Simplicial Opposite

namespace Published3.Links.TwoPoints

/-- The simplices of the two points of the proofs are families of points, one for each vertex of a
product of simplices. -/
def equiv {n : ℕ} (k : (Fin (n + 2) → SimplexCategory)ᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    ((Canon.MultiSimplicialSpace.twoPoints n).obj k).obj m ≃
      ((SegalSpace.codiscrete (n + 2) Bool).obj k).obj m where
  toFun s v j := Codiscrete.equivFun s j
    (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (k.unop i) (v i))
  invFun s := Codiscrete.equivFun.symm fun j b => s (fun i => (b.unop i).toOrderHom 0) j
  left_inv s := Codiscrete.equivFun.injective <| funext fun j => funext fun b =>
    congrArg (Codiscrete.equivFun s j) <| Quiver.Hom.unop_inj <| funext fun i =>
      (SimplexCategory.eq_const_of_zero (b.unop i)).symm
  right_inv _ := rfl

/-- **Two points joined by inverse 1-morphisms** in the proofs are the official codiscrete
simplicial space on two points. -/
def iso (n : ℕ) :
    Canon.MultiSimplicialSpace.twoPoints n ≅ SegalSpace.codiscrete (n + 2) Bool :=
  NatIso.ofComponents (fun k => NatIso.ofComponents (fun m => (equiv k m).toIso) fun _ => rfl)
    fun _ => rfl

end Published3.Links.TwoPoints
