import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Central
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Middle
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Presentable

/-!
# Existence of composites of central algebras

The balanced Deligne–Kelly product of two composable central algebras over the middle category
carries the structure of their composite.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebraComposition

open AlgebraComposite

attribute [local instance] AlgebraComposite.rightAction AlgebraComposite.leftAction

/-- A balanced Deligne–Kelly product over the middle category of two composable central algebras
carries the structure of their composite. -/
theorem exists_of_isBalancedDeligneKellyProduct (C : CentralAlgebra A B) (D : CentralAlgebra B E)
    (P : PresentableLinearCategory.{w, v, u} k)
    (U : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier)
    (hU : U.IsBalancedDeligneKellyProduct) :
    ∃ T : CentralAlgebra A E, T.toPresentableLinearCategory = P ∧
      Nonempty (CentralAlgebraComposition C D T) := by
  have hb := isCocontinuousBilinear_proj hU
  have := AlgebraComposite.middle_isMonoidal hU
  let F := middleBalancedFunctor (AlgebraComposite.middle hU)
    (fun c ↦ (hb.cocontinuousLinear_left c).isRightExactLinear)
    (fun d ↦ (hb.cocontinuousLinear_right d).isRightExactLinear)
  let e₀ := Functor.currying.unitIso.app U.toFunctor
  have e₀app : ∀ c d, (e₀.hom.app c).app d = 𝟙 _ := fun c d ↦ by simp [e₀]
  have e₀app' : ∀ c d, (e₀.inv.app c).app d = 𝟙 _ := fun c d ↦ by simp [e₀]
  let e : U ≅ F :=
    { hom := { toNatTrans := e₀.hom
               comm := fun c b d ↦ by
                 rw [e₀app, e₀app]
                 exact (Category.comp_id _).trans
                   ((middleBalance_middle hU c b d).symm.trans (Category.id_comp _).symm) }
      inv := { toNatTrans := e₀.inv
               comm := fun c b d ↦ by
                 rw [e₀app', e₀app']
                 exact (Category.comp_id _).trans
                   ((middleBalance_middle hU c b d).trans (Category.id_comp _).symm) }
      hom_inv_id := BalancedFunctor.hom_ext e₀.hom_inv_id
      inv_hom_id := BalancedFunctor.hom_ext e₀.inv_hom_id }
  obtain ⟨T, hT, γ⟩ := exists_of_data (T := tensorCat hU) (AlgebraComposite.proj hU) hb
    (AlgebraComposite.middle hU) (AlgebraComposite.middle_crossing hU) (hU.of_iso e hb)
  exact ⟨T, congrArg TensorCat.toPresentableLinearCategory hT, γ⟩

/-- Composable central algebras have a composite. -/
theorem exists_composition {k : Type w} [CommRing k]
    {A B E : BraidedTensorCat.{w, w, w + 1} k} (C : CentralAlgebra A B) (D : CentralAlgebra B E) :
    ∃ T : CentralAlgebra A E, Nonempty (CentralAlgebraComposition C D T) := by
  obtain ⟨P, U, hU⟩ := C.exists_isBalancedDeligneKellyProduct D
  obtain ⟨T, -, γ⟩ := exists_of_isBalancedDeligneKellyProduct C D P U hU
  exact ⟨T, γ⟩

end CentralAlgebraComposition

end Canon
