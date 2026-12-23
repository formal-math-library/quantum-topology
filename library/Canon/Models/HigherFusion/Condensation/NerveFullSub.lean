import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherFusion.Condensation.MonadExtension
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Maps into the nerve of a full subcategory

A map of 1-uple simplicial spaces into the nerve of a category with discrete levels all of whose
vertices lie in a full subcategory factors through the nerve of the subcategory.

## Main results

* `HigherFusion.exists_factor_nerve_fullSubcategory`: the factorisation.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion

variable {C : Type u} [Category.{u} C] (P : ObjectProperty C)

/-- A map into the nerve of a category with discrete levels whose values have all their objects
in a full subcategory factors through the nerve of that subcategory. -/
theorem exists_factor_nerve_fullSubcategory {W : NUpleSimplicialSpace.{u} 1}
    (G : W ⟶ discreteSpace.obj (nerve C))
    (hG : ∀ (k : (Fin 1 → SimplexCategory)ᵒᵖ) (x : (W.obj k) _⦋0⦌)
      (i : Fin ((k.unop 0).len + 1)),
      P ((show ComposableArrows C (k.unop 0).len from (G.app k).app (op ⦋0⦌) x).obj i)) :
    ∃ H : W ⟶ discreteSpace.obj (nerve P.FullSubcategory),
      H ≫ discreteSpace.map (nerveMap P.ι) = G := by
  let f : ∀ k : (Fin 1 → SimplexCategory)ᵒᵖ,
      (W.obj k) _⦋0⦌ → ComposableArrows P.FullSubcategory (k.unop 0).len :=
    fun k x => P.lift (show ComposableArrows C (k.unop 0).len from (G.app k).app (op ⦋0⦌) x)
      (hG k x)
  have hf : ∀ (k : (Fin 1 → SimplexCategory)ᵒᵖ) (x : (W.obj k) _⦋0⦌),
      (nerveMap P.ι).app (op (k.unop 0))
        (show (nerve P.FullSubcategory).obj (op (k.unop 0)) from f k x) =
        (G.app k).app (op ⦋0⦌) x :=
    fun k x => rfl
  have hconst : ∀ k, ∃ φ : W.obj k ⟶ (discreteSpace.obj (nerve P.FullSubcategory)).obj k,
      ∀ x, φ.app (op ⦋0⦌) x = f k x := by
    intro k
    refine ⟨discreteHomEquiv.symm (SSet.π₀.lift (f k) fun a b e => ?_), fun x =>
      ((discreteHomEquiv_mk _ x).symm.trans
        (congrFun (discreteHomEquiv.apply_symm_apply _) (SSet.π₀.mk x))).trans rfl⟩
    refine Condensation.injective_nerveMap_app P _ ?_
    erw [hf, hf]
    exact discrete_app_edge (G.app k) e
  choose φ hφ using hconst
  refine ⟨{ app := φ, naturality := fun k k' θ => ?_ }, ?_⟩
  · refine discrete_hom_ext fun x => Condensation.injective_nerveMap_app P _ ?_
    have h := congrArg (fun t => t.app (op ⦋0⦌) x) (G.naturality θ)
    change (nerveMap P.ι).app (op (k'.unop 0)) ((φ k').app _ ((W.map θ).app _ x)) =
      (nerveMap P.ι).app (op (k'.unop 0)) ((nerve _).map _ ((φ k).app _ x))
    rw [hφ, hφ]
    exact h
  · ext1
    funext k
    refine discrete_hom_ext fun x => ?_
    change (nerveMap P.ι).app (op (k.unop 0)) ((φ k).app _ x) = _
    rw [hφ]
    rfl

end HigherFusion
