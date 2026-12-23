import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ListBlock

/-!
# Lists of discs renumbered or with an empty disc

The identification for renumbered discs is the identity. That for a disc left out inserts the unit
at the place of that disc and is the identity on the others.

## Main results

* `Canon.DiscTuple.relabelListIso_app`: renumbered discs;
* `Canon.DiscTuple.addUnitListIso_zero_cons`, `Canon.DiscTuple.addUnitListIso_succ_cons`: a disc
  left out.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscTuple

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {r : ℕ}

/-- The renumbered product is the product of the renumbered tuple. -/
theorem relabelListIso_obj (τ : Equiv.Perm (Fin r)) (X : Fin r → A) : ∀ L : List (Fin r),
    tensorList X (L.flatMap (relabelBlocks τ)) = tensorList ((relabel A τ).obj X) L
  | [] => rfl
  | b :: L => congrArg (X (τ b) ⊗ ·) (relabelListIso_obj τ X L)

/-- The identification for renumbered discs is the identity. -/
theorem relabelListIso_app (τ : Equiv.Perm (Fin r)) (X : Fin r → A) : ∀ L : List (Fin r),
    (relabelListIso A τ L).hom.app X = eqToHom (relabelListIso_obj τ X L)
  | [] => (Category.comp_id _).trans rfl
  | b :: L => by
    have key {x R R' : A} (g : R ⟶ R') :
        (x ◁ (λ_ R).inv ≫ (α_ x (𝟙_ A) R).inv) ≫ ((ρ_ x).hom ⊗ₘ g) = x ◁ g := by
      rw [tensorHom_def]; monoidal
    refine (tensorListBlockIso_cons X _ _ b L).trans ((key _).trans ?_)
    rw [show (tensorListBlockIso X _ _ L).hom = _ from relabelListIso_app τ X L]
    exact whiskerLeft_eqToHom _ _

/-- An empty disc in front. -/
theorem addUnitListIso_zero_cons (L : List (Fin (r + 1))) (X : Fin r → A) :
    (addUnitListIso A (0 :: L)).hom.app X =
      (λ_ (tensorList X (L.flatMap (addUnitBlocks r)))).inv ≫
        𝟙_ A ◁ (addUnitListIso A L).hom.app X :=
  (tensorListBlockIso_cons X _ _ 0 L).trans (congrArg _ (id_tensorHom _ _))

/-- A disc which is not empty in front. -/
theorem addUnitListIso_succ_cons (i : Fin r) (L : List (Fin (r + 1))) (X : Fin r → A) :
    (addUnitListIso A (i.succ :: L)).hom.app X = X i ◁ (addUnitListIso A L).hom.app X := by
  have key {R R' x : A} (g : R ⟶ R') :
      (x ◁ (λ_ R).inv ≫ (α_ x (𝟙_ A) R).inv) ≫ ((ρ_ x).hom ⊗ₘ g) = x ◁ g := by
    rw [tensorHom_def]; monoidal
  exact (tensorListBlockIso_cons X _ _ i.succ L).trans (key _)

end Canon.DiscTuple

end
