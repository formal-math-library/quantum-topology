/-
Module functors among the bimodule functors of induced bimodule categories.
-/
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms
import Canon.TensorCat.Picard.ModuleCat

/-!
# Module functors between induced bimodule categories

* `TensorCat.SemisimpleModuleCat.underlying`: the functor of a bimodule functor, on the module
  categories.
* `TensorCat.SemisimpleModuleCat.IsModuleFunctor.of_iso`,
  `TensorCat.SemisimpleModuleCat.IsModuleFunctor.of_inverse`: module functors are closed under
  isomorphisms and inverses.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N : SemisimpleModuleCat k C}

/-- The functor of a bimodule functor between induced bimodule categories. -/
abbrev underlying (F : M.toBimod ⟶ N.toBimod) : M.carrier ⥤ N.carrier :=
  F.toFunctor

instance (F : M.toBimod ⟶ N.toBimod) : (underlying F).LeftLinear C.carrier :=
  F.leftLinear

/-- A bimodule functor isomorphic to a module functor is one. -/
theorem IsModuleFunctor.of_iso {F G : M.toBimod ⟶ N.toBimod} (i : F ≅ G)
    (hF : IsModuleFunctor F) : IsModuleFunctor G := fun (m : M.toBimod.carrier) x => by
  have h₁ := i.hom.2.1 x m
  have h₂ := i.hom.2.2 m x
  rw [hF m x] at h₂
  have : IsIso (i.hom.1.app (m ⊙ᵣ x)) :=
    ⟨i.inv.1.app (m ⊙ᵣ x), congrArg (fun t => NatTrans.app (Subtype.val t) (m ⊙ᵣ x)) i.hom_inv_id,
      congrArg (fun t => NatTrans.app (Subtype.val t) (m ⊙ᵣ x)) i.inv_hom_id⟩
  exact (cancel_epi (i.hom.1.app (m ⊙ᵣ x))).1 (h₂.symm.trans h₁)

/-- An inverse of a module functor is a module functor. -/
theorem IsModuleFunctor.of_inverse {F : M.toBimod ⟶ N.toBimod} {J : N.toBimod ⟶ M.toBimod}
    (hF : IsModuleFunctor F) (η₁ : F ≫ J ≅ 𝟙 _) (η₂ : J ≫ F ≅ 𝟙 _) : IsModuleFunctor J := by
  have hFJ : IsModuleFunctor (F ≫ J) := IsModuleFunctor.of_iso η₁.symm (G := F ≫ J) fun _ _ => rfl
  have key : ∀ (m : M.toBimod.carrier) (x : C.carrier), δᵣ J.toFunctor (F.toFunctor.obj m) x =
      δₗ J.toFunctor x (F.toFunctor.obj m) := fun m x => by
    have h := hFJ m x
    change J.toFunctor.map (δᵣ F.toFunctor m x) ≫ δᵣ J.toFunctor (F.toFunctor.obj m) x =
      J.toFunctor.map (δₗ F.toFunctor x m) ≫ δₗ J.toFunctor x (F.toFunctor.obj m) at h
    rw [hF m x] at h
    exact (cancel_epi (J.toFunctor.map (δₗ F.toFunctor x m))).1 h
  intro (n : N.toBimod.carrier) x
  let e : F.toFunctor.obj (J.toFunctor.obj n) ≅ n := (FinBimodCat.toFunctorIso η₂).app n
  have h₁ := δᵣ_naturality_left J.toFunctor e.hom x
  have h₂ := δₗ_naturality_right J.toFunctor x e.hom
  refine (cancel_epi (J.toFunctor.map (e.hom ⊵ᵣ x))).1 (h₁.trans ?_)
  rw [key]
  exact h₂.symm

end SemisimpleModuleCat

end TensorCat

end
