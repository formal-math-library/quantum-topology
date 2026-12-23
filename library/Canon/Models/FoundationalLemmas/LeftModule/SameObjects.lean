import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Models.FoundationalLemmas.LeftModule.ActionModule

/-!
# Algebras with the same objects

Two monoid structures on the same type give algebras with the same values on objects, and a module
over one of them is none over the other.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FoundationalLemmas.MonoidAction

attribute [local instance] isDeltaMonoidal_prodTypes

/-- The truth values with the conjunction. -/
@[reducible] def andMonoid : Monoid Bool where
  mul := (· && ·)
  one := true
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- The truth values with the disjunction. -/
@[reducible] def orMonoid : Monoid Bool where
  mul := (· || ·)
  one := false
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- **Equal objects do not give equal algebras.**  Two different algebras with the same values on
objects and a module over the first. -/
theorem exists_same_objects :
    ∃ (A A' : NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1))
      (M : NDelta.{1} 1 ⟶ (selfTensored prodTypes : SSet.{1})),
      IsLeftModuleObject prodTypes A M ∧ IsDeltaAlg (𝟙 (NDelta.{1} 1)) prodTypes A' ∧
        M ≫ selfTensored.toBase prodTypes = 𝟙 _ ∧
        (∀ v, A.app (op ⦋0⦌) v = A'.app (op ⦋0⦌) v) ∧ A ≠ A' := by
  let act : @MulAction Bool Bool andMonoid := @Monoid.toMulAction Bool andMonoid
  refine ⟨@monoidAlg Bool andMonoid, @monoidAlg Bool orMonoid, @actionModule Bool Bool andMonoid act,
    @isLeftModuleObject_actionModule Bool Bool andMonoid act,
    @isDeltaAlg_monoidAlg Bool orMonoid, ?_, fun v => ?_, fun h => ?_⟩
  · rw [selfTensored.toBase, ← Category.assoc, @actionModule_toOperad Bool Bool andMonoid act,
      monoidAlg_snd]
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective v
    refine app_ext_of_isPullback isPullback_prodTypes ?_ ?_
    · exact ((congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ x))
        (@monoidAlg_fst Bool andMonoid)).trans (nerveMap_app_mk₀ _ _)).trans
          ((congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ x))
            (@monoidAlg_fst Bool orMonoid)).trans (nerveMap_app_mk₀ _ _)).symm
    · exact (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ x))
        (@monoidAlg_snd Bool andMonoid)).trans (congrArg (fun φ => φ.app (op ⦋0⦌)
          (ComposableArrows.mk₀ x)) (@monoidAlg_snd Bool orMonoid)).symm
  · let f : obj 0 ⟶ obj 1 := arrow (SimplexCategory.σ (0 : Fin 1))
    have e : (ComposableArrows.mk₁ ((@monoidFam Bool andMonoid).map f) :
          ComposableArrows TypeProd 1) = ComposableArrows.mk₁ ((@monoidFam Bool orMonoid).map f) :=
      (((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
        (@monoidAlg_fst Bool andMonoid)).trans (nerveMap_app_mk₁ _ f)).symm.trans
        (congrArg (fun A => (A ≫ prodFst).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h)).trans
        ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
          (@monoidAlg_fst Bool orMonoid)).trans (nerveMap_app_mk₁ _ f))
    have e₁ : (@monoidFam Bool andMonoid).map f = (@monoidFam Bool orMonoid).map f :=
      eq_of_heq (congr_arg_heq (fun s : ComposableArrows TypeProd 1 => s.hom) e)
    let j : Fin ((DeltaN.cut 1).obj (obj 1)).card := cell (obj 1) 0 Nat.zero_lt_one
    have key : ∀ (m : Monoid Bool) v, ((@monoidFam Bool m).map f).map j v = m.one := fun m v => by
      change @intervalProd Bool m (@factor Bool m _ _ f j v) (vert f j) (vert f (j + 1)) = _
      have h0 : ∀ k, vert f k = 0 := fun k => Nat.le_zero.1 (vert_le f k)
      rw [h0, h0]
      exact @intervalProd_self Bool m _ _
    let v : ∀ i, ((@monoidFam Bool andMonoid).map f).index i = some j →
        ((@monoidFam Bool andMonoid).obj (obj 0)).mem i := fun _ _ => true
    have := TypeProd.map_eq_of_eq e₁ j v
    have h₁ : (true : Bool) = false := (key andMonoid v).symm.trans (this.trans (key orMonoid _))
    exact Bool.noConfusion h₁

end FoundationalLemmas.MonoidAction
