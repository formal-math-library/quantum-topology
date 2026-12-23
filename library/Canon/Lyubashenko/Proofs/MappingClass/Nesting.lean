/-
The two nestings of the tensor power.
-/
import Canon.BraidRep.AtFactor
import Canon.Lyubashenko.Proofs.MappingClass.Closed

/-!
# The two nestings

The tensor power nested to the right is the one nested to the left, and an automorphism in a
factor corresponds to the tower of that automorphism of the last factor.

## Main definitions

* `Lyubashenko.MappingClass.nestingIso`: the isomorphism.
* `Lyubashenko.MappingClass.atFactorHom`: the action of the twists on the right-nested power.

## Main results

* `Lyubashenko.MappingClass.atFactorHom_meridian`: the twists in a factor are the meridians.
-/

universe w v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The first factor, moved into the power nested to the left. -/
def prependIso (F : C) : ∀ n, F ⊗ leftPow F n ≅ leftPow F (n + 1)
  | 0 => ρ_ F ≪≫ (λ_ F).symm
  | n + 1 => (α_ F (leftPow F n) F).symm ≪≫ whiskerRightIso (prependIso F n) F

/-- The power nested to the right is the one nested to the left. -/
def nestingIso (F : C) : ∀ n, BraidRep.tensorPow F n ≅ leftPow F n
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso F (nestingIso F n) ≪≫ prependIso F n

variable {F : C} (M : F ≅ F)

/-- The first factor in the power nested to the left. -/
theorem intertwines_prependIso_zero : ∀ n,
    Intertwines (prependIso F n).hom (onLeft F (leftPow F n) (unitOfIso M))
      (tower (meridianAt M) 1 (n + 1))
  | 0 => by
    rw [tower_self]
    show ((ρ_ F).hom ≫ (λ_ F).inv) ≫ 𝟙_ C ◁ M.hom = M.hom ▷ 𝟙_ C ≫ (ρ_ F).hom ≫ (λ_ F).inv
    simp
  | n + 1 => by
    rw [tower_succ _ (by omega)]
    refine (intertwines_carry (α_ F (leftPow F n) F).symm
      (onLeft F (leftPow F n ⊗ F) (unitOfIso M))).comp ?_
    rw [carry_associator_onLeft]
    exact (intertwines_prependIso_zero n).onLeft F

/-- The other factors in the power nested to the left. -/
theorem intertwines_prependIso_succ : ∀ {n l : ℕ}, 1 ≤ l → l ≤ n →
    Intertwines (prependIso F n).hom (onRight F (leftPow F n) (tower (meridianAt M) l n))
      (tower (meridianAt M) (l + 1) (n + 1))
  | 0, l, h, h' => absurd (h.trans h') (by omega)
  | n + 1, l, h, h' => by
    rcases h'.lt_or_eq with h' | rfl
    · rw [tower_succ _ (by omega), tower_succ _ (by omega)]
      refine (intertwines_carry (α_ F (leftPow F n) F).symm
        (onRight F (leftPow F n ⊗ F) (onLeft _ F (tower (meridianAt M) l n)))).comp ?_
      rw [carry_associator_middle]
      exact (intertwines_prependIso_succ (by omega) (by omega)).onLeft F
    · rw [tower_self, tower_self]
      refine (intertwines_carry (α_ F (leftPow F n) F).symm
        (onRight F (leftPow F n ⊗ F) (onRight (leftPow F n) F (unitOfIso M)))).comp ?_
      rw [carry_associator_onRight]
      exact intertwines_exchange _ _

/-- An automorphism in a factor is the tower of the automorphism of the last factor. -/
theorem intertwines_atFactor : ∀ {n : ℕ} (j : Fin n),
    Intertwines (nestingIso F n).hom (unitOfIso (atFactor M n j))
      (tower (meridianAt M) (j + 1) n)
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ((intertwines_exchange' (nestingIso F n).hom (unitOfIso M))).comp
        (intertwines_prependIso_zero M n)
    · rw [Fin.val_succ]
      exact ((intertwines_atFactor i).onRight F).comp
        (intertwines_prependIso_succ M (by omega) i.isLt)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The action of the left-nested power on the forms of the right-nested one. -/
def atFactorHom (F : C) (g : ℕ) :
    (End (leftPow F g))ˣ →*
      ((BraidRep.tensorPow F g ⟶ 𝟙_ C) ≃ₗ[k] (BraidRep.tensorPow F g ⟶ 𝟙_ C)) ⧸
      Subgroup.center ((BraidRep.tensorPow F g ⟶ 𝟙_ C) ≃ₗ[k] (BraidRep.tensorPow F g ⟶ 𝟙_ C)) :=
  (projAction k (BraidRep.tensorPow F g) (𝟙_ C)).comp (carry (nestingIso F g).symm)

/-- The twists in a factor are the meridians. -/
theorem atFactorHom_meridian {g : ℕ} (j : Fin g) :
    atFactorHom k F g (tower (meridianAt M) (j + 1) g) =
      QuotientGroup.mk (Linear.homCongr k (atFactor M g j) (Iso.refl (𝟙_ C))) := by
  rw [← projAction_unitOfIso]
  refine congrArg (projAction k _ _) (units_ext ?_)
  have h : (nestingIso F g).hom ≫ (tower (meridianAt M) (j + 1) g).1.asHom =
      (unitOfIso (atFactor M g j)).1.asHom ≫ (nestingIso F g).hom := intertwines_atFactor M j
  show (nestingIso F g).hom ≫ (tower (meridianAt M) (j + 1) g).1.asHom ≫ (nestingIso F g).inv = _
  rw [reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

end Lyubashenko.MappingClass
