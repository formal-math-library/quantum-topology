import Canon.BraidRep.AtFactor
import Canon.BraidRep.AtPair
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Thirteen

/-!
# Two factors of the coend for the modular category of `ℤ/3`

On `F ⊗ F`, with the basis `e_x ⊗ e_y`, the twists of one factor, of two adjacent strands and of a
strand with all that follows it are diagonal matrices of powers of `3`.

## Main definitions

* `StatementNotions.diagonalThirteen s`: multiplication of `e_x ⊗ e_y` by `3 ^ (s x y)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace StatementNotions

open TensorCat TensorCat.VecG Lyubashenko.Graded BraidRep

attribute [local instance] fact_prime_thirteen

/-- Multiplication of `e_x ⊗ e_y` by `3 ^ (s x y)`. -/
def diagonalThirteen (s : ZMod 3 → ZMod 3 → ZMod 3) :
    tensorPow thirteenCoend 2 ≅ tensorPow thirteenCoend 2 :=
  monoIso (Equiv.refl (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × PUnit))
    (Obj.DegPreserving.refl _) fun p => cubeRootThirteen ^ (s p.1.toAdd p.2.1.toAdd).val

/-- A diagonal automorphism is determined by its entries. -/
private theorem hom_eq_diagonalThirteen {f : tensorPow thirteenCoend 2 ⟶ tensorPow thirteenCoend 2}
    {s : ZMod 3 → ZMod 3 → ZMod 3}
    (h : ∀ p q : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × PUnit.{1},
      mat f p q = if p = q then (3 : ZMod 13) ^ (s p.1.toAdd p.2.1.toAdd).val else 0) :
    f = (diagonalThirteen s).hom := by
  apply hom_ext
  intro (p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × PUnit.{1})
    (q : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × PUnit.{1})
  refine (h p q).trans ?_
  by_cases e : p = q
  · exact (if_pos e).trans ((if_pos e).trans (Units.val_pow_eq_pow_val cubeRootThirteen _)).symm
  · exact (if_neg e).trans (if_neg e).symm

/-- The twist of the first factor. -/
theorem atFactor_twist_zero :
    atFactor (coendTwistIso cyclicThirteen) 2 0 = diagonalThirteen fun x _ => x ^ 2 := by
  ext1
  refine hom_eq_diagonalThirteen fun p q => (mat_whiskerRight _ _ _ _).trans ?_
  rw [mat_coendTwistIso]
  revert p q
  decide

/-- The twist of the second factor. -/
theorem atFactor_twist_one :
    atFactor (coendTwistIso cyclicThirteen) 2 1 = diagonalThirteen fun _ y => y ^ 2 := by
  ext1
  refine hom_eq_diagonalThirteen fun p q => (mat_whiskerLeft thirteenCoend
    ((coendTwistIso cyclicThirteen).hom ▷ 𝟙_ _) p q).trans ?_
  rw [mat_whiskerRight, mat_coendTwistIso]
  revert p q
  decide

/-- The twist of the inner strands of both factors. -/
theorem atPair_twist :
    atPair (coendMonodromyIso cyclicThirteen ≪≫
      (coendTwistIso cyclicThirteen ⊗ᵢ coendTwistIso cyclicThirteen)) 1 0 =
        diagonalThirteen fun x y => (x - y) ^ 2 := by
  ext1
  refine hom_eq_diagonalThirteen fun p q => ?_
  change mat ((α_ thirteenCoend thirteenCoend (𝟙_ _)).inv ≫
    ((coendMonodromyIso cyclicThirteen).hom ≫
      ((coendTwistIso cyclicThirteen).hom ⊗ₘ (coendTwistIso cyclicThirteen).hom)) ▷ 𝟙_ _ ≫
        (α_ thirteenCoend thirteenCoend (𝟙_ _)).hom) p q = _
  rw [associator_inv_eq, associator_hom_eq, mat_mono_comp, mat_comp_mono, mat_whiskerRight,
    coendMonodromyIso, monoIso_hom, mat_mono_comp]
  revert p q
  decide

/-- The twist of the second strand of the first factor with the second factor, which has degree
zero. -/
theorem tail_twist_zero :
    (coendTwistIso cyclicThirteen ⊗ᵢ (twist cyclicThirteen).app (tensorPow thirteenCoend 1)) ≪≫
      rightMonodromyIso cyclicThirteen (tensorPow thirteenCoend 1) =
        diagonalThirteen fun x _ => x ^ 2 := by
  ext1
  refine hom_eq_diagonalThirteen fun p q => ?_
  let Y : VecG (ZMod 13) (toCocycle cyclicThirteen) := thirteenCoend ⊗ 𝟙_ _
  let t : Y ⟶ Y := (twist cyclicThirteen).hom.app Y
  change mat (((coendTwistIso cyclicThirteen).hom ⊗ₘ t) ≫
    (rightMonodromyIso cyclicThirteen Y).hom) p q = _
  rw [rightMonodromyIso, monoIso_hom, mat_comp_mono]
  revert p q
  decide

/-- The twist of the second strand of the second factor. -/
theorem tail_twist_one :
    whiskerLeftIso thirteenCoend ((coendTwistIso cyclicThirteen ⊗ᵢ
      (twist cyclicThirteen).app (tensorPow thirteenCoend 0)) ≪≫
        rightMonodromyIso cyclicThirteen (tensorPow thirteenCoend 0)) =
          diagonalThirteen fun _ y => y ^ 2 := by
  ext1
  refine hom_eq_diagonalThirteen fun p q => ?_
  let Y : VecG (ZMod 13) (toCocycle cyclicThirteen) := 𝟙_ _
  let t : Y ⟶ Y := (twist cyclicThirteen).hom.app Y
  change mat (thirteenCoend ◁ (((coendTwistIso cyclicThirteen).hom ⊗ₘ t) ≫
    (rightMonodromyIso cyclicThirteen Y).hom)) p q = _
  rw [rightMonodromyIso, monoIso_hom, mat_whiskerLeft, mat_comp_mono]
  revert p q
  decide

end StatementNotions

end
