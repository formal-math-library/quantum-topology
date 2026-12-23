import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.RightModule.LocalBraiding

/-!
# The local right modules form a fusion subcategory

The local modules contain the unit and are closed under tensor products, retracts and direct
sums, so they form a fusion category as soon as the right modules form one.

## Main results

* `TensorCat.RightMod.isLocal_biprod`: a direct sum of local modules is local.
* `TensorCat.RightMod.isFusion_isLocal_fullSubcategory`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits BraidedCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] {A : C} [MonObj A]

/-- A direct sum of two local modules is local. -/
theorem RightMod.isLocal_biprod {M N : RightMod A} (b : BinaryBicone M N) (hb : b.IsBilimit)
    (hM : isLocal A M) (hN : isLocal A N) : isLocal A b.pt := by
  have ht : b.fst.1 ≫ b.inl.1 + b.snd.1 ≫ b.inr.1 = 𝟙 b.pt.X :=
    congrArg Subtype.val (IsBilimit.binary_total hb)
  have key : ∀ {L : RightMod A} (p : b.pt ⟶ L), isLocal A L →
      ((β_ b.pt.X A).hom ≫ (β_ A b.pt.X).hom ≫ b.pt.act) ≫ p.1 = b.pt.act ≫ p.1 := fun p hL => by
    simp only [Category.assoc, p.2]
    rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc]
    exact congrArg (_ ≫ ·) hL
  show (β_ b.pt.X A).hom ≫ (β_ A b.pt.X).hom ≫ b.pt.act = b.pt.act
  have hsum : ∀ f : b.pt.X ⊗ A ⟶ b.pt.X,
      f = (f ≫ b.fst.1) ≫ b.inl.1 + (f ≫ b.snd.1) ≫ b.inr.1 := fun f => by
    simp only [Category.assoc, ← Preadditive.comp_add, ht, Category.comp_id]
  rw [hsum ((β_ b.pt.X A).hom ≫ _), key b.fst hM, key b.snd hN]
  exact (hsum b.pt.act).symm

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The local right modules are a thick monoidal class. -/
instance RightMod.isThickMonoidal_isLocal : IsThickMonoidal (isLocal A) where
  of_retract r h := isLocal_retract r h
  prop_biprod := isLocal_biprod

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C]

/-- Over an algebraically closed field, the local right modules are a fusion category when the
right modules form one. -/
theorem RightMod.isFusion_isLocal_fullSubcategory [IsFusion k (RightMod A)] :
    IsFusion k (RightMod.isLocal A).FullSubcategory :=
  IsThickMonoidal.isFusion_fullSubcategory k _

end TensorCat
