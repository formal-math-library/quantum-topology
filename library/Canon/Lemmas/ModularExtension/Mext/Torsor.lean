/-
The action of the classes of modular extensions of super vector spaces on those of a
super-modular category, from the charge.
-/
import Canon.Lemmas.ModularExtension.Mext.ChargeEquivalence
import Canon.Lemmas.ModularExtension.Mext.ChargeRatio
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.ClassGroup

/-!
# The torsor of the modular extensions of a super-modular category, from the charge

The charge of a modular extension is the same for equivalent extensions, so it is a function
`TensorCat.Mext.charge` on the classes.  For a super-modular category `B` it separates the
classes (`TensorCat.ModularExtension.mk_eq_mk_of_charge_eq`) and the quotient of two of its
values is a sixteenth root of unity
(`TensorCat.ModularExtension.charge_div_charge_pow_sixteen`); on the classes of modular
extensions of super vector spaces it is the braiding invariant, an isomorphism onto the group
of the sixteenth roots of unity.

Hence, as soon as a modular extension of `B` and one of `sVec` always have a product over
`sVec`, and the charge of a product is the product of the charges, the classes of modular
extensions of `sVec` act on those of `B` by products, and the action is free and transitive:
all the laws are identities between charges.

## Main results

* `TensorCat.ModularExtension.charge_eq_invariant`: the charge of a modular extension of
  `sVec` is its braiding invariant.
* `TensorCat.Mext.charge`, `TensorCat.Mext.charge_injective`: the charge of a class.
* `TensorCat.Mext.exists_mulAction_of_isProductOverSVec`: the action and the torsor, from the
  existence of products and the multiplicativity of the charge.
-/

universe u

namespace TensorCat

open CategoryTheory

/-- The charge of a modular extension of the category of super vector spaces is its braiding
invariant. -/
theorem ModularExtension.charge_eq_invariant (E : ModularExtension SVec.1) :
    E.charge = Sixteen.invariant E := by
  let _ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  obtain ⟨θ, hθ⟩ := E.exists_isPositiveTwist
  rw [E.charge_eq hθ]
  exact E.isMinimalExtension.centralCharge_eq_of_isPositiveTwist hθ
    (Sixteen.isInvariant_invariant E)

namespace Mext

section Charge

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- The charge of a class of modular extensions: the charge of any extension in the class. -/
noncomputable def charge : Mext B → ℂ :=
  Quot.lift ModularExtension.charge fun _ _ h =>
    ModularExtension.charge_eq_of_isEquivalentExtension h.isEquivalentExtension

/-- The charge of a class of modular extensions is not zero. -/
theorem charge_ne_zero (x : Mext B) : x.charge ≠ 0 := by
  induction x using Quot.ind with | _ E => ?_
  exact E.charge_ne_zero

variable [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryBraidedFusion B]

/-- The charge separates the classes of modular extensions of a super-modular category. -/
theorem charge_injective {θ : 𝟭 B ≅ 𝟭 B} (hB : IsSuperModular B θ) :
    Function.Injective (charge (B := B)) := by
  intro x y h
  induction x using Quot.ind with | _ E => ?_
  induction y using Quot.ind with | _ E' => ?_
  exact ModularExtension.mk_eq_mk_of_charge_eq θ hB E E' h

/-- The quotient of the charges of two classes of modular extensions of a super-modular
category is a sixteenth root of unity. -/
theorem charge_div_charge_pow_sixteen {θ : 𝟭 B ≅ 𝟭 B} (hB : IsSuperModular B θ)
    (x y : Mext B) : (y.charge / x.charge) ^ 16 = 1 := by
  induction x using Quot.ind with | _ E => ?_
  induction y using Quot.ind with | _ E' => ?_
  exact ModularExtension.charge_div_charge_pow_sixteen θ hB E E'

end Charge

section SVec

attribute [local instance] Sixteen.classCommGroup

/-- The charge of a class of modular extensions of `sVec` is its image under the isomorphism
with the sixteenth roots of unity. -/
theorem charge_eq_classMulEquiv (g : Mext SVec.1) :
    g.charge = ((Sixteen.classMulEquiv g : ℂˣ) : ℂ) := by
  induction g using Quot.ind with | _ E => ?_
  exact E.charge_eq_invariant

/-- The charge of a product of classes of modular extensions of `sVec` is the product of the
charges. -/
theorem charge_mul (g h : Mext SVec.1) : (g * h).charge = g.charge * h.charge := by
  rw [charge_eq_classMulEquiv, charge_eq_classMulEquiv, charge_eq_classMulEquiv, map_mul]
  rfl

/-- The charge of the identity class of modular extensions of `sVec` is `1`. -/
theorem charge_one : (1 : Mext SVec.1).charge = 1 := by
  rw [charge_eq_classMulEquiv, map_one]
  rfl

/-- The charge separates the classes of modular extensions of `sVec`. -/
theorem charge_injective_sVec : Function.Injective (charge (B := SVec.1)) := by
  intro g h e
  rw [charge_eq_classMulEquiv, charge_eq_classMulEquiv] at e
  exact Sixteen.classMulEquiv.injective (Subtype.ext (Units.ext e))

/-- Every sixteenth root of unity is the charge of a class of modular extensions of `sVec`. -/
theorem exists_charge_eq {z : ℂ} (hz : z ^ 16 = 1) : ∃ g : Mext SVec.1, g.charge = z :=
  ⟨Sixteen.classMulEquiv.symm (rootsOfUnity.mkOfPowEq z hz), by
    rw [charge_eq_classMulEquiv, MulEquiv.apply_symm_apply]
    rfl⟩

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B]

/-- **The torsor of the modular extensions of a super-modular category, from the charge.**
Let `B` be a super-modular category such that every modular extension of `B` and every modular
extension of `sVec` have a product over `sVec`, and such that the charge of a product is the
product of the charges.  Then the group of the classes of modular extensions of `sVec` acts on
the set of the classes of modular extensions of `B`, a class acting on a class by any product
of representatives, and for each ordered pair of classes of `Mext B` exactly one class of
`Mext(sVec)` carries the first to the second. -/
theorem exists_mulAction_of_isProductOverSVec {θ : 𝟭 B ≅ 𝟭 B} (hB : IsSuperModular B θ)
    (hex : ∀ (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1),
      ∃ E₃ : ModularExtension B, IsProductOverSVec E₁ E₂ E₃)
    (hch : ∀ (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1) (E₃ : ModularExtension B),
      IsProductOverSVec E₁ E₂ E₃ → E₃.charge = E₁.charge * E₂.charge) :
    letI : Group (Mext SVec.1) := Sixteen.classCommGroup.toGroup
    ∃ _ : MulAction (Mext SVec.1) (Mext B),
      (∀ (g : Mext SVec.1) (x : Mext B) (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1)
        (E₃ : ModularExtension B), Mext.mk E₁ = x → Mext.mk E₂ = g →
        IsProductOverSVec E₁ E₂ E₃ → g • x = Mext.mk E₃) ∧
      ∀ x y : Mext B, ∃! g : Mext SVec.1, g • x = y := by
  have hinj := charge_injective hB
  -- the class with the product of the charges
  have hy : ∀ (g : Mext SVec.1) (x : Mext B), ∃ y : Mext B, y.charge = g.charge * x.charge := by
    intro g x
    induction g using Quot.ind with | _ E₂ => ?_
    induction x using Quot.ind with | _ E₁ => ?_
    obtain ⟨E₃, h₃⟩ := hex E₁ E₂
    exact ⟨Mext.mk E₃, (hch E₁ E₂ E₃ h₃).trans (mul_comm _ _)⟩
  choose f hf using hy
  refine ⟨{ smul := f
            one_smul := fun x => hinj ((hf 1 x).trans (by rw [charge_one, one_mul]))
            mul_smul := fun g h x => hinj ?_ }, ?_, ?_⟩
  · change (f (g * h) x).charge = (f g (f h x)).charge
    rw [hf, hf, hf, charge_mul, mul_assoc]
  · rintro g x E₁ E₂ E₃ rfl rfl h₃
    exact hinj ((hf _ _).trans ((mul_comm _ _).trans (hch E₁ E₂ E₃ h₃).symm))
  · intro x y
    obtain ⟨g, hg⟩ := exists_charge_eq (charge_div_charge_pow_sixteen hB x y)
    refine ⟨g, hinj ((hf g x).trans ?_), fun g' hg' => charge_injective_sVec ?_⟩
    · rw [hg, div_mul_cancel₀ _ (charge_ne_zero x)]
    · have h := hf g' x
      rw [show f g' x = y from hg'] at h
      rw [hg, h, mul_div_cancel_right₀ _ (charge_ne_zero x)]

end SVec

end Mext

end TensorCat
