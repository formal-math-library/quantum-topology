/-
Modules over an algebra of a braided category, as modules over an algebra of its Drinfeld centre.
-/
import Canon.Lemmas.Published5.LocalCentre
import Canon.Lemmas.Published5.ToCentre
import Canon.Lemmas.TensorCat.RightModule.LocalCentre

/-!
# Algebras of a braided category in its Drinfeld centre

An algebra `A` of a braided monoidal category `C` is an algebra of the Drinfeld centre of `C`, with
the half-braiding `c_{A,-}`.  The right `A`-modules with the tensor product
`TensorCat.RightMod.monoidal` are the right modules `Published5.CentralMod`, and on the local
modules of `C` the half-braidings `Published5.CentralMod.halfBraidingIso` are
`Published5.RightMod.halfBraidingIso`.

## Main definitions

* `Published5.ofRight V`: a right module over `A` as an object of `CentralMod (toCentre A)`.
* `Published5.localToCentre M`: a local module over `A` as a local module over `toCentre A`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory Limits TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- A right module over an algebra `A` of a braided category as a right module over the algebra
`toCentre A` of the Drinfeld centre. -/
noncomputable def rightToCentre (V : RightMod A) : RightMod (toCentre A) where
  X := toCentre V.X
  act := homMk (X := toCentre V.X ⊗ toCentre A) (Y := toCentre V.X) V.act fun U => by
    have h : V.act ▷ U ≫ (β_ V.X U).hom = ((α_ V.X A U).hom ≫ V.X ◁ (β_ A U).hom ≫
        (α_ V.X U A).inv ≫ (β_ V.X U).hom ▷ A ≫ (α_ U V.X A).hom) ≫ U ◁ V.act := by
      rw [braiding_naturality_left, braiding_tensor_left_hom]
    exact h
  act_one := hom_ext V.act_one
  act_mul := by
    have h : (α_ V.X A A).hom ≫ V.X ◁ μ[A] ≫ V.act = V.act ▷ A ≫ V.act := by
      rw [V.act_mul, Iso.hom_inv_id_assoc]
    rw [Iso.eq_inv_comp]
    exact hom_ext h

/-- A local module over an algebra `A` of a braided category as a local module over the algebra
`toCentre A` of the Drinfeld centre. -/
noncomputable def localToCentre (M : LocalMod A) : LocalMod (toCentre A) :=
  LocalMod.ofRightMod (rightToCentre ((LocalMod.toRightMod A).obj M)) (hom_ext M.act_local)

variable [IsCommMonObj A]

/-- A right module over a commutative algebra `A` of a braided category as a module of
`CentralMod (toCentre A)`. -/
noncomputable def ofRight (V : RightMod A) : CentralMod (toCentre A) :=
  CentralMod.ofRightMod
    { X := V.X
      act := V.act
      act_one := (congrArg (fun f : 𝟙_ C ⟶ A => V.X ◁ f ≫ V.act)
        (Category.id_comp η[A])).trans V.act_one
      act_mul := (congrArg (fun f : A ⊗ A ⟶ A => V.X ◁ f ≫ V.act)
        (Category.id_comp μ[A])).trans V.act_mul }

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projections onto the tensor products over `A` and over `toCentre A` are the same. -/
theorem tensorπ_ofRight (V W : RightMod A) :
    CentralMod.tensorπ (ofRight V) (ofRight W) = RightMod.tensorπ V W :=
  rfl

/-- The half-braiding of a local module `M` of a braided category in the centre of the right modules
over `toCentre A` is the one that the braiding `c_{M,V}` induces. -/
theorem val_halfBraidingIso_localToCentre (M : LocalMod A) (V : RightMod A) :
    CentralMod.val (CentralMod.halfBraidingIso (localToCentre M) (ofRight V)).hom =
      (RightMod.halfBraidingIso (M := (LocalMod.toRightMod A).obj M) M.act_local V).hom.1 :=
  rfl

end Published5
