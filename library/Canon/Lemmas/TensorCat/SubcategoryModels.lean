import Canon.Lemmas.TensorCat.RepTrivialOn
import Canon.Lemmas.TensorCat.Vec
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Classes of objects that are almost subcategories of a tensor category

Facts, in Mathlib's terms alone, about classes of objects that have all but one of the closure
properties asked of a subcategory of a tensor category (unit object, tensor products, direct
sums, direct summands).

* Dimensions of finite-dimensional vector spaces: the unit has dimension one, dimensions
  multiply under tensor products, add under direct sums and do not grow under retracts.  Hence
  the nonzero spaces contain the unit and are closed under tensor products and direct sums but
  not under direct summands, and the spaces of dimension at most one contain the unit and are
  closed under tensor products and direct summands but not under direct sums.
* For a monoid `G` acting on objects of a preadditive category `V`, the class `sumOneOn g h c`
  of objects of `Action V G` on which the endomorphisms for `g` and `h` add up to the identity
  plus the endomorphism for `c` contains the unit and is closed under direct summands and
  direct sums.  It is not closed under tensor products: on the sign actions of the four-group
  `ℤˣ × ℤˣ` through its two factors (`fstSignAction`, `sndSignAction`) the elements `(-1, 1)`,
  `(1, -1)`, `(-1, -1)` act by `-1`, `1`, `-1` and by `1`, `-1`, `-1`, and on their tensor
  product by `-1`, `-1`, `1`.
-/

namespace TensorCat.Witnesses

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section Vec

variable {k : Type u} [Field k]

/-- The unit object of finite-dimensional vector spaces has dimension one. -/
theorem fgModuleCat_finrank_unit : finrank k (𝟙_ (FGModuleCat.{u} k)) = 1 :=
  Module.finrank_self k

/-- Dimensions multiply under the tensor product of finite-dimensional vector spaces. -/
theorem fgModuleCat_finrank_tensor (X Y : FGModuleCat.{u} k) :
    finrank k (X ⊗ Y : FGModuleCat.{u} k) = finrank k X * finrank k Y :=
  Module.finrank_tensorProduct (R := k) (S := k) (M := X) (M' := Y)

/-- A retract of a finite-dimensional vector space has at most its dimension. -/
theorem fgModuleCat_finrank_le_of_retract {X Y : FGModuleCat.{u} k} (r : Retract X Y) :
    finrank k X ≤ finrank k Y := by
  have h : Function.Injective r.i.hom.hom :=
    (fgModuleCat_mono_iff_injective r.i).1 inferInstance
  exact LinearMap.finrank_le_finrank_of_injective h

/-- Dimensions add under direct sums of finite-dimensional vector spaces. -/
theorem fgModuleCat_finrank_binaryBicone {X Y : FGModuleCat.{u} k} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) : finrank k b.pt = finrank k X + finrank k Y := by
  have h1 : ∀ x, b.fst.hom.hom (b.inl.hom.hom x) = x := fun x =>
    congrArg (fun f : X ⟶ X => f.hom.hom x) b.inl_fst
  have h2 : ∀ x, b.snd.hom.hom (b.inl.hom.hom x) = 0 := fun x =>
    congrArg (fun f : X ⟶ Y => f.hom.hom x) b.inl_snd
  have h3 : ∀ y, b.fst.hom.hom (b.inr.hom.hom y) = 0 := fun y =>
    congrArg (fun f : Y ⟶ X => f.hom.hom y) b.inr_fst
  have h4 : ∀ y, b.snd.hom.hom (b.inr.hom.hom y) = y := fun y =>
    congrArg (fun f : Y ⟶ Y => f.hom.hom y) b.inr_snd
  have h5 : ∀ v, b.inl.hom.hom (b.fst.hom.hom v) + b.inr.hom.hom (b.snd.hom.hom v) = v :=
    fun v => congrArg (fun f : b.pt ⟶ b.pt => f.hom.hom v) (IsBilimit.binary_total hb)
  have e : b.pt ≃ₗ[k] X × Y :=
    { toFun := fun v => (b.fst.hom.hom v, b.snd.hom.hom v)
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp
      invFun := fun p => b.inl.hom.hom p.1 + b.inr.hom.hom p.2
      left_inv := fun v => h5 v
      right_inv := fun p => by
        ext
        · simp [h1, h3]
        · simp [h2, h4] }
  rw [e.finrank_eq, Module.finrank_prod]

/-- The unit object of finite-dimensional vector spaces is not a zero object. -/
theorem fgModuleCat_not_isZero_unit : ¬ IsZero (𝟙_ (FGModuleCat.{u} k)) := by
  rw [fgModuleCat_isZero_iff_finrank, fgModuleCat_finrank_unit]
  exact one_ne_zero

/-- The tensor product of two nonzero finite-dimensional vector spaces is not zero. -/
theorem fgModuleCat_not_isZero_tensor {X Y : FGModuleCat.{u} k} (hX : ¬ IsZero X)
    (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y : FGModuleCat.{u} k) := by
  rw [fgModuleCat_isZero_iff_finrank] at hX hY ⊢
  rw [fgModuleCat_finrank_tensor]
  exact Nat.mul_ne_zero hX hY

/-- A direct sum of finite-dimensional vector spaces with a nonzero first summand is not
zero. -/
theorem fgModuleCat_not_isZero_binaryBicone {X Y : FGModuleCat.{u} k} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : ¬ IsZero X) : ¬ IsZero b.pt := by
  rw [fgModuleCat_isZero_iff_finrank] at hX ⊢
  rw [fgModuleCat_finrank_binaryBicone b hb]
  omega

/-- Over a field in which `2 ≠ 0`, four times the identity of a finite-dimensional vector
space of nonzero dimension is not zero. -/
theorem fgModuleCat_four_id_ne_zero (h2 : (2 : k) ≠ 0) (Y : FGModuleCat.{u} k)
    (hY : finrank k Y ≠ 0) : 𝟙 Y + 𝟙 Y + (𝟙 Y + 𝟙 Y) ≠ 0 := by
  intro h
  apply hY
  rw [finrank_zero_iff]
  have key : ∀ z : Y, z = 0 := fun z => by
    have h1 : z + z + (z + z) = 0 := congrArg (fun f : Y ⟶ Y => f.hom.hom z) h
    have h3 : (2 : k) • (2 : k) • z = 0 := by rw [two_smul, two_smul]; exact h1
    exact (smul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left h2)).resolve_left h2
  exact ⟨fun x y => by rw [key x, key y]⟩

end Vec

section Action

variable {V : Type u} [Category.{v} V] [Preadditive V] {G : Type w} [Monoid G]

/-- The class of objects of `Action V G` on which the endomorphisms by which two elements `g`
and `h` act add up to the identity plus the endomorphism by which a third element `c` acts. -/
def sumOneOn (g h c : G) : ObjectProperty (Action V G) :=
  fun X => X.ρ g + X.ρ h = 1 + X.ρ c

/-- Membership in `sumOneOn g h c` in terms of the three endomorphisms by which `g`, `h` and
`c` act. -/
theorem sumOneOn_iff (g h c : G) (X : Action V G) (a b d : X.V ⟶ X.V) (ha : X.ρ g = a)
    (hb : X.ρ h = b) (hd : X.ρ c = d) : sumOneOn g h c X ↔ a + b = 𝟙 X.V + d := by
  subst ha hb hd
  exact Iff.rfl

/-- A retract of an object of `sumOneOn g h c` is in `sumOneOn g h c`. -/
theorem sumOneOn_of_retract (g h c : G) {X Y : Action V G} (r : Retract X Y)
    (hY : sumOneOn g h c Y) : sumOneOn g h c X := by
  have h2 : r.i.hom ≫ r.r.hom = 𝟙 X.V := by
    rw [← Action.comp_hom, r.retract, Action.id_hom]
  have hY' : (Y.ρ g : Y.V ⟶ Y.V) + (Y.ρ h : Y.V ⟶ Y.V)
      = 𝟙 Y.V + show Y.V ⟶ Y.V from Y.ρ c := hY
  have key : ((X.ρ g : X.V ⟶ X.V) + X.ρ h) ≫ r.i.hom
      = (𝟙 X.V + show X.V ⟶ X.V from X.ρ c) ≫ r.i.hom := by
    rw [Preadditive.add_comp, Preadditive.add_comp, r.i.comm g, r.i.comm h, r.i.comm c,
      ← Preadditive.comp_add, hY', Preadditive.comp_add, Category.comp_id, Category.id_comp]
  calc (X.ρ g : X.V ⟶ X.V) + X.ρ h
      = (((X.ρ g : X.V ⟶ X.V) + X.ρ h) ≫ r.i.hom) ≫ r.r.hom := by
        rw [Category.assoc, h2, Category.comp_id]
    _ = 𝟙 X.V + show X.V ⟶ X.V from X.ρ c := by
        rw [key, Category.assoc, h2, Category.comp_id]

/-- A direct sum of two objects of `sumOneOn g h c` is in `sumOneOn g h c`. -/
theorem sumOneOn_binaryBicone (g h c : G) {X Y : Action V G} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : sumOneOn g h c X) (hY : sumOneOn g h c Y) :
    sumOneOn g h c b.pt := by
  have total : b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom = 𝟙 b.pt.V := by
    have h := congrArg Action.Hom.hom (IsBilimit.binary_total hb)
    simpa using h
  have hX' : (X.ρ g : X.V ⟶ X.V) + (X.ρ h : X.V ⟶ X.V)
      = 𝟙 X.V + show X.V ⟶ X.V from X.ρ c := hX
  have hY' : (Y.ρ g : Y.V ⟶ Y.V) + (Y.ρ h : Y.V ⟶ Y.V)
      = 𝟙 Y.V + show Y.V ⟶ Y.V from Y.ρ c := hY
  have h1 : ((b.pt.ρ g : b.pt.V ⟶ b.pt.V) + b.pt.ρ h) ≫ b.fst.hom
      = (𝟙 b.pt.V + show b.pt.V ⟶ b.pt.V from b.pt.ρ c) ≫ b.fst.hom := by
    rw [Preadditive.add_comp, Preadditive.add_comp, b.fst.comm g, b.fst.comm h, b.fst.comm c,
      ← Preadditive.comp_add, hX', Preadditive.comp_add, Category.comp_id, Category.id_comp]
  have h2 : ((b.pt.ρ g : b.pt.V ⟶ b.pt.V) + b.pt.ρ h) ≫ b.snd.hom
      = (𝟙 b.pt.V + show b.pt.V ⟶ b.pt.V from b.pt.ρ c) ≫ b.snd.hom := by
    rw [Preadditive.add_comp, Preadditive.add_comp, b.snd.comm g, b.snd.comm h, b.snd.comm c,
      ← Preadditive.comp_add, hY', Preadditive.comp_add, Category.comp_id, Category.id_comp]
  calc (b.pt.ρ g : b.pt.V ⟶ b.pt.V) + b.pt.ρ h
      = ((b.pt.ρ g : b.pt.V ⟶ b.pt.V) + b.pt.ρ h) ≫
          (b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom) := by
        rw [total, Category.comp_id]
    _ = (𝟙 b.pt.V + show b.pt.V ⟶ b.pt.V from b.pt.ρ c) ≫ (b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom) := by
        rw [Preadditive.comp_add, ← Category.assoc, h1, ← Category.assoc, h2,
          Preadditive.comp_add, Category.assoc, Category.assoc]
    _ = 𝟙 b.pt.V + show b.pt.V ⟶ b.pt.V from b.pt.ρ c := by rw [total, Category.comp_id]

/-- The unit object of `Action V G` is in `sumOneOn g h c`: every element acts on it as the
identity. -/
theorem sumOneOn_unit [MonoidalCategory V] (g h c : G) : sumOneOn g h c (𝟙_ (Action V G)) :=
  (sumOneOn_iff g h c (𝟙_ (Action V G)) (𝟙 (𝟙_ V)) (𝟙 (𝟙_ V)) (𝟙 (𝟙_ V)) Action.tensorUnit_ρ
    Action.tensorUnit_ρ Action.tensorUnit_ρ).2 rfl

end Action

section FourGroup

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- The action of the four-group `ℤˣ × ℤˣ` on an object `X` of a preadditive category in which
`(u, v)` acts as `u • 𝟙 X`. -/
def fstSignAction (X : V) : Action V (ℤˣ × ℤˣ) :=
  (Action.res V (MonoidHom.fst ℤˣ ℤˣ)).obj (signAction X)

/-- The action of the four-group `ℤˣ × ℤˣ` on an object `X` of a preadditive category in which
`(u, v)` acts as `v • 𝟙 X`. -/
def sndSignAction (X : V) : Action V (ℤˣ × ℤˣ) :=
  (Action.res V (MonoidHom.snd ℤˣ ℤˣ)).obj (signAction X)

/-- The unit `1` acts on the sign action as the identity. -/
theorem signAction_ρ_one (X : V) : (signAction X).ρ 1 = 𝟙 X := map_one _

/-- The pair `(u, v)` acts on `fstSignAction X` as `u` acts on the sign action. -/
theorem fstSignAction_ρ (X : V) (u v : ℤˣ) :
    ((fstSignAction X).ρ (u, v) : X ⟶ X) = (signAction X).ρ u := rfl

/-- The pair `(u, v)` acts on `sndSignAction X` as `v` acts on the sign action. -/
theorem sndSignAction_ρ (X : V) (u v : ℤˣ) :
    ((sndSignAction X).ρ (u, v) : X ⟶ X) = (signAction X).ρ v := rfl

/-- The sign action through the first factor is in `sumOneOn (-1, 1) (1, -1) (-1, -1)`. -/
theorem sumOneOn_fstSignAction (X : V) :
    sumOneOn ((-1, 1) : ℤˣ × ℤˣ) (1, -1) (-1, -1) (fstSignAction X) :=
  (sumOneOn_iff _ _ _ (fstSignAction X) (-𝟙 X) (𝟙 X) (-𝟙 X)
    ((fstSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))
    ((fstSignAction_ρ X _ _).trans (signAction_ρ_one X))
    ((fstSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))).2 (add_comm _ _)

/-- The sign action through the second factor is in `sumOneOn (-1, 1) (1, -1) (-1, -1)`. -/
theorem sumOneOn_sndSignAction (X : V) :
    sumOneOn ((-1, 1) : ℤˣ × ℤˣ) (1, -1) (-1, -1) (sndSignAction X) :=
  (sumOneOn_iff _ _ _ (sndSignAction X) (𝟙 X) (-𝟙 X) (-𝟙 X)
    ((sndSignAction_ρ X _ _).trans (signAction_ρ_one X))
    ((sndSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))
    ((sndSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))).2 rfl

/-- On the tensor product of the two sign actions, `(-1, 1)` and `(1, -1)` act as minus the
identity and `(-1, -1)` as the identity, so the product is outside
`sumOneOn (-1, 1) (1, -1) (-1, -1)` as soon as twice its identity is not zero. -/
theorem not_sumOneOn_tensor_signAction [MonoidalCategory V] [MonoidalPreadditive V] (X : V)
    (h : 𝟙 (X ⊗ X) + 𝟙 (X ⊗ X) + (𝟙 (X ⊗ X) + 𝟙 (X ⊗ X)) ≠ 0) :
    ¬ sumOneOn ((-1, 1) : ℤˣ × ℤˣ) (1, -1) (-1, -1) (fstSignAction X ⊗ sndSignAction X) := by
  intro hP
  apply h
  have hneg : ∀ f : X ⟶ X, (-𝟙 X) ⊗ₘ f = -(𝟙 X ⊗ₘ f) := fun f =>
    eq_neg_of_add_eq_zero_left (by
      rw [← MonoidalPreadditive.add_tensor, neg_add_cancel, MonoidalPreadditive.zero_tensor])
  have hneg' : ∀ f : X ⟶ X, f ⊗ₘ (-𝟙 X) = -(f ⊗ₘ 𝟙 X) := fun f =>
    eq_neg_of_add_eq_zero_left (by
      rw [← MonoidalPreadditive.tensor_add, neg_add_cancel, MonoidalPreadditive.tensor_zero])
  have ha : ((fstSignAction X ⊗ sndSignAction X).ρ ((-1, 1) : ℤˣ × ℤˣ) : X ⊗ X ⟶ X ⊗ X)
      = -𝟙 (X ⊗ X) := by
    have e : ((fstSignAction X ⊗ sndSignAction X).ρ ((-1, 1) : ℤˣ × ℤˣ) : X ⊗ X ⟶ X ⊗ X)
        = (-𝟙 X) ⊗ₘ (𝟙 X) := by
      rw [Action.tensor_ρ]
      exact congrArg₂ (fun a b : X ⟶ X => a ⊗ₘ b)
        ((fstSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))
        ((sndSignAction_ρ X _ _).trans (signAction_ρ_one X))
    rw [e, hneg, MonoidalCategory.id_tensorHom_id]
  have hb : ((fstSignAction X ⊗ sndSignAction X).ρ ((1, -1) : ℤˣ × ℤˣ) : X ⊗ X ⟶ X ⊗ X)
      = -𝟙 (X ⊗ X) := by
    have e : ((fstSignAction X ⊗ sndSignAction X).ρ ((1, -1) : ℤˣ × ℤˣ) : X ⊗ X ⟶ X ⊗ X)
        = (𝟙 X) ⊗ₘ (-𝟙 X) := by
      rw [Action.tensor_ρ]
      exact congrArg₂ (fun a b : X ⟶ X => a ⊗ₘ b)
        ((fstSignAction_ρ X _ _).trans (signAction_ρ_one X))
        ((sndSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))
    rw [e, hneg', MonoidalCategory.id_tensorHom_id]
  have hc : ((fstSignAction X ⊗ sndSignAction X).ρ ((-1, -1) : ℤˣ × ℤˣ) : X ⊗ X ⟶ X ⊗ X)
      = 𝟙 (X ⊗ X) := by
    have e : ((fstSignAction X ⊗ sndSignAction X).ρ ((-1, -1) : ℤˣ × ℤˣ) : X ⊗ X ⟶ X ⊗ X)
        = (-𝟙 X) ⊗ₘ (-𝟙 X) := by
      rw [Action.tensor_ρ]
      exact congrArg₂ (fun a b : X ⟶ X => a ⊗ₘ b)
        ((fstSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))
        ((sndSignAction_ρ X _ _).trans (signAction_ρ_neg_one X))
    rw [e, hneg, hneg', neg_neg, MonoidalCategory.id_tensorHom_id]
  have h3 : -𝟙 (X ⊗ X) + -𝟙 (X ⊗ X) = 𝟙 (X ⊗ X) + 𝟙 (X ⊗ X) :=
    (sumOneOn_iff _ _ _ (fstSignAction X ⊗ sndSignAction X) _ _ _ ha hb hc).1 hP
  have h4 : 𝟙 (X ⊗ X) + 𝟙 (X ⊗ X) + (𝟙 (X ⊗ X) + 𝟙 (X ⊗ X))
      = 𝟙 (X ⊗ X) + 𝟙 (X ⊗ X) - (-𝟙 (X ⊗ X) + -𝟙 (X ⊗ X)) := by abel
  rw [h4, h3, sub_self]

end FourGroup

section FourGroupVec

variable {k : Type u} [Field k]

/-- Over a field in which `2 ≠ 0`, the tensor product of the two sign representations of the
four-group `ℤˣ × ℤˣ` on the line is outside `sumOneOn (-1, 1) (1, -1) (-1, -1)`. -/
theorem not_sumOneOn_tensor_signAction_unit (h2 : (2 : k) ≠ 0) :
    ¬ sumOneOn ((-1, 1) : ℤˣ × ℤˣ) (1, -1) (-1, -1)
      (fstSignAction (𝟙_ (FGModuleCat.{u} k)) ⊗ sndSignAction (𝟙_ (FGModuleCat.{u} k))) := by
  refine not_sumOneOn_tensor_signAction _ (fgModuleCat_four_id_ne_zero h2 _ ?_)
  rw [fgModuleCat_finrank_tensor, fgModuleCat_finrank_unit]
  exact one_ne_zero

end FourGroupVec

/-- The order of the group `{1, -1}` is not zero in a field in which `2` is not zero. -/
theorem neZero_card_intUnits (k : Type*) [Field k] [NeZero (2 : k)] :
    NeZero ((Nat.card ℤˣ : ℕ) : k) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  exact_mod_cast (inferInstance : NeZero (2 : k))

/-- The order of the four-group `{1, -1} × {1, -1}` is not zero in a field in which `2` is not
zero. -/
theorem neZero_card_intUnits_prod (k : Type*) [Field k] [NeZero (2 : k)] :
    NeZero ((Nat.card (ℤˣ × ℤˣ) : ℕ) : k) := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units_int]
  refine ⟨?_⟩
  rw [Nat.cast_mul]
  exact mul_ne_zero (NeZero.ne (2 : k)) (NeZero.ne (2 : k))

end TensorCat.Witnesses
