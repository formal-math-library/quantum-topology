import Canon.Lemmas.TensorCat.SignTwist
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The toric code as a category of representations, with algebras and modules in it

The complex representations of the group `ℤˣ × ℤˣ` (two commuting involutions, the charge
operator and the flux operator) form a symmetric monoidal category.  Composing its symmetry with
the sign operator of the charge of the first factor and the flux of the second gives another
braiding, `x ⊗ y ↦ (-1)^{charge(x) flux(y)} y ⊗ x`, which is not symmetric: this is the braided
category of representations of the quantum double of `ℤ/2`, the toric code, without the
restriction to finite dimension.  It serves as a test object for notions on braided monoidal
categories: it is linear over `ℂ`, has all colimits, its tensor product preserves them, and
its objects are honest vector spaces.

## Main definitions

* `TensorCat.repMonObj`: an algebra on which a group acts by algebra maps, as a monoid object of
  the category of representations.
* `TensorCat.ToricRep`: the category, with its instances, among them `BraidedCategory`.
* `TensorCat.ToricRep.e`, `TensorCat.ToricRep.m`: the electric and the magnetic line.  Each is
  a boson, and their double braiding is `-1`.
* `TensorCat.ToricRep.permAlg φ`: the algebra `ℂ × ℂ` of functions on two points, exchanged by
  the group elements on which the sign character `φ` is `-1`.  It is separable.  For the charge
  character it is the commutative algebra `𝟙 ⊕ e` (`chargeAlg`); for the product of the two
  signs it is the algebra `𝟙 ⊕ f` of the fermion (`fermionAlg`), which is not commutative; for
  the trivial character it is `𝟙 ⊕ 𝟙` (`trivAlg`), which is not connected.
* `TensorCat.ToricRep.dualAlg`: the dual numbers with a nilpotent of charge `-1`: commutative
  and connected, but not separable.
* `TensorCat.ToricRep.fluxMod` with `TensorCat.ToricRep.fluxAct`: the algebra `chargeAlg` as a
  right module over itself with flux `-1` (the module `m ⊗ (𝟙 ⊕ e)`).  Its action is unital and
  associative, and the double braiding with the algebra changes it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj Limits
open scoped TensorProduct

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Monoid G]

section Ring

variable {R : Type u} [Ring R] [Algebra k R] (ρ σ : Representation k G R)

/-- The multiplication of an algebra `R` as a morphism of representations
`(R, σ) ⊗ (R, ρ) ⟶ (R, τ)`, for three actions on `R` of which the third is multiplicative
for the first two. -/
def repMul (τ : Representation k G R) (h : ∀ g x y, τ g (x * y) = σ g x * ρ g y) :
    Rep.of σ ⊗ Rep.of ρ ⟶ Rep.of τ :=
  Rep.ofHom ⟨LinearMap.mul' k R, fun g => by
    ext x y
    simp [h]⟩

/-- The unit of an algebra as a morphism of representations from the trivial representation,
for an action fixing the unit. -/
def repOne (h : ∀ g, ρ g 1 = 1) : 𝟙_ (Rep.{u} k G) ⟶ Rep.of ρ :=
  Rep.ofHom ⟨Algebra.linearMap k R, fun g => by
    ext
    simp [h]⟩

theorem repMul_apply (τ : Representation k G R) (h : ∀ g x y, τ g (x * y) = σ g x * ρ g y)
    (x y : R) : (repMul ρ σ τ h).hom (x ⊗ₜ[k] y) = x * y :=
  rfl

theorem repOne_apply (h : ∀ g, ρ g 1 = 1) (c : k) : (repOne ρ h).hom c = algebraMap k R c :=
  rfl

/-- A `k`-algebra on which a monoid acts by algebra maps is a monoid object of the category of
representations. -/
@[instance_reducible]
def repMonObj (hone : ∀ g, ρ g 1 = 1) (hmul : ∀ g x y, ρ g (x * y) = ρ g x * ρ g y) :
    MonObj (Rep.of ρ) where
  one := repOne ρ hone
  mul := repMul ρ ρ ρ hmul
  one_mul := by
    ext : 2
    refine TensorProduct.ext' fun c x => ?_
    simp only [Rep.tensor_V, Rep.hom_comp, Rep.hom_whiskerRight, Rep.hom_hom_leftUnitor]
    simp
    rw [repOne_apply, repMul_apply, Algebra.smul_def]
  mul_one := by
    ext : 2
    refine TensorProduct.ext' fun x c => ?_
    simp
    rw [repOne_apply, repMul_apply, Algebra.smul_def, Algebra.commutes]
  mul_assoc := by
    ext : 2
    refine TensorProduct.ext_threefold fun x y z => ?_
    simp
    rw [repMul_apply, repMul_apply, repMul_apply, repMul_apply, _root_.mul_assoc]

/-- The unit of the algebra acts as the identity from the right. -/
theorem whiskerLeft_repOne_comp_repMul (hone : ∀ g, ρ g 1 = 1)
    (h : ∀ g x y, σ g (x * y) = σ g x * ρ g y) :
    Rep.of σ ◁ repOne ρ hone ≫ repMul ρ σ σ h = (ρ_ (Rep.of σ)).hom := by
  ext : 2
  refine TensorProduct.ext' fun x c => ?_
  simp
  rw [repOne_apply, repMul_apply, Algebra.smul_def, Algebra.commutes]

/-- Acting from the right by a product is acting twice. -/
theorem whiskerLeft_repMul_comp_repMul (hmul : ∀ g x y, ρ g (x * y) = ρ g x * ρ g y)
    (h : ∀ g x y, σ g (x * y) = σ g x * ρ g y) :
    Rep.of σ ◁ repMul ρ ρ ρ hmul ≫ repMul ρ σ σ h =
      (α_ (Rep.of σ) (Rep.of ρ) (Rep.of ρ)).inv ≫ repMul ρ σ σ h ▷ Rep.of ρ ≫
        repMul ρ σ σ h := by
  ext : 2
  refine TensorProduct.ext_threefold' fun x y z => ?_
  simp
  rw [repMul_apply, repMul_apply, repMul_apply, repMul_apply, _root_.mul_assoc]

end Ring

section CommRing

variable {R : Type u} [CommRing R] [Algebra k R] (ρ σ τ : Representation k G R)

/-- The multiplication of a commutative algebra is unchanged by the exchange of the two
tensor factors. -/
theorem braiding_comp_repMul (h : ∀ g x y, τ g (x * y) = σ g x * ρ g y)
    (h' : ∀ g x y, τ g (x * y) = ρ g x * σ g y) :
    (β_ (Rep.of σ) (Rep.of ρ)).hom ≫ repMul σ ρ τ h' = repMul ρ σ τ h := by
  ext : 2
  refine TensorProduct.ext' fun x y => ?_
  simp
  rw [repMul_apply, repMul_apply, mul_comm]

end CommRing

/-! ### Morphisms from the unit, and products of three factors -/

section Field

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- If the invariant elements of an algebra with a group action are the scalars, then the
morphisms from the trivial representation to it form a line. -/
theorem rep_finrank_hom_unit_eq_one {R : Type u} [Ring R] [Algebra k R] [Nontrivial R]
    (ρ : Representation k G R) (hone : ∀ g, ρ g 1 = 1)
    (h : ∀ x, (∀ g, ρ g x = x) → ∃ c : k, algebraMap k R c = x) :
    Module.finrank k (𝟙_ (Rep.{u} k G) ⟶ Rep.of ρ) = 1 := by
  refine finrank_eq_one (repOne ρ hone) ?_ fun f => ?_
  · intro h0
    have h1 := congrArg (fun f : 𝟙_ (Rep.{u} k G) ⟶ Rep.of ρ => f.hom (1 : k)) h0
    have h2 : algebraMap k R 1 = 0 := h1
    rw [map_one] at h2
    exact one_ne_zero h2
  · obtain ⟨c, hc⟩ := h (f.hom (1 : k)) fun g => by
      have := Rep.hom_comm_apply f g (1 : k)
      exact this.symm
    refine ⟨c, ?_⟩
    ext : 2
    refine LinearMap.ext_ring ?_
    change c • algebraMap k R 1 = f.hom (1 : k)
    rw [← hc, map_one, Algebra.algebraMap_eq_smul_one]

section Ring

variable {R : Type u} [Ring R] [Algebra k R] (ρ : Representation k G R)
  (hmul : ∀ g x y, ρ g (x * y) = ρ g x * ρ g y)

/-- Multiplying the first two of three factors, when the last two are any tensor. -/
theorem rep_associator_inv_comp_repMul_whiskerRight_apply (a : R) (q : R ⊗[k] R) :
    ((α_ (Rep.of ρ) (Rep.of ρ) (Rep.of ρ)).inv ≫ repMul ρ ρ ρ hmul ▷ Rep.of ρ).hom
        (a ⊗ₜ[k] q) =
      TensorProduct.map (LinearMap.mulLeft k a) LinearMap.id q := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp
    rfl
  | add q₁ q₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]

/-- Multiplying the last two of three factors, when the first two are any tensor. -/
theorem rep_associator_hom_comp_whiskerLeft_repMul_apply (q : R ⊗[k] R) (a : R) :
    ((α_ (Rep.of ρ) (Rep.of ρ) (Rep.of ρ)).hom ≫ Rep.of ρ ◁ repMul ρ ρ ρ hmul).hom
        (q ⊗ₜ[k] a) =
      TensorProduct.map LinearMap.id (LinearMap.mulRight k a) q := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp
    rfl
  | add q₁ q₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]

end Ring

end Field

section Sign

universe w

variable {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] {X Y : C}

/-- The sign operator of `s` and `-1` is `s ⊗ 1`. -/
theorem signTwist_neg_id_right (s : X ⟶ X) : signTwist k s (-𝟙 Y) = s ▷ Y := by
  have h2 : X ◁ (-𝟙 Y) = -𝟙 (X ⊗ Y) := by
    rw [← MonoidalCategory.whiskerLeft_id]
    exact (tensorLeft X).map_neg
  simp only [signTwist, signPoly, h2, Preadditive.comp_neg, Category.comp_id]
  module

end Sign

/-- The action of a group element of square one on a representation of a commutative group is
an involution. -/
theorem rep_applyAsHom_comp_self {k G : Type*} [CommRing k] [CommGroup G] (A : Rep k G) (g : G)
    (hg : g * g = 1) : A.applyAsHom g ≫ A.applyAsHom g = 𝟙 A := by
  ext x
  change A.ρ g (A.ρ g x) = x
  rw [← Module.End.mul_apply, ← map_mul, hg, map_one, Module.End.one_apply]

/-- The category of complex representations of the group `ℤˣ × ℤˣ`, which carries below the
braiding of the toric code. -/
def ToricRep : Type 1 :=
  Rep.{0} ℂ (ℤˣ × ℤˣ)

/-- Tensoring on the left with a representation preserves colimits. -/
theorem rep_preservesColimits_tensorLeft (X : Rep.{0} ℂ (ℤˣ × ℤˣ)) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  inferInstance

/-- Tensoring on the right with a representation preserves colimits. -/
theorem rep_preservesColimits_tensorRight (X : Rep.{0} ℂ (ℤˣ × ℤˣ)) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  inferInstance

namespace ToricRep

instance : Category ToricRep :=
  inferInstanceAs (Category (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : Preadditive ToricRep :=
  inferInstanceAs (Preadditive (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : Linear ℂ ToricRep :=
  inferInstanceAs (Linear ℂ (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : MonoidalCategory ToricRep :=
  inferInstanceAs (MonoidalCategory (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : MonoidalPreadditive ToricRep :=
  inferInstanceAs (MonoidalPreadditive (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : MonoidalLinear ℂ ToricRep :=
  inferInstanceAs (MonoidalLinear ℂ (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance : HasCoequalizers ToricRep :=
  inferInstanceAs (HasCoequalizers (Rep.{0} ℂ (ℤˣ × ℤˣ)))

instance (X : ToricRep) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  rep_preservesColimits_tensorLeft X

instance (X : ToricRep) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  rep_preservesColimits_tensorRight X

/-- The action of a group element on an object, as an endomorphism of the object. -/
def actHom (g : ℤˣ × ℤˣ) (X : ToricRep) : X ⟶ X :=
  Rep.applyAsHom (k := ℂ) (G := ℤˣ × ℤˣ) X g

theorem actHom_comp_actHom (g : ℤˣ × ℤˣ) (hg : g * g = 1) (X : ToricRep) :
    actHom g X ≫ actHom g X = 𝟙 X :=
  rep_applyAsHom_comp_self (k := ℂ) (G := ℤˣ × ℤˣ) X g hg

theorem actHom_naturality (g : ℤˣ × ℤˣ) {X Y : ToricRep} (f : X ⟶ Y) :
    actHom g X ≫ f = f ≫ actHom g Y :=
  Rep.applyAsHom_comm (k := ℂ) (G := ℤˣ × ℤˣ) f g

/-- The exchange `x ⊗ y ↦ y ⊗ x` of the two factors of a tensor product: the symmetric
braiding of representations. -/
def swap (X Y : ToricRep) : X ⊗ Y ≅ Y ⊗ X :=
  BraidedCategory.braiding (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) X Y

/-- The charge operator of an object: the action of `(-1, 1)`. -/
abbrev charge (X : ToricRep) : X ⟶ X :=
  actHom (-1, 1) X

/-- The flux operator of an object: the action of `(1, -1)`. -/
abbrev flux (X : ToricRep) : X ⟶ X :=
  actHom (1, -1) X

theorem charge_comp_charge (X : ToricRep) : charge X ≫ charge X = 𝟙 X :=
  actHom_comp_actHom _ (by decide) X

theorem flux_comp_flux (X : ToricRep) : flux X ≫ flux X = 𝟙 X :=
  actHom_comp_actHom _ (by decide) X

/-- The sign operator of two objects: `(1 + c ⊗ 1 + 1 ⊗ f - c ⊗ f) / 2` for the charge operator
`c` of the first and the flux operator `f` of the second.  It is `-1` on the tensor product of
the part of charge `-1` of the first object and the part of flux `-1` of the second, and `1` on
the three other parts. -/
def sign (X Y : ToricRep) : X ⊗ Y ⟶ X ⊗ Y :=
  (2⁻¹ : ℂ) • (𝟙 (X ⊗ Y) + charge X ▷ Y + X ◁ flux Y - charge X ▷ Y ≫ X ◁ flux Y)

theorem sign_eq_signTwist (X Y : ToricRep) : sign X Y = signTwist ℂ (charge X) (flux Y) :=
  rfl

/-- The braiding of the toric code, `x ⊗ y ↦ (-1)^{charge(x) flux(y)} y ⊗ x`: the exchange of
the two factors composed with the sign operator of the charge of the first factor and the
flux of the second. -/
def braiding (X Y : ToricRep) : X ⊗ Y ≅ Y ⊗ X where
  hom := sign X Y ≫ (swap X Y).hom
  inv := (swap X Y).inv ≫ sign X Y
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, sign_eq_signTwist,
      signTwist_comp_self _ _ (charge_comp_charge X) (flux_comp_flux Y)]
  inv_hom_id := by
    rw [Category.assoc, sign_eq_signTwist, reassoc_of% signTwist_comp_self (k := ℂ) _ _
      (charge_comp_charge X) (flux_comp_flux Y), Iso.inv_hom_id]

theorem braiding_naturality_right (X : ToricRep) {Y Z : ToricRep} (f : Y ⟶ Z) :
    X ◁ f ≫ (braiding X Z).hom = (braiding X Y).hom ≫ f ▷ X := by
  have h := signTwist_comp_tensorHom (k := ℂ) (s := charge X) (s' := charge X) (𝟙 X) f
    (by rw [Category.comp_id, Category.id_comp]) (actHom_naturality (1, -1) f)
  rw [id_tensorHom] at h
  change X ◁ f ≫ signTwist ℂ (charge X) (flux Z) ≫ (swap X Z).hom =
    (signTwist ℂ (charge X) (flux Y) ≫ (swap X Y).hom) ≫ f ▷ X
  rw [← reassoc_of% h, Category.assoc]
  congr 1
  exact BraidedCategory.braiding_naturality_right (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) X f

theorem braiding_naturality_left {X Y : ToricRep} (f : X ⟶ Y) (Z : ToricRep) :
    f ▷ Z ≫ (braiding Y Z).hom = (braiding X Z).hom ≫ Z ◁ f := by
  have h := signTwist_comp_tensorHom (k := ℂ) (t := flux Z) (t' := flux Z) f (𝟙 Z)
    (actHom_naturality (-1, 1) f) (by rw [Category.comp_id, Category.id_comp])
  rw [tensorHom_id] at h
  change f ▷ Z ≫ signTwist ℂ (charge Y) (flux Z) ≫ (swap Y Z).hom =
    (signTwist ℂ (charge X) (flux Z) ≫ (swap X Z).hom) ≫ Z ◁ f
  rw [← reassoc_of% h, Category.assoc]
  congr 1
  exact BraidedCategory.braiding_naturality_left (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) f Z

theorem hexagon_forward (X Y Z : ToricRep) :
    (α_ X Y Z).hom ≫ (braiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braiding X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braiding X Z).hom :=
  signTwist_hexagon_forward (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) (k := ℂ)
    (charge X) (flux Y) (flux Z) (charge_comp_charge X)

theorem hexagon_reverse (X Y Z : ToricRep) :
    (α_ X Y Z).inv ≫ (braiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braiding Y Z).hom ≫ (α_ X Z Y).inv ≫ (braiding X Z).hom ▷ Y :=
  signTwist_hexagon_reverse (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) (k := ℂ)
    (charge X) (charge Y) (flux Z) (flux_comp_flux Z)

instance : BraidedCategory ToricRep where
  braiding := braiding
  braiding_naturality_right := braiding_naturality_right
  braiding_naturality_left := braiding_naturality_left
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

theorem braiding_hom_eq (X Y : ToricRep) :
    (β_ X Y).hom = signTwist ℂ (charge X) (flux Y) ≫ (swap X Y).hom :=
  rfl

/-- The braiding with an object of trivial flux on the right is the exchange of factors. -/
theorem braiding_hom_of_flux_eq_id (X : ToricRep) {Y : ToricRep} (h : flux Y = 𝟙 Y) :
    (β_ X Y).hom = (swap X Y).hom := by
  rw [braiding_hom_eq, h, signTwist_id_right, Category.id_comp]

/-- The braiding with an object of flux `-1` on the right is the exchange of factors after
the charge operator of the left factor. -/
theorem braiding_hom_of_flux_eq_neg_id (X : ToricRep) {Y : ToricRep} (h : flux Y = -𝟙 Y) :
    (β_ X Y).hom = charge X ▷ Y ≫ (swap X Y).hom := by
  rw [braiding_hom_eq, h, signTwist_neg_id_right]

theorem swap_hom_comp_swap_hom (X Y : ToricRep) : (swap X Y).hom ≫ (swap Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) X Y

theorem swap_naturality_right (X : ToricRep) {Y Z : ToricRep} (f : Y ⟶ Z) :
    X ◁ f ≫ (swap X Z).hom = (swap X Y).hom ≫ f ▷ X :=
  BraidedCategory.braiding_naturality_right (C := Rep.{0} ℂ (ℤˣ × ℤˣ)) X f

/-! ### Evaluation of morphisms on vectors -/

/-- A group element acting trivially on a representation gives the identity endomorphism. -/
theorem applyAsHom_eq_id (A : Rep.{0} ℂ (ℤˣ × ℤˣ)) (g : ℤˣ × ℤˣ) (h : ∀ x, A.ρ g x = x) :
    A.applyAsHom g = 𝟙 A := by
  ext x
  exact h x

/-- A group element acting by `-1` on a representation gives minus the identity
endomorphism. -/
theorem applyAsHom_eq_neg_id (A : Rep.{0} ℂ (ℤˣ × ℤˣ)) (g : ℤˣ × ℤˣ) (h : ∀ x, A.ρ g x = -x) :
    A.applyAsHom g = -𝟙 A := by
  ext x
  exact h x

/-- The object of a representation of `ℤˣ × ℤˣ`. -/
abbrev of {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (ℤˣ × ℤˣ) V) :
    ToricRep :=
  Rep.of ρ

/-- The first sign of an element of `ℤˣ × ℤˣ`, as a complex character. -/
def chi₁ : ℤˣ × ℤˣ →* ℂ :=
  ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp (MonoidHom.fst ℤˣ ℤˣ)

/-- The second sign of an element of `ℤˣ × ℤˣ`, as a complex character. -/
def chi₂ : ℤˣ × ℤˣ →* ℂ :=
  ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp (MonoidHom.snd ℤˣ ℤˣ)

theorem chi₁_apply (g : ℤˣ × ℤˣ) : chi₁ g = ((g.1 : ℤ) : ℂ) :=
  rfl

theorem chi₂_apply (g : ℤˣ × ℤˣ) : chi₂ g = ((g.2 : ℤ) : ℂ) :=
  rfl

/-- The representation on a vector space by the scalars of a character. -/
def scalarRep (χ : ℤˣ × ℤˣ →* ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] :
    Representation ℂ (ℤˣ × ℤˣ) V :=
  (algebraMap ℂ (Module.End ℂ V)).toMonoidHom.comp χ

theorem scalarRep_apply (χ : ℤˣ × ℤˣ →* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (g : ℤˣ × ℤˣ) (v : V) : scalarRep χ V g v = χ g • v :=
  rfl

/-- The representation in which the group elements where a sign character takes the value
`-1` act by a given involution, and the others act trivially. -/
def involutionRep (φ : ℤˣ × ℤˣ →* ℤˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (s : V →ₗ[ℂ] V) (hs : s ∘ₗ s = LinearMap.id) : Representation ℂ (ℤˣ × ℤˣ) V where
  toFun g := if φ g = 1 then 1 else s
  map_one' := by simp
  map_mul' g h := by
    rcases Int.units_eq_one_or (φ g) with h1 | h1 <;>
      rcases Int.units_eq_one_or (φ h) with h2 | h2 <;>
      simp [h1, h2, Module.End.mul_eq_comp, hs, Module.End.one_eq_id]

theorem involutionRep_apply (φ : ℤˣ × ℤˣ →* ℤˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (s : V →ₗ[ℂ] V) (hs : s ∘ₗ s = LinearMap.id) (g : ℤˣ × ℤˣ) (x : V) :
    involutionRep φ s hs g x = if φ g = 1 then x else s x := by
  change (if φ g = 1 then (1 : Module.End ℂ V) else s) x = _
  split_ifs <;> rfl

/-- The product of a representation with a character. -/
def twistRep (χ : ℤˣ × ℤˣ →* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ℤˣ × ℤˣ) V) : Representation ℂ (ℤˣ × ℤˣ) V where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, smul_mul_smul_comm]

theorem twistRep_apply (χ : ℤˣ × ℤˣ →* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ℤˣ × ℤˣ) V) (g : ℤˣ × ℤˣ) (v : V) :
    twistRep χ ρ g v = χ g • ρ g v :=
  rfl

/-! ### The electric and the magnetic line -/

/-- The electric line `e`: the complex line with charge `-1` and trivial flux. -/
def e : ToricRep :=
  of (scalarRep chi₁ ℂ)

/-- The magnetic line `m`: the complex line with trivial charge and flux `-1`. -/
def m : ToricRep :=
  of (scalarRep chi₂ ℂ)

theorem charge_e : charge e = -𝟙 e :=
  applyAsHom_eq_neg_id (Rep.of (scalarRep chi₁ ℂ)) _ fun x => by
    simp [scalarRep_apply, chi₁_apply]

theorem flux_e : flux e = 𝟙 e :=
  applyAsHom_eq_id (Rep.of (scalarRep chi₁ ℂ)) _ fun x => by
    simp [scalarRep_apply, chi₁_apply]

theorem flux_m : flux m = -𝟙 m :=
  applyAsHom_eq_neg_id (Rep.of (scalarRep chi₂ ℂ)) _ fun x => by
    simp [scalarRep_apply, chi₂_apply]

theorem braiding_e_m : (β_ e m).hom = -(swap e m).hom := by
  rw [braiding_hom_eq, charge_e, flux_m, signTwist_neg_id_neg_id, Preadditive.neg_comp,
    Category.id_comp]

theorem braiding_m_e : (β_ m e).hom = (swap m e).hom :=
  braiding_hom_of_flux_eq_id m flux_e

/-- The double braiding of the electric and the magnetic line is `-1`. -/
theorem braiding_e_m_comp_braiding_m_e : (β_ e m).hom ≫ (β_ m e).hom = -𝟙 (e ⊗ m) := by
  rw [braiding_e_m, braiding_m_e, Preadditive.neg_comp, swap_hom_comp_swap_hom]

/-- The identity of `e ⊗ m` is not its own negative. -/
theorem neg_id_e_m_ne : -𝟙 (e ⊗ m) ≠ 𝟙 (e ⊗ m) := by
  intro h
  have h1 := congrArg (fun f : (Rep.of (scalarRep chi₁ ℂ) ⊗ Rep.of (scalarRep chi₂ ℂ) :
      Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of (scalarRep chi₁ ℂ) ⊗ Rep.of (scalarRep chi₂ ℂ) =>
    f.hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) h
  have h2 : -((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := h1
  have h3 := congrArg (TensorProduct.lid ℂ ℂ) h2
  norm_num at h3

/-- The identity of the unit object is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ ToricRep) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) =>
    f.hom (1 : ℂ)) h
  have h2 : (1 : ℂ) = 0 := h1
  exact one_ne_zero h2

/-- Every morphism from the unit object to the electric line is zero. -/
theorem hom_unit_e_eq_zero (f : 𝟙_ ToricRep ⟶ e) : f = 0 := by
  have h := actHom_naturality (-1, 1) f
  rw [show actHom (-1, 1) e = -𝟙 e from charge_e, Preadditive.comp_neg, Category.comp_id] at h
  have h0 : actHom (-1, 1) (𝟙_ ToricRep) = 𝟙 (𝟙_ ToricRep) :=
    applyAsHom_eq_id (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) _ fun x => rfl
  rw [h0, Category.id_comp] at h
  have h2 : (2 : ℂ) • f = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel f
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The unit object is not isomorphic to the electric line. -/
theorem isEmpty_iso_unit_e : IsEmpty (𝟙_ ToricRep ≅ e) :=
  ⟨fun i => id_unit_ne_zero (by
    rw [← i.hom_inv_id, hom_unit_e_eq_zero i.hom, Limits.zero_comp])⟩

/-! ### The algebras of functions on two points -/

/-- The exchange of the two coordinates of `ℂ × ℂ`. -/
def swapEnd : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap

/-- The representation on `ℂ × ℂ` in which the group elements where a sign character takes the
value `-1` exchange the two coordinates. -/
def permRep (φ : ℤˣ × ℤˣ →* ℤˣ) : Representation ℂ (ℤˣ × ℤˣ) (ℂ × ℂ) :=
  involutionRep φ swapEnd (by ext <;> rfl)

theorem permRep_apply (φ : ℤˣ × ℤˣ →* ℤˣ) (g : ℤˣ × ℤˣ) (x : ℂ × ℂ) :
    permRep φ g x = if φ g = 1 then x else (x.2, x.1) :=
  involutionRep_apply φ _ _ g x

theorem permRep_one (φ : ℤˣ × ℤˣ →* ℤˣ) (g : ℤˣ × ℤˣ) : permRep φ g 1 = 1 := by
  rw [permRep_apply]
  split_ifs <;> rfl

theorem permRep_mul (φ : ℤˣ × ℤˣ →* ℤˣ) (g : ℤˣ × ℤˣ) (x y : ℂ × ℂ) :
    permRep φ g (x * y) = permRep φ g x * permRep φ g y := by
  simp only [permRep_apply]
  split_ifs <;> rfl

/-- The algebra `ℂ × ℂ` of functions on two points, exchanged by the group elements where a
sign character takes the value `-1`, as an object of the toric code. -/
def permAlg (φ : ℤˣ × ℤˣ →* ℤˣ) : ToricRep :=
  of (permRep φ)

instance (φ : ℤˣ × ℤˣ →* ℤˣ) : MonObj (permAlg φ) :=
  repMonObj (permRep φ) (permRep_one φ) (permRep_mul φ)

/-- If the flux operator does not exchange the two points, the algebra of functions has trivial
flux. -/
theorem flux_permAlg (φ : ℤˣ × ℤˣ →* ℤˣ) (h : φ (1, -1) = 1) :
    flux (permAlg φ) = 𝟙 (permAlg φ) :=
  applyAsHom_eq_id (Rep.of (permRep φ)) _ fun x => by
    rw [Rep.of_ρ, permRep_apply, if_pos h]

/-- If the flux operator does not exchange the two points, the algebra of functions is
commutative. -/
theorem isCommMonObj_permAlg (φ : ℤˣ × ℤˣ →* ℤˣ) (h : φ (1, -1) = 1) :
    IsCommMonObj (permAlg φ) where
  mul_comm := by
    rw [braiding_hom_of_flux_eq_id (permAlg φ) (flux_permAlg φ h)]
    exact braiding_comp_repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ)
      (permRep_mul φ)

/-- The diagonal section `u ↦ u.1 • (1, 0) ⊗ (1, 0) + u.2 • (0, 1) ⊗ (0, 1)` of the
multiplication of `ℂ × ℂ`. -/
def diagLin : ℂ × ℂ →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ))) +
    (LinearMap.snd ℂ ℂ ℂ).smulRight ((((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ)))

theorem diagLin_apply (u : ℂ × ℂ) :
    diagLin u = u.1 • ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ))) +
      u.2 • ((((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ))) :=
  rfl

/-- The diagonal section as a morphism of representations. -/
def permSectionRep (φ : ℤˣ × ℤˣ →* ℤˣ) :
    (Rep.of (permRep φ) : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of (permRep φ) ⊗ Rep.of (permRep φ) :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := permRep φ) (σ := (permRep φ).tprod (permRep φ))
    ⟨diagLin, fun g => by
      refine LinearMap.ext fun u => ?_
      simp only [LinearMap.comp_apply, diagLin_apply, Representation.tprod_apply, map_add,
        map_smul, TensorProduct.map_tmul, permRep_apply]
      split_ifs
      · rfl
      · exact add_comm _ _⟩

theorem permSectionRep_apply (φ : ℤˣ × ℤˣ →* ℤˣ) (u : ℂ × ℂ) :
    (permSectionRep φ).hom u = diagLin u :=
  rfl

theorem mul_fst_basis (a : ℂ × ℂ) : a * ((1 : ℂ), (0 : ℂ)) = a.1 • ((1 : ℂ), (0 : ℂ)) := by
  ext <;> simp

theorem mul_snd_basis (a : ℂ × ℂ) : a * ((0 : ℂ), (1 : ℂ)) = a.2 • ((0 : ℂ), (1 : ℂ)) := by
  ext <;> simp

theorem fst_basis_mul (a : ℂ × ℂ) : ((1 : ℂ), (0 : ℂ)) * a = a.1 • ((1 : ℂ), (0 : ℂ)) := by
  ext <;> simp

theorem snd_basis_mul (a : ℂ × ℂ) : ((0 : ℂ), (1 : ℂ)) * a = a.2 • ((0 : ℂ), (1 : ℂ)) := by
  ext <;> simp

theorem permSectionRep_comp_repMul (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permSectionRep φ ≫ repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ) =
      𝟙 (Rep.of (permRep φ)) := by
  ext : 2
  refine LinearMap.ext fun u => ?_
  change (repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ)).hom (diagLin u) = u
  rw [diagLin_apply, map_add, map_smul, map_smul, repMul_apply, repMul_apply]
  ext <;> simp

theorem whiskerLeft_permSectionRep (φ : ℤˣ × ℤˣ →* ℤˣ) :
    Rep.of (permRep φ) ◁ permSectionRep φ ≫
      (α_ (Rep.of (permRep φ)) (Rep.of (permRep φ)) (Rep.of (permRep φ))).inv ≫
        repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ) ▷ Rep.of (permRep φ) =
      repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ) ≫ permSectionRep φ := by
  ext : 2
  refine TensorProduct.ext' fun a u => ?_
  simp
  rw [repMul_apply, permSectionRep_apply, permSectionRep_apply, diagLin_apply, diagLin_apply]
  simp [TensorProduct.tmul_add, TensorProduct.tmul_smul]
  rw [repMul_apply, repMul_apply, mul_fst_basis, mul_snd_basis, ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul', smul_smul, smul_smul, mul_comm u.1, mul_comm u.2]

theorem permSectionRep_whiskerRight (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permSectionRep φ ▷ Rep.of (permRep φ) ≫
      (α_ (Rep.of (permRep φ)) (Rep.of (permRep φ)) (Rep.of (permRep φ))).hom ≫
        Rep.of (permRep φ) ◁ repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ) =
      repMul (permRep φ) (permRep φ) (permRep φ) (permRep_mul φ) ≫ permSectionRep φ := by
  ext : 2
  refine TensorProduct.ext' fun u a => ?_
  simp
  rw [repMul_apply, permSectionRep_apply, permSectionRep_apply, diagLin_apply, diagLin_apply]
  simp [TensorProduct.add_tmul, TensorProduct.smul_tmul']
  rw [repMul_apply, repMul_apply, fst_basis_mul, snd_basis_mul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul]
  simp [TensorProduct.smul_tmul', mul_comm]

/-- The diagonal section of the multiplication of the algebra of functions on two points: it
is a section, and it commutes with multiplication on the left and on the right. -/
def permSection (φ : ℤˣ × ℤˣ →* ℤˣ) : permAlg φ ⟶ permAlg φ ⊗ permAlg φ :=
  permSectionRep φ

theorem permSection_comp_mul (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permSection φ ≫ μ[permAlg φ] = 𝟙 (permAlg φ) :=
  permSectionRep_comp_repMul φ

theorem whiskerLeft_permSection (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permAlg φ ◁ permSection φ ≫ (α_ (permAlg φ) (permAlg φ) (permAlg φ)).inv ≫
      μ[permAlg φ] ▷ permAlg φ = μ[permAlg φ] ≫ permSection φ :=
  whiskerLeft_permSectionRep φ

theorem permSection_whiskerRight (φ : ℤˣ × ℤˣ →* ℤˣ) :
    permSection φ ▷ permAlg φ ≫ (α_ (permAlg φ) (permAlg φ) (permAlg φ)).hom ≫
      permAlg φ ◁ μ[permAlg φ] = μ[permAlg φ] ≫ permSection φ :=
  permSectionRep_whiskerRight φ

/-- If some group element exchanges the two points, the morphisms from the unit object to the
algebra of functions on the two points form a line. -/
theorem finrank_hom_unit_permAlg (φ : ℤˣ × ℤˣ →* ℤˣ) (g : ℤˣ × ℤˣ) (hg : φ g ≠ 1) :
    Module.finrank ℂ (𝟙_ ToricRep ⟶ permAlg φ) = 1 := by
  refine rep_finrank_hom_unit_eq_one (permRep φ) (permRep_one φ) fun x hx => ⟨x.1, ?_⟩
  have h := hx g
  rw [permRep_apply, if_neg hg] at h
  have h2 : x.2 = x.1 := congrArg Prod.fst h
  ext
  · simp
  · simp [h2]

/-- The morphism from the unit object onto the first coordinate of the algebra of functions on
two points with trivial action. -/
def fstPoint : (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) ⟶ Rep.of (permRep 1) :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ)
    (σ := permRep 1) ⟨LinearMap.inl ℂ ℂ ℂ, fun g => by
      refine LinearMap.ext fun c => ?_
      simp [permRep_apply]⟩

/-- For the trivial action on two points, the morphisms from the unit object to the algebra of
functions do not form a line. -/
theorem finrank_hom_unit_permAlg_one : Module.finrank ℂ (𝟙_ ToricRep ⟶ permAlg 1) ≠ 1 := by
  intro h
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c₁, h₁⟩ := hv (repOne (permRep 1) (permRep_one 1))
  obtain ⟨c₂, h₂⟩ := hv fstPoint
  obtain ⟨x, hx⟩ : ∃ x : ℂ × ℂ,
      x = (v : 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of (permRep 1)).hom (1 : ℂ) := ⟨_, rfl⟩
  have e₁ : c₁ • x = ((1 : ℂ), (1 : ℂ)) := by
    rw [hx]
    exact congrArg (fun f : 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of (permRep 1) => f.hom (1 : ℂ)) h₁
  have e₂ : c₂ • x = ((1 : ℂ), (0 : ℂ)) := by
    rw [hx]
    exact congrArg (fun f : 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of (permRep 1) => f.hom (1 : ℂ)) h₂
  have e₃ : c₂ * x.1 = 1 := congrArg Prod.fst e₂
  have e₄ : c₂ * x.2 = 0 := congrArg Prod.snd e₂
  have e₅ : c₁ * x.2 = 1 := congrArg Prod.snd e₁
  have hc : c₂ ≠ 0 := fun h0 => by simp [h0] at e₃
  have hx2 : x.2 = 0 := (mul_eq_zero.1 e₄).resolve_left hc
  rw [hx2, mul_zero] at e₅
  exact zero_ne_one e₅

/-- The sign character of the fermion: the product of the two signs. -/
def fermionSign : ℤˣ × ℤˣ →* ℤˣ :=
  MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ

/-- The algebra of functions on two points exchanged by the charge operator and by the flux
operator is not commutative. -/
theorem not_isCommMonObj_permAlg_fermionSign : ¬ IsCommMonObj (permAlg fermionSign) := by
  intro h
  have h0 := h.mul_comm
  rw [braiding_hom_eq] at h0
  have h1 := congrArg (fun f : (Rep.of (permRep fermionSign) ⊗ Rep.of (permRep fermionSign) :
      Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of (permRep fermionSign) =>
    (f.hom ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ)))).1) h0
  have h2 : ((repMul (permRep fermionSign) (permRep fermionSign) (permRep fermionSign)
      (permRep_mul fermionSign)).hom ((β_ (Rep.of (permRep fermionSign) : Rep.{0} ℂ (ℤˣ × ℤˣ))
        (Rep.of (permRep fermionSign))).hom.hom
      ((2⁻¹ : ℂ) • ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) +
        permRep fermionSign (-1, 1) ((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) +
        (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] permRep fermionSign (1, -1) ((1 : ℂ), (0 : ℂ)) -
        permRep fermionSign (-1, 1) ((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ]
          permRep fermionSign (1, -1) ((1 : ℂ), (0 : ℂ)))))).1 =
      ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) * ((1 : ℂ), (0 : ℂ))).1 := h1
  rw [permRep_apply, permRep_apply, if_neg (by decide), if_neg (by decide)] at h2
  simp only [map_smul, map_add, map_sub] at h2
  simp at h2
  have h3 : (2⁻¹ : ℂ) * (((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) * ((1 : ℂ), (0 : ℂ))).1 +
      ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) * ((0 : ℂ), (1 : ℂ))).1 +
      ((((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) * ((1 : ℂ), (0 : ℂ))).1 -
      ((((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) * ((0 : ℂ), (1 : ℂ))).1) = 1 := h2
  norm_num at h3

/-- The algebra `𝟙 ⊕ e` of the toric code: the functions on two points exchanged by the charge
operator, with trivial flux. -/
abbrev chargeAlg : ToricRep :=
  permAlg (MonoidHom.fst ℤˣ ℤˣ)

/-- The algebra `𝟙 ⊕ f` of the fermion: the functions on two points exchanged by the charge
operator and by the flux operator. -/
abbrev fermionAlg : ToricRep :=
  permAlg fermionSign

/-- The algebra `𝟙 ⊕ 𝟙`: the functions on two points with trivial action. -/
abbrev trivAlg : ToricRep :=
  permAlg 1

instance : IsCommMonObj chargeAlg :=
  isCommMonObj_permAlg _ rfl

instance : IsCommMonObj trivAlg :=
  isCommMonObj_permAlg _ rfl

/-- The representation underlying `chargeAlg`. -/
abbrev chargeRep : Representation ℂ (ℤˣ × ℤˣ) (ℂ × ℂ) :=
  permRep (MonoidHom.fst ℤˣ ℤˣ)

theorem chargeRep_apply (g : ℤˣ × ℤˣ) (x : ℂ × ℂ) :
    chargeRep g x = if g.1 = 1 then x else (x.2, x.1) :=
  permRep_apply _ g x

theorem chargeRep_one (g : ℤˣ × ℤˣ) : chargeRep g 1 = 1 :=
  permRep_one _ g

theorem chargeRep_mul (g : ℤˣ × ℤˣ) (x y : ℂ × ℂ) :
    chargeRep g (x * y) = chargeRep g x * chargeRep g y :=
  permRep_mul _ g x y

theorem flux_chargeAlg : flux chargeAlg = 𝟙 chargeAlg :=
  flux_permAlg _ rfl

/-- The electric line centralizes the algebra `chargeAlg`. -/
theorem braiding_e_chargeAlg :
    (β_ e chargeAlg).hom ≫ (β_ chargeAlg e).hom = 𝟙 (e ⊗ chargeAlg) := by
  rw [braiding_hom_of_flux_eq_id e flux_chargeAlg, braiding_hom_of_flux_eq_id chargeAlg flux_e,
    swap_hom_comp_swap_hom]

/-- The double braiding of the magnetic line with the algebra `chargeAlg` is the charge
operator of the algebra. -/
theorem braiding_m_chargeAlg :
    (β_ m chargeAlg).hom ≫ (β_ chargeAlg m).hom = m ◁ charge chargeAlg := by
  rw [braiding_hom_of_flux_eq_id m flux_chargeAlg,
    braiding_hom_of_flux_eq_neg_id chargeAlg flux_m, ← Category.assoc,
    ← swap_naturality_right, Category.assoc, swap_hom_comp_swap_hom, Category.comp_id]

/-- The magnetic line does not centralize the algebra `chargeAlg`. -/
theorem braiding_m_chargeAlg_ne :
    (β_ m chargeAlg).hom ≫ (β_ chargeAlg m).hom ≠ 𝟙 (m ⊗ chargeAlg) := by
  rw [braiding_m_chargeAlg]
  intro h
  have h1 := congrArg (fun f : (Rep.of (scalarRep chi₂ ℂ) ⊗ Rep.of chargeRep :
      Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of (scalarRep chi₂ ℂ) ⊗ Rep.of chargeRep =>
    f.hom ((1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ)))) h
  have h2 : (1 : ℂ) ⊗ₜ[ℂ] chargeRep (-1, 1) ((1 : ℂ), (0 : ℂ)) =
      (1 : ℂ) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) := h1
  rw [chargeRep_apply, if_neg (by decide)] at h2
  have h3 := congrArg (TensorProduct.lid ℂ (ℂ × ℂ)) h2
  norm_num at h3

/-- The multiplication of the algebra `chargeAlg` is not a monomorphism: it kills the tensor
product of the two coordinate functions. -/
theorem mul_chargeAlg_not_mono : ¬ Mono μ[chargeAlg] := by
  intro h
  have hinj : Function.Injective
      (repMul chargeRep chargeRep chargeRep chargeRep_mul).hom :=
    (Rep.mono_iff_injective _).1 h
  have h0 : (repMul chargeRep chargeRep chargeRep chargeRep_mul).hom
      ((((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ))) =
      (repMul chargeRep chargeRep chargeRep chargeRep_mul).hom 0 := by
    rw [repMul_apply, map_zero]
    ext <;> simp
  have h1 : (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) ⊗ₜ[ℂ] (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) = 0 := hinj h0
  have h2 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ
    TensorProduct.map (LinearMap.fst ℂ ℂ ℂ) (LinearMap.snd ℂ ℂ ℂ)) h1
  simp at h2

/-! ### A module that is not local -/

/-- The representation on `ℂ × ℂ` in which the elements of first sign `-1` exchange the two
coordinates and those of second sign `-1` act by `-1`. -/
def fluxRep : Representation ℂ (ℤˣ × ℤˣ) (ℂ × ℂ) :=
  twistRep chi₂ chargeRep

theorem fluxRep_mul (g : ℤˣ × ℤˣ) (x y : ℂ × ℂ) :
    fluxRep g (x * y) = fluxRep g x * chargeRep g y := by
  simp only [fluxRep, twistRep_apply, chargeRep_mul, smul_mul_assoc]

/-- The algebra `ℂ × ℂ` with flux `-1`, as an object. -/
def fluxMod : ToricRep :=
  of fluxRep

/-- The right action of the algebra `chargeAlg` on `fluxMod` by multiplication. -/
def fluxAct : fluxMod ⊗ chargeAlg ⟶ fluxMod :=
  repMul chargeRep fluxRep fluxRep fluxRep_mul

theorem fluxAct_one : fluxMod ◁ η[chargeAlg] ≫ fluxAct = (ρ_ fluxMod).hom :=
  whiskerLeft_repOne_comp_repMul chargeRep fluxRep chargeRep_one fluxRep_mul

theorem fluxAct_mul :
    fluxMod ◁ μ[chargeAlg] ≫ fluxAct =
      (α_ fluxMod chargeAlg chargeAlg).inv ≫ fluxAct ▷ chargeAlg ≫ fluxAct :=
  whiskerLeft_repMul_comp_repMul chargeRep fluxRep chargeRep_mul fluxRep_mul

theorem flux_fluxMod : flux fluxMod = -𝟙 fluxMod :=
  applyAsHom_eq_neg_id (Rep.of fluxRep) _ fun x => by
    rw [Rep.of_ρ, fluxRep, twistRep_apply, chargeRep_apply, if_pos rfl, chi₂_apply]
    simp

/-- The double braiding of `fluxMod` with the algebra is the charge operator of the
algebra. -/
theorem braiding_fluxMod_chargeAlg :
    (β_ fluxMod chargeAlg).hom ≫ (β_ chargeAlg fluxMod).hom = fluxMod ◁ charge chargeAlg := by
  rw [braiding_hom_of_flux_eq_id fluxMod flux_chargeAlg,
    braiding_hom_of_flux_eq_neg_id chargeAlg flux_fluxMod, ← Category.assoc,
    ← swap_naturality_right, Category.assoc, swap_hom_comp_swap_hom, Category.comp_id]

/-- The module `fluxMod` is not local: the double braiding with the algebra changes its
action. -/
theorem fluxAct_not_local :
    (β_ fluxMod chargeAlg).hom ≫ (β_ chargeAlg fluxMod).hom ≫ fluxAct ≠ fluxAct := by
  rw [← Category.assoc, braiding_fluxMod_chargeAlg]
  intro h
  have h1 := congrArg (fun f : (Rep.of fluxRep ⊗ Rep.of chargeRep : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶
      Rep.of fluxRep => (f.hom (((1 : ℂ), (1 : ℂ)) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ)))).1) h
  have h2 : ((((1 : ℂ), (1 : ℂ)) : ℂ × ℂ) * chargeRep (-1, 1) ((1 : ℂ), (0 : ℂ))).1 =
      ((((1 : ℂ), (1 : ℂ)) : ℂ × ℂ) * ((1 : ℂ), (0 : ℂ))).1 := h1
  rw [chargeRep_apply, if_neg (by decide)] at h2
  norm_num at h2

/-! ### The dual numbers with an odd nilpotent -/

/-- The involution `a + b ε ↦ a - b ε` of the dual numbers. -/
def dualConj : DualNumber ℂ →ₐ[ℂ] DualNumber ℂ :=
  TrivSqZeroExt.map (-LinearMap.id)

theorem dualConj_comp_dualConj :
    dualConj.toLinearMap ∘ₗ dualConj.toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun x => TrivSqZeroExt.ext ?_ ?_
  · simp [dualConj]
  · simp [dualConj]

/-- The representation on the dual numbers in which the elements of first sign `-1` act by
`a + b ε ↦ a - b ε`. -/
def dualRep : Representation ℂ (ℤˣ × ℤˣ) (DualNumber ℂ) :=
  involutionRep (MonoidHom.fst ℤˣ ℤˣ) dualConj.toLinearMap dualConj_comp_dualConj

theorem dualRep_apply (g : ℤˣ × ℤˣ) (x : DualNumber ℂ) :
    dualRep g x = if g.1 = 1 then x else dualConj x :=
  involutionRep_apply _ _ _ g x

theorem dualRep_one (g : ℤˣ × ℤˣ) : dualRep g 1 = 1 := by
  rw [dualRep_apply]
  split_ifs
  · rfl
  · exact map_one dualConj

theorem dualRep_mul (g : ℤˣ × ℤˣ) (x y : DualNumber ℂ) :
    dualRep g (x * y) = dualRep g x * dualRep g y := by
  simp only [dualRep_apply]
  split_ifs
  · rfl
  · exact map_mul dualConj x y

/-- The dual numbers `ℂ[ε]/(ε²)` with `ε` of charge `-1` and trivial flux: the object `𝟙 ⊕ e`
with the multiplication in which `e` squares to zero. -/
def dualAlg : ToricRep :=
  of dualRep

instance : MonObj dualAlg :=
  repMonObj dualRep dualRep_one dualRep_mul

theorem flux_dualAlg : flux dualAlg = 𝟙 dualAlg :=
  applyAsHom_eq_id (Rep.of dualRep) _ fun x => by
    rw [Rep.of_ρ, dualRep_apply, if_pos rfl]

instance : IsCommMonObj dualAlg where
  mul_comm := by
    rw [braiding_hom_of_flux_eq_id dualAlg flux_dualAlg]
    exact braiding_comp_repMul dualRep dualRep dualRep dualRep_mul dualRep_mul

/-- The morphisms from the unit object to the dual numbers form a line. -/
theorem finrank_hom_unit_dualAlg : Module.finrank ℂ (𝟙_ ToricRep ⟶ dualAlg) = 1 := by
  refine rep_finrank_hom_unit_eq_one dualRep dualRep_one fun x hx => ⟨x.fst, ?_⟩
  have h := hx (-1, 1)
  rw [dualRep_apply, if_neg (by decide)] at h
  have h2 : -x.snd = x.snd := by
    have := congrArg TrivSqZeroExt.snd h
    simpa [dualConj] using this
  have h3 : x.snd = 0 := by
    have h4 : (2 : ℂ) * x.snd = 0 := by
      rw [two_mul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    exact (mul_eq_zero.1 h4).resolve_left two_ne_zero
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.algebraMap_eq_inl]
    exact TrivSqZeroExt.fst_inl _ _
  · rw [TrivSqZeroExt.algebraMap_eq_inl, h3]
    exact TrivSqZeroExt.snd_inl _ _


/-- The dual numbers have no separability element: no tensor `p` with product `1` and
`ε p = p ε`. -/
theorem dualNumber_no_separability (p σ : DualNumber ℂ ⊗[ℂ] DualNumber ℂ)
    (h₁ : LinearMap.mul' ℂ (DualNumber ℂ) p = 1)
    (h₂ : TensorProduct.map (LinearMap.mulLeft ℂ (DualNumber.eps : DualNumber ℂ))
      LinearMap.id p = σ)
    (h₃ : TensorProduct.map LinearMap.id
      (LinearMap.mulRight ℂ (DualNumber.eps : DualNumber ℂ)) p = σ) : False := by
  let fstL : DualNumber ℂ →ₗ[ℂ] ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toLinearMap
  let sndL : DualNumber ℂ →ₗ[ℂ] ℂ := TrivSqZeroExt.sndHom ℂ ℂ
  let φ : DualNumber ℂ ⊗[ℂ] DualNumber ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map fstL sndL
  have e₁ : φ ∘ₗ TensorProduct.map (LinearMap.mulLeft ℂ (DualNumber.eps : DualNumber ℂ))
      LinearMap.id = 0 := by
    refine TensorProduct.ext' fun x y => ?_
    simp [φ, fstL, sndL]
  have e₂ : φ ∘ₗ TensorProduct.map LinearMap.id
      (LinearMap.mulRight ℂ (DualNumber.eps : DualNumber ℂ)) =
      fstL ∘ₗ LinearMap.mul' ℂ (DualNumber ℂ) := by
    refine TensorProduct.ext' fun x y => ?_
    simp [φ, fstL, sndL]
  have a₁ : φ σ = 0 := by
    rw [← h₂]
    exact LinearMap.congr_fun e₁ p
  have a₂ : φ σ = 1 := by
    rw [← h₃]
    have h4 : fstL (LinearMap.mul' ℂ (DualNumber ℂ) p) = 1 := by
      rw [h₁]
      rfl
    exact (LinearMap.congr_fun e₂ p).trans h4
  rw [a₁] at a₂
  exact zero_ne_one a₂


/-- The multiplication of the dual numbers has no section of representations that commutes
with multiplication on the left and on the right. -/
theorem dualRep_no_section
    (s : (Rep.of dualRep : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of dualRep ⊗ Rep.of dualRep)
    (hs : s ≫ repMul dualRep dualRep dualRep dualRep_mul = 𝟙 (Rep.of dualRep))
    (hl : Rep.of dualRep ◁ s ≫ (α_ (Rep.of dualRep) (Rep.of dualRep) (Rep.of dualRep)).inv ≫
      repMul dualRep dualRep dualRep dualRep_mul ▷ Rep.of dualRep =
        repMul dualRep dualRep dualRep dualRep_mul ≫ s)
    (hr : s ▷ Rep.of dualRep ≫ (α_ (Rep.of dualRep) (Rep.of dualRep) (Rep.of dualRep)).hom ≫
      Rep.of dualRep ◁ repMul dualRep dualRep dualRep dualRep_mul =
        repMul dualRep dualRep dualRep dualRep_mul ≫ s) : False := by
  have h₁ : LinearMap.mul' ℂ (DualNumber ℂ) (s.hom (1 : DualNumber ℂ)) = 1 :=
    congrArg (fun f : (Rep.of dualRep : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of dualRep =>
      f.hom (1 : DualNumber ℂ)) hs
  have h₂ := congrArg (fun f : (Rep.of dualRep ⊗ Rep.of dualRep : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶
    Rep.of dualRep ⊗ Rep.of dualRep =>
      f.hom ((DualNumber.eps : DualNumber ℂ) ⊗ₜ[ℂ] (1 : DualNumber ℂ))) hl
  have h₃ := congrArg (fun f : (Rep.of dualRep ⊗ Rep.of dualRep : Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶
    Rep.of dualRep ⊗ Rep.of dualRep =>
      f.hom ((1 : DualNumber ℂ) ⊗ₜ[ℂ] (DualNumber.eps : DualNumber ℂ))) hr
  have h₂' : TensorProduct.map (LinearMap.mulLeft ℂ (DualNumber.eps : DualNumber ℂ))
      LinearMap.id (s.hom (1 : DualNumber ℂ)) = s.hom (DualNumber.eps : DualNumber ℂ) := by
    rw [← rep_associator_inv_comp_repMul_whiskerRight_apply dualRep dualRep_mul]
    refine Eq.trans ?_ (h₂.trans ?_)
    · rfl
    · change s.hom ((DualNumber.eps : DualNumber ℂ) * 1) = _
      rw [_root_.mul_one]
  have h₃' : TensorProduct.map LinearMap.id
      (LinearMap.mulRight ℂ (DualNumber.eps : DualNumber ℂ)) (s.hom (1 : DualNumber ℂ)) =
        s.hom (DualNumber.eps : DualNumber ℂ) := by
    rw [← rep_associator_hom_comp_whiskerLeft_repMul_apply dualRep dualRep_mul]
    refine Eq.trans ?_ (h₃.trans ?_)
    · rfl
    · change s.hom (1 * (DualNumber.eps : DualNumber ℂ)) = _
      rw [_root_.one_mul]
  exact dualNumber_no_separability _ _ h₁ h₂' h₃'


/-- The multiplication of the algebra `dualAlg` has no section that commutes with
multiplication on the left and on the right. -/
theorem dualAlg_no_section (s : dualAlg ⟶ dualAlg ⊗ dualAlg)
    (hs : s ≫ μ[dualAlg] = 𝟙 dualAlg)
    (hl : dualAlg ◁ s ≫ (α_ dualAlg dualAlg dualAlg).inv ≫ μ[dualAlg] ▷ dualAlg =
      μ[dualAlg] ≫ s)
    (hr : s ▷ dualAlg ≫ (α_ dualAlg dualAlg dualAlg).hom ≫ dualAlg ◁ μ[dualAlg] =
      μ[dualAlg] ≫ s) : False :=
  dualRep_no_section s hs hl hr

end ToricRep

end TensorCat
