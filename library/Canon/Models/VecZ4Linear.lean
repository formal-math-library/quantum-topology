import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Pivotal
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace VecZ4Linear

/-- The object of `Vec_{ℤ/4}`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
structure PtZ4 : Type where
  /-- The point. -/
  star ::

/-- The 1-cells of `Vec_{ℤ/4}`: `ℤ/4` under addition.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def Cell1 : Type := ZMod 4

instance : AddCommGroup Cell1 := inferInstanceAs (AddCommGroup (ZMod 4))
instance : DecidableEq Cell1 := inferInstanceAs (DecidableEq (ZMod 4))
instance : Fintype Cell1 := inferInstanceAs (Fintype (ZMod 4))

/-- The 2-cells `f ⟶ g` of `Vec_{ℤ/4}`: elements of `ZMod 5`, zero unless `f = g`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
@[ext]
structure Cell2 (f g : Cell1) : Type where
  /-- The scalar. -/
  val : ZMod 5
  eq_zero : f ≠ g → val = 0

/-- The character `χ : ℤ/4 → (ZMod 5)ˣ`, `χ(g) = 2 ^ g`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
def chi (g : Cell1) : ZMod 5 := 2 ^ (show ZMod 4 from g).val

/-- `χ(g) χ(-g) = 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem chi_mul_chi_neg : ∀ g : Cell1, chi g * chi (-g) = 1 := by decide

/-- `χ` is a character.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem chi_add : ∀ g h : Cell1, chi (g + h) = chi g * chi h := by decide

/-- `χ(0) = 1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem chi_zero : chi 0 = 1 := by decide

/-- The 2-cells of `Vec_{ℤ/4}` under multiplication.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
instance : Category Cell1 where
  Hom := Cell2
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} x y := ⟨x.val * y.val, fun hfh => by
    by_cases hfg : f = g
    · subst hfg; rw [y.eq_zero hfh, mul_zero]
    · rw [x.eq_zero hfg, zero_mul]⟩
  id_comp x := Cell2.ext (one_mul x.val)
  comp_id x := Cell2.ext (mul_one x.val)
  assoc x y z := Cell2.ext (mul_assoc x.val y.val z.val)

/-- The structural 2-cell `1` between equal 1-cells.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def oneIso {f g : Cell1} (h : f = g) : f ≅ g where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext (mul_one 1)
  inv_hom_id := Cell2.ext (mul_one 1)

/-- Left whiskering in `Vec_{ℤ/4}`: the identity on scalars.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def whiskerL (f : Cell1) {g h : Cell1} (η : g ⟶ h) : (f + g ⟶ f + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (f + ·) e))

/-- Right whiskering in `Vec_{ℤ/4}`: the identity on scalars.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def whiskerR {f g : Cell1} (η : f ⟶ g) (h : Cell1) : (f + h ⟶ g + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (· + h) e))

/-- `x = 1 · (x · 1)` in `ZMod 5`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem eq_one_mul_mul_one' (x : ZMod 5) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

/-- `Vec_{ℤ/4}`: one object, 1-cells `ℤ/4`, 2-cells `Cell2`, all constraints `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
instance : Bicategory PtZ4 where
  Hom _ _ := Cell1
  id _ := (0 : Cell1)
  comp f g := (f + g : Cell1)
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := oneIso (add_assoc f g h)
  leftUnitor f := oneIso (zero_add f)
  rightUnitor f := oneIso (add_zero f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance (a b : PtZ4) : AddCommGroup (a ⟶ b) := inferInstanceAs (AddCommGroup Cell1)

variable {a b c d : PtZ4} {f g h : a ⟶ b}

/-- Vertical composition multiplies scalars.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_comp (x : f ⟶ g) (y : g ⟶ h) : Cell2.val (x ≫ y) = x.val * y.val := rfl

/-- Identity 2-cells are `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_id (f : a ⟶ b) : Cell2.val (𝟙 f) = 1 := rfl

/-- Left whiskering keeps the scalar.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_whiskerLeft (f : c ⟶ a) (x : g ⟶ h) : Cell2.val (f ◁ x) = x.val := rfl

/-- Right whiskering keeps the scalar.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13,
pdf p. 58.
-/
theorem val_whiskerRight (x : f ⟶ g) (h : b ⟶ c) : Cell2.val (x ▷ h) = x.val := rfl

/-- `eqToHom` is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_eqToHom (e : f = g) : Cell2.val (eqToHom e) = 1 := by subst e; rfl

/-- The associator is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem val_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).hom = 1 := rfl

/-- The inverse associator is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem val_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).inv = 1 := rfl

/-- The left unitor is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_leftUnitor_hom (f : a ⟶ b) : Cell2.val (λ_ f).hom = 1 := rfl

/-- The inverse left unitor is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem val_leftUnitor_inv (f : a ⟶ b) : Cell2.val (λ_ f).inv = 1 := rfl

/-- The right unitor is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem val_rightUnitor_hom (f : a ⟶ b) : Cell2.val (ρ_ f).hom = 1 := rfl

/-- The inverse right unitor is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_rightUnitor_inv (f : a ⟶ b) : Cell2.val (ρ_ f).inv = 1 := rfl

/-- The identity 1-cell is `0 ∈ ℤ/4`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem id_eq_zero (a : PtZ4) : 𝟙 a = (0 : a ⟶ a) := rfl

/-- The unit `η_f = χ(f) : 𝟙 ⟶ f ≫ (-f)`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def unitZ4 (f : a ⟶ b) : 𝟙 a ⟶ f ≫ (-f : b ⟶ a) :=
  Cell2.mk (chi f) (fun h => absurd (add_neg_cancel (show Cell1 from f)).symm h)

/-- The counit `ε_f = χ(-f) = χ(f)⁻¹ : (-f) ≫ f ⟶ 𝟙`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def counitZ4 (f : a ⟶ b) : (-f : b ⟶ a) ≫ f ⟶ 𝟙 b :=
  Cell2.mk (chi (-f)) (fun h => absurd (neg_add_cancel (show Cell1 from f)) h)

/-- The unit's scalar.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_unitZ4 (f : a ⟶ b) : Cell2.val (unitZ4 f) = chi f := rfl

/-- The counit's scalar.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_counitZ4 (f : a ⟶ b) : Cell2.val (counitZ4 f) = chi (-f) := rfl

/-- The adjunction `f ⊣ -f` of `Vec_{ℤ/4}` with unit `χ(f)` and counit `χ(f)⁻¹`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def adjZ4 (f : a ⟶ b) : f ⊣ (-f : b ⟶ a) where
  unit := unitZ4 f
  counit := counitZ4 f
  left_triangle := Cell2.ext (by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, val_id, val_associator_hom, val_leftUnitor_hom,
      val_rightUnitor_inv, val_comp, val_whiskerLeft, val_whiskerRight, val_unitZ4, val_counitZ4]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f)
  right_triangle := Cell2.ext (by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, val_id, val_associator_inv,
      val_leftUnitor_inv, val_rightUnitor_hom, val_comp, val_whiskerLeft, val_whiskerRight,
      val_unitZ4, val_counitZ4]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f)

/-- The planar pivotal structure of `Vec_{ℤ/4}`: `g* = -g`, `η_g = χ(g)`, `ε_g = χ(g)⁻¹`. C3 holds
because `χ` is a character, C5 because the only non-zero 2-cells are endomorphisms.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def pivZ4 : PlanarPivotal PtZ4 where
  dual f := -f
  adj f := adjZ4 f
  dual_id _ := neg_zero
  dual_comp f g := neg_add_rev f g
  unit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_inv, mul_one, adjZ4,
      val_unitZ4, id_eq_zero]
    exact chi_zero)
  counit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_hom, one_mul, adjZ4,
      val_counitZ4, id_eq_zero]
    exact (congrArg chi neg_zero).trans chi_zero)
  unit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
      val_associator_hom, val_associator_inv, val_leftUnitor_inv, val_whiskerLeft, val_whiskerRight,
      mul_one, adjZ4, val_unitZ4]
    rw [one_mul]
    exact chi_add f g)
  counit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
      val_associator_hom, val_associator_inv, val_leftUnitor_hom, val_whiskerLeft, val_whiskerRight,
      one_mul, adjZ4, val_counitZ4]
    exact (congrArg chi (neg_add (show Cell1 from f) g)).trans (chi_add _ _))
  dual_dual f := neg_neg f
  mate_eq {_ _ f g} α := by
    rw [Equiv.eq_symm_apply, conjugateEquiv_apply', conjugateEquiv_apply']
    apply Cell2.ext
    simp only [val_comp, val_eqToHom, val_whiskerLeft, val_whiskerRight, val_associator_inv,
      val_leftUnitor_hom, val_rightUnitor_inv, adjZ4, val_unitZ4, val_counitZ4]
    rcases eq_or_ne f g with rfl | hfg
    · rw [neg_neg]
      linear_combination (Cell2.val α * (chi f * chi (-f) + 1)) * chi_mul_chi_neg f
    · rw [Cell2.eq_zero α hfg]
      simp only [mul_zero, zero_mul]

/-- The non-identity 1-cell `1 ∈ ℤ/4` of `Vec_{ℤ/4}`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def oneZ4 : PtZ4.star ⟶ PtZ4.star := (1 : ZMod 4)

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

instance (f g : Cell1) : Zero (Cell2 f g) := ⟨⟨0, fun _ => rfl⟩⟩
instance (f g : Cell1) : Add (Cell2 f g) :=
  ⟨fun x y => ⟨x.val + y.val, fun h => by rw [x.eq_zero h, y.eq_zero h, add_zero]⟩⟩
instance (f g : Cell1) : Neg (Cell2 f g) :=
  ⟨fun x => ⟨-x.val, fun h => by rw [x.eq_zero h, neg_zero]⟩⟩
instance (f g : Cell1) : Sub (Cell2 f g) :=
  ⟨fun x y => ⟨x.val - y.val, fun h => by rw [x.eq_zero h, y.eq_zero h, sub_zero]⟩⟩
instance (f g : Cell1) : SMul ℕ (Cell2 f g) :=
  ⟨fun n x => ⟨n • x.val, fun h => by rw [x.eq_zero h, smul_zero]⟩⟩
instance (f g : Cell1) : SMul ℤ (Cell2 f g) :=
  ⟨fun n x => ⟨n • x.val, fun h => by rw [x.eq_zero h, smul_zero]⟩⟩
instance (f g : Cell1) : SMul (ZMod 5) (Cell2 f g) :=
  ⟨fun c x => ⟨c * x.val, fun h => by rw [x.eq_zero h, mul_zero]⟩⟩

instance (f g : Cell1) : AddCommGroup (Cell2 f g) :=
  Function.Injective.addCommGroup Cell2.val (fun _ _ h => Cell2.ext h) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance (f g : Cell1) : Module (ZMod 5) (Cell2 f g) :=
  Function.Injective.module (ZMod 5) (⟨⟨Cell2.val, rfl⟩, fun _ _ => rfl⟩ : Cell2 f g →+ ZMod 5)
    (fun _ _ h => Cell2.ext h) (fun _ _ => rfl)

instance (f g : Cell1) : Finite (Cell2 f g) :=
  Finite.of_injective Cell2.val (fun _ _ h => Cell2.ext h)

instance (a b : PtZ4) : Preadditive (a ⟶ b) where
  homGroup f g := (inferInstance : AddCommGroup (Cell2 f g))
  add_comp _ _ _ _ _ _ := Cell2.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Cell2.ext (mul_add _ _ _)

instance (a b : PtZ4) : Linear (ZMod 5) (a ⟶ b) where
  homModule f g := (inferInstance : Module (ZMod 5) (Cell2 f g))
  smul_comp _ _ _ _ _ _ := Cell2.ext (mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := Cell2.ext (mul_left_comm _ _ _)

/-- Sums of 2-cells add scalars.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_add (x y : f ⟶ g) : Cell2.val (x + y) = x.val + y.val := rfl

/-- Scalar multiples of 2-cells multiply scalars.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem val_smul (r : ZMod 5) (x : f ⟶ g) : Cell2.val (r • x) = r * x.val := rfl

/-- `Vec_{ℤ/4}` is a linear 2-category over `ZMod 5`: finite hom spaces, linear whiskering.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
instance locallyLinear : LocallyLinear (ZMod 5) PtZ4 where
  homFinite _ _ := ⟨fun f g =>
    @Module.Finite.of_finite (ZMod 5) (Cell2 f g) _ _ _ (inferInstance : Finite (Cell2 f g))⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

/-- `End(𝟙 ∗) = ZMod 5`: the unit map is bijective.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem bijZ4 : Function.Bijective (algebraMap (ZMod 5) (End (𝟙 PtZ4.star))) := by
  refine ⟨fun c c' h => ?_, fun x => ⟨Cell2.val x, Cell2.ext (mul_one (Cell2.val x))⟩⟩
  have h' : c * 1 = c' * 1 := congrArg Cell2.val h
  simpa only [mul_one] using h'

/-- The scalar `c` as a 2-endomorphism of a 1-cell `f`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
def cell (f : PtZ4.star ⟶ PtZ4.star) (c : ZMod 5) : (f ⟶ f) := ⟨c, fun h => absurd rfl h⟩

/-- `a b σ(c d) = a σ(c) (b σ(d))`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem mul_sigma (σ : ZMod 5 →*₀ ZMod 5) (a b c d : ZMod 5) :
    a * b * σ (c * d) = a * σ c * (b * σ d) := by
  rw [map_mul]; ring

/-- `1 · σ(1) = 1`, written as the associator's scalar.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem one_sigma₄ (σ : ZMod 5 →*₀ ZMod 5) : (1 : ZMod 5) * σ 1 = 1 * (1 * (1 * (1 * 1))) := by
  rw [map_one]; decide

/-- `1 · σ(1) = 1`, written as a unitor's scalar.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
theorem one_sigma₂ (σ : ZMod 5 →*₀ ZMod 5) : (1 : ZMod 5) * σ 1 = 1 * (1 * 1) := by
  rw [map_one]; decide

/-- `⊠_σ : (f, g) ↦ f + g`, `(a, b) ↦ a · σ(b)`, all constraints `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
def tensorZ4 (σ : ZMod 5 →*₀ ZMod 5) : PtZ4 × PtZ4 ⥤ᵖ PtZ4 where
  obj _ := PtZ4.star
  map f := (f.1 + f.2 : Cell1)
  map₂ {_ _ f g} η := Cell2.mk (Cell2.val η.1 * σ (Cell2.val η.2)) (fun h => by
    by_cases h1 : f.1 = g.1
    · rw [Cell2.eq_zero η.2 (fun h2 => h (by rw [h1, h2])), map_zero, mul_zero]
    · rw [Cell2.eq_zero η.1 h1, zero_mul])
  map₂_id := by
    intros; exact Cell2.ext ((congrArg (fun x => (1 : ZMod 5) * x) (map_one σ)).trans (one_mul 1))
  map₂_comp := by intros; exact Cell2.ext (mul_sigma σ _ _ _ _)
  mapId _ := oneIso (add_zero _)
  mapComp f g := oneIso (add_add_add_comm f.1 g.1 f.2 g.2)
  map₂_whisker_left := by intros; exact Cell2.ext (eq_one_mul_mul_one' _)
  map₂_whisker_right := by intros; exact Cell2.ext (eq_one_mul_mul_one' _)
  map₂_associator := by intros; exact Cell2.ext (one_sigma₄ σ)
  map₂_left_unitor := by intros; exact Cell2.ext (one_sigma₂ σ)
  map₂_right_unitor := by intros; exact Cell2.ext (one_sigma₂ σ)

/-- `σ = id`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58.
-/
def idZ5 : ZMod 5 →*₀ ZMod 5 := MonoidWithZeroHom.id (ZMod 5)

/-- `- ⊠_σ A` is `ZMod 5`-linear on 2-cells for every object `A`: `η ↦ η · σ(1) = η`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
theorem tensorZ4_sectL_locallyLinear (σ : ZMod 5 →*₀ ZMod 5) (A : PtZ4) :
    ((Prod.sectL PtZ4 A).toPseudofunctor.comp (tensorZ4 σ)).LocallyLinear (ZMod 5) where
  map₂_add η θ := Cell2.ext (add_mul η.val θ.val _)
  map₂_smul r η := Cell2.ext (mul_assoc r η.val _)

/-- `σ = (·)²`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.3.13, pdf p. 58 (a model for its tests).
-/
def sqZ5 : ZMod 5 →*₀ ZMod 5 where
  toFun x := x ^ 2
  map_zero' := by decide
  map_one' := by decide
  map_mul' x y := mul_pow x y 2

end VecZ4Linear
