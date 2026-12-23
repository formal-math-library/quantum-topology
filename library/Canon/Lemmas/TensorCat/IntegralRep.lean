/-
The representations of the integers over the rationals on which the generator acts integrally: a
Serre class closed under tensor products which is not closed under duals.
-/
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Integral representations of `ℤ` over `ℚ`

A finite-dimensional representation of `ℤ` over `ℚ` is here called *integral* when the generator
`1` acts by an endomorphism that is integral over `ℤ`, a root of a monic polynomial with integer
coefficients.  These representations contain the trivial one and are closed under subobjects,
quotients, extensions, tensor products and double duals.  They are not closed under duals: on the
representation `n ↦ 2ⁿ` the generator acts by `2`, on its dual by `1/2`.  So a Serre class that
contains the unit and is closed under tensor products and double duals need not be closed under
duals, even in a rigid abelian monoidal category.

* `CategoryTheory.IntegralRep.integralOn`: the class of integral representations;
* `CategoryTheory.IntegralRep.isSerreClass_integralOn`,
  `CategoryTheory.IntegralRep.isMonoidal_integralOn`,
  `CategoryTheory.IntegralRep.integralOn_rightDual_rightDual`: its closure properties;
* `CategoryTheory.IntegralRep.twoPow`, `CategoryTheory.IntegralRep.integralOn_twoPow`,
  `CategoryTheory.IntegralRep.not_integralOn_rightDual_twoPow`: the representation `n ↦ 2ⁿ` is
  integral and its dual is not.
-/

namespace CategoryTheory.IntegralRep

open MonoidalCategory Polynomial

open scoped ZeroObject

section Ring

variable {E E' : Type*} [Ring E] [Ring E']

/-- A ring homomorphism sends roots of monic integer polynomials to such roots. -/
theorem isIntegralElem_map (φ : E →+* E') {x : E} (hx : (Int.castRingHom E).IsIntegralElem x) :
    (Int.castRingHom E').IsIntegralElem (φ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, ?_⟩
  rw [← RingHom.ext_int (φ.comp (Int.castRingHom E)) (Int.castRingHom E'), ← hom_eval₂, hpx,
    map_zero]

/-- An injective ring homomorphism reflects roots of monic integer polynomials. -/
theorem isIntegralElem_of_map (φ : E →+* E') (hφ : Function.Injective φ) {x : E}
    (hx : (Int.castRingHom E').IsIntegralElem (φ x)) : (Int.castRingHom E).IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, hφ ?_⟩
  rw [hom_eval₂, RingHom.ext_int (φ.comp (Int.castRingHom E)) (Int.castRingHom E'), hpx,
    map_zero]

open scoped IsMulCommutative in
/-- The product of two commuting roots of monic integer polynomials in a ring is such a root. -/
theorem isIntegralElem_mul_of_commute {x y : E} (hx : (Int.castRingHom E).IsIntegralElem x)
    (hy : (Int.castRingHom E).IsIntegralElem y) (h : Commute x y) :
    (Int.castRingHom E).IsIntegralElem (x * y) := by
  have hcomm : ∀ a ∈ ({x, y} : Set E), ∀ b ∈ ({x, y} : Set E), a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl)
    exacts [rfl, h.eq, h.eq.symm, rfl]
  have := Subring.isMulCommutative_closure hcomm
  have hx' : (Int.castRingHom (Subring.closure ({x, y} : Set E))).IsIntegralElem
      ⟨x, Subring.subset_closure (Set.mem_insert _ _)⟩ :=
    isIntegralElem_of_map (Subring.closure ({x, y} : Set E)).subtype Subtype.val_injective hx
  have hy' : (Int.castRingHom (Subring.closure ({x, y} : Set E))).IsIntegralElem
      ⟨y, Subring.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ :=
    isIntegralElem_of_map (Subring.closure ({x, y} : Set E)).subtype Subtype.val_injective hy
  exact isIntegralElem_map (Subring.closure ({x, y} : Set E)).subtype (hx'.mul _ hy')

end Ring

section Category

variable {D : Type*} [Category D]

/-- A morphism that intertwines two endomorphisms intertwines their powers. -/
theorem pow_comp_eq {A B : D} {a : End A} {b : End B} {f : A ⟶ B} (h : a ≫ f = f ≫ b) (n : ℕ) :
    (a ^ n : End A) ≫ f = f ≫ (b ^ n : End B) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, End.one_def, End.one_def, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih, ← Category.assoc, h,
      Category.assoc]

variable [Preadditive D]

/-- A morphism that intertwines two endomorphisms intertwines their values on each polynomial
with integer coefficients. -/
theorem eval₂_comp_eq {A B : D} {a : End A} {b : End B} {f : A ⟶ B} (h : a ≫ f = f ≫ b)
    (p : ℤ[X]) : (p.eval₂ (Int.castRingHom (End A)) a : End A) ≫ f =
      f ≫ (p.eval₂ (Int.castRingHom (End B)) b : End B) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, eval₂_add, Preadditive.add_comp, Preadditive.comp_add, hp, hq]
  | monomial n c =>
    have hA : Int.castRingHom (End A) c = c • 𝟙 A := by rw [eq_intCast, ← zsmul_one, End.one_def]
    have hB : Int.castRingHom (End B) c = c • 𝟙 B := by rw [eq_intCast, ← zsmul_one, End.one_def]
    rw [eval₂_monomial, eval₂_monomial, End.mul_def, End.mul_def, hA, hB,
      Preadditive.comp_zsmul, Preadditive.comp_zsmul, Category.comp_id, Category.comp_id,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, pow_comp_eq h n]

/-- An additive map between endomorphism rings that preserves the identity and reverses
compositions sends roots of monic integer polynomials to such roots. -/
theorem isIntegralElem_of_comp_reversing {A B : D} (m : End A → End B) (hid : m (𝟙 A) = 𝟙 B)
    (hadd : ∀ f g : End A, m (f + g) = m f + m g)
    (hcomp : ∀ f g : End A, m (f ≫ g) = m g ≫ m f) {a : End A}
    (ha : (Int.castRingHom (End A)).IsIntegralElem a) :
    (Int.castRingHom (End B)).IsIntegralElem (m a) := by
  obtain ⟨p, hp, hpa⟩ := ha
  have hpow : ∀ n : ℕ, m (a ^ n) = m a ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, End.one_def, End.one_def, hid]
    | succ n ih => rw [pow_succ, pow_succ', End.mul_def, End.mul_def, hcomp, ih]
  have key : ∀ q : ℤ[X], q.eval₂ (Int.castRingHom (End B)) (m a) =
      m (q.eval₂ (Int.castRingHom (End A)) a) := fun q => by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [eval₂_add, eval₂_add, hadd, hq, hr]
    | monomial n c =>
      rw [eval₂_monomial, eval₂_monomial, eq_intCast, eq_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul,
        ← hpow]
      exact (map_zsmul (AddMonoidHom.mk' m hadd) c (a ^ n)).symm
  refine ⟨p, hp, ?_⟩
  rw [key, hpa]
  exact map_zero (AddMonoidHom.mk' m hadd)

variable [MonoidalCategory D] [MonoidalPreadditive D]

/-- The tensor product of two endomorphisms that are roots of monic integer polynomials is such a
root. -/
theorem isIntegralElem_tensorHom {A B : D} {a : End A} {b : End B}
    (ha : (Int.castRingHom (End A)).IsIntegralElem a)
    (hb : (Int.castRingHom (End B)).IsIntegralElem b) :
    (Int.castRingHom (End (A ⊗ B))).IsIntegralElem (a ⊗ₘ b) := by
  let φ : End A →+* End (A ⊗ B) :=
    { toFun := fun a => a ▷ B
      map_one' := id_whiskerRight A B
      map_mul' := fun a b => comp_whiskerRight b a B
      map_zero' := MonoidalPreadditive.zero_whiskerRight
      map_add' := fun a b => MonoidalPreadditive.add_whiskerRight a b }
  let ψ : End B →+* End (A ⊗ B) :=
    { toFun := fun b => A ◁ b
      map_one' := whiskerLeft_id A B
      map_mul' := fun a b => whiskerLeft_comp A b a
      map_zero' := MonoidalPreadditive.whiskerLeft_zero
      map_add' := fun a b => MonoidalPreadditive.whiskerLeft_add a b }
  rw [tensorHom_def]
  exact isIntegralElem_mul_of_commute (isIntegralElem_map ψ hb) (isIntegralElem_map φ ha)
    (whisker_exchange a b).symm

/-- The right adjoint mate of a scalar multiple of a morphism. -/
theorem rightAdjointMate_smul {R : Type*} [Semiring R] [Linear R D] [MonoidalLinear R D]
    {A B : D} [HasRightDual A] [HasRightDual B] (r : R) (f : A ⟶ B) : (r • f)ᘁ = r • fᘁ := by
  simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp]

/-- The right adjoint mate of a sum of two morphisms. -/
theorem rightAdjointMate_add {A B : D} [HasRightDual A] [HasRightDual B] (f g : A ⟶ B) :
    (f + g)ᘁ = fᘁ + gᘁ := by
  simp only [rightAdjointMate, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, Preadditive.add_comp]

/-- The left adjoint mate of a sum of two morphisms. -/
theorem leftAdjointMate_add {A B : D} [HasLeftDual A] [HasLeftDual B] (f g : A ⟶ B) :
    (ᘁ(f + g)) = (ᘁf) + ᘁg := by
  simp only [leftAdjointMate, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, Preadditive.add_comp]

/-- The right adjoint mate of an endomorphism that is a root of a monic integer polynomial is
such a root. -/
theorem isIntegralElem_rightAdjointMate {A : D} [HasRightDual A] {a : End A}
    (ha : (Int.castRingHom (End A)).IsIntegralElem a) :
    (Int.castRingHom (End Aᘁ)).IsIntegralElem (aᘁ) :=
  isIntegralElem_of_comp_reversing (fun f : End A => (fᘁ : End Aᘁ)) rightAdjointMate_id
    rightAdjointMate_add (fun _ _ => comp_rightAdjointMate) ha

/-- The left adjoint mate of an endomorphism that is a root of a monic integer polynomial is
such a root. -/
theorem isIntegralElem_leftAdjointMate {A : D} [HasLeftDual A] {a : End A}
    (ha : (Int.castRingHom (End A)).IsIntegralElem a) :
    (Int.castRingHom (End (ᘁA))).IsIntegralElem (ᘁa) :=
  isIntegralElem_of_comp_reversing (fun f : End A => ((ᘁf) : End (ᘁA))) leftAdjointMate_id
    leftAdjointMate_add (fun _ _ => comp_leftAdjointMate) ha

/-- The right dual of an object whose identity is not zero has the same property. -/
theorem id_rightDual_ne_zero {A : D} [HasRightDual A] (h : 𝟙 A ≠ 0) : 𝟙 (Aᘁ) ≠ 0 := by
  intro h0
  apply h
  have hη : η_ A Aᘁ = 0 := by
    rw [← Category.comp_id (η_ A Aᘁ), ← whiskerLeft_id, h0, MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero]
  have hz := ExactPairing.evaluation_coevaluation A Aᘁ
  rw [hη, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hz
  rw [← cancel_epi (λ_ A).hom, ← cancel_mono (ρ_ A).inv, Category.comp_id, ← hz,
    Limits.comp_zero, Limits.zero_comp]

end Category

section Action

variable {V : Type*} [Category V] [Preadditive V] [MonoidalCategory V] [MonoidalPreadditive V]
  {G : Type*} [Group G]

/-- If an element `g` of a group acts on a representation by a root of a monic integer
polynomial, then so does `g⁻¹` on the right dual. -/
theorem isIntegralElem_rightDual_ρ [RightRigidCategory V] {X : Action V G} {g : G}
    (h : (Int.castRingHom (End X.V)).IsIntegralElem (X.ρ g)) :
    (Int.castRingHom (End (Xᘁ).V)).IsIntegralElem ((Xᘁ).ρ g⁻¹) := by
  rw [Action.rightDual_ρ, inv_inv]
  exact isIntegralElem_rightAdjointMate h

/-- If an element `g` of a group acts on a representation by a root of a monic integer
polynomial, then so does `g⁻¹` on the left dual. -/
theorem isIntegralElem_leftDual_ρ [LeftRigidCategory V] {X : Action V G} {g : G}
    (h : (Int.castRingHom (End X.V)).IsIntegralElem (X.ρ g)) :
    (Int.castRingHom (End (ᘁX).V)).IsIntegralElem ((ᘁX).ρ g⁻¹) := by
  rw [Action.leftDual_ρ, inv_inv]
  exact isIntegralElem_leftAdjointMate h

end Action

/-- The representations of `ℤ` over `ℚ` on which the generator acts by an endomorphism that is
integral over `ℤ`: a root of a monic polynomial with integer coefficients. -/
def integralOn : ObjectProperty (Action (FGModuleCat ℚ) (Multiplicative ℤ)) :=
  fun X => (Int.castRingHom (End X.V)).IsIntegralElem (X.ρ (Multiplicative.ofAdd 1))

/-- The integral representations of `ℤ` over `ℚ` contain the zero representation and are closed
under subobjects, quotients and extensions. -/
theorem isSerreClass_integralOn : integralOn.IsSerreClass where
  exists_zero := by
    refine ⟨0, Limits.isZero_zero _, Polynomial.X, monic_X, ?_⟩
    exact ((Action.forget (FGModuleCat ℚ) (Multiplicative ℤ)).map_isZero
      (Limits.isZero_zero _)).eq_of_src _ _
  prop_of_mono := by
    rintro X Y f _ ⟨p, hp, hpY⟩
    have : Mono f.hom := (Action.forget (FGModuleCat ℚ) (Multiplicative ℤ)).map_mono f
    refine ⟨p, hp, ?_⟩
    rw [← cancel_mono f.hom, eval₂_comp_eq (f.comm _) p, hpY, Limits.comp_zero, Limits.zero_comp]
  prop_of_epi := by
    rintro X Y f _ ⟨p, hp, hpX⟩
    have : Epi f.hom := (Action.forget (FGModuleCat ℚ) (Multiplicative ℤ)).map_epi f
    refine ⟨p, hp, ?_⟩
    rw [← cancel_epi f.hom, ← eval₂_comp_eq (f.comm _) p, hpX, Limits.comp_zero, Limits.zero_comp]
  prop_X₂_of_shortExact := by
    rintro S hS ⟨p₁, hp₁, h₁⟩ ⟨p₃, hp₃, h₃⟩
    have := hS.mono_f
    have := hS.epi_g
    have : Mono ((Action.forget (FGModuleCat ℚ) (Multiplicative ℤ)).map S.f) :=
      (Action.forget (FGModuleCat ℚ) (Multiplicative ℤ)).map_mono S.f
    have : Epi ((Action.forget (FGModuleCat ℚ) (Multiplicative ℤ)).map S.g) :=
      (Action.forget (FGModuleCat ℚ) (Multiplicative ℤ)).map_epi S.g
    have hS' := hS.map (Action.forget (FGModuleCat ℚ) (Multiplicative ℤ))
    have := hS'.mono_f
    refine ⟨p₁ * p₃, hp₁.mul hp₃, ?_⟩
    have hug : (p₃.eval₂ (Int.castRingHom (End S.X₂.V)) (S.X₂.ρ (Multiplicative.ofAdd 1)) :
        End S.X₂.V) ≫ S.g.hom = 0 := by
      rw [eval₂_comp_eq (S.g.comm _) p₃, h₃, Limits.comp_zero]
    obtain ⟨l, hl⟩ : ∃ l : S.X₂.V ⟶ S.X₁.V, l ≫ S.f.hom =
        p₃.eval₂ (Int.castRingHom (End S.X₂.V)) (S.X₂.ρ (Multiplicative.ofAdd 1)) :=
      ⟨hS'.exact.lift _ hug, hS'.exact.lift_f _ hug⟩
    rw [eval₂_mul_noncomm _ _ fun k => (Int.cast_commute _ _), End.mul_def, ← hl, Category.assoc,
      ← eval₂_comp_eq (S.f.comm _) p₁, h₁, Limits.zero_comp, Limits.comp_zero]

/-- The integral representations of `ℤ` over `ℚ` contain the trivial representation and are
closed under tensor products. -/
theorem isMonoidal_integralOn : integralOn.IsMonoidal where
  prop_unit := by
    refine ⟨X - C 1, monic_X_sub_C 1, ?_⟩
    rw [eval₂_sub, eval₂_X, eval₂_C, Action.tensorUnit_ρ]
    exact sub_eq_zero.2 (map_one (Int.castRingHom _)).symm
  prop_tensor := by
    intro X Y hX hY
    have h := isIntegralElem_tensorHom hX hY
    rw [← Action.tensor_ρ] at h
    exact h

/-- The integral representations of `ℤ` over `ℚ` are closed under double duals: the generator
acts on the double dual by the double mate of its action. -/
theorem integralOn_rightDual_rightDual {X : Action (FGModuleCat ℚ) (Multiplicative ℤ)}
    (hX : integralOn X) :
    integralOn ((Xᘁ : Action (FGModuleCat ℚ) (Multiplicative ℤ))ᘁ) := by
  have h := isIntegralElem_rightDual_ρ (isIntegralElem_rightDual_ρ hX)
  rwa [inv_inv] at h

/-- The representation of `ℤ` on `ℚ` in which `n` acts by `2ⁿ`. -/
noncomputable abbrev twoPow : Action (FGModuleCat ℚ) (Multiplicative ℤ) where
  V := FGModuleCat.of ℚ ℚ
  ρ := (algebraMap ℚ (End (FGModuleCat.of ℚ ℚ)) : ℚ →* End (FGModuleCat.of ℚ ℚ)).comp
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))

/-- In the representation `n ↦ 2ⁿ`, the integer `n` acts by the scalar `2ⁿ`. -/
theorem twoPow_ρ (n : ℤ) :
    twoPow.ρ (Multiplicative.ofAdd n) = algebraMap ℚ (End (FGModuleCat.of ℚ ℚ)) (2 ^ n) := by
  change algebraMap ℚ (End (FGModuleCat.of ℚ ℚ))
    ((zpowersHom ℚˣ (Units.mk0 2 two_ne_zero) (Multiplicative.ofAdd n) : ℚˣ) : ℚ) = _
  rw [zpowersHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, toAdd_ofAdd]

/-- The representation `n ↦ 2ⁿ` is integral: the generator acts by `2`. -/
theorem integralOn_twoPow : integralOn twoPow := by
  refine ⟨X - C 2, monic_X_sub_C 2, ?_⟩
  rw [eval₂_sub, eval₂_X, eval₂_C, twoPow_ρ, zpow_one, eq_intCast, Int.cast_ofNat, map_ofNat]
  exact sub_self _

/-- The dual of the representation `n ↦ 2ⁿ` is not integral: the generator acts by `1/2`. -/
theorem not_integralOn_rightDual_twoPow : ¬ integralOn twoPowᘁ := by
  intro h
  have hρ : (twoPowᘁ).ρ (Multiplicative.ofAdd 1) =
      algebraMap ℚ (End (FGModuleCat.of ℚ ℚ)ᘁ) 2⁻¹ := by
    rw [Action.rightDual_ρ, ← ofAdd_neg, twoPow_ρ, zpow_neg_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact (rightAdjointMate_smul (2⁻¹ : ℚ) (𝟙 (FGModuleCat.of ℚ ℚ))).trans
      (congrArg _ (rightAdjointMate_id))
  have hne : 𝟙 (FGModuleCat.of ℚ ℚ) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun f => f.hom.hom (1 : ℚ)) h0
    exact one_ne_zero h1
  have : Nontrivial (End (FGModuleCat.of ℚ ℚ)ᘁ) := ⟨⟨1, 0, id_rightDual_ne_zero hne⟩⟩
  have h1 : (Int.castRingHom (End (FGModuleCat.of ℚ ℚ)ᘁ)).IsIntegralElem
      (algebraMap ℚ (End (FGModuleCat.of ℚ ℚ)ᘁ) 2⁻¹) := by
    rw [← hρ]
    exact h
  have h' : IsIntegral ℤ (2⁻¹ : ℚ) :=
    isIntegralElem_of_map (algebraMap ℚ (End (FGModuleCat.of ℚ ℚ)ᘁ))
      (algebraMap ℚ (End (FGModuleCat.of ℚ ℚ)ᘁ)).injective h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  have h2 : (2 * y : ℚ) = 1 := by
    rw [show (y : ℚ) = algebraMap ℤ ℚ y from rfl, hy]
    norm_num
  have h3 : 2 * y = 1 := by exact_mod_cast h2
  omega

end CategoryTheory.IntegralRep
