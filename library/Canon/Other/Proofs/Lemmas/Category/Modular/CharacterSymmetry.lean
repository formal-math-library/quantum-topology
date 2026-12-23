import Canon.Other.Proofs.Lemmas.Category.BasedRing.CharacterBound
import Canon.Other.Proofs.Lemmas.Category.Modular.GaloisAction
import Canon.Other.Proofs.Lemmas.Category.Modular.Vafa
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Symmetry of the character table and Galois fixed rows

The algebraic characters of a modular category weighted by the dimensions form a symmetric table:
`d X * χ X Y = d Y * χ Y X`, both being the entry of the S-matrix. A row fixed by the Galois group
has integer values, and the balancing relation holds among algebraic numbers with twists of
absolute value one.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

noncomputable section

namespace Canon

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]

open GrothendieckRing (basis)

omit [CharZero k] [IsAlgClosed k] [BraidedCategory C] [RibbonCategory C]
  [Finite (SimpleClass C)] in
/-- The class of the unit is the one of the Grothendieck ring. -/
theorem basis_unitClass_eq_one : basis k C (unitClass k C) = 1 := by
  rw [← GrothendieckRing.classOf_rep k (unitClass k C), GrothendieckRing.one_eq_classOf]
  exact GrothendieckRing.classOf_congr k (nonempty_unitClass_iso (k := k)).some

omit [CharZero k] [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)] in
/-- The unit class is its own dual. -/
theorem dualClass_unitClass_eq : GrothendieckRing.dualClass k (unitClass k C) = unitClass k C := by
  have h' := multiplicity_unitClass (k := k) (unitClass k C) (unitClass k C)
  rw [multiplicity_congr k
    (((nonempty_unitClass_iso (k := k)).some ⊗ᵢ (nonempty_unitClass_iso (k := k)).some) ≪≫
      λ_ (𝟙_ C) ≪≫ (nonempty_unitClass_iso (k := k)).some.symm),
    multiplicity_simple] at h'
  by_contra hne
  simp [hne] at h'

omit [CharZero k] [IsAlgClosed k] [BraidedCategory C] [RibbonCategory C] in
/-- A product of basis elements has the multiplicities as coefficients. -/
theorem basis_mul_basis_eq_sum (X Y : SimpleClass C) :
    basis k C X * basis k C Y = ∑ W, (multiplicity k (X.rep ⊗ Y.rep) W : ℤ) • basis k C W := by
  rw [GrothendieckRing.basis_mul_basis]
  conv_lhs => rw [← (basis k C).sum_repr (GrothendieckRing.classOf k (X.rep ⊗ Y.rep))]
  exact Finset.sum_congr rfl fun W _ => by rw [GrothendieckRing.repr_classOf]

omit [CharZero k] [IsAlgClosed k] [RibbonCategory C] [Finite (SimpleClass C)] in
/-- In a braided category the multiplicities of a product do not depend on the order. -/
theorem multiplicity_tensor_comm (X Y W : SimpleClass C) :
    multiplicity k (X.rep ⊗ Y.rep) W = multiplicity k (Y.rep ⊗ X.rep) W :=
  congrFun (multiplicity_congr k (β_ X.rep Y.rep)) W

/-- Every character is one at the unit. -/
theorem algebraicChar_basis_unitClass (X : SimpleClass C) :
    algebraicChar X (basis k C (unitClass k C)) = 1 := by
  rw [basis_unitClass_eq_one, map_one]

/-- The algebraic dimension of a simple class is not zero. -/
theorem algebraicChar_unitClass_ne_zero (X : SimpleClass C) :
    algebraicChar (unitClass k C) (basis k C X) ≠ 0 := fun h =>
  qdim_simple_ne_zero (k := k) X.rep (by
    rw [← coe_algebraicChar_unitClass X, h, ZeroMemClass.coe_zero])

/-- The weighted character table is symmetric, both sides being the entry of the S-matrix. -/
theorem algebraicChar_symm (X Y : SimpleClass C) :
    algebraicChar (unitClass k C) (basis k C X) * algebraicChar X (basis k C Y) =
      algebraicChar (unitClass k C) (basis k C Y) * algebraicChar Y (basis k C X) := by
  refine Subtype.ext ?_
  push_cast
  rw [coe_algebraicChar_unitClass, coe_algebraicChar_unitClass, coe_algebraicChar_basis,
    coe_algebraicChar_basis, mul_div_cancel₀ _ (qdim_simple_ne_zero X.rep),
    mul_div_cancel₀ _ (qdim_simple_ne_zero Y.rep), sMatrix_comm]

/-- The rows of classes that are not dual to each other are orthogonal. -/
theorem sum_algebraicChar_mul_eq_zero (hS : IsUnit (sMatrix k C)) {X W : SimpleClass C}
    (h : GrothendieckRing.dualClass k X ≠ W) :
    ∑ Y, algebraicChar X (basis k C Y) * algebraicChar W (basis k C Y) = 0 :=
  Subtype.ext (by rw [coe_sum_algebraicChar_mul hS, if_neg h, ZeroMemClass.coe_zero])

/-- The formal codegree of a row times the squared dimension of its class is that of the unit. -/
theorem rowCodegree_mul_sq (hS : IsUnit (sMatrix k C)) (X : SimpleClass C) :
    rowCodegree (k := k) X * algebraicChar (unitClass k C) (basis k C X) ^ 2 =
      rowCodegree (k := k) (unitClass k C) := by
  refine Subtype.ext ?_
  push_cast
  rw [coe_rowCodegree hS, coe_rowCodegree hS, coe_algebraicChar_unitClass, qdim_unitClass,
    one_pow, div_one, div_mul_cancel₀ _ (pow_ne_zero 2 (qdim_simple_ne_zero X.rep))]

/-- A row fixed by every Galois automorphism has integer values. -/
theorem exists_intCast_of_forall_galoisPerm_eq (hS : IsUnit (sMatrix k C)) {X : SimpleClass C}
    (h : ∀ σ, galoisPerm hS σ X = X) (Y : SimpleClass C) :
    ∃ n : ℤ, algebraicChar X (basis k C Y) = n := by
  have := isAlgClosure_algebraicNumbers (k := k)
  have : IsGalois ℚ (algebraicClosure ℚ k) := IsAlgClosure.isGalois ℚ _
  have hfix : algebraicChar X (basis k C Y) ∈ Set.range (algebraMap ℚ (algebraicClosure ℚ k)) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by
      rw [← algebraicChar_galoisPerm hS σ X, h σ]
  obtain ⟨q, hq⟩ := hfix
  have hint : IsIntegral ℤ q := by
    refine (isIntegral_algebraMap_iff (algebraMap ℚ (algebraicClosure ℚ k)).injective).1 ?_
    rw [hq]
    refine (isIntegral_algebraMap_iff (algebraMap (algebraicClosure ℚ k) k).injective).1 ?_
    rw [show algebraMap (algebraicClosure ℚ k) k (algebraicChar X (basis k C Y)) = _ from
        coe_algebraicChar_basis X Y]
    exact isIntegral_sMatrix_div X Y
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨n, by rw [← hq, ← hn, eq_intCast, map_intCast]⟩

/-- The balancing relation among algebraic numbers, with twists of absolute value one. -/
theorem exists_twist_algebraicChar :
    ∃ θ : SimpleClass C → algebraicClosure ℚ k, θ (unitClass k C) = 1 ∧
      (∀ W (φ : algebraicClosure ℚ k →+* ℂ), ‖φ (θ W)‖ = 1) ∧
      ∀ X Y,
        θ X * θ Y * (algebraicChar (unitClass k C) (basis k C X) * algebraicChar X (basis k C Y)) =
          ∑ W, (multiplicity k (X.rep ⊗ Y.rep) W : algebraicClosure ℚ k) *
            (θ W * algebraicChar (unitClass k C) (basis k C W)) := by
  have hfin : ∀ W : SimpleClass C, IsOfFinOrder (twistScalar k W.rep) := isOfFinOrder_twistScalar
  have hmem : ∀ W : SimpleClass C, twistScalar k W.rep ∈ algebraicClosure ℚ k := fun W => by
    obtain ⟨n, hn, h⟩ := (hfin W).exists_pow_eq_one
    exact mem_algebraicClosure_iff.2 (IsIntegral.of_pow hn (h ▸ isIntegral_one)).isAlgebraic
  refine ⟨fun W => ⟨_, hmem W⟩, Subtype.ext ?_, fun W φ => ?_, fun X Y => Subtype.ext ?_⟩
  · have := simple_unit k (C := C)
    push_cast
    rw [twistScalar_congr (nonempty_unitClass_iso (k := k)).some, twistScalar_tensorUnit]
  · obtain ⟨n, hn, h⟩ := (hfin W).exists_pow_eq_one
    refine Complex.norm_eq_one_of_pow_eq_one ?_ hn.ne'
    rw [← map_pow, ← map_one φ]
    exact congrArg φ (Subtype.ext (by push_cast; exact h))
  · push_cast
    simp only [coe_algebraicChar_unitClass]
    rw [coe_algebraicChar_basis, mul_div_cancel₀ _ (qdim_simple_ne_zero X.rep),
      show sMatrix k C X Y = hopfLinkScalar k X.rep Y.rep from rfl,
      twist_mul_twist_mul_hopfLinkScalar]

end Canon

end
