import Canon.Lemmas.ModularData.Integrality
import Canon.Lemmas.ModularData.TwistOrder
import Canon.Lemmas.TensorCat.AndersonMooreVafa
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Lemmas.TensorCat.TwistScalar
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Vafa's theorem and integrality for a pre-modular category

Let `C` be a pre-modular category over an algebraically closed field `k` with ribbon structure
`θ` (`TensorCat.IsPremodular`).

* `TensorCat.IsPremodular.isIntegral_ribbonScalarDim`,
  `TensorCat.IsPremodular.isIntegral_sMatrix`: the dimensions of the simple objects and the
  entries of the S-matrix are integral over `ℤ` (Etingof–Gelaki–Nikshych–Ostrik,
  Proposition 8.13.11 (ii)).
* `TensorCat.IsPremodular.isOfFinOrder_twistScalar`: in characteristic zero the twist of every
  simple object is a root of unity (Vafa's theorem, Corollary 8.18.2 (i) of the same book,
  without the bound on the order), by the Anderson–Moore–Vafa equations
  (`TensorCat.amv_equation`) and the computation
  `ModularData.orderOf_pos_and_isIntegral_div_of_amv`.
* `TensorCat.IsPremodular.isIntegral_twistScalar`, `TensorCat.IsPremodular.isAlgebraic_sMatrix`,
  `TensorCat.IsPremodular.isAlgebraic_tMatrix`: hence, in characteristic zero, the entries of
  the S-matrix and of the T-matrix are algebraic numbers, and
  `TensorCat.IsPremodular.exists_map_algebraMap_eq` lifts both matrices to the field of the
  algebraic numbers of `k`.

No finiteness of the set of classes of simple objects is assumed: it follows from the
definition of a fusion category.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The dimension of a simple object of a pre-modular category over an algebraically closed
field is integral over `ℤ`. -/
theorem IsPremodular.isIntegral_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (x : SimpleClass C) : IsIntegral ℤ (ribbonScalarDim k θ x.out) := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  exact ModularData.isIntegral_dim
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (sMatrix_mul_sMatrix k θ h.2.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (ribbonScalarDim_unit_out k θ h.2.1) x

/-- The entries of the S-matrix of a pre-modular category over an algebraically closed field
are integral over `ℤ`. -/
theorem IsPremodular.isIntegral_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (x y : SimpleClass C) : IsIntegral ℤ (sMatrix k θ x y) := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hd : ∀ x : SimpleClass C, ribbonScalarDim k θ x.out ≠ 0 := fun x =>
    ribbonScalarDim_ne_zero k θ x.out
  have h1 := ModularData.isIntegral_S_div_dim
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (one := SimpleClass.unit k C) (S := sMatrix k θ) (d := fun x => ribbonScalarDim k θ x.out)
    (sMatrix_mul_sMatrix k θ h.2.1) (sMatrix_unit_right k θ) hd x y
  have h2 := (h.isIntegral_ribbonScalarDim k x).mul h1
  rwa [mul_div_cancel₀ _ (hd x)] at h2

variable [CharZero k]

/-- **Vafa's theorem** for a pre-modular category over an algebraically closed field of
characteristic zero: the twist of the chosen representative of every class of simple objects is
a root of unity. -/
theorem IsPremodular.isOfFinOrder_twistScalar {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (a : SimpleClass C) : IsOfFinOrder (twistScalar k θ a.out) := by
  have := h.1
  have hr : IsRibbon θ := h.2
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hb := fun z : SimpleClass C => IsLocallyFinite.bijective_algebraMap_end k z.out
  let T : SimpleClass C → kˣ := fun x => Units.mk0 _ (twistScalar_out_ne_zero k θ x)
  have hamv : ∀ i j m r : SimpleClass C,
      (T i * T j * T m * T r) ^ (∑ p : SimpleClass C,
          fusionCoeff k i.out j.out p.out * fusionCoeff k p.out m.out r.out)
        = ∏ p : SimpleClass C, T p ^ (fusionCoeff k i.out j.out p.out
              * fusionCoeff k p.out m.out r.out
            + fusionCoeff k i.out m.out p.out * fusionCoeff k j.out p.out r.out
            + fusionCoeff k j.out m.out p.out * fusionCoeff k i.out p.out r.out) := by
    intro i j m r
    apply Units.ext
    have := amv_equation k θ hr.1 (fun x => twistScalar k θ x.out)
      (fun x => (twistScalar_smul_id k θ (hb x)).symm) i j m r
    simpa [T, Units.coe_prod] using this
  have hfrob := SimpleClass.fusionCoeff_dual_frobenius k (C := C)
  have hmul := ModularData.dim_mul_dim_eq_sum
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (ribbonScalarDim_unit_out k θ hr.1)
  have hD : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero_of_charZero
      (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
      (SimpleClass.dual_involutive k) hfrob (fun x y z => fusionCoeff_comm k x.out y.out z.out)
      hmul (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
  have key := (ModularData.orderOf_pos_and_isIntegral_div_of_amv
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (d := fun x => ribbonScalarDim k θ x.out) (T := T)
    hfrob hmul (hr.ribbonScalarDim_dual_out k) (h.isIntegral_ribbonScalarDim k) hamv a
    (mul_ne_zero (pow_ne_zero 2 hD) (ribbonScalarDim_ne_zero k θ a.out))).1
  have hfin : IsOfFinOrder (T a) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf (T a), key, pow_orderOf_eq_one (T a)⟩
  exact (Units.isOfFinOrder_val (u := T a)).mpr hfin

/-- In a pre-modular category over an algebraically closed field of characteristic zero the
twist of every class of simple objects is integral over `ℤ`. -/
theorem IsPremodular.isIntegral_twistScalar {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (a : SimpleClass C) : IsIntegral ℤ (twistScalar k θ a.out) := by
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_twistScalar k a)
  exact IsIntegral.of_pow hn (by rw [hx]; exact isIntegral_one)

/-- In characteristic zero the entries of the S-matrix of a pre-modular category are algebraic
numbers. -/
theorem IsPremodular.isAlgebraic_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (x y : SimpleClass C) : IsAlgebraic ℚ (sMatrix k θ x y) :=
  ((h.isIntegral_sMatrix k x y).tower_top (A := ℚ)).isAlgebraic

/-- In characteristic zero the twists of a pre-modular category are algebraic numbers. -/
theorem IsPremodular.isAlgebraic_twistScalar {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (a : SimpleClass C) : IsAlgebraic ℚ (twistScalar k θ a.out) :=
  ((h.isIntegral_twistScalar k a).tower_top (A := ℚ)).isAlgebraic

/-- In characteristic zero the entries of the T-matrix of a pre-modular category are algebraic
numbers. -/
theorem IsPremodular.isAlgebraic_tMatrix [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) (x y : SimpleClass C) : IsAlgebraic ℚ (tMatrix k θ x y) := by
  rw [tMatrix, Matrix.diagonal_apply]
  split_ifs
  · exact (h.isAlgebraic_twistScalar k x).inv
  · exact isAlgebraic_zero

/-- In characteristic zero the S-matrix and the T-matrix of a pre-modular category have their
entries in the field of the elements of `k` that are algebraic over `ℚ`. -/
theorem IsPremodular.exists_map_algebraMap_eq [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) :
    ∃ S₀ T₀ : Matrix (SimpleClass C) (SimpleClass C) (algebraicClosure ℚ k),
      S₀.map (algebraMap (algebraicClosure ℚ k) k) = sMatrix k θ ∧
        T₀.map (algebraMap (algebraicClosure ℚ k) k) = tMatrix k θ :=
  ⟨Matrix.of fun x y =>
      ⟨sMatrix k θ x y, mem_algebraicClosure_iff.mpr (h.isAlgebraic_sMatrix k x y)⟩,
    Matrix.of fun x y =>
      ⟨tMatrix k θ x y, mem_algebraicClosure_iff.mpr (h.isAlgebraic_tMatrix k x y)⟩,
    rfl, rfl⟩

end TensorCat
