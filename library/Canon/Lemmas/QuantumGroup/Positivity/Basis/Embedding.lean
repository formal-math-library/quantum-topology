/-
The map from `f` to the space on the indecomposable summands.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Norm
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigComul
import Canon.Lemmas.Crystal.LusztigString
import Canon.QuantumGroup.LusztigComul
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The isometric embedding of `f`

For summand data `D` on `P`, sending the monomial of a word to its vector of multiplicities
gives an injective linear map `D.toVector : f → ℚ(q)^(P)`.  It carries Lusztig's form to the
pairing, the product to juxtaposition, `r` to restriction (for decomposition data) and the bar
involution to
`q ↦ q⁻¹` on the coordinates, and it sends the integral form to vectors with coordinates in
`ℤ[q, q⁻¹]`.
-/

open TensorProduct
open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

universe v u

variable {I : Type u} {C : CartanDatum I}

/-- The semiring `ℕ[q, q⁻¹]` lies in `ℤ[q, q⁻¹]`. -/
theorem mem_laurentSubalgebra_of_mem_natLaurent {a : RatFunc ℚ} (ha : a ∈ natLaurent) :
    a ∈ laurentSubalgebra ℤ ℚ := by
  have h : natLaurent ≤ (laurentSubalgebra ℤ ℚ).toSubsemiring := by
    refine Subsemiring.closure_le.mpr ?_
    rintro x (rfl | rfl)
    · exact Algebra.subset_adjoin (Or.inl rfl)
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rw [Set.mem_singleton_iff, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact h ha

/-- The comultiplication of a monomial is the sum over the splittings of its word. -/
theorem comul_word_eq_sum_splits (w : List I) :
    LusztigFree.comul C (LusztigFree.word w) = ((splits C w).map fun s =>
      (RatFunc.X : RatFunc ℚ) ^ s.2 •
        (LusztigFree.word s.1.1 ⊗ₜ[RatFunc ℚ] LusztigFree.word s.1.2)).sum := by
  induction w with
  | nil => simp [splits_nil, LusztigFree.word_nil]
  | cons i w ih =>
    have htwist : ∀ l : List I, LusztigFree.twist C i (LusztigFree.word l) =
        (RatFunc.X : RatFunc ℚ) ^ (-(l.map (C.pairing i)).sum) • LusztigFree.word l := by
      intro l
      induction l with
      | nil => simp [LusztigFree.word_nil]
      | cons j l ihl =>
        rw [LusztigFree.word_cons, map_mul, LusztigFree.twist_ι, ihl, smul_mul_smul_comm,
          ← zpow_add₀ RatFunc.X_ne_zero, List.map_cons, List.sum_cons, neg_add]
    rw [LusztigFree.word_cons, LusztigFree.comul_ι_mul, ih, splits_cons, List.map_append,
      List.sum_append, map_list_sum, map_list_sum]
    congr 1
    · simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp [LusztigFree.word_cons]
    · simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp [LusztigFree.word_cons, htwist, TensorProduct.smul_tmul', smul_smul, sub_eq_add_neg,
        zpow_add₀ (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0)]

namespace SummandData

variable {P : Type v} (D : SummandData C P)

/-- The pairing on `ℚ(q)^(P)`, with values in Laurent series. -/
noncomputable def gram :
    (P →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] (P →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] LaurentSeries ℚ :=
  bilinExtend fun a b => HahnSeries.ofPowerSeries ℤ ℚ (D.pairing a b)

/-- The linear map on the free algebra sending a monomial to its multiplicities. -/
noncomputable def freeVector : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] P →₀ RatFunc ℚ :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
    fun w => D.mult (FreeMonoid.toList w)

/-- The vector of a monomial. -/
@[simp] theorem freeVector_word (w : List I) : D.freeVector (LusztigFree.word w) = D.mult w := by
  have h := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => D.mult (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [LusztigFree.basisFreeMonoid_eq_word] at h
  exact h

/-- The pairing of two vectors is Lusztig's form. -/
theorem gram_freeVector (x y : FreeAlgebra (RatFunc ℚ) I) :
    D.gram (D.freeVector x) (D.freeVector y) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (LusztigFree.form C x y) := by
  induction x using LusztigFree.induction_word with
  | hw w =>
    induction y using LusztigFree.induction_word with
    | hw w' =>
      rw [gram, freeVector_word, freeVector_word]
      exact D.pairing_mult w w'
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha, smul_eq_mul, map_mul, Algebra.smul_def]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha =>
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ha, smul_eq_mul,
      map_mul, Algebra.smul_def]

/-- The radical of the form is exactly what the map to multiplicities kills. -/
theorem freeVector_eq_zero_iff (x : FreeAlgebra (RatFunc ℚ) I) :
    D.freeVector x = 0 ↔ x ∈ LusztigFree.formRadical C := by
  constructor
  · intro h y
    apply (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
    rw [← D.gram_freeVector, h, map_zero, LinearMap.zero_apply, map_zero]
  · intro h
    refine eq_zero_of_bilinExtend_self D.constantCoeff_eq_zero D.one_le_constantCoeff ?_
    have h1 := D.gram_freeVector x x
    rwa [LusztigFree.form_eq_zero_of_mem_radical C h, map_zero] at h1

/-- The map from `f` to `ℚ(q)^(P)`. -/
noncomputable def toVector : LusztigAlgebraB C →ₗ[RatFunc ℚ] P →₀ RatFunc ℚ :=
  LusztigAlgebraB.liftLinear C D.freeVector fun x hx => (D.freeVector_eq_zero_iff x).mpr hx

/-- The map from `f` on classes of elements of the free algebra. -/
@[simp] theorem toVector_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    D.toVector (LusztigAlgebraB.mk C x) = D.freeVector x :=
  LusztigAlgebraB.liftLinear_mk C _ _ x

/-- The map from `f` is injective. -/
theorem toVector_injective : Function.Injective D.toVector := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    rw [toVector_mk, freeVector_eq_zero_iff] at hx
    exact (LusztigAlgebraB.mk_eq_zero_iff C a).mpr hx

/-- The map from `f` is an isometry. -/
theorem gram_toVector (x y : LusztigAlgebraB C) :
    D.gram (D.toVector x) (D.toVector y) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (LusztigAlgebraB.form C x y) := by
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    induction y using LusztigAlgebraB.induction_on with
    | h b => rw [toVector_mk, toVector_mk, LusztigAlgebraB.form_mk, gram_freeVector]

/-- The map from `f` takes products to juxtapositions. -/
theorem toVector_mul (x y : LusztigAlgebraB C) :
    D.toVector (x * y) = bilinExtend D.product (D.toVector x) (D.toVector y) := by
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    induction y using LusztigAlgebraB.induction_on with
    | h b =>
      rw [← map_mul, toVector_mk, toVector_mk, toVector_mk]
      induction a using LusztigFree.induction_word with
      | hw w =>
        induction b using LusztigFree.induction_word with
        | hw w' => rw [← LusztigFree.word_append, freeVector_word, freeVector_word,
            freeVector_word, D.mult_append]
        | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
        | hsmul c a ha => simp only [mul_smul_comm, map_smul, ha]
      | hadd a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
      | hsmul c a ha => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, ha]

/-- The map from `f` takes the bar involution to `q ↦ q⁻¹` on the coordinates. -/
theorem toVector_bar_apply (x : LusztigAlgebraB C) (a : P) :
    D.toVector (LusztigAlgebraB.bar C x) a = ratFuncBar (D.toVector x a) := by
  induction x using LusztigAlgebraB.induction_on with
  | h y =>
    rw [LusztigAlgebraB.bar_mk, toVector_mk, toVector_mk]
    induction y using LusztigFree.induction_word with
    | hw w => rw [LusztigFree.bar_word, freeVector_word, D.bar_mult]
    | hadd y z hy hz => simp [hy, hz]
    | hsmul c y hy => simp [LusztigFree.bar_smul, hy]

/-- The coordinates of `1` lie in `ℕ[q, q⁻¹]`. -/
theorem toVector_one_apply_mem (a : P) : D.toVector 1 a ∈ natLaurent := by
  rw [← map_one (LusztigAlgebraB.mk C), toVector_mk, ← LusztigFree.word_nil, freeVector_word]
  exact D.mult_mem [] a

/-- The coordinates of a divided power lie in `ℕ[q, q⁻¹]`. -/
theorem toVector_dividedPower_apply_mem (i : I) (n : ℕ) (a : P) :
    D.toVector (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) n) a ∈ natLaurent := by
  obtain ⟨x, hx, hxn⟩ := D.exists_mult_replicate i n
  have h : LusztigAlgebraB.theta C i ^ n =
      LusztigAlgebraB.mk C (LusztigFree.word (List.replicate n i)) := by
    rw [LusztigAlgebraB.mk_word_eq_prod, List.map_replicate, List.prod_replicate]
  rw [dividedPowerB, map_smul, h, toVector_mk, freeVector_word, hxn,
    Ring.inverse_eq_inv', smul_smul,
    inv_mul_cancel₀ (qFactorial_X_pow_ne_zero (C.d_pos i) n), one_smul]
  exact hx a

/-- The map from `f` sends the integral form to vectors with coordinates in `ℤ[q, q⁻¹]`. -/
theorem toVector_apply_mem_laurentSubalgebra {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.integralForm C) (a : P) :
    D.toVector x a ∈ laurentSubalgebra ℤ ℚ := by
  unfold LusztigAlgebraB.integralForm LusztigAlgebraB.dividedPowerSubalgebra at hx
  induction hx using Algebra.adjoin_induction generalizing a with
  | mem y hy =>
    obtain ⟨i, n, rfl⟩ := hy
    exact mem_laurentSubalgebra_of_mem_natLaurent (D.toVector_dividedPower_apply_mem i n a)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul (RatFunc ℚ) r, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem r.2 (mem_laurentSubalgebra_of_mem_natLaurent (D.toVector_one_apply_mem a))
  | add y z _ _ hy hz =>
    rw [map_add, Finsupp.add_apply]
    exact add_mem (hy a) (hz a)
  | mul y z _ _ hy hz =>
    rw [toVector_mul, bilinExtend_apply, Finsupp.finsetSum_apply]
    refine sum_mem fun b _ => ?_
    rw [Finsupp.finsetSum_apply]
    refine sum_mem fun c _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem (mul_mem (hy b) (hz c))
      (mem_laurentSubalgebra_of_mem_natLaurent (D.product_mem b c a))

end SummandData

namespace DecompositionData

open SummandData

variable {P : Type v} (D : DecompositionData C P)

/-- The map from `f` takes `r` to restrictions. -/
theorem toVector_comul (x : LusztigAlgebraB C) :
    finsuppTensorFinsupp' (RatFunc ℚ) P P
        (TensorProduct.map D.toVector D.toVector (LusztigAlgebraB.comul C x)) =
      Finsupp.linearCombination (RatFunc ℚ) D.restriction (D.toVector x) := by
  have hpair : ∀ u v : P →₀ RatFunc ℚ,
      bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ)) u v =
        finsuppTensorFinsupp' (RatFunc ℚ) P P (u ⊗ₜ[RatFunc ℚ] v) := by
    intro u v
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
    | single a r =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd =>
        rw [map_add, hc, hd, TensorProduct.tmul_add, map_add]
      | single b s => simp
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    rw [toVector_mk, show LusztigAlgebraB.comul C (LusztigAlgebraB.mk C a) =
      TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap
        (LusztigFree.comul C a) from rfl]
    induction a using LusztigFree.induction_word with
    | hw w =>
      rw [comul_word_eq_sum_splits, freeVector_word, D.restriction_mult, map_list_sum,
        map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp [hpair]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]

end DecompositionData

end PositivityRoute

end QuantumGroup
