import Canon.Supergeometry.OddPath
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal

/-!
# The algebra `A[θ]` as a graded tensor product

The superalgebra that is obtained from `A` by adjoining an odd variable is Mathlib's graded tensor
product of `A` with the exterior algebra on one generator.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace Supplements.OddVariable

open SuperCommAlgebra

variable (A : SuperCommAlgebra.{u})

/-- The elements of degree `i` of a superalgebra, even for `i = 0` and odd for `i = 1`. -/
def part (i : ZMod 2) : Submodule ℝ A where
  carrier := {a | A.parity a = (-1 : ℤˣ) ^ i • a}
  add_mem' {a b} ha hb := by
    change A.parity (a + b) = _
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by
    change A.parity 0 = _
    rw [map_zero, smul_zero]
  smul_mem' r a ha := by
    change A.parity (r • a) = _
    rw [map_smul, ha, smul_comm]

variable {A}

theorem mem_part_zero {a : A} : a ∈ part A 0 ↔ A.parity a = a := by
  change A.parity a = (-1 : ℤˣ) ^ (0 : ZMod 2) • a ↔ _
  rw [uzpow_zero, one_smul]

theorem mem_part_one {a : A} : a ∈ part A 1 ↔ A.parity a = -a := by
  change A.parity a = (-1 : ℤˣ) ^ (1 : ZMod 2) • a ↔ _
  rw [uzpow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]

instance : SetLike.GradedMonoid (part A) where
  one_mem := mem_part_zero.2 (map_one _)
  mul_mem i j a b ha hb := by
    change A.parity (a * b) = (-1 : ℤˣ) ^ (i + j) • (a * b)
    rw [map_mul, ha, hb, uzpow_add, smul_mul_smul_comm]

variable (A) in
/-- The projection to the even elements. -/
def evenPart : A →ₗ[ℝ] part A 0 :=
  ((2⁻¹ : ℝ) • (LinearMap.id + A.parity.toLinearMap)).codRestrict _ fun a => mem_part_zero.2 <| by
    change A.parity ((2⁻¹ : ℝ) • (a + A.parity a)) = (2⁻¹ : ℝ) • (a + A.parity a)
    rw [map_smul, map_add, A.parity_parity, add_comm]

variable (A) in
/-- The projection to the odd elements. -/
def oddPart : A →ₗ[ℝ] part A 1 :=
  ((2⁻¹ : ℝ) • (LinearMap.id - A.parity.toLinearMap)).codRestrict _ fun a => mem_part_one.2 <| by
    change A.parity ((2⁻¹ : ℝ) • (a - A.parity a)) = -((2⁻¹ : ℝ) • (a - A.parity a))
    rw [map_smul, map_sub, A.parity_parity, ← smul_neg, neg_sub]

open DirectSum in
instance : GradedAlgebra (part A) where
  toDecomposition := .ofLinearMap _
    (lof ℝ (ZMod 2) (fun i => part A i) 0 ∘ₗ evenPart A +
      lof ℝ (ZMod 2) (fun i => part A i) 1 ∘ₗ oddPart A)
    (by
      ext a
      change coeLinearMap (part A) (lof ℝ (ZMod 2) (fun i => part A i) 0 (evenPart A a) +
        lof ℝ (ZMod 2) (fun i => part A i) 1 (oddPart A a)) = a
      rw [map_add, coeLinearMap_lof, coeLinearMap_lof]
      change (2⁻¹ : ℝ) • (a + A.parity a) + (2⁻¹ : ℝ) • (a - A.parity a) = a
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ a, inv_smul_smul₀ two_ne_zero])
    (by
      ext i a : 2
      change lof ℝ (ZMod 2) (fun i => part A i) 0 (evenPart A (coeLinearMap (part A)
          (lof ℝ (ZMod 2) (fun i => part A i) i a))) +
        lof ℝ (ZMod 2) (fun i => part A i) 1 (oddPart A (coeLinearMap (part A)
          (lof ℝ (ZMod 2) (fun i => part A i) i a))) = lof ℝ (ZMod 2) (fun i => part A i) i a
      rw [coeLinearMap_lof]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by clear a; revert i; decide
      · have h := mem_part_zero.1 a.2
        have h₀ : evenPart A a = a := Subtype.ext <| by
          change (2⁻¹ : ℝ) • ((a : A) + A.parity a) = a
          rw [h, ← two_smul ℝ (a : A), inv_smul_smul₀ two_ne_zero]
        have h₁ : oddPart A a = 0 := Subtype.ext <| by
          change (2⁻¹ : ℝ) • ((a : A) - A.parity a) = 0
          rw [h, sub_self, smul_zero]
        rw [h₀, h₁, map_zero, add_zero]
      · have h := mem_part_one.1 a.2
        have h₀ : evenPart A a = 0 := Subtype.ext <| by
          change (2⁻¹ : ℝ) • ((a : A) + A.parity a) = 0
          rw [h, add_neg_cancel, smul_zero]
        have h₁ : oddPart A a = a := Subtype.ext <| by
          change (2⁻¹ : ℝ) • ((a : A) - A.parity a) = a
          rw [h, sub_neg_eq_add, ← two_smul ℝ (a : A), inv_smul_smul₀ two_ne_zero]
        rw [h₀, h₁, map_zero, zero_add])

/-- Homogeneous elements commute up to the sign of the product of their degrees. -/
theorem mul_comm_of_mem {i j : ZMod 2} {a b : A} (ha : a ∈ part A i) (hb : b ∈ part A j) :
    a * b = (-1 : ℤˣ) ^ (j * i) • (b * a) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by clear ha; revert i; decide
  · rw [mul_zero, uzpow_zero, one_smul, A.even_comm a b (mem_part_zero.1 ha)]
  · rw [mul_one, A.odd_comm a b (mem_part_one.1 ha), show A.parity b = (-1 : ℤˣ) ^ j • b from hb,
      smul_mul_assoc]

/-- The exterior algebra on one generator, as the functions on the odd line. -/
abbrev Line : Type :=
  ExteriorAlgebra ℝ ℝ

/-- The grading of the exterior algebra by the parity of the degree. -/
abbrev linePart : ZMod 2 → Submodule ℝ Line :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ)

variable (A) in
/-- The inclusion of the coefficients into `A[θ]`. -/
def inclusion : A →ₐ[ℝ] A.OddExtension where
  toFun a := ThetaPair.mk a 0
  map_one' := rfl
  map_mul' a b := ThetaPair.ext rfl (show (0 : A) = 0 * b + A.parity a * 0 by simp)
  map_zero' := rfl
  map_add' a b := ThetaPair.ext rfl (add_zero (0 : A)).symm
  commutes' _ := rfl

variable (A) in
/-- The odd variable `θ`. -/
def theta : A.OddExtension :=
  ThetaPair.mk 0 1

theorem theta_mem : theta A ∈ part A.OddExtension 1 :=
  mem_part_one.2 <| ThetaPair.ext (show A.parity 0 = -0 by simp) (show -A.parity 1 = -1 by simp)

theorem theta_mul_theta : theta A * theta A = 0 :=
  ThetaPair.ext (zero_mul (0 : A)) (show 1 * 0 + A.parity 0 * 1 = (0 : A) by simp)

theorem inclusion_mem {i : ZMod 2} {a : A} (ha : a ∈ part A i) :
    inclusion A a ∈ part A.OddExtension i := by
  have h : A.OddExtension.parity (inclusion A a) = inclusion A (A.parity a) :=
    ThetaPair.ext rfl (show -A.parity 0 = 0 by simp)
  change A.OddExtension.parity (inclusion A a) = _
  rw [h, show A.parity a = (-1 : ℤˣ) ^ i • a from ha, Units.smul_def, Units.smul_def, map_zsmul]

variable (A) in
/-- The homomorphism from the exterior algebra on one generator to `A[θ]` that sends the generator
to `θ`. -/
def ofLine : Line →ₐ[ℝ] A.OddExtension :=
  ExteriorAlgebra.lift ℝ ⟨LinearMap.toSpanSingleton ℝ A.OddExtension (theta A), fun r => by
    rw [LinearMap.toSpanSingleton_apply, smul_mul_smul_comm, theta_mul_theta, smul_zero]⟩

theorem ofLine_ι (r : ℝ) : ofLine A (ExteriorAlgebra.ι ℝ r) = r • theta A :=
  ExteriorAlgebra.lift_ι_apply ℝ _ _ r

theorem ofLine_mem {j : ZMod 2} {b : Line} (hb : b ∈ linePart j) :
    ofLine A b ∈ part A.OddExtension j := by
  have h : (A.OddExtension.parity : A.OddExtension →ₐ[ℝ] A.OddExtension).comp (ofLine A) =
      (ofLine A).comp CliffordAlgebra.involute := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun r => ?_)
    change A.OddExtension.parity (ofLine A (ExteriorAlgebra.ι ℝ r)) =
      ofLine A (CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ r))
    rw [CliffordAlgebra.involute_ι, map_neg]
    refine (congrArg _ (ofLine_ι r)).trans (Eq.trans ?_ (congrArg Neg.neg (ofLine_ι r).symm))
    rw [map_smul, mem_part_one.1 theta_mem, smul_neg]
  have h' : A.OddExtension.parity (ofLine A b) = ofLine A (CliffordAlgebra.involute b) :=
    DFunLike.congr_fun h b
  obtain rfl | rfl : j = 0 ∨ j = 1 := by clear hb; revert j; decide
  · exact mem_part_zero.2 (h'.trans (congrArg _ (CliffordAlgebra.involute_eq_of_mem_even hb)))
  · exact mem_part_one.2 (h'.trans ((congrArg _ (CliffordAlgebra.involute_eq_of_mem_odd hb)).trans
      (map_neg _ b)))

/-- An element of the exterior algebra on one generator is a constant plus a multiple of the
generator. -/
theorem exists_eq_add_smul (b : Line) :
    ∃ r s : ℝ, b = algebraMap ℝ Line r + s • ExteriorAlgebra.ι ℝ 1 := by
  refine ⟨(CliffordAlgebraDualNumber.equiv b).fst, (CliffordAlgebraDualNumber.equiv b).snd,
    CliffordAlgebraDualNumber.equiv.injective ?_⟩
  rw [map_add, AlgEquiv.commutes, map_smul]
  refine Eq.trans ?_ (congrArg₂ (· + ·) rfl (congrArg _ (CliffordAlgebraDualNumber.equiv_ι 1).symm))
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

variable (A) in
/-- The homomorphism `a ⊗ b ↦ a b` from the graded tensor product. -/
def ofTensor : part A ᵍ⊗[ℝ] linePart →ₐ[ℝ] A.OddExtension :=
  GradedTensorProduct.lift _ _ (inclusion A) (ofLine A) fun _ _ a b =>
    mul_comm_of_mem (inclusion_mem a.2) (ofLine_mem b.2)

theorem ofTensor_tmul (a : A) (r s : ℝ) :
    ofTensor A (a ᵍ⊗ₜ[ℝ] (algebraMap ℝ Line r + s • ExteriorAlgebra.ι ℝ 1)) =
      ThetaPair.mk (r • a) (s • A.parity a) := by
  refine (GradedTensorProduct.lift_tmul _ _ _ _ _ a _).trans ?_
  rw [map_add, AlgHom.commutes, map_smul, ofLine_ι, one_smul, Algebra.smul_def s (theta A)]
  refine ThetaPair.ext ?_ ?_
  · change a * (algebraMap ℝ A r + algebraMap ℝ A s * 0) = r • a
    rw [mul_zero, add_zero, ← Algebra.commutes, Algebra.smul_def]
  · change 0 * _ + A.parity a * (0 + (0 * 0 + A.parity (algebraMap ℝ A s) * 1)) = s • A.parity a
    rw [zero_mul, zero_add, zero_add, zero_mul, zero_add, mul_one, AlgEquiv.commutes,
      ← Algebra.commutes, Algebra.smul_def]

/-- Every element `a + θ b` comes from the tensor `a ⊗ 1 + σ(b) ⊗ θ`, with `σ` the parity, and from
no other. -/
theorem bijective_ofTensor : Function.Bijective (ofTensor A) := by
  let g (x : A.OddExtension) : part A ᵍ⊗[ℝ] linePart :=
    x.const ᵍ⊗ₜ[ℝ] 1 + A.parity x.coeff ᵍ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ 1
  have hg (x y : A.OddExtension) : g (x + y) = g x + g y := by
    change GradedTensorProduct.of ℝ _ _ ((x.const + y.const) ⊗ₜ[ℝ] 1) +
      GradedTensorProduct.of ℝ _ _ (A.parity (x.coeff + y.coeff) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ 1) = _
    rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add]
    exact add_add_add_comm _ _ _ _
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := (GradedTensorProduct.of ℝ (part A) linePart).surjective x
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      change GradedTensorProduct.of ℝ _ _ ((0 : A) ⊗ₜ[ℝ] 1) +
        GradedTensorProduct.of ℝ _ _ (A.parity 0 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ 1) = 0
      rw [map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, add_zero]
    | add x y hx hy => rw [map_add, map_add, hg, hx, hy]
    | tmul a b =>
      obtain ⟨r, s, rfl⟩ := exists_eq_add_smul b
      refine (congrArg g (ofTensor_tmul a r s)).trans ?_
      change GradedTensorProduct.of ℝ _ _ ((r • a) ⊗ₜ[ℝ] 1) +
        GradedTensorProduct.of ℝ _ _ (A.parity (s • A.parity a) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ 1) = _
      rw [map_smul, A.parity_parity, TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← map_add,
        ← TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one]
  · change ofTensor A (x.const ᵍ⊗ₜ[ℝ] 1 + A.parity x.coeff ᵍ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ 1) = x
    have h₁ := ofTensor_tmul x.const 1 0
    have h₂ := ofTensor_tmul (A.parity x.coeff) 0 1
    rw [map_one, zero_smul, add_zero, one_smul, zero_smul] at h₁
    rw [map_zero, zero_add, one_smul, zero_smul, one_smul, A.parity_parity] at h₂
    rw [map_add]
    exact (congrArg₂ (· + ·) h₁ h₂).trans (ThetaPair.ext (add_zero x.const) (zero_add x.coeff))

variable (A) in
/-- **`A[θ]` is the graded tensor product of `A` with the exterior algebra on one generator.**  The
isomorphism keeps the elements of `A`, sends the generator to `θ`, and adds degrees. -/
theorem exists_algEquiv_gradedTensorProduct :
    ∃ e : part A ᵍ⊗[ℝ] linePart ≃ₐ[ℝ] A.OddExtension,
      (∀ a, e (a ᵍ⊗ₜ[ℝ] 1) = ThetaPair.mk a 0) ∧
      e (1 ᵍ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ 1) = ThetaPair.mk 0 1 ∧
      ∀ (i j : ZMod 2) (a : A) (b : Line), a ∈ part A i → b ∈ linePart j →
        A.OddExtension.parity (e (a ᵍ⊗ₜ[ℝ] b)) = (-1 : ℤˣ) ^ (i + j) • e (a ᵍ⊗ₜ[ℝ] b) := by
  refine ⟨.ofBijective (ofTensor A) bijective_ofTensor, fun a => ?_, ?_, fun i j a b ha hb => ?_⟩
  · have h := ofTensor_tmul a 1 0
    rwa [map_one, zero_smul, add_zero, one_smul, zero_smul] at h
  · have h := ofTensor_tmul (1 : A) 0 1
    rwa [map_zero, zero_add, one_smul, zero_smul, one_smul, map_one A.parity] at h
  · exact SetLike.mul_mem_graded (A := part A.OddExtension) (inclusion_mem ha) (ofLine_mem hb)

end Supplements.OddVariable
