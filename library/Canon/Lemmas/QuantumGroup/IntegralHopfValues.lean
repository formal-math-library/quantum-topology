/-
Values of the Hopf structure maps of the restricted quantum group of finite type over any
commutative ring, and agreement with the structure over algebras over the rational numbers.
-/
import Canon.Lemmas.QuantumGroup.IntegralHopf

/-!
# The Hopf structure of the restricted quantum group over any commutative ring, computed

For a Cartan datum of finite type the restricted quantum group at a unit `ζ` of any commutative
ring `B` carries the Hopf algebra structure `RestrictedUq.hopfAlgebraOfIsFiniteType`, the base
change of the structure of Lusztig's integral form over `ℤ[X, X⁻¹]`.  This file computes its
coproduct, its counit and its antipode on the generators `K_μ`, `E_i^(n)` and `F_i^(n)`: the
values are those of the sources for every ring of coefficients, fields of positive
characteristic included.

## Main results

* `RestrictedUq.comul_K_ofIsFiniteType`, `RestrictedUq.comul_E_ofIsFiniteType`,
  `RestrictedUq.comul_F_ofIsFiniteType`, and their analogues for the counit and the antipode:
  the values on the generators.
* `RestrictedUq.hopfAlgebraOfIsFiniteType_eq`: over an algebra over the rational numbers the
  structure is equal to `RestrictedUq.hopfAlgebra`.
* `HopfAlgebra.ext_of_heq`: a Hopf algebra structure is determined by its algebra structure, its
  coproduct, its counit and its antipode.
-/

open scoped TensorProduct

namespace HopfAlgebra

/-- Two Hopf algebra structures with the same underlying algebra structure, the same coproduct,
the same counit and the same antipode are equal. -/
theorem ext_of_heq {R A : Type*} [CommSemiring R] [Semiring A] {H₁ H₂ : HopfAlgebra R A}
    (halg : H₁.toAlgebra = H₂.toAlgebra)
    (hcomul : HEq (@Coalgebra.comul R A _ _ _ H₁.toCoalgebra.toCoalgebraStruct)
      (@Coalgebra.comul R A _ _ _ H₂.toCoalgebra.toCoalgebraStruct))
    (hcounit : HEq (@Coalgebra.counit R A _ _ _ H₁.toCoalgebra.toCoalgebraStruct)
      (@Coalgebra.counit R A _ _ _ H₂.toCoalgebra.toCoalgebraStruct))
    (hantipode : HEq (@HopfAlgebra.antipode R A _ _ H₁.toHopfAlgebraStruct)
      (@HopfAlgebra.antipode R A _ _ H₂.toHopfAlgebraStruct)) : H₁ = H₂ := by
  cases H₁ with | mk p₁ q₁ =>
  cases H₂ with | mk p₂ q₂ =>
  rename_i S₁ S₂
  cases S₁ with | mk s₁ =>
  cases S₂ with | mk s₂ =>
  rename_i B₁ B₂
  cases B₁ with | mk b₁ b₂ b₃ b₄ =>
  cases B₂ with | mk b₁' b₂' b₃' b₄' =>
  rename_i a₁ C₁ a₂ C₂
  cases C₁ with | mk c₁ c₂ c₃ =>
  cases C₂ with | mk c₁' c₂' c₃' =>
  rename_i D₁ D₂
  cases D₁ with | mk δ₁ ε₁ =>
  cases D₂ with | mk δ₂ ε₂ =>
  cases halg
  cases hcomul
  cases hcounit
  cases hantipode
  rfl

end HopfAlgebra

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ) (hC : C.IsFiniteType) (B : Type*) [CommRing B] (ζ : Bˣ)

/-! ### Values on the generators -/

/-- `K_μ` is group-like in the restricted quantum group over any commutative ring:
`Δ K_μ = K_μ ⊗ K_μ`. -/
theorem comul_K_ofIsFiniteType (μ : Λ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (K R B ζ μ) = K R B ζ μ ⊗ₜ[B] K R B ζ μ := by
  have h := comul_tmul_ofIsFiniteType R hC B ζ {()}
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩)
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩) 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
    (by rw [Finset.sum_singleton]; exact Uq.comul_K μ)
  rw [Finset.sum_singleton] at h
  exact h

/-- The counit of the restricted quantum group over any commutative ring sends `K_μ` to `1`. -/
theorem counit_K_ofIsFiniteType (μ : Λ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.counit (R := B) (K R B ζ μ) = 1 := by
  have h := counit_tmul_ofIsFiniteType R hC B ζ 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩ 1 (Uq.counit_K μ)
  rw [map_one, mul_one] at h
  exact h

/-- The antipode of the restricted quantum group over any commutative ring sends `K_μ` to
`K_(-μ)`. -/
theorem antipode_K_ofIsFiniteType (μ : Λ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (K R B ζ μ) = K R B ζ (-μ) := by
  refine antipode_tmul_ofIsFiniteType R hC B ζ 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-μ), Uq.K_mem_lusztigForm (-μ)⟩ ?_
  change (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R (Uq.K _ _ R μ)).unop = _
  rw [Uq.antipode_K, MulOpposite.unop_op]

/-- The counit of the restricted quantum group over any commutative ring kills the divided
powers `E_i^(n)`, `n > 0`, and sends `E_i^(0) = 1` to `1`. -/
theorem counit_E_ofIsFiniteType (i : I) (n : ℕ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.counit (R := B) (E R B ζ i n) = if n = 0 then 1 else 0 := by
  have h := counit_tmul_ofIsFiniteType R hC B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ (if n = 0 then 1 else 0) (by
      change Uq.counit (RatFunc ℚ) (genericParameter ℚ) R _ = _
      rw [map_dividedPower, Uq.counit_E]
      rcases n with _ | n
      · rw [dividedPower_zero]
        rfl
      · rw [dividedPower_eq_inv_smul, pow_succ, mul_zero, smul_zero]
        rfl)
  rw [mul_one] at h
  refine h.trans ?_
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- The counit of the restricted quantum group over any commutative ring kills the divided
powers `F_i^(n)`, `n > 0`, and sends `F_i^(0) = 1` to `1`. -/
theorem counit_F_ofIsFiniteType (i : I) (n : ℕ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.counit (R := B) (F R B ζ i n) = if n = 0 then 1 else 0 := by
  have h := counit_tmul_ofIsFiniteType R hC B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ (if n = 0 then 1 else 0) (by
      change Uq.counit (RatFunc ℚ) (genericParameter ℚ) R _ = _
      rw [map_dividedPower, Uq.counit_F]
      rcases n with _ | n
      · rw [dividedPower_zero]
        rfl
      · rw [dividedPower_eq_inv_smul, pow_succ, mul_zero, smul_zero]
        rfl)
  rw [mul_one] at h
  refine h.trans ?_
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` in the restricted quantum group over any commutative ring,
where `E_i = E_i^(1)`. -/
theorem comul_E_one_ofIsFiniteType (i : I) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (E R B ζ i 1) =
      E R B ζ i 1 ⊗ₜ[B] K R B ζ (R.root i) + 1 ⊗ₜ[B] E R B ζ i 1 := by
  have h := comul_tmul_ofIsFiniteType R hC B ζ Finset.univ
    ![⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩, 1]
    ![⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
        Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩,
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩] 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dividedPower_one]
      exact Uq.comul_E i)
  rw [Fin.sum_univ_two] at h
  exact h

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` in the restricted quantum group over any commutative ring,
where `F_i = F_i^(1)`. -/
theorem comul_F_one_ofIsFiniteType (i : I) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (F R B ζ i 1) =
      F R B ζ i 1 ⊗ₜ[B] 1 + K R B ζ (-R.root i) ⊗ₜ[B] F R B ζ i 1 := by
  have h := comul_tmul_ofIsFiniteType R hC B ζ Finset.univ
    ![⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩,
      ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
        Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩]
    ![1,
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩] 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dividedPower_one]
      exact Uq.comul_F i)
  rw [Fin.sum_univ_two] at h
  exact h

/-- `S E_i = -E_i K_i⁻¹` in the restricted quantum group over any commutative ring, where
`E_i = E_i^(1)`. -/
theorem antipode_E_one_ofIsFiniteType (i : I) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (E R B ζ i 1) = -(E R B ζ i 1 * K R B ζ (-R.root i)) := by
  let _ := specializationAlgebra B ζ
  refine (antipode_tmul_ofIsFiniteType R hC B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩
    (-(⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ *
      ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
        Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩)) ?_).trans ?_
  · change (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R
      (dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E _ _ R i) 1)).unop =
        -(dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E _ _ R i) 1 * Uq.K _ _ R (-R.root i))
    rw [dividedPower_one, Uq.antipode_E, MulOpposite.unop_op]
  · rw [TensorProduct.tmul_neg]
    congr 1
    refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul
      (R := laurentSubalgebra ℤ ℚ) (1 : B) (1 : B) _ _).symm
    rw [mul_one]

/-- `S F_i = -K_i F_i` in the restricted quantum group over any commutative ring, where
`F_i = F_i^(1)`. -/
theorem antipode_F_one_ofIsFiniteType (i : I) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (F R B ζ i 1) = -(K R B ζ (R.root i) * F R B ζ i 1) := by
  let _ := specializationAlgebra B ζ
  refine (antipode_tmul_ofIsFiniteType R hC B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩
    (-(⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
        Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ *
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩)) ?_).trans ?_
  · change (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R
      (dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F _ _ R i) 1)).unop =
        -(Uq.K _ _ R (R.root i) * dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F _ _ R i) 1)
    rw [dividedPower_one, Uq.antipode_F, MulOpposite.unop_op]
  · rw [TensorProduct.tmul_neg]
    congr 1
    refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul
      (R := laurentSubalgebra ℤ ℚ) (1 : B) (1 : B) _ _).symm
    rw [mul_one]

/-- The coproduct of the restricted quantum group over any commutative ring on a divided power:
`Δ E_i^(n) = ∑ s, ζ_i ^ (-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)`, with `ζ_i = ζ ^ d_i`. -/
theorem comul_E_ofIsFiniteType (i : I) (n : ℕ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (E R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (n - s))) •
        (E R B ζ i s ⊗ₜ[B] (K R B ζ (R.root i) ^ s * E R B ζ i (n - s))) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := comul_tmul_ofIsFiniteType R hC B ζ (Finset.range (n + 1))
    (fun s => ((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R))
    (fun s => (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
        Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^ s *
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (n - s),
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n - s, rfl⟩))⟩) 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ (by
      change Uq.comul (RatFunc ℚ) (genericParameter ℚ) R _ = _
      rw [map_dividedPower, Uq.comul_E]
      refine (Uq.dividedPower_comulE (q := genericParameter ℚ) (R := R) i n hgen).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← coe_parameterUnit_inv_pow, TensorProduct.smul_tmul']
      rfl)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ofLusztigForm R B ζ (((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R)) =
      ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (n - s))) • E R B ζ i s := by
    rw [ofLusztigForm_smul, specializationHom_parameterUnit_inv_pow]
    rfl
  have e2 : ofLusztigForm R B ζ ((⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
        Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^ s *
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (n - s),
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n - s, rfl⟩))⟩) =
      K R B ζ (R.root i) ^ s * E R B ζ i (n - s) := by
    rw [map_mul, map_pow]
    rfl
  rw [TensorProduct.smul_tmul', ← e1, ← e2]
  rfl

/-- The coproduct of the restricted quantum group over any commutative ring on a divided power:
`Δ F_i^(n) = ∑ s, ζ_i ^ (s (n - s)) F_i^(s) K_i^(-(n - s)) ⊗ F_i^(n - s)`, with
`ζ_i = ζ ^ d_i`. -/
theorem comul_F_ofIsFiniteType (i : I) (n : ℕ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (F R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), (((ζ ^ C.d i : Bˣ) : B) ^ (s * (n - s))) •
        ((F R B ζ i s * K R B ζ (-R.root i) ^ (n - s)) ⊗ₜ[B] F R B ζ i (n - s)) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := comul_tmul_ofIsFiniteType R hC B ζ (Finset.range (n + 1))
    (fun s => (((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R) *
       (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
        Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^
          (n - s)))
    (fun s => ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) (n - s),
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n - s, rfl⟩))⟩) 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ (by
      change Uq.comul (RatFunc ℚ) (genericParameter ℚ) R _ = _
      rw [map_dividedPower, Uq.comul_F]
      refine (Uq.dividedPower_comulF (q := genericParameter ℚ) (R := R) i n hgen).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← coe_parameterUnit_pow, TensorProduct.smul_tmul']
      rfl)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ofLusztigForm R B ζ ((((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R) *
       (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
        Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^
          (n - s))) =
      (((ζ ^ C.d i : Bˣ) : B) ^ (s * (n - s))) •
        (F R B ζ i s * K R B ζ (-R.root i) ^ (n - s)) := by
    rw [ofLusztigForm_smul, specializationHom_parameterUnit_pow, map_mul, map_pow]
    rfl
  rw [TensorProduct.smul_tmul', ← e1]
  rfl

/-- The antipode of the restricted quantum group over any commutative ring on a divided power:
`S E_i^(n) = (-1)^n ζ_i^(-n (n - 1)) E_i^(n) K_i^(-n)`. -/
theorem antipode_E_ofIsFiniteType (i : I) (n : ℕ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (E R B ζ i n) =
      ((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) •
        (E R B ζ i n * K R B ζ (-R.root i) ^ n) := by
  have h := antipode_tmul_ofIsFiniteType R hC B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
    (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        (((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R) *
        (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
          Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n))
    (by
      refine (Uq.antipode_dividedPower_E i n).trans ?_
      rw [← coe_parameterUnit_inv_pow]
      rfl)
  refine h.trans ?_
  have e1 : ofLusztigForm R B ζ (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        (((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R) *
        (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
          Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n)) =
      ((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) •
        (E R B ζ i n * K R B ζ (-R.root i) ^ n) := by
    rw [ofLusztigForm_smul, map_mul (specializationHom B ζ),
      specializationHom_parameterUnit_inv_pow, map_pow (specializationHom B ζ), map_neg, map_one,
      map_mul, map_pow]
    rfl
  exact e1

/-- The antipode of the restricted quantum group over any commutative ring on a divided power:
`S F_i^(n) = (-1)^n ζ_i^(n (n - 1)) K_i^n F_i^(n)`. -/
theorem antipode_F_ofIsFiniteType (i : I) (n : ℕ) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (F R B ζ i n) =
      ((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) •
        (K R B ζ (R.root i) ^ n * F R B ζ i n) := by
  have h := antipode_tmul_ofIsFiniteType R hC B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
    (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        ((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
          Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n *
        (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R)))
    (by
      refine (Uq.antipode_dividedPower_F i n).trans ?_
      rw [← coe_parameterUnit_pow]
      rfl)
  refine h.trans ?_
  have e1 : ofLusztigForm R B ζ (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        ((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
          Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n *
        (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R))) =
      ((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) •
        (K R B ζ (R.root i) ^ n * F R B ζ i n) := by
    rw [ofLusztigForm_smul, map_mul (specializationHom B ζ), specializationHom_parameterUnit_pow,
      map_pow (specializationHom B ζ), map_neg, map_one, map_mul, map_pow]
    rfl
  exact e1

/-! ### Agreement with the structure over algebras over the rational numbers -/

/-- Over an algebra over the rational numbers, the Hopf algebra structure of the restricted
quantum group of finite type built from the integral form over `ℤ[X, X⁻¹]` is equal to
`RestrictedUq.hopfAlgebra`, which is built from the integral form over `ℚ[X, X⁻¹]`. -/
theorem hopfAlgebraOfIsFiniteType_eq [Algebra ℚ B] :
    hopfAlgebraOfIsFiniteType R B ζ hC = hopfAlgebra R B ζ :=
  HopfAlgebra.ext_of_heq rfl
    (heq_of_eq (LinearMap.ext fun z => comul_ofIsFiniteType_eq R hC B ζ z))
    (heq_of_eq (LinearMap.ext fun z => counit_ofIsFiniteType_eq R hC B ζ z))
    (heq_of_eq (LinearMap.ext fun z => antipode_ofIsFiniteType_eq R hC B ζ z))

end RestrictedUq

end QuantumGroup
