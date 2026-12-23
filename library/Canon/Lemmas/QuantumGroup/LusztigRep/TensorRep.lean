/-
The tensor product of representations of the restricted quantum group of a Cartan datum of
finite type.
-/
import Canon.Lemmas.Hopf.SubalgebraRep
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.IntegralFree.Free
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# Tensor products of representations of the restricted quantum group

The coproduct of the generic quantum group `U_q(𝔤)` over `ℚ(X)` maps Lusztig's integral form
`U_A` over `A = ℤ[X, X⁻¹]` into the image of `U_A ⊗ U_A`.  For a Cartan datum of finite type
`U_A` is free over `A` (`Uq.free_lusztigForm`), so `U_A ⊗ U_A` embeds in `U_q(𝔤) ⊗ U_q(𝔤)` and
the coproduct restricts to `U_A`.  Hence two representations `ρ`, `σ` of the restricted quantum
group `RestrictedUq R k q = k ⊗ U_A` on modules `V`, `W` over any commutative ring `k` have a
tensor product representation (`Subalgebra.tensorRep`): an element `1 ⊗ x` acts as
`∑ ρ (1 ⊗ x₁) ⊗ σ (1 ⊗ x₂)` whenever the coproduct of `x` in the generic quantum group is
`∑ x₁ ⊗ x₂` with all `x₁`, `x₂` in the integral form.

## Main definitions

* `QuantumGroup.RestrictedUq.tensorRep hC ρ σ`: the tensor product of two representations.
* `QuantumGroup.RestrictedUq.trivialRep R k q`: the representation on `k` through the counit.

## Main results

* `QuantumGroup.RestrictedUq.tensorRep_K`, `QuantumGroup.RestrictedUq.tensorRep_E`,
  `QuantumGroup.RestrictedUq.tensorRep_F`, `QuantumGroup.RestrictedUq.tensorRep_kBinomial_zero`:
  the action of the generators and of the binomial elements on a tensor product.
* `QuantumGroup.RestrictedUq.isRepHom_map_tensorRep`,
  `QuantumGroup.RestrictedUq.isRepHom_assoc_tensorRep`,
  `QuantumGroup.RestrictedUq.isRepHom_lid_tensorRep`,
  `QuantumGroup.RestrictedUq.isRepHom_rid_tensorRep`: the tensor product is natural, associative
  and has the trivial representation as unit.
-/

open TensorProduct Hopf

namespace QuantumGroup

/-- The field `ℚ(X)` is the field of fractions of `ℤ[X, X⁻¹]`. -/
instance isFractionRing_laurentSubalgebra_int :
    IsFractionRing (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) := by
  refine IsFractionRing.of_field (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) fun z => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := laurentSubalgebra ℚ ℚ) z
  obtain ⟨s, hs, ha'⟩ := exists_smul_mem_laurentSubalgebra ℤ ℚ a.2
  obtain ⟨t, ht, hb'⟩ := exists_smul_mem_laurentSubalgebra ℤ ℚ b.2
  refine ⟨⟨_, Subalgebra.smul_mem _ ha' t⟩, ⟨_, Subalgebra.smul_mem _ hb' s⟩, ?_⟩
  have hinj : Function.Injective (algebraMap ℤ (RatFunc ℚ)) :=
    (algebraMap ℤ (RatFunc ℚ)).injective_int
  have hs0 : algebraMap ℤ (RatFunc ℚ) s ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hs)
  have ht0 : algebraMap ℤ (RatFunc ℚ) t ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ht)
  have hb0 : (b : RatFunc ℚ) ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero hb (Subtype.ext h0)
  have e1 : algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) ⟨_, Subalgebra.smul_mem _ ha' t⟩ =
      algebraMap ℤ (RatFunc ℚ) t * (algebraMap ℤ (RatFunc ℚ) s * (a : RatFunc ℚ)) :=
    (Algebra.smul_def t _).trans (congrArg _ (Algebra.smul_def s _))
  have e2 : algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) ⟨_, Subalgebra.smul_mem _ hb' s⟩ =
      algebraMap ℤ (RatFunc ℚ) s * (algebraMap ℤ (RatFunc ℚ) t * (b : RatFunc ℚ)) :=
    (Algebra.smul_def s _).trans (congrArg _ (Algebra.smul_def t _))
  rw [e1, e2]
  change (a : RatFunc ℚ) / (b : RatFunc ℚ) = _
  field_simp

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The coproduct of the generic quantum group maps Lusztig's integral form over `ℤ[X, X⁻¹]`
into the image of its tensor square. -/
theorem comul_mem_range_tensorVal (x : lusztigForm ℤ ℚ R) :
    haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
    comul (RatFunc ℚ) (genericParameter ℚ) R (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) ∈
      ((lusztigForm ℤ ℚ R).tensorVal (K := RatFunc ℚ)).range :=
  comul_mem_range_tensorVal_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
    (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x

/-- The counit of the generic quantum group takes values in `ℤ[X, X⁻¹]` on Lusztig's integral
form. -/
theorem counit_mem_range (x : lusztigForm ℤ ℚ R) :
    counit (RatFunc ℚ) (genericParameter ℚ) R (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) ∈
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range :=
  counit_mem_range_lusztigForm x

end Uq

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [CommRing k] {q : kˣ}

variable {V W X V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

section TensorRep

variable [Fintype I] (hC : C.IsFiniteType)

/-- The tensor product of two representations `ρ`, `σ` of the restricted quantum group of a
Cartan datum of finite type on `k`-modules `V`, `W`: the image of an element `x` of the integral
form acts as `∑ ρ x₁ ⊗ σ x₂`, where `∑ x₁ ⊗ x₂` is the coproduct of `x` in the generic quantum
group, written with elements of the integral form (`RestrictedUq.tensorRep_ofLusztigForm`). -/
noncomputable def tensorRep (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (σ : RestrictedUq R k q →ₐ[k] Module.End k W) :
    RestrictedUq R k q →ₐ[k] Module.End k (V ⊗[k] W) :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).tensorRep (Uq.comul (RatFunc ℚ) (genericParameter ℚ) R)
    (Uq.comul_mem_range_tensorVal R) ρ σ

/-- The action on a tensor product of the image of an element `x` of the integral form: it is
`∑ i, ρ (u i) ⊗ σ (v i)` as soon as the coproduct of `x` in the generic quantum group is
`∑ i, u i ⊗ v i` with `u i`, `v i` in the integral form. -/
theorem tensorRep_ofLusztigForm (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (σ : RestrictedUq R k q →ₐ[k] Module.End k W)
    {ι : Type*} (s : Finset ι) (u v : ι → Uq.lusztigForm ℤ ℚ R) (x : Uq.lusztigForm ℤ ℚ R)
    (h : Uq.comul (RatFunc ℚ) (genericParameter ℚ) R
        (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    tensorRep hC ρ σ (ofLusztigForm R k q x) =
      ∑ i ∈ s, TensorProduct.map (ρ (ofLusztigForm R k q (u i)))
        (σ (ofLusztigForm R k q (v i))) := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have := Uq.free_lusztigForm hC R
  have key := (Uq.lusztigForm ℤ ℚ R).tensorRep_one_tmul
    (Uq.comul (RatFunc ℚ) (genericParameter ℚ) R) (Uq.comul_mem_range_tensorVal R) ρ σ
    (x := x) (y := ∑ i ∈ s, u i ⊗ₜ[laurentSubalgebra ℤ ℚ] v i)
    (by rw [map_sum, h]; rfl)
  exact key.trans (map_sum ((Uq.lusztigForm ℤ ℚ R).pairRep ρ σ).toAddMonoidHom _ s)

end TensorRep

section Generators

variable [Fintype I] (hC : C.IsFiniteType) (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
  (σ : RestrictedUq R k q →ₐ[k] Module.End k W)

/-- On a tensor product `K_μ` acts as `K_μ ⊗ K_μ`. -/
theorem tensorRep_K (μ : Λ) :
    tensorRep hC ρ σ (K R k q μ) = TensorProduct.map (ρ (K R k q μ)) (σ (K R k q μ)) := by
  have h := tensorRep_ofLusztigForm hC ρ σ {()}
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩)
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩)
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
    (by rw [Finset.sum_singleton]; exact Uq.comul_K μ)
  rw [Finset.sum_singleton] at h
  exact h

/-- On a tensor product the divided power `E_i^(n)` acts as
`∑ s, q_i ^ (-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)`, with `q_i = q ^ d_i`. -/
theorem tensorRep_E (i : I) (n : ℕ) :
    tensorRep hC ρ σ (E R k q i n) =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (ρ (E R k q i s)) (σ (K R k q (R.root i) ^ s * E R k q i (n - s))) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := tensorRep_ofLusztigForm hC ρ σ (Finset.range (n + 1))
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
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n - s, rfl⟩))⟩)
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ (by
      rw [map_dividedPower, Uq.comul_E]
      refine (Uq.dividedPower_comulE (q := genericParameter ℚ) (R := R) i n hgen).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← coe_parameterUnit_inv_pow, TensorProduct.smul_tmul']
      rfl)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ofLusztigForm R k q (((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R)) =
      ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) • E R k q i s := by
    rw [ofLusztigForm_smul, specializationHom_parameterUnit_inv_pow]
    rfl
  have e2 : ofLusztigForm R k q ((⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
        Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^ s *
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (n - s),
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n - s, rfl⟩))⟩) =
      K R k q (R.root i) ^ s * E R k q i (n - s) := by
    rw [map_mul, map_pow]
    rfl
  rw [e1, e2, map_smul, TensorProduct.map_smul_left]

/-- On a tensor product the divided power `F_i^(n)` acts as
`∑ s, q_i ^ (s (n - s)) F_i^(s) K_i^(-(n - s)) ⊗ F_i^(n - s)`, with `q_i = q ^ d_i`. -/
theorem tensorRep_F (i : I) (n : ℕ) :
    tensorRep hC ρ σ (F R k q i n) =
      ∑ s ∈ Finset.range (n + 1), (((q ^ C.d i : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (ρ (F R k q i s * K R k q (-R.root i) ^ (n - s)))
          (σ (F R k q i (n - s))) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := tensorRep_ofLusztigForm hC ρ σ (Finset.range (n + 1))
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
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n - s, rfl⟩))⟩)
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ (by
      rw [map_dividedPower, Uq.comul_F]
      refine (Uq.dividedPower_comulF (q := genericParameter ℚ) (R := R) i n hgen).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← coe_parameterUnit_pow, TensorProduct.smul_tmul']
      rfl)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ofLusztigForm R k q ((((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R) *
       (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
        Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^
          (n - s))) =
      (((q ^ C.d i : kˣ) : k) ^ (s * (n - s))) •
        (F R k q i s * K R k q (-R.root i) ^ (n - s)) := by
    rw [ofLusztigForm_smul, specializationHom_parameterUnit_pow, map_mul, map_pow]
    rfl
  rw [e1, map_smul, TensorProduct.map_smul_left]
  rfl

/-- On a tensor product the binomial element `[K_i; 0 choose t]` acts as
`∑ j, K_i^j [K_i; 0 choose t - j] ⊗ K_i^(-(t - j)) [K_i; 0 choose j]`. -/
theorem tensorRep_kBinomial_zero (i : I) (t : ℕ) :
    tensorRep hC ρ σ (kBinomial R k q i 0 t) =
      ∑ j ∈ Finset.range (t + 1),
        TensorProduct.map (ρ (K R k q (R.root i) ^ j * kBinomial R k q i 0 (t - j)))
          (σ (K R k q (-R.root i) ^ (t - j) * kBinomial R k q i 0 j)) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let κ : Λ → Uq.lusztigForm ℤ ℚ R := fun μ =>
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩
  let β : ℕ → Uq.lusztigForm ℤ ℚ R := fun s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) 0 s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv 0 s⟩
  have h := tensorRep_ofLusztigForm hC ρ σ (Finset.range (t + 1))
    (fun j => κ (R.root i) ^ j * β (t - j)) (fun j => κ (-R.root i) ^ (t - j) * β j) (β t)
    (Uq.comul_kBinom_zero i hv t)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ofLusztigForm R k q (κ (R.root i) ^ j * β (t - j)) =
      K R k q (R.root i) ^ j * kBinomial R k q i 0 (t - j) := by
    rw [map_mul, map_pow]
    rfl
  have e2 : ofLusztigForm R k q (κ (-R.root i) ^ (t - j) * β j) =
      K R k q (-R.root i) ^ (t - j) * kBinomial R k q i 0 j := by
    rw [map_mul, map_pow]
    rfl
  rw [e1, e2]

end Generators

section Trivial

variable (R k q)

/-- The trivial representation of the restricted quantum group on `k`: the image of an element
`x` of the integral form multiplies by the value at `X = q` of its counit, a Laurent polynomial
with integer coefficients. -/
noncomputable def trivialRep : RestrictedUq R k q →ₐ[k] Module.End k k :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  (Uq.lusztigForm ℤ ℚ R).counitRep k (Uq.counit (RatFunc ℚ) (genericParameter ℚ) R)
    (Uq.counit_mem_range R)

/-- The trivial representation on the image of an element `x` of the integral form whose counit
in the generic quantum group is the Laurent polynomial `a`: multiplication by the value of `a`
at `X = q`. -/
theorem trivialRep_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ R) (a : laurentSubalgebra ℤ ℚ)
    (h : Uq.counit (RatFunc ℚ) (genericParameter ℚ) R
      (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = a) :
    trivialRep R k q (ofLusztigForm R k q x) = specializationHom k q a • 1 := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  refine ((Uq.lusztigForm ℤ ℚ R).counitRep_one_tmul
    (Uq.counit (RatFunc ℚ) (genericParameter ℚ) R) (Uq.counit_mem_range R) x).trans ?_
  congr 2
  apply IsFractionRing.injective (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
  rw [Subalgebra.algebraMap_counitRestrict, h]
  rfl

/-- `K_μ` acts on the trivial representation as the identity. -/
@[simp]
theorem trivialRep_K (μ : Λ) : trivialRep R k q (K R k q μ) = 1 := by
  have h := trivialRep_ofLusztigForm R k q
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩ 1 (Uq.counit_K μ)
  rw [map_one, one_smul] at h
  exact h

/-- The divided powers `E_i^(n)`, `n ≠ 0`, act on the trivial representation by zero. -/
theorem trivialRep_E (i : I) (n : ℕ) :
    trivialRep R k q (E R k q i n) = if n = 0 then 1 else 0 := by
  have h := trivialRep_ofLusztigForm R k q
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ (if n = 0 then 1 else 0) (by
      rw [map_dividedPower, Uq.counit_E]
      rcases n with _ | n
      · rw [dividedPower_zero]
        rfl
      · rw [dividedPower_eq_inv_smul, pow_succ, mul_zero, smul_zero]
        rfl)
  refine h.trans ?_
  split_ifs
  · rw [map_one, one_smul]
  · rw [map_zero, zero_smul]

/-- The divided powers `F_i^(n)`, `n ≠ 0`, act on the trivial representation by zero. -/
theorem trivialRep_F (i : I) (n : ℕ) :
    trivialRep R k q (F R k q i n) = if n = 0 then 1 else 0 := by
  have h := trivialRep_ofLusztigForm R k q
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ (if n = 0 then 1 else 0) (by
      rw [map_dividedPower, Uq.counit_F]
      rcases n with _ | n
      · rw [dividedPower_zero]
        rfl
      · rw [dividedPower_eq_inv_smul, pow_succ, mul_zero, smul_zero]
        rfl)
  refine h.trans ?_
  split_ifs
  · rw [map_one, one_smul]
  · rw [map_zero, zero_smul]

/-- The binomial element `[K_i; c choose t]` acts on the trivial representation as the Gaussian
binomial coefficient `[c choose t]` at `q_i = q ^ d_i`. -/
theorem trivialRep_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    trivialRep R k q (kBinomial R k q i c t) = qBinomialInt (q ^ C.d i) c t • 1 := by
  have hX : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ := Algebra.subset_adjoin (by simp)
  have hX' : (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ := Algebra.subset_adjoin (by simp)
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  have h := trivialRep_ofLusztigForm R k q
    ⟨kBinom ((genericParameter ℚ) ^ C.d i) (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c t⟩
    (qBinomialInt (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
      hX hX' ^ C.d i) c t) (by
      rw [map_kBinom, Uq.counit_K, Uq.counit_K, kBinom_one_one hv]
      have h1 := map_qBinomialInt (algebraMap (laurentSubalgebra ℤ ℚ)
        (RatFunc ℚ)) (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
          hX hX' ^ C.d i) c t
      rw [map_pow, map_unitOfMem] at h1
      exact h1.symm)
  rw [map_qBinomialInt, map_pow] at h
  have e : Units.map ((specializationHom k q : laurentSubalgebra ℤ ℚ →+* k) :
        laurentSubalgebra ℤ ℚ →* k)
      (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ) hX hX') = q :=
    map_adjoinUnitEval_unitOfMem (genericParameter ℚ) transcendental_int_ratFunc_X q _ _
  rw [e] at h
  exact h

end Trivial

section Intertwiners

variable [Fintype I] (hC : C.IsFiniteType) (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
  (σ : RestrictedUq R k q →ₐ[k] Module.End k W) (τ : RestrictedUq R k q →ₐ[k] Module.End k X)

/-- The tensor product of two intertwiners intertwines the tensor product representations. -/
theorem isRepHom_map_tensorRep {ρ : RestrictedUq R k q →ₐ[k] Module.End k V}
    {σ : RestrictedUq R k q →ₐ[k] Module.End k W}
    {ρ' : RestrictedUq R k q →ₐ[k] Module.End k V'}
    {σ' : RestrictedUq R k q →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {g : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hg : IsRepHom σ σ' g) :
    IsRepHom (tensorRep hC ρ σ) (tensorRep hC ρ' σ') (TensorProduct.map f g) :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_map_tensorRep _ _ hf hg

/-- The associativity isomorphism of the tensor product of modules intertwines the
representations `(ρ ⊗ σ) ⊗ τ` and `ρ ⊗ (σ ⊗ τ)` of the restricted quantum group. -/
theorem isRepHom_assoc_tensorRep :
    IsRepHom (tensorRep hC (tensorRep hC ρ σ) τ) (tensorRep hC ρ (tensorRep hC σ τ))
      (TensorProduct.assoc k V W X).toLinearMap :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_assoc_tensorRep _ _ ρ σ τ
    (Uq.comul_coassoc (k := RatFunc ℚ) (q := genericParameter ℚ) (R := R))

/-- The left unit isomorphism of the tensor product of modules intertwines the tensor product of
the trivial representation with `ρ` and `ρ`. -/
theorem isRepHom_lid_tensorRep :
    IsRepHom (tensorRep hC (trivialRep R k q) ρ) ρ (TensorProduct.lid k V).toLinearMap :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_lid_tensorRep _ _ _ _
    (Uq.counit_rTensor (k := RatFunc ℚ) (q := genericParameter ℚ) (R := R)) ρ

/-- The right unit isomorphism of the tensor product of modules intertwines the tensor product
of `ρ` with the trivial representation and `ρ`. -/
theorem isRepHom_rid_tensorRep :
    IsRepHom (tensorRep hC ρ (trivialRep R k q)) ρ (TensorProduct.rid k V).toLinearMap :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_rid_tensorRep _ _ _ _
    (Uq.counit_lTensor (k := RatFunc ℚ) (q := genericParameter ℚ) (R := R)) ρ

end Intertwiners

end RestrictedUq

end QuantumGroup
