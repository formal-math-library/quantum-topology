/-
The tensor product of representations of the restricted quantum group through the coproduct
with the torus inverted.
-/
import Canon.Lemmas.QuantumGroup.IntegralFormHopfInverse
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight

/-!
# Tensor products through the coproduct with `K_i` and `K_i⁻¹` exchanged

The quantum group `U_q(𝔤)` has a second coproduct `Δ''` (`QuantumGroup.Uq.comulInv`), with

`Δ'' K_μ = K_μ ⊗ K_μ`, `Δ'' E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ'' F_i = F_i ⊗ 1 + K_i ⊗ F_i`,

which also maps Lusztig's integral form over `ℤ[X, X⁻¹]` into its tensor square.  Through it
the restricted quantum group acts on the tensor product of two of its modules
(`QuantumGroup.RestrictedUq.tensorRepInv`), and this action satisfies the laws of an object of
`Rep_q(G)` for the grading `Submodule.tensorGrading`.  It is the tensor product of the quantum
group at `q⁻¹`, and differs from the tensor product `QuantumGroup.RestrictedUq.tensorRep` of
`Rep_q(G)`: where `E_i` acts on the second factor after `K_i`, here it acts after `K_i⁻¹`.

## Main definitions

* `QuantumGroup.RestrictedUq.tensorRepInv hC ρ σ`: the tensor product of two representations
  through `Δ''`.

## Main results

* `QuantumGroup.RestrictedUq.tensorRepInv_K`, `QuantumGroup.RestrictedUq.tensorRepInv_E`,
  `QuantumGroup.RestrictedUq.tensorRepInv_F`,
  `QuantumGroup.RestrictedUq.tensorRepInv_kBinomial_zero`: the action of the generators and of
  the binomial elements.
* `QuantumGroup.RestrictedUq.isRepHom_map_tensorRepInv`,
  `QuantumGroup.RestrictedUq.isRepHom_assoc_tensorRepInv`,
  `QuantumGroup.RestrictedUq.isRepHom_lid_tensorRepInv`,
  `QuantumGroup.RestrictedUq.isRepHom_rid_tensorRepInv`: this tensor product is natural,
  associative and has the trivial representation as unit.
* `QuantumGroup.LusztigRep.tensorRepInv_K_apply`,
  `QuantumGroup.LusztigRep.tensorRepInv_kBinomial_apply`,
  `QuantumGroup.LusztigRep.tensorRepInv_E_mem`, `QuantumGroup.LusztigRep.tensorRepInv_F_mem`,
  `QuantumGroup.LusztigRep.finite_tensorRepInv_E`,
  `QuantumGroup.LusztigRep.finite_tensorRepInv_F`: the laws of an object of `Rep_q(G)`.
-/

universe u

open TensorProduct Hopf

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section Field

variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}

/-- The divided powers of the value `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i` of the coproduct with the torus
inverted, when the quantum factorial does not vanish:
`∑ s, q_i ^ (s (n - s)) E_i^(s) ⊗ K_i^(-s) E_i^(n - s)`. -/
theorem dividedPower_comulInvE (i : I) (n : ℕ) (hn : qFactorial (q ^ C.d i) n ≠ 0) :
    dividedPowerB (q ^ C.d i) (comulInvE k q R i) n =
      ∑ s ∈ Finset.range (n + 1), (((q ^ C.d i : kˣ) : k) ^ (s * (n - s))) •
        (dividedPowerB (q ^ C.d i) (E k q R i) s ⊗ₜ[k]
          (K k q R (-R.root i) ^ s * dividedPowerB (q ^ C.d i) (E k q R i) (n - s))) := by
  rw [dividedPower_eq_inv_smul, comulInvE,
    inv_qFactorial_smul_add_pow_of_qcomm (q ^ C.d i) (one_tmul_E_mul_E_tmul_K_neg i) n hn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, ← dividedPower_eq_inv_smul, ← dividedPower_eq_inv_smul]

/-- The divided powers of the value `F_i ⊗ 1 + K_i ⊗ F_i` of the coproduct with the torus
inverted, when the quantum factorial does not vanish:
`∑ s, q_i ^ (-s (n - s)) F_i^(s) K_i^(n - s) ⊗ F_i^(n - s)`. -/
theorem dividedPower_comulInvF (i : I) (n : ℕ) (hn : qFactorial (q ^ C.d i) n ≠ 0) :
    dividedPowerB (q ^ C.d i) (comulInvF k q R i) n =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        ((dividedPowerB (q ^ C.d i) (F k q R i) s * K k q R (R.root i) ^ (n - s)) ⊗ₜ[k]
          dividedPowerB (q ^ C.d i) (F k q R i) (n - s)) := by
  rw [← dividedPower_inv, dividedPower_eq_inv_smul, comulInvF,
    inv_qFactorial_smul_add_pow_of_qcomm (q ^ C.d i)⁻¹ (K_tmul_F_mul_F_tmul_one i) n
      (by rwa [qFactorial_inv])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, qFactorial_inv, ← dividedPower_eq_inv_smul, ← dividedPower_eq_inv_smul,
    dividedPower_inv]

/-- The coproduct with the torus inverted of the binomial element `[K_i; 0 choose t]`:
`∑ j, K_i^j [K_i; 0 choose t - j] ⊗ K_i^(-(t - j)) [K_i; 0 choose j]`, as for the coproduct
`Uq.comul`, since both send `K_μ` to `K_μ ⊗ K_μ`. -/
theorem comulInv_kBinom_zero (i : I) (hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1) (t : ℕ) :
    comulInv k q R (kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) 0 t) =
      ∑ j ∈ Finset.range (t + 1),
        (K k q R (R.root i) ^ j *
          kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) 0 (t - j)) ⊗ₜ[k]
        (K k q R (-R.root i) ^ (t - j) *
          kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) 0 j) := by
  rw [map_kBinom, comulInv_K, comulInv_K]
  exact KBinomial.kBinom_tmul_eq_sum hv _ _ ((K_mul_K_neg _).trans (K_neg_mul_K _).symm) t

end Field

variable (R : LatticeDatum C Λ)

/-- The coproduct with the torus inverted of the generic quantum group maps Lusztig's integral
form over `ℤ[X, X⁻¹]` into the image of its tensor square. -/
theorem comulInv_mem_range_tensorVal (x : lusztigForm ℤ ℚ R) :
    haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
    comulInv (RatFunc ℚ) (genericParameter ℚ) R (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) ∈
      ((lusztigForm ℤ ℚ R).tensorVal (K := RatFunc ℚ)).range :=
  comulInv_mem_range_tensorVal_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
    (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x

end Uq

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [CommRing k] {q : kˣ}

variable {V W X V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

section TensorRepInv

variable [Fintype I] (hC : C.IsFiniteType)

/-- The tensor product of two representations `ρ`, `σ` of the restricted quantum group of a
Cartan datum of finite type through the coproduct `Δ''` with the torus inverted: the image of an
element `x` of the integral form acts as `∑ ρ x₁ ⊗ σ x₂`, where `∑ x₁ ⊗ x₂` is `Δ'' x` in the
generic quantum group, written with elements of the integral form. -/
noncomputable def tensorRepInv (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (σ : RestrictedUq R k q →ₐ[k] Module.End k W) :
    RestrictedUq R k q →ₐ[k] Module.End k (V ⊗[k] W) :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).tensorRep (Uq.comulInv (RatFunc ℚ) (genericParameter ℚ) R)
    (Uq.comulInv_mem_range_tensorVal R) ρ σ

/-- The action through `Δ''` on a tensor product of the image of an element `x` of the integral
form: it is `∑ i, ρ (u i) ⊗ σ (v i)` as soon as `Δ'' x = ∑ i, u i ⊗ v i` in the generic quantum
group with `u i`, `v i` in the integral form. -/
theorem tensorRepInv_ofLusztigForm (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (σ : RestrictedUq R k q →ₐ[k] Module.End k W)
    {ι : Type*} (s : Finset ι) (u v : ι → Uq.lusztigForm ℤ ℚ R) (x : Uq.lusztigForm ℤ ℚ R)
    (h : Uq.comulInv (RatFunc ℚ) (genericParameter ℚ) R
        (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    tensorRepInv hC ρ σ (ofLusztigForm R k q x) =
      ∑ i ∈ s, TensorProduct.map (ρ (ofLusztigForm R k q (u i)))
        (σ (ofLusztigForm R k q (v i))) := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have := Uq.free_lusztigForm hC R
  have key := (Uq.lusztigForm ℤ ℚ R).tensorRep_one_tmul
    (Uq.comulInv (RatFunc ℚ) (genericParameter ℚ) R) (Uq.comulInv_mem_range_tensorVal R) ρ σ
    (x := x) (y := ∑ i ∈ s, u i ⊗ₜ[laurentSubalgebra ℤ ℚ] v i)
    (by rw [map_sum, h]; rfl)
  exact key.trans (map_sum ((Uq.lusztigForm ℤ ℚ R).pairRep ρ σ).toAddMonoidHom _ s)

end TensorRepInv

section Generators

variable [Fintype I] (hC : C.IsFiniteType) (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
  (σ : RestrictedUq R k q →ₐ[k] Module.End k W)

/-- Through `Δ''`, `K_μ` acts on a tensor product as `K_μ ⊗ K_μ`. -/
theorem tensorRepInv_K (μ : Λ) :
    tensorRepInv hC ρ σ (K R k q μ) = TensorProduct.map (ρ (K R k q μ)) (σ (K R k q μ)) := by
  have h := tensorRepInv_ofLusztigForm hC ρ σ {()}
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩)
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩)
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
    (by rw [Finset.sum_singleton]; exact Uq.comulInv_K μ)
  rw [Finset.sum_singleton] at h
  exact h

/-- Through `Δ''`, the divided power `E_i^(n)` acts on a tensor product as
`∑ s, q_i ^ (s (n - s)) E_i^(s) ⊗ K_i^(-s) E_i^(n - s)`, with `q_i = q ^ d_i`. -/
theorem tensorRepInv_E (i : I) (n : ℕ) :
    tensorRepInv hC ρ σ (E R k q i n) =
      ∑ s ∈ Finset.range (n + 1), (((q ^ C.d i : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (ρ (E R k q i s))
          (σ (K R k q (-R.root i) ^ s * E R k q i (n - s))) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := tensorRepInv_ofLusztigForm hC ρ σ (Finset.range (n + 1))
    (fun s => (((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R))
    (fun s => (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
        Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^ s *
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (n - s),
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n - s, rfl⟩))⟩)
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ (by
      rw [map_dividedPower, Uq.comulInv_E]
      refine (Uq.dividedPower_comulInvE (q := genericParameter ℚ) (R := R) i n hgen).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← coe_parameterUnit_pow, TensorProduct.smul_tmul']
      rfl)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ofLusztigForm R k q ((((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R)) =
      (((q ^ C.d i : kˣ) : k) ^ (s * (n - s))) • E R k q i s := by
    rw [ofLusztigForm_smul, specializationHom_parameterUnit_pow]
    rfl
  have e2 : ofLusztigForm R k q ((⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
        Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^ s *
      ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (n - s),
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n - s, rfl⟩))⟩) =
      K R k q (-R.root i) ^ s * E R k q i (n - s) := by
    rw [map_mul, map_pow]
    rfl
  rw [e1, e2, map_smul, TensorProduct.map_smul_left]

/-- Through `Δ''`, the divided power `F_i^(n)` acts on a tensor product as
`∑ s, q_i ^ (-s (n - s)) F_i^(s) K_i^(n - s) ⊗ F_i^(n - s)`, with `q_i = q ^ d_i`. -/
theorem tensorRepInv_F (i : I) (n : ℕ) :
    tensorRepInv hC ρ σ (F R k q i n) =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (ρ (F R k q i s * K R k q (R.root i) ^ (n - s)))
          (σ (F R k q i (n - s))) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := tensorRepInv_ofLusztigForm hC ρ σ (Finset.range (n + 1))
    (fun s => ((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R) *
       (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
        Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^
          (n - s)))
    (fun s => ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) (n - s),
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n - s, rfl⟩))⟩)
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ (by
      rw [map_dividedPower, Uq.comulInv_F]
      refine (Uq.dividedPower_comulInvF (q := genericParameter ℚ) (R := R) i n hgen).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← coe_parameterUnit_inv_pow, TensorProduct.smul_tmul']
      rfl)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ofLusztigForm R k q (((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (s * (n - s))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, s, rfl⟩))⟩ :
        Uq.lusztigForm ℤ ℚ R) *
       (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
        Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
        Uq.lusztigForm ℤ ℚ R) ^
          (n - s))) =
      ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        (F R k q i s * K R k q (R.root i) ^ (n - s)) := by
    rw [ofLusztigForm_smul, specializationHom_parameterUnit_inv_pow, map_mul, map_pow]
    rfl
  rw [e1, map_smul, TensorProduct.map_smul_left]
  rfl

/-- Through `Δ''`, the binomial element `[K_i; 0 choose t]` acts on a tensor product as
`∑ j, K_i^j [K_i; 0 choose t - j] ⊗ K_i^(-(t - j)) [K_i; 0 choose j]`. -/
theorem tensorRepInv_kBinomial_zero (i : I) (t : ℕ) :
    tensorRepInv hC ρ σ (kBinomial R k q i 0 t) =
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
  have h := tensorRepInv_ofLusztigForm hC ρ σ (Finset.range (t + 1))
    (fun j => κ (R.root i) ^ j * β (t - j)) (fun j => κ (-R.root i) ^ (t - j) * β j) (β t)
    (Uq.comulInv_kBinom_zero i hv t)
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

section Intertwiners

variable [Fintype I] (hC : C.IsFiniteType) (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
  (σ : RestrictedUq R k q →ₐ[k] Module.End k W) (τ : RestrictedUq R k q →ₐ[k] Module.End k X)

/-- The tensor product of two intertwiners intertwines the tensor products through `Δ''`. -/
theorem isRepHom_map_tensorRepInv {ρ : RestrictedUq R k q →ₐ[k] Module.End k V}
    {σ : RestrictedUq R k q →ₐ[k] Module.End k W}
    {ρ' : RestrictedUq R k q →ₐ[k] Module.End k V'}
    {σ' : RestrictedUq R k q →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {g : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hg : IsRepHom σ σ' g) :
    IsRepHom (tensorRepInv hC ρ σ) (tensorRepInv hC ρ' σ') (TensorProduct.map f g) :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_map_tensorRep _ _ hf hg

/-- The associativity isomorphism of the tensor product of modules intertwines the
representations `(ρ ⊗ σ) ⊗ τ` and `ρ ⊗ (σ ⊗ τ)` through `Δ''`, which is coassociative. -/
theorem isRepHom_assoc_tensorRepInv :
    IsRepHom (tensorRepInv hC (tensorRepInv hC ρ σ) τ) (tensorRepInv hC ρ (tensorRepInv hC σ τ))
      (TensorProduct.assoc k V W X).toLinearMap :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_assoc_tensorRep _ _ ρ σ τ
    (Uq.comulInv_coassoc (k := RatFunc ℚ) (q := genericParameter ℚ) (R := R))

/-- The left unit isomorphism of the tensor product of modules intertwines the tensor product
through `Δ''` of the trivial representation with `ρ` and `ρ`. -/
theorem isRepHom_lid_tensorRepInv :
    IsRepHom (tensorRepInv hC (trivialRep R k q) ρ) ρ (TensorProduct.lid k V).toLinearMap :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_lid_tensorRep _ _ _ _
    (Uq.counit_rTensor_comulInv (k := RatFunc ℚ) (q := genericParameter ℚ) (R := R)) ρ

/-- The right unit isomorphism of the tensor product of modules intertwines the tensor product
through `Δ''` of `ρ` with the trivial representation and `ρ`. -/
theorem isRepHom_rid_tensorRepInv :
    IsRepHom (tensorRepInv hC ρ (trivialRep R k q)) ρ (TensorProduct.rid k V).toLinearMap :=
  letI := specializationAlgebra k q
  haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  haveI := Uq.free_lusztigForm hC R
  (Uq.lusztigForm ℤ ℚ R).isRepHom_rid_tensorRep _ _ _ _
    (Uq.counit_lTensor_comulInv (k := RatFunc ℚ) (q := genericParameter ℚ) (R := R)) ρ

end Intertwiners

end RestrictedUq

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

variable (V W : LusztigRep G k q)

/-- Through `Δ''`, `K_μ` multiplies the tensors of degree `x` by `q ^ ⟨x, μ⟩`. -/
theorem tensorRepInv_K_apply (μ : Λ →+ ℤ) {x : Λ} {t : V.V ⊗[k] W.V}
    (ht : t ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ (RestrictedUq.K G.latticeDatum k q μ) t =
      ((q ^ μ x : kˣ) : k) • t := by
  refine Submodule.tensorGrading_induction
    (p := fun t => RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ
        (RestrictedUq.K G.latticeDatum k q μ) t = ((q ^ μ x : kˣ) : k) • t) ?_ ?_ ?_ ?_ ht
  · rw [map_zero, smul_zero]
  · rintro a b rfl v hv w hw
    rw [RestrictedUq.tensorRepInv_K, TensorProduct.map_tmul, V.K_apply μ a v hv,
      W.K_apply μ b w hw, TensorProduct.smul_tmul_smul, map_add, zpow_add, Units.val_mul]
  · intro s t hs ht
    rw [map_add, hs, ht, smul_add]
  · intro c t ht
    rw [map_smul, ht, smul_comm]

/-- Through `Δ''`, the binomial element `[K_i; c choose t]` multiplies the tensors of degree `x`
by the Gaussian binomial coefficient `[⟨x, α_i^∨⟩ + c choose t]` at `q ^ d i`. -/
theorem tensorRepInv_kBinomial_apply (i : I) (c : ℤ) (t : ℕ) {x : Λ} {u : V.V ⊗[k] W.V}
    (hu : u ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ
        (RestrictedUq.kBinomial G.latticeDatum k q i c t) u =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • u := by
  refine RestrictedUq.kBinomial_apply_of_zero _ i (G.coroot i x) ?_ (fun t => ?_) c t
  · rw [tensorRepInv_K_apply V W _ hu, zpow_latticeDatum_root]
  · refine Submodule.tensorGrading_induction
      (p := fun u => RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ
          (RestrictedUq.kBinomial G.latticeDatum k q i 0 t) u =
        qBinomialInt (q ^ G.cartan.d i) (G.coroot i x) t • u) ?_ ?_ ?_ ?_ hu
    · rw [map_zero, smul_zero]
    · rintro a b rfl v hv w hw
      rw [RestrictedUq.tensorRepInv_kBinomial_zero, LinearMap.sum_apply, map_add,
        qBinomialInt_add, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := V.kBinomial_apply i 0 (t - j) a v hv
      have h2 := W.kBinomial_apply i 0 j b w hw
      rw [add_zero] at h1 h2
      rw [TensorProduct.map_tmul, map_mul, Module.End.mul_apply, h1, map_smul,
        V.K_pow_apply _ j hv, map_mul, Module.End.mul_apply, h2, map_smul,
        W.K_pow_apply _ (t - j) hw, zpow_latticeDatum_root, zpow_neg_latticeDatum_root, smul_smul,
        smul_smul, TensorProduct.smul_tmul_smul]
      congr 1
      ring
    · intro s t hs ht
      rw [map_add, hs, ht, smul_add]
    · intro c t ht
      rw [map_smul, ht, smul_comm]

/-- Through `Δ''`, `E_i^(r)` raises the degree of a tensor by `r α_i`. -/
theorem tensorRepInv_E_mem (i : I) (r : ℕ) {x : Λ} {t : V.V ⊗[k] W.V}
    (ht : t ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ (RestrictedUq.E G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x + r • G.root i) := by
  refine Submodule.tensorGrading_induction
    (p := fun t => RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ
        (RestrictedUq.E G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x + r • G.root i)) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [RestrictedUq.tensorRepInv_E, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have e : a + b + r • G.root i = (a + s • G.root i) + (b + (r - s) • G.root i) := by
      rw [add_add_add_comm, ← add_nsmul, Nat.add_sub_cancel' hsr]
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, map_mul, Module.End.mul_apply, e]
    exact Submodule.smul_mem _ _ (Submodule.tmul_mem_tensorGrading (V.E_mem i s a v hv)
      (W.K_pow_mem _ s (W.E_mem i (r - s) b w hw)))
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact Submodule.smul_mem _ c ht

/-- Through `Δ''`, `F_i^(r)` lowers the degree of a tensor by `r α_i`. -/
theorem tensorRepInv_F_mem (i : I) (r : ℕ) {x : Λ} {t : V.V ⊗[k] W.V}
    (ht : t ∈ Submodule.tensorGrading V.weight W.weight x) :
    RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ (RestrictedUq.F G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x - r • G.root i) := by
  refine Submodule.tensorGrading_induction
    (p := fun t => RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ
        (RestrictedUq.F G.latticeDatum k q i r) t ∈
      Submodule.tensorGrading V.weight W.weight (x - r • G.root i)) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [RestrictedUq.tensorRepInv_F, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have e : a + b - r • G.root i = (a - s • G.root i) + (b - (r - s) • G.root i) := by
      rw [sub_add_sub_comm, ← add_nsmul, Nat.add_sub_cancel' hsr]
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, map_mul, Module.End.mul_apply, e]
    exact Submodule.smul_mem _ _ (Submodule.tmul_mem_tensorGrading
      (V.F_mem i s a _ (V.K_pow_mem _ (r - s) hv)) (W.F_mem i (r - s) b w hw))
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact Submodule.smul_mem _ c ht

/-- Through `Δ''`, only finitely many divided powers of `E_i` do not kill a given tensor. -/
theorem finite_tensorRepInv_E (i : I) (t : V.V ⊗[k] W.V) :
    {r : ℕ | RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ
      (RestrictedUq.E G.latticeDatum k q i r) t ≠ 0}.Finite := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    obtain ⟨N, hN⟩ := (V.finite_E i v).bddAbove
    obtain ⟨M, hM⟩ := (W.finite_E i w).bddAbove
    refine (Set.finite_Iic (N + M)).subset fun r hr => ?_
    by_contra hlt
    refine hr ?_
    rw [RestrictedUq.tensorRepInv_E, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [LinearMap.smul_apply, TensorProduct.map_tmul]
    by_cases hs : s ≤ N
    · have hw : W.ρ (RestrictedUq.E G.latticeDatum k q i (r - s)) w = 0 := by
        by_contra h
        have := hM h
        simp only [Set.mem_Iic, not_le] at hlt
        omega
      rw [map_mul, Module.End.mul_apply, hw, map_zero, tmul_zero, smul_zero]
    · have hv : V.ρ (RestrictedUq.E G.latticeDatum k q i s) v = 0 := by
        by_contra h
        exact hs (hN h)
      rw [hv, zero_tmul, smul_zero]
  | add s t hs ht =>
    refine (hs.union ht).subset fun r hr => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hr (by rw [map_add, h.1, h.2, add_zero])

/-- Through `Δ''`, only finitely many divided powers of `F_i` do not kill a given tensor. -/
theorem finite_tensorRepInv_F (i : I) (t : V.V ⊗[k] W.V) :
    {r : ℕ | RestrictedUq.tensorRepInv G.isFiniteType V.ρ W.ρ
      (RestrictedUq.F G.latticeDatum k q i r) t ≠ 0}.Finite := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    obtain ⟨N, hN⟩ := (V.finite_F i v).bddAbove
    obtain ⟨M, hM⟩ := (W.finite_F i w).bddAbove
    refine (Set.finite_Iic (N + M)).subset fun r hr => ?_
    by_contra hlt
    refine hr ?_
    rw [RestrictedUq.tensorRepInv_F, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [LinearMap.smul_apply, TensorProduct.map_tmul]
    by_cases hs : s ≤ N
    · have hw : W.ρ (RestrictedUq.F G.latticeDatum k q i (r - s)) w = 0 := by
        by_contra h
        have := hM h
        simp only [Set.mem_Iic, not_le] at hlt
        omega
      rw [hw, tmul_zero, smul_zero]
    · have hv : V.ρ (RestrictedUq.F G.latticeDatum k q i s) v = 0 := by
        by_contra h
        exact hs (hN h)
      rw [RestrictedUq.F_mul_K_pow, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, hv, map_zero, smul_zero, zero_tmul, smul_zero]
  | add s t hs ht =>
    refine (hs.union ht).subset fun r hr => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hr (by rw [map_add, h.1, h.2, add_zero])

end LusztigRep

end QuantumGroup
