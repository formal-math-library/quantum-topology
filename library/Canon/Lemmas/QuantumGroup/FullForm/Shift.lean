/-
Binomial elements of Lusztig's quantum group past its divided powers.
-/
import Canon.Lemmas.QuantumGroup.FullForm.WeightSpace

/-!
# Binomial elements with a shift

In Lusztig's quantum group the binomial elements `[K_μ; c choose t]` with a shift `c` arise when
`[K_μ; 0 choose t]` moves past a divided power.  They act on a vector of weight `x` by
`[μ(x) + c choose t]`, so the divided powers shift the weights by multiples of the roots.
-/

noncomputable section

namespace QuantumGroup.LusztigUq

open KBinomial Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (q : ℂˣ)

theorem ofFullForm_smul (a : genericLaurent ℚ)
    (x : fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R) :
    letI := fieldSpecializationAlgebra ℚ ℂ q
    ofFullForm R q (a • x) = algebraMap (genericLaurent ℚ) ℂ a • ofFullForm R q x := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  change (1 : ℂ) ⊗ₜ[genericLaurent ℚ] (a • x) = algebraMap (genericLaurent ℚ) ℂ a •
    ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] x)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]

/-- The element `[K_μ; c choose t]` of Lusztig's quantum group. -/
def binomShift (μ : Λ) (c : ℤ) (t : ℕ) : LusztigUq R q :=
  ofFullForm R q ⟨_, kBinom_K_mem_fullFormOver (fun _ hn => genericParameter_pow_ne_one ℚ hn)
    (val_mem_range_algebraMap_laurentSubalgebra ℚ ℚ)
    (val_inv_mem_range_algebraMap_laurentSubalgebra ℚ ℚ) μ c t⟩

/-- `[K_μ; c choose t]` in terms of the elements without shift. -/
theorem binomShift_eq_sum (μ : Λ) (c : ℤ) (t : ℕ) :
    binomShift R q μ c t = ∑ j ∈ Finset.range (t + 1),
      ((((q ^ c)⁻¹ : ℂˣ) : ℂ) ^ (t - j) * qBinomialInt q c j) •
        (K R q μ ^ j * binom R q μ (t - j)) := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  let κ : fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R :=
    ⟨Uq.K _ _ R μ, lusztigFormOver_le_fullFormOver (K_mem_lusztigForm μ)⟩
  let β : ℕ → fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R := fun n =>
    ⟨_, kBinom_mem_fullFormOver μ n⟩
  let a : ℕ → genericLaurent ℚ := fun j =>
    (((laurentUnit ℚ ℚ ^ c)⁻¹ : (genericLaurent ℚ)ˣ) : genericLaurent ℚ) ^ (t - j) *
      qBinomialInt (laurentUnit ℚ ℚ) c j
  have hu : Units.map (algebraMap (genericLaurent ℚ) ℂ : genericLaurent ℚ →* ℂ)
      (laurentUnit ℚ ℚ) = q := map_fieldSpecialization_laurentUnit ℚ ℂ q
  have hu' : Units.map (algebraMap (genericLaurent ℚ) (RatFunc ℚ) : genericLaurent ℚ →* RatFunc ℚ)
      (laurentUnit ℚ ℚ) = genericParameter ℚ := Units.ext rfl
  have ha : ∀ j, algebraMap (genericLaurent ℚ) (RatFunc ℚ) (a j) =
      ((((genericParameter ℚ ^ c)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (t - j) *
        qBinomialInt (genericParameter ℚ) c j) := fun j => by
    rw [map_mul, map_pow, map_qBinomialInt, map_val_zpow_inv, hu']
  have ha' : ∀ j, algebraMap (genericLaurent ℚ) ℂ (a j) =
      ((((q ^ c)⁻¹ : ℂˣ) : ℂ) ^ (t - j) * qBinomialInt q c j) := fun j => by
    rw [map_mul, map_pow, map_qBinomialInt, map_val_zpow_inv, hu]
  have key : (⟨_, kBinom_K_mem_fullFormOver (fun _ hn => genericParameter_pow_ne_one ℚ hn)
      (val_mem_range_algebraMap_laurentSubalgebra ℚ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℚ ℚ) μ c t⟩ :
        fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R) =
      ∑ j ∈ Finset.range (t + 1), a j • (κ ^ j * β (t - j)) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    refine (kBinom_eq_sum (fun _ hn => genericParameter_pow_ne_one ℚ hn) _ _
      ((Uq.K_mul_K_neg _).trans (Uq.K_neg_mul_K _).symm) c t).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ha j]
    rfl
  refine (congrArg (ofFullForm R q) key).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofFullForm_smul, ha', map_mul, map_pow, ofFullForm_K]
  rfl

theorem ofFullForm_E (i : I) (n : ℕ) :
    ofFullForm R q ⟨_, lusztigFormOver_le_fullFormOver (dividedPower_E_mem_lusztigForm i n)⟩ =
      E R q i n :=
  rfl

theorem ofFullForm_F (i : I) (n : ℕ) :
    ofFullForm R q ⟨_, lusztigFormOver_le_fullFormOver (dividedPower_F_mem_lusztigForm i n)⟩ =
      F R q i n :=
  rfl

/-- A binomial element moves past a divided power of `E_i` with a shift by the root. -/
theorem binom_mul_E (μ : Λ) (t : ℕ) (i : I) (n : ℕ) :
    binom R q μ t * E R q i n = E R q i n * binomShift R q μ (R.pairing i μ * n) t := by
  rw [← ofFullForm_E]
  refine (map_mul (ofFullForm R q) ⟨_, kBinom_mem_fullFormOver μ t⟩ _).symm.trans
    (Eq.trans ?_ (map_mul (ofFullForm R q) _ _))
  refine congrArg (ofFullForm R q) (Subtype.ext ?_)
  refine (kBinom_K_mul_dividedPower_E μ i _ n 0 t).trans ?_
  rw [zero_add]
  rfl

/-- A binomial element moves past a divided power of `F_i` with a shift by the root. -/
theorem binom_mul_F (μ : Λ) (t : ℕ) (i : I) (n : ℕ) :
    binom R q μ t * F R q i n = F R q i n * binomShift R q μ (-(R.pairing i μ * n)) t := by
  rw [← ofFullForm_F]
  refine (map_mul (ofFullForm R q) ⟨_, kBinom_mem_fullFormOver μ t⟩ _).symm.trans
    (Eq.trans ?_ (map_mul (ofFullForm R q) _ _))
  refine congrArg (ofFullForm R q) (Subtype.ext ?_)
  refine (kBinom_K_mul_dividedPower_F μ i _ n 0 t).trans ?_
  rw [zero_add]
  rfl

/-- For a short root the binomial elements of the restricted quantum group are those of `K_i`. -/
theorem ofRestricted_kBinomial {i : I} (hi : C.d i = 1) (c : ℤ) (t : ℕ) :
    ofRestricted R q (RestrictedUq.kBinomial R ℂ q i c t) = binomShift R q (R.root i) c t := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  have hmem := Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
    (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') c t
  refine (congrArg (ofRestricted R q)
    (RestrictedUq.rationalEquiv_symm_tmul R ℂ q 1 ⟨_, hmem⟩).symm).trans ?_
  refine (ofRestricted_rationalEquiv_symm 1
    ⟨_, Uq.lusztigForm_le_of_algebra ℤ ℚ R hmem⟩).trans ?_
  refine congrArg (ofFullForm R q) (Subtype.ext ?_)
  change kBinom (genericParameter ℚ ^ C.d i) _ _ c t = kBinom (genericParameter ℚ) _ _ c t
  rw [hi, pow_one]

section WeightSpace

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V} {x : Λ} {v : V}
  (hv : v ∈ weightSpace G q ρ x)
include hv

/-- `[K_μ; c choose t]` acts on a vector of weight `x` by `[μ(x) + c choose t]`. -/
theorem binomShift_apply (μ : Λ →+ ℤ) (c : ℤ) (t : ℕ) :
    ρ (binomShift G.latticeDatum q μ c t) v = qBinomialInt q (μ x + c) t • v := by
  have hpow : ∀ j : ℕ, (ρ (K G.latticeDatum q μ) ^ j) v = ((q ^ μ x : ℂˣ) : ℂ) ^ j • v := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, (mem_weightSpace.1 hv μ).1, smul_smul,
        pow_succ]
  rw [binomShift_eq_sum, map_sum, LinearMap.sum_apply, qBinomialInt_add, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, (mem_weightSpace.1 hv μ).2,
    map_smul, map_pow, hpow, smul_smul, smul_smul]
  congr 1
  ring

/-- The divided powers of `E_i` raise the weight by multiples of the root. -/
theorem E_apply_mem_weightSpace (i : I) (n : ℕ) :
    ρ (E G.latticeDatum q i n) v ∈ weightSpace G q ρ (x + n • G.root i) := by
  refine mem_weightSpace.2 fun μ => ⟨?_, fun t => ?_⟩
  · have h : K G.latticeDatum q μ * E G.latticeDatum q i n =
        ((q ^ μ (G.root i) : ℂˣ) : ℂ) ^ n • (E G.latticeDatum q i n * K G.latticeDatum q μ) := by
      rw [← ofRestricted_K, ← ofRestricted_E, ← map_mul, RestrictedUq.K_mul_E, map_smul, map_mul]
      rfl
    rw [← Module.End.mul_apply, ← map_mul, h, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, (mem_weightSpace.1 hv μ).1, map_smul, smul_smul, map_add, map_nsmul,
      nsmul_eq_mul, zpow_add, mul_comm (n : ℤ), zpow_mul, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val, mul_comm]
  · rw [← Module.End.mul_apply, ← map_mul, binom_mul_E, map_mul, Module.End.mul_apply,
      binomShift_apply hv, map_smul, map_add, map_nsmul, nsmul_eq_mul, mul_comm (n : ℤ)]
    rfl

/-- The divided powers of `F_i` lower the weight by multiples of the root. -/
theorem F_apply_mem_weightSpace (i : I) (n : ℕ) :
    ρ (F G.latticeDatum q i n) v ∈ weightSpace G q ρ (x - n • G.root i) := by
  refine mem_weightSpace.2 fun μ => ⟨?_, fun t => ?_⟩
  · have h : K G.latticeDatum q μ * F G.latticeDatum q i n =
        ((q ^ (-μ (G.root i)) : ℂˣ) : ℂ) ^ n • (F G.latticeDatum q i n * K G.latticeDatum q μ) := by
      rw [← ofRestricted_K, ← ofRestricted_F, ← map_mul, RestrictedUq.K_mul_F, map_smul, map_mul]
      rfl
    rw [← Module.End.mul_apply, ← map_mul, h, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, (mem_weightSpace.1 hv μ).1, map_smul, smul_smul, map_sub, map_nsmul,
      nsmul_eq_mul, sub_eq_add_neg, ← mul_neg, zpow_add, mul_comm (n : ℤ), zpow_mul, zpow_natCast,
      Units.val_mul, Units.val_pow_eq_pow_val, mul_comm]
  · rw [← Module.End.mul_apply, ← map_mul, binom_mul_F, map_mul, Module.End.mul_apply,
      binomShift_apply hv, map_smul, map_sub, map_nsmul, nsmul_eq_mul, mul_comm (n : ℤ),
      sub_eq_add_neg]
    rfl

end WeightSpace

/-- **The weight spaces of a module algebra over Lusztig's quantum group** of a simply laced group
grade it as a module algebra over the restricted quantum group. -/
theorem isWeightGrading_weightSpace {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} (hd : ∀ i, G.cartan.d i = 1)
    {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
    {τ : Bialgebra.ModuleAlgebra ℂ (LusztigUq G.latticeDatum q) A}
    {M : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A}
    (h : ∀ u, τ.act (ofRestricted G.latticeDatum q u) = M.act u)
    (htop : ⨆ x, weightSpace G q τ.act x = ⊤) :
    FurtherNotions.QuantumQuiver.IsWeightGrading M (weightSpace G q τ.act) where
  indep := iSupIndep_weightSpace τ.act
  iSup_eq_top := htop
  one_mem := one_mem_weightSpace τ
  mul_mem _ _ _ ha _ hb := mul_mem_weightSpace ha hb
  K_apply μ x a ha := by
    rw [← h, ofRestricted_K]
    exact (mem_weightSpace.1 ha μ).1
  kBinomial_apply i c t x a ha := by
    rw [← h, ofRestricted_kBinomial G.latticeDatum q (hd i), binomShift_apply ha,
      ReductiveDatum.latticeDatum_root, hd, Nat.cast_one, one_smul, pow_one]
  E_mem i r x a ha := by
    rw [← h, ofRestricted_E]
    exact E_apply_mem_weightSpace ha i r
  F_mem i r x a ha := by
    rw [← h, ofRestricted_F]
    exact F_apply_mem_weightSpace ha i r

end QuantumGroup.LusztigUq

end
