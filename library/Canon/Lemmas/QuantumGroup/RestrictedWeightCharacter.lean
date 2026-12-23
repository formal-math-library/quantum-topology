/-
Weight characters of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.QuantumGroup.RestrictedWeight

/-!
# Weight characters of the restricted quantum group

Let `R` be lattice data of a quantum group on the lattice `Λ` of the `K_μ`, and let `x : Λ → ℤ`
be an additive map that vanishes on every `root i`: a weight that pairs to `0` with every simple
coroot.

* `QuantumGroup.Uq.weightHom q R x hx`: the algebra map `U_q(𝔤) → k` that kills the `E_i` and
  `F_i` and sends `K_μ` to `q ^ x μ`.  On Lusztig's integral form over a subring `A` that
  contains the integer powers of `q` it takes values in `A`
  (`QuantumGroup.Uq.integralWeightHom`).
* `QuantumGroup.RestrictedUq.weightHom R B ζ x hx`: the algebra map from the restricted quantum
  group at a unit `ζ` of a commutative ring `B` to `B` that kills the divided powers
  `E_i^(n)`, `F_i^(n)`, `n ≠ 0`, sends `K_μ` to `ζ ^ x μ` and sends the binomial element
  `[K_i; c choose t]` to the Gaussian binomial coefficient `[c choose t]` at `ζ ^ d i`.
* `QuantumGroup.RestrictedUq.weightRep R B ζ x hx M`: the action on a `B`-module `M` through
  this character.
-/

namespace QuantumGroup

open TensorProduct

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

namespace Uq

section Field

variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ) (x : Λ →+ ℤ)
  (hx : ∀ i, x (R.root i) = 0)

/-- The weight character of `U_q(𝔤)` attached to an additive map `x : Λ → ℤ` that vanishes on
every `root i`: the algebra map to `k` that kills every `E i` and `F i` and sends `K μ` to
`q ^ x μ`. -/
noncomputable def weightHom : Uq k q R →ₐ[k] k :=
  ofCharacter q R (fun μ => ((q ^ x μ : kˣ) : k)) (by simp)
    (fun μ ν => by rw [← Units.val_mul, ← zpow_add, map_add])
    (fun i => by rw [map_neg, hx i, neg_zero])

/-- The weight character kills `E i`. -/
theorem weightHom_E (i : I) : weightHom q R x hx (E k q R i) = 0 := by
  simp [weightHom]

/-- The weight character kills `F i`. -/
theorem weightHom_F (i : I) : weightHom q R x hx (F k q R i) = 0 := by
  simp [weightHom]

/-- The weight character sends `K μ` to `q ^ x μ`. -/
theorem weightHom_K (μ : Λ) : weightHom q R x hx (K k q R μ) = ((q ^ x μ : kˣ) : k) := by
  simp [weightHom]

variable (A : Type*) [CommRing A] [Algebra A k]

/-- The weight characters of the quantum group take values in the image of the coefficient ring
on Lusztig's integral form, when this image contains the integer powers of `q`. -/
theorem weightHom_mem_range (hq : ∀ n : ℤ, ((q ^ n : kˣ) : k) ∈ (algebraMap A k).range)
    {u : Uq k q R} (hu : u ∈ Uq.lusztigFormOver A q R) :
    weightHom q R x hx u ∈ (algebraMap A k).range := by
  have h : Uq.lusztigFormOver A q R ≤
      Subalgebra.comap ((weightHom q R x hx).restrictScalars A) ⊥ := by
    refine Algebra.adjoin_le ?_
    rintro y ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · change weightHom q R x hx _ ∈ (⊥ : Subalgebra A k)
      rw [map_dividedPower, weightHom_E]
      rcases n with _ | n
      · rw [dividedPower_zero]
        exact Subalgebra.one_mem _
      · rw [dividedPowerB, pow_succ, mul_zero, smul_zero]
        exact Subalgebra.zero_mem _
    · change weightHom q R x hx _ ∈ (⊥ : Subalgebra A k)
      rw [map_dividedPower, weightHom_F]
      rcases n with _ | n
      · rw [dividedPower_zero]
        exact Subalgebra.one_mem _
      · rw [dividedPowerB, pow_succ, mul_zero, smul_zero]
        exact Subalgebra.zero_mem _
    · change weightHom q R x hx _ ∈ (⊥ : Subalgebra A k)
      rw [weightHom_K]
      exact Algebra.mem_bot.mpr (hq (x μ))
  exact Algebra.mem_bot.mp (h hu)

/-- The weight character of Lusztig's integral form over `A`, with values in `A`, for a
coefficient ring `A` that embeds in the ground field and contains the integer powers of `q`. -/
noncomputable def integralWeightHom (hinj : Function.Injective (algebraMap A k))
    (hq : ∀ n : ℤ, ((q ^ n : kˣ) : k) ∈ (algebraMap A k).range) :
    Uq.lusztigFormOver A q R →ₐ[A] A :=
  (Algebra.botEquivOfInjective hinj).toAlgHom.comp
    ((((weightHom q R x hx).restrictScalars A).comp (Uq.lusztigFormOver A q R).val).codRestrict ⊥
      fun u => Algebra.mem_bot.mpr (weightHom_mem_range q R x hx A hq u.2))

/-- The integral weight character is the restriction of the weight character. -/
theorem algebraMap_integralWeightHom (hinj : Function.Injective (algebraMap A k))
    (hq : ∀ n : ℤ, ((q ^ n : kˣ) : k) ∈ (algebraMap A k).range)
    (u : Uq.lusztigFormOver A q R) :
    algebraMap A k (integralWeightHom q R x hx A hinj hq u) =
      weightHom q R x hx (u : Uq k q R) := by
  rw [integralWeightHom, AlgHom.comp_apply]
  exact congrArg Subtype.val ((Algebra.botEquivOfInjective hinj).symm_apply_apply _)

end Field

end Uq

namespace RestrictedUq

variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ) (x : Λ →+ ℤ)
  (hx : ∀ i, x (R.root i) = 0)

/-- The integer powers of the parameter `X` of `ℚ(X)` lie in `ℤ[X, X⁻¹]`. -/
theorem genericParameter_zpow_mem_range (n : ℤ) :
    ((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range :=
  ⟨((parameterUnit ^ n : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ),
    coe_unitOfMem_zpow _ _ _ _ n⟩

/-- The specialisation `X ↦ ζ` sends the integer powers of `X` to those of `ζ`. -/
theorem specializationHom_parameterUnit_zpow (n : ℤ) :
    specializationHom B ζ ((parameterUnit ^ n : (laurentSubalgebra ℤ ℚ)ˣ) :
      laurentSubalgebra ℤ ℚ) = ((ζ ^ n : Bˣ) : B) := by
  have h := congrArg (fun u : Bˣ => (u : B))
    (map_zpow (Units.map (specializationHom B ζ : laurentSubalgebra ℤ ℚ →* B)) parameterUnit n)
  rw [map_parameterUnit] at h
  exact h

/-- The weight character of the restricted quantum group at `ζ` attached to an additive map
`x : Λ → ℤ` that vanishes on every `root i`: the algebra map to `B` that kills the divided
powers `E_i^(n)`, `F_i^(n)` with `n ≠ 0` and sends `K_μ` to `ζ ^ x μ`. -/
noncomputable def weightHom : RestrictedUq R B ζ →ₐ[B] B :=
  letI := specializationAlgebra B ζ
  (Algebra.TensorProduct.lift (Algebra.ofId B B)
    ((Algebra.ofId (laurentSubalgebra ℤ ℚ) B).comp
      (Uq.integralWeightHom (genericParameter ℚ) R x hx (laurentSubalgebra ℤ ℚ)
        Subtype.val_injective genericParameter_zpow_mem_range))
    (fun _ _ => Commute.all _ _) :
    B ⊗[laurentSubalgebra ℤ ℚ]
      Uq.lusztigForm ℤ ℚ R →ₐ[B] B)

/-- The value of the weight character on `1 ⊗ u`. -/
theorem weightHom_one_tmul (u : Uq.lusztigForm ℤ ℚ R) :
    letI := specializationAlgebra B ζ
    weightHom R B ζ x hx ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] u) =
      specializationHom B ζ
        (Uq.integralWeightHom (genericParameter ℚ) R x hx (laurentSubalgebra ℤ ℚ)
          Subtype.val_injective genericParameter_zpow_mem_range u) :=
  letI := specializationAlgebra B ζ
  (Algebra.TensorProduct.lift_tmul _ _ _ (1 : B) u).trans (by
    rw [map_one, one_mul]
    rfl)

/-- The weight character kills the divided powers `E_i^(n)`, `n ≠ 0`. -/
theorem weightHom_E (i : I) {n : ℕ} (hn : n ≠ 0) : weightHom R B ζ x hx (E R B ζ i n) = 0 := by
  refine (weightHom_one_tmul R B ζ x hx _).trans ?_
  have h : Uq.integralWeightHom (genericParameter ℚ) R x hx (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective genericParameter_zpow_mem_range
        ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩ = 0 := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralWeightHom (genericParameter ℚ) R x hx
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective genericParameter_zpow_mem_range _).trans ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_dividedPower, Uq.weightHom_E, dividedPowerB, pow_succ, mul_zero, smul_zero]
    rfl
  exact (congrArg _ h).trans (map_zero _)

/-- The weight character kills the divided powers `F_i^(n)`, `n ≠ 0`. -/
theorem weightHom_F (i : I) {n : ℕ} (hn : n ≠ 0) : weightHom R B ζ x hx (F R B ζ i n) = 0 := by
  refine (weightHom_one_tmul R B ζ x hx _).trans ?_
  have h : Uq.integralWeightHom (genericParameter ℚ) R x hx (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective genericParameter_zpow_mem_range
        ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩ = 0 := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralWeightHom (genericParameter ℚ) R x hx
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective genericParameter_zpow_mem_range _).trans ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_dividedPower, Uq.weightHom_F, dividedPowerB, pow_succ, mul_zero, smul_zero]
    rfl
  exact (congrArg _ h).trans (map_zero _)

/-- The weight character sends `K_μ` to `ζ ^ x μ`. -/
theorem weightHom_K (μ : Λ) : weightHom R B ζ x hx (K R B ζ μ) = ((ζ ^ x μ : Bˣ) : B) := by
  refine (weightHom_one_tmul R B ζ x hx _).trans ?_
  have h : Uq.integralWeightHom (genericParameter ℚ) R x hx (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective genericParameter_zpow_mem_range ⟨_, Uq.K_mem_lusztigForm μ⟩ =
        ((parameterUnit ^ x μ : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralWeightHom (genericParameter ℚ) R x hx
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective genericParameter_zpow_mem_range _).trans ?_
    rw [Uq.weightHom_K]
    exact (coe_unitOfMem_zpow _ _ _ _ (x μ)).symm
  exact (congrArg _ h).trans (specializationHom_parameterUnit_zpow B ζ (x μ))

/-- The weight character sends Lusztig's binomial element `[K_i; c choose t]` to the Gaussian
binomial coefficient `[c choose t]` at `ζ_i = ζ ^ d i`. -/
theorem weightHom_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    weightHom R B ζ x hx (kBinomial R B ζ i c t) = qBinomialInt (ζ ^ C.d i) c t := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  refine (weightHom_one_tmul R B ζ x hx _).trans ?_
  have h : Uq.integralWeightHom (genericParameter ℚ) R x hx (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective genericParameter_zpow_mem_range
        ⟨kBinom ((genericParameter ℚ) ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t,
          Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c t⟩ =
        qBinomialInt (parameterUnit ^ C.d i) c t := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralWeightHom (genericParameter ℚ) R x hx
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective genericParameter_zpow_mem_range _).trans ?_
    rw [map_kBinom, Uq.weightHom_K, Uq.weightHom_K, map_neg, hx i, neg_zero, zpow_zero,
      Units.val_one, kBinom_one_one hv]
    have h1 := map_qBinomialInt (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))
      (parameterUnit ^ C.d i) c t
    rw [map_pow, parameterUnit, map_unitOfMem] at h1
    exact h1.symm
  refine (congrArg _ h).trans ?_
  rw [map_qBinomialInt, map_pow, map_parameterUnit]

section Rep

variable (M : Type*) [AddCommGroup M] [Module B M]

/-- The action of the restricted quantum group at `ζ` on a `B`-module `M` through the weight
character of `x`: every element acts by the scalar that the character gives it. -/
noncomputable def weightRep : RestrictedUq R B ζ →ₐ[B] Module.End B M :=
  (Algebra.ofId B (Module.End B M)).comp (weightHom R B ζ x hx)

/-- An element acts through the weight character by its value. -/
theorem weightRep_apply (a : RestrictedUq R B ζ) (v : M) :
    weightRep R B ζ x hx M a v = weightHom R B ζ x hx a • v := by
  rw [weightRep, AlgHom.comp_apply, Algebra.ofId_apply, Module.algebraMap_end_apply]

/-- Through the weight character of `x` the element `K_μ` acts by `ζ ^ x μ`. -/
theorem weightRep_K (μ : Λ) (v : M) :
    weightRep R B ζ x hx M (K R B ζ μ) v = ((ζ ^ x μ : Bˣ) : B) • v := by
  rw [weightRep_apply, weightHom_K]

/-- Through the weight character the binomial element `[K_i; c choose t]` acts by the Gaussian
binomial coefficient `[c choose t]` at `ζ ^ d i`. -/
theorem weightRep_kBinomial (i : I) (c : ℤ) (t : ℕ) (v : M) :
    weightRep R B ζ x hx M (kBinomial R B ζ i c t) v = qBinomialInt (ζ ^ C.d i) c t • v := by
  rw [weightRep_apply, weightHom_kBinomial]

/-- Through the weight character the divided powers `E_i^(n)`, `n ≠ 0`, act by zero. -/
theorem weightRep_E (i : I) {n : ℕ} (hn : n ≠ 0) (v : M) :
    weightRep R B ζ x hx M (E R B ζ i n) v = 0 := by
  rw [weightRep_apply, weightHom_E R B ζ x hx i hn, zero_smul]

/-- Through the weight character the divided powers `F_i^(n)`, `n ≠ 0`, act by zero. -/
theorem weightRep_F (i : I) {n : ℕ} (hn : n ≠ 0) (v : M) :
    weightRep R B ζ x hx M (F R B ζ i n) v = 0 := by
  rw [weightRep_apply, weightHom_F R B ζ x hx i hn, zero_smul]

end Rep

end RestrictedUq

end QuantumGroup
