/-
Evaluation of the Cartan part of the full integral form at the weights.
-/
import Canon.Lemmas.QuantumGroup.FullForm.Extension
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# The Cartan part of the full form as functions on the weights
-/

noncomputable section

namespace QuantumGroup.Uq.torusForm

open AddMonoidAlgebra KBinomial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The character `K_μ ↦ q ^ m μ` of the group algebra. -/
def character {k : Type*} [Field k] (q : kˣ) (m : Λ →+ ℤ) : AddMonoidAlgebra k Λ →ₐ[k] k :=
  AddMonoidAlgebra.lift k k Λ ((Units.coeHom k).comp
    ((zpowersHom kˣ q).comp (AddMonoidHom.toMultiplicative m)))

theorem character_single {k : Type*} [Field k] (q : kˣ) (m : Λ →+ ℤ) (μ : Λ) :
    character q m (single μ 1) = ((q ^ m μ : kˣ) : k) := by
  rw [character, lift_single, one_smul]
  rfl

/-- The value of a character on a binomial element is a Gaussian binomial coefficient. -/
theorem character_kBinom {k : Type*} [Field k] (q v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (m : Λ →+ ℤ) (μ : Λ) (a : ℤ) (h : q ^ m μ = v ^ a) (c : ℤ) (t : ℕ) :
    character q m (kBinom v (single μ 1) (single (-μ) 1) c t) = qBinomialInt v (a + c) t := by
  rw [map_kBinom, character_single, character_single, map_neg, zpow_neg, h]
  have h1 := kBinom_smul_eq (K := ((v ^ a : kˣ) : k)) (K' := (((v ^ a)⁻¹ : kˣ) : k)) hv
    (x := (1 : k)) a (by rw [Units.val_zpow_eq_zpow_val])
    (by rw [← zpow_neg, Units.val_zpow_eq_zpow_val]) c t
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_one, prod_qInt_eq_ite hv] at h1
  exact h1

/-- The evaluation of the Cartan part of the full form at an integral weight `m`, with values in
`ℚ[X, X⁻¹]`. -/
theorem exists_eval (m : Λ →+ ℤ) (b : I → ℤ) (hb : ∀ i, m (R.root i) = C.d i * b i) :
    ∃ ε : torusForm (genericLaurent ℚ) (genericParameter ℚ) R →ₐ[genericLaurent ℚ] genericLaurent ℚ,
      (∀ μ, ε (K _ _ R μ) = ((laurentUnit ℚ ℚ ^ m μ : (genericLaurent ℚ)ˣ) : genericLaurent ℚ)) ∧
      (∀ μ c t, ε (binom _ _ R μ c t) = qBinomialInt (laurentUnit ℚ ℚ) (m μ + c) t) ∧
      ∀ i c t, ε (rootBinom _ _ R i c t) = qBinomialInt (laurentUnit ℚ ℚ ^ C.d i) (b i + c) t := by
  have hinj := IsFractionRing.injective (genericLaurent ℚ) (RatFunc ℚ)
  have hX : ∀ n : ℕ, n ≠ 0 → genericParameter ℚ ^ n ≠ 1 := fun n hn =>
    genericParameter_pow_ne_one ℚ hn
  have hv : ∀ i, ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 := fun i n hn => by
    rw [← pow_mul]
    exact hX _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)
  let χ : torusForm (genericLaurent ℚ) (genericParameter ℚ) R →ₐ[genericLaurent ℚ] RatFunc ℚ :=
    ((character (genericParameter ℚ) m).restrictScalars (genericLaurent ℚ)).comp
      (torusForm (genericLaurent ℚ) (genericParameter ℚ) R).val
  have hK : ∀ μ, χ (K _ _ R μ) = algebraMap (genericLaurent ℚ) (RatFunc ℚ)
      ((laurentUnit ℚ ℚ ^ m μ : (genericLaurent ℚ)ˣ) : genericLaurent ℚ) := fun μ => by
    refine (character_single (genericParameter ℚ) m μ).trans ?_
    rw [← map_laurentUnit ℚ ℚ, ← map_zpow]
    rfl
  have hbin : ∀ μ c t, χ (binom _ _ R μ c t) = algebraMap (genericLaurent ℚ) (RatFunc ℚ)
      (qBinomialInt (laurentUnit ℚ ℚ) (m μ + c) t) := fun μ c t => by
    refine (character_kBinom (genericParameter ℚ) _ hX m μ (m μ) rfl c t).trans ?_
    rw [map_qBinomialInt, map_laurentUnit]
  have hroot : ∀ i c t, χ (rootBinom _ _ R i c t) = algebraMap (genericLaurent ℚ) (RatFunc ℚ)
      (qBinomialInt (laurentUnit ℚ ℚ ^ C.d i) (b i + c) t) := fun i c t => by
    refine (character_kBinom (genericParameter ℚ) _ (hv i) m (R.root i) (b i) ?_ c t).trans ?_
    · rw [hb, zpow_mul, zpow_natCast]
    · rw [map_qBinomialInt, map_pow, map_laurentUnit]
  have hrange : ∀ t, χ t ∈ (Algebra.ofId (genericLaurent ℚ) (RatFunc ℚ)).range := fun t => by
    have ht : t ∈ Algebra.adjoin (genericLaurent ℚ)
        (generators (genericLaurent ℚ) (genericParameter ℚ) R) :=
      adjoin_generators.ge Algebra.mem_top
    have hle : Algebra.adjoin (genericLaurent ℚ)
        (generators (genericLaurent ℚ) (genericParameter ℚ) R) ≤
        (Algebra.ofId (genericLaurent ℚ) (RatFunc ℚ)).range.comap χ := by
      refine Algebra.adjoin_le ?_
      rintro x ((⟨μ, rfl⟩ | ⟨μ, c, t, rfl⟩) | ⟨i, c, t, rfl⟩)
      · exact ⟨_, (hK μ).symm⟩
      · exact ⟨_, (hbin μ c t).symm⟩
      · exact ⟨_, (hroot i c t).symm⟩
    exact hle ht
  let e := AlgEquiv.ofInjective (Algebra.ofId (genericLaurent ℚ) (RatFunc ℚ)) hinj
  have he : ∀ t, algebraMap (genericLaurent ℚ) (RatFunc ℚ)
      ((e.symm.toAlgHom.comp (χ.codRestrict _ hrange)) t) = χ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply (χ.codRestrict _ hrange t))
  exact ⟨e.symm.toAlgHom.comp (χ.codRestrict _ hrange),
    fun μ => hinj ((he _).trans (hK μ)), fun μ c t => hinj ((he _).trans (hbin μ c t)),
    fun i c t => hinj ((he _).trans (hroot i c t))⟩

end QuantumGroup.Uq.torusForm
