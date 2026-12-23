/-
Weyl groups, alternants and characters of the Cartan data of finite type, without hypotheses.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.RootSystem.WeylCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Weyl alternants and Weyl characters in finite type

The lemmas of `Canon.Lemmas.RootSystem.WeylFacts` work under the hypothesis `WeylLowers` on a
Cartan datum `C`: the elements of the Weyl group lower the dominant weights.  For a datum of
finite type this hypothesis is read off from the weights of the simple modules of the quantum
group at a parameter that is not a root of unity (`CartanDatum.weylLowers_of_generic`); taking
the rational number `2` as parameter removes it:

* `CartanDatum.IsFiniteType.weylLowers`, `CartanDatum.IsFiniteType.finite_weylGroup`: the
  lowering property holds and the Weyl group is finite;
* `CartanDatum.IsFiniteType.weylAlternant_rho_ne_zero`: the alternant `A_ρ` is not zero;
* `CartanDatum.IsFiniteType.coeff_weylCharacter`: the coefficients of the Weyl character `χ_x`
  of a dominant weight are the weight multiplicities of the simple module of highest weight `x`
  (through `coeff_character`), and the coefficient at `x` is `1`;
* `CartanDatum.IsFiniteType.exists_weylGroup_apply_nonneg`: every weight is conjugate to a
  dominant weight under the Weyl group;
* `CartanDatum.IsFiniteType.weylAlternant_rho_mul_weylCharacter`: Weyl's formula
  `A_ρ * χ_x = A_(x + ρ)` for *every* weight `x`, dominant or not, so that in finite type the
  Weyl character is a quotient of alternants at every weight.
-/

namespace QuantumGroup

section CharacterCoeff

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- If `q` is not a root of unity, the coefficient of the formal character of a
finite-dimensional module at a weight is the dimension of the weight space. -/
theorem coeff_character [FiniteDimensional k V] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (wt : Λ →+ ℤ) :
    (character q R V).coeff wt = Module.finrank k (weightSpace q R V wt) := by
  classical
  have h1 : {wt : Λ →+ ℤ | weightSpace q R V wt ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)
  have hsub : (Function.support fun wt : Λ →+ ℤ =>
      AddMonoidAlgebra.single wt (Module.finrank k (weightSpace q R V wt) : ℤ)) ⊆
      ↑h1.toFinset := by
    intro wt' hwt'
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro hb
    apply hwt'
    show AddMonoidAlgebra.single wt' _ = 0
    rw [hb, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]
  rw [character, finsum_eq_sum_of_support_subset _ hsub, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    rw [h, finrank_bot, Nat.cast_zero]

end CharacterCoeff

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The rational number `2` is not a root of unity. -/
private theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    Units.mk0 (2 : ℚ) two_ne_zero ^ n ≠ 1 := by
  intro h
  have h1 : ((Units.mk0 (2 : ℚ) two_ne_zero ^ n : ℚˣ) : ℚ) = 1 := by rw [h]; rfl
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_eq_one_iff_of_nonneg (by norm_num) hn] at h1
  norm_num at h1

/-- The elements of the Weyl group of a Cartan datum of finite type lower the dominant weights:
`w x = x - ∑ ν_i α_i` with all `ν_i ≥ 0`, for every dominant weight `x` and every `w`. -/
theorem IsFiniteType.weylLowers (hC : C.IsFiniteType) : C.WeylLowers := by
  classical
  exact weylLowers_of_generic hC _ two_pow_ne_one

/-- The Weyl group of a Cartan datum of finite type is finite. -/
theorem IsFiniteType.finite_weylGroup (hC : C.IsFiniteType) : Finite C.weylGroup :=
  CartanDatum.finite_weylGroup hC hC.weylLowers

/-- The Weyl alternant of `ρ` of a Cartan datum of finite type is not zero. -/
theorem IsFiniteType.weylAlternant_rho_ne_zero (hC : C.IsFiniteType) :
    C.weylAlternant C.rho ≠ 0 :=
  weylAlternant_ne_zero hC hC.weylLowers fun _ => Int.one_pos

/-- For a Cartan datum of finite type and `q` not a root of unity, the coefficients of the Weyl
character of a dominant weight `x` are the dimensions of the weight spaces of the simple module
of highest weight `x` of the quantum group. -/
theorem IsFiniteType.coeff_weylCharacter [DecidableEq I] (hC : C.IsFiniteType) {k : Type*}
    [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} (hx : C.IsDominant x)
    (z : I → ℤ) :
    (C.weylCharacter x).coeff z = Module.finrank k (weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) (C.weight z)) := by
  have hfd := finiteDimensional_simpleModule hC hq hx
  have h := congrArg (fun a : AddMonoidAlgebra ℤ ((I →₀ ℤ) →+ ℤ) => a.coeff (C.weight z))
    (character_simpleModule hC hq hx)
  rw [coeff_character hq] at h
  rw [h]
  exact (Finsupp.mapDomain_apply C.weight_injective _ _).symm

/-- The Weyl character of a dominant weight `x` of a Cartan datum of finite type has
coefficient `1` at `x`. -/
theorem IsFiniteType.coeff_weylCharacter_self (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) : (C.weylCharacter x).coeff x = 1 := by
  classical
  rw [hC.coeff_weylCharacter two_pow_ne_one hx,
    finrank_weightSpace_simpleModule_self hC two_pow_ne_one x]
  rfl

/-- Weyl's formula for a dominant weight `x` of a Cartan datum of finite type:
`A_ρ * χ_x = A_(x + ρ)`. -/
theorem IsFiniteType.weylAlternant_rho_mul_weylCharacter_of_isDominant (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x) :
    C.weylAlternant C.rho * C.weylCharacter x = C.weylAlternant (x + C.rho) := by
  have h1 := hC.coeff_weylCharacter_self hx
  by_cases h : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)
  · rw [weylCharacter, dif_pos h]
    exact h.2.choose_spec
  · rw [weylCharacter, dif_neg h] at h1
    simp at h1

/-- Every weight of a Cartan datum of finite type is moved to a dominant weight by an element
of the Weyl group. -/
theorem IsFiniteType.exists_weylGroup_apply_nonneg (hC : C.IsFiniteType) (y : I → ℤ) :
    ∃ w ∈ C.weylGroup, ∀ i, 0 ≤ w y i := by
  classical
  have := hC.finite_weylGroup
  obtain ⟨N, hN, hw⟩ := hC.exists_form_toWeight_eq
  obtain ⟨v, hv⟩ := hw fun _ => 1
  obtain ⟨w₀, hmax⟩ := Finite.exists_max fun w : C.weylGroup =>
    N * C.form v ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y)
  refine ⟨w₀, w₀.2, fun i => ?_⟩
  have h1 := hmax (⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i⟩ * w₀)
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, simpleReflectionEquiv_apply] at h1
  have h2 : C.form v (C.simpleRoot i) = N := by
    rw [← C.toWeight_single i, C.form_toWeight_comm, hv]
    simp [Pi.single_apply]
  rw [simpleReflection, form_sub_right, form_smul_right, h2] at h1
  have hN2 : 0 < N * N := mul_self_pos.mpr hN
  nlinarith

/-- For a Cartan datum of finite type the alternant of `x + ρ` is a multiple of the alternant of
`ρ` for every weight `x`, dominant or not. -/
theorem IsFiniteType.exists_weylAlternant_rho_mul_eq (hC : C.IsFiniteType) (x : I → ℤ) :
    ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) := by
  obtain ⟨w, hw, hdom⟩ := hC.exists_weylGroup_apply_nonneg (x + C.rho)
  have halt : C.weylAlternant (x + C.rho) =
      ((LinearEquiv.det w : ℤˣ) : ℤ) • C.weylAlternant (w (x + C.rho)) := by
    rw [C.weylAlternant_apply_of_mem hw, smul_smul]
    rcases Int.units_eq_one_or (LinearEquiv.det w) with h | h <;> simp [h]
  by_cases hz : ∃ i, w (x + C.rho) i = 0
  · obtain ⟨i, hi⟩ := hz
    exact ⟨0, by rw [mul_zero, halt, C.weylAlternant_eq_zero_of_apply_eq_zero hi, smul_zero]⟩
  · have hdom' : C.IsDominant (w (x + C.rho) - C.rho) := fun i => by
      have h1 := hdom i
      have h2 := (not_exists.mp hz) i
      simp only [Pi.sub_apply, rho]
      omega
    have h1 := hC.weylAlternant_rho_mul_weylCharacter_of_isDominant hdom'
    rw [sub_add_cancel] at h1
    exact ⟨((LinearEquiv.det w : ℤˣ) : ℤ) • C.weylCharacter (w (x + C.rho) - C.rho), by
      rw [mul_smul_comm, h1, halt]⟩

/-- Weyl's formula for every weight `x` of a Cartan datum of finite type:
`A_ρ * χ_x = A_(x + ρ)`, with `A_ρ ≠ 0`.  So in finite type the Weyl character is a quotient of
alternants at every weight. -/
theorem IsFiniteType.weylAlternant_rho_mul_weylCharacter (hC : C.IsFiniteType) (x : I → ℤ) :
    C.weylAlternant C.rho * C.weylCharacter x = C.weylAlternant (x + C.rho) := by
  have h : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) :=
    ⟨hC.weylAlternant_rho_ne_zero, hC.exists_weylAlternant_rho_mul_eq x⟩
  rw [weylCharacter, dif_pos h]
  exact h.2.choose_spec

end CartanDatum

end QuantumGroup
