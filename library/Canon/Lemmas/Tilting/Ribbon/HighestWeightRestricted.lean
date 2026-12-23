/-
Highest weight vectors of modules of the restricted quantum group and the left ideal of their
weight.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.Tilting.Ribbon.HighestWeightIdeal
import Canon.Lemmas.Tilting.WeylVector

/-!
# The left ideal of a highest weight in the restricted quantum group

Let `ρ` be a module of the restricted quantum group of the root lattice datum at a unit `ζ` of a
commutative ring `B`, and `v` a vector of weight `x` killed by the divided powers `E_i^(r)`,
`r ≠ 0`.  The integral form `U_A`, `A = ℤ[X, X⁻¹]`, acts on `v` through `u ↦ ρ (1 ⊗ u) v`.

* `QuantumGroup.RestrictedUq.K_apply_of_mem_weightSpace`: `K_μ` multiplies a vector of weight
  `x` by `ζ ^ (μ | x)`, for every `μ` of the root lattice.
* `QuantumGroup.RestrictedUq.ofLusztigForm_apply_eq_zero_of_mem_highestWeightIdeal`: the left
  ideal `Uq.highestWeightIdeal` of the weight `x` kills `v`.
* `QuantumGroup.RestrictedUq.exists_sub_mem_highestWeightIdeal`: every `u` of `U_A` differs
  from an element `y` of the negative part `U_A⁻` by an element of that ideal; so
  `ρ (1 ⊗ u) v = ρ (1 ⊗ y) v` with one `y` for all modules, rings and vectors
  (`QuantumGroup.RestrictedUq.ofLusztigForm_apply_eq_of_sub_mem_highestWeightIdeal`).
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I}

/-- Specialisation of `ℤ[X, X⁻¹]` at a unit `ζ` sends the unit `X` to `ζ`. -/
theorem map_specializationHom_laurentUnit (B : Type*) [CommRing B] (ζ : Bˣ) :
    Units.map (specializationHom B ζ : laurentSubalgebra ℤ ℚ →* B) (laurentUnit ℤ ℚ) = ζ :=
  Units.ext (adjoinUnitEval_unit (genericParameter ℚ) transcendental_int_ratFunc_X ζ)

/-- The image in the restricted quantum group at `ζ` of a scalar of `ℤ[X, X⁻¹]` in the integral
form is its value at `X = ζ`. -/
theorem ofLusztigForm_algebraMap (B : Type*) [CommRing B] (ζ : Bˣ)
    (a : laurentSubalgebra ℤ ℚ) :
    ofLusztigForm (RootDatum.rootLattice C) B ζ
        (algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) a) =
      algebraMap B (RestrictedUq (RootDatum.rootLattice C) B ζ) (specializationHom B ζ a) := by
  rw [Algebra.algebraMap_eq_smul_one, ofLusztigForm_smul, map_one, Algebra.algebraMap_eq_smul_one]

variable {B : Type*} [CommRing B] {ζ : Bˣ} {M : Type*} [AddCommGroup M] [Module B M]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B M}

/-- On a vector of weight `x` the element `K_μ`, `μ` in the root lattice, acts as the scalar
`ζ ^ (μ | x)`. -/
theorem K_apply_of_mem_weightSpace {x : I → ℤ} {v : M} (hv : v ∈ weightSpace ρ x)
    (μ : I →₀ ℤ) :
    ρ (K (RootDatum.rootLattice C) B ζ μ) v = ((ζ ^ C.weight x μ : Bˣ) : B) • v := by
  have hadd : ∀ μ ν : I →₀ ℤ,
      ρ (K (RootDatum.rootLattice C) B ζ μ) v = ((ζ ^ C.weight x μ : Bˣ) : B) • v →
      ρ (K (RootDatum.rootLattice C) B ζ ν) v = ((ζ ^ C.weight x ν : Bˣ) : B) • v →
      ρ (K (RootDatum.rootLattice C) B ζ (μ + ν)) v =
        ((ζ ^ C.weight x (μ + ν) : Bˣ) : B) • v := by
    intro μ ν hμ hν
    rw [← K_mul_K, map_mul, Module.End.mul_apply, hν, map_smul, hμ, smul_smul, map_add, zpow_add,
      Units.val_mul, mul_comm]
  have hroot : ∀ i, ρ (K (RootDatum.rootLattice C) B ζ (Finsupp.single i 1)) v =
      ((ζ ^ C.weight x (Finsupp.single i 1) : Bˣ) : B) • v := by
    intro i
    have h := (hv i).1
    rw [← zpow_natCast ζ (C.d i), ← zpow_mul, ← Tilting.WeylModule.weight_root] at h
    exact h
  have hneg : ∀ i, ρ (K (RootDatum.rootLattice C) B ζ (-Finsupp.single i 1)) v =
      ((ζ ^ C.weight x (-Finsupp.single i 1) : Bˣ) : B) • v := by
    intro i
    have h := K_neg_root_apply_of_mem_weightSpace hv i
    rw [← zpow_natCast ζ (C.d i), ← zpow_mul, ← Tilting.WeylModule.weight_root, ← zpow_neg,
      ← map_neg] at h
    exact h
  induction μ using Finsupp.induction_linear with
  | zero =>
    rw [K_zero, map_one, Module.End.one_apply, map_zero, zpow_zero, Units.val_one, one_smul]
  | add μ ν hμ hν => exact hadd μ ν hμ hν
  | single i n =>
    induction n using Int.induction_on with
    | zero =>
      rw [Finsupp.single_zero, K_zero, map_one, Module.End.one_apply, map_zero, zpow_zero,
        Units.val_one, one_smul]
    | succ n ih =>
      rw [Finsupp.single_add]
      exact hadd _ _ ih (hroot i)
    | pred n ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg i (1 : ℤ)]
      exact hadd _ _ ih (hneg i)

/-- **The left ideal of a highest weight kills the highest weight vectors of the restricted
quantum group.**  In a module of the restricted quantum group at a unit `ζ` of a commutative
ring, a vector of weight `x` that the divided powers `E_i^(r)`, `r ≠ 0`, kill is killed by the
image of every element of the left ideal of the integral form attached to the weight `x`. -/
theorem ofLusztigForm_apply_eq_zero_of_mem_highestWeightIdeal {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) B ζ i r) v = 0)
    {j : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (hj : j ∈ Uq.highestWeightIdeal (genericParameter ℚ) (RootDatum.rootLattice C)
      (laurentSubalgebra ℤ ℚ) (laurentUnit ℤ ℚ) (C.weight x) x) :
    ρ (ofLusztigForm (RootDatum.rootLattice C) B ζ j) v = 0 := by
  induction hj using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (⟨i, r, hr, hg⟩ | ⟨μ, hg⟩) | ⟨i, c, t, hg⟩
    · have e : ofLusztigForm (RootDatum.rootLattice C) B ζ g =
          E (RootDatum.rootLattice C) B ζ i r :=
        congrArg (ofLusztigForm (RootDatum.rootLattice C) B ζ) (Subtype.ext hg)
      rw [e, hE i r hr]
    · have e : g = ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ,
          Uq.K_mem_lusztigForm μ⟩ -
          algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
            ((laurentUnit ℤ ℚ ^ C.weight x μ : (laurentSubalgebra ℤ ℚ)ˣ) :
              laurentSubalgebra ℤ ℚ) :=
        Subtype.ext hg
      have e' : ofLusztigForm (RootDatum.rootLattice C) B ζ
          ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ,
            Uq.K_mem_lusztigForm μ⟩ = K (RootDatum.rootLattice C) B ζ μ := rfl
      rw [e, map_sub, e', ofLusztigForm_algebraMap, map_sub, LinearMap.sub_apply,
        K_apply_of_mem_weightSpace hv, AlgHom.commutes, Module.algebraMap_end_apply,
        map_val_zpow, map_specializationHom_laurentUnit, sub_self]
    · have hqd : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
        Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
      have e : g = ⟨kBinom ((genericParameter ℚ) ^ C.d i)
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
              ((RootDatum.rootLattice C).root i))
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
              (-(RootDatum.rootLattice C).root i)) c t,
            Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) (RootDatum.rootLattice C) ℤ i
              hqd c t⟩ -
          algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
            (qBinomialInt (laurentUnit ℤ ℚ ^ C.d i) (x i + c) t) :=
        Subtype.ext hg
      have e' : ofLusztigForm (RootDatum.rootLattice C) B ζ
          ⟨kBinom ((genericParameter ℚ) ^ C.d i)
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
              ((RootDatum.rootLattice C).root i))
            (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
              (-(RootDatum.rootLattice C).root i)) c t,
            Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) (RootDatum.rootLattice C) ℤ i
              hqd c t⟩ = kBinomial (RootDatum.rootLattice C) B ζ i c t := rfl
      rw [e, map_sub, e', ofLusztigForm_algebraMap, map_sub, LinearMap.sub_apply,
        kBinomial_apply_of_mem_weightSpace hv, AlgHom.commutes, Module.algebraMap_end_apply,
        map_qBinomialInt, map_pow, map_specializationHom_laurentUnit, sub_self]
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul a b _ hb => rw [smul_eq_mul, map_mul, map_mul, Module.End.mul_apply, hb, map_zero]

/-- If two elements `u`, `y` of the integral form differ by an element of the left ideal of the
weight `x`, their images act in the same way on every vector of weight `x` that the divided
powers `E_i^(r)`, `r ≠ 0`, kill. -/
theorem ofLusztigForm_apply_eq_of_sub_mem_highestWeightIdeal {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (E (RootDatum.rootLattice C) B ζ i r) v = 0)
    {u y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (h : u - y ∈ Uq.highestWeightIdeal (genericParameter ℚ) (RootDatum.rootLattice C)
      (laurentSubalgebra ℤ ℚ) (laurentUnit ℤ ℚ) (C.weight x) x) :
    ρ (ofLusztigForm (RootDatum.rootLattice C) B ζ u) v =
      ρ (ofLusztigForm (RootDatum.rootLattice C) B ζ y) v := by
  have h0 := ofLusztigForm_apply_eq_zero_of_mem_highestWeightIdeal hv hE h
  rwa [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0

variable (C) in
/-- Every element of the integral form over `ℤ[X, X⁻¹]` differs from an element of its negative
part by an element of the left ideal of the weight `x`. -/
theorem exists_sub_mem_highestWeightIdeal (x : I → ℤ)
    (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    ∃ y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      (y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ∈
        Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ∧
      u - y ∈ Uq.highestWeightIdeal (genericParameter ℚ) (RootDatum.rootLattice C)
        (laurentSubalgebra ℤ ℚ) (laurentUnit ℤ ℚ) (C.weight x) x :=
  Uq.exists_sub_mem_highestWeightIdeal (genericParameter ℚ) (RootDatum.rootLattice C)
    (laurentSubalgebra ℤ ℚ) (fun _ hn => genericParameter_pow_ne_one ℚ hn) (laurentUnit ℤ ℚ)
    (map_laurentUnit ℤ ℚ) (C.weight x) x u

end QuantumGroup.RestrictedUq
