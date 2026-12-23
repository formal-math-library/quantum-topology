/-
Values of the Hopf structure maps of Lusztig's integral form and of the restricted quantum group.
-/
import Canon.QuantumGroup.IntegralFormHopf
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Hopf.QuantumTrace

/-!
# The Hopf structure maps of the restricted quantum group, computed

The Hopf algebra structures `Uq.lusztigFormHopfAlgebra` on the integral form and
`RestrictedUq.hopfAlgebra` on the restricted quantum group at `ζ` are both induced from the
quantum group `U_q(𝔤)` over `ℚ(X)`.  This file makes that explicit.

* `Uq.coe_antipode_lusztigForm`, `Uq.algebraMap_counit_lusztigForm`,
  `Uq.tensorVal_comul_lusztigForm`, `Uq.comul_lusztigForm_eq_sum`: the structure maps of the
  integral form are the restrictions of those of `U_q(𝔤)`.
* `RestrictedUq.comul_tmul`, `RestrictedUq.counit_tmul`, `RestrictedUq.antipode_tmul`: the
  structure maps of the restricted quantum group on `b ⊗ x`, for `x` in the integral form over
  `ℤ[X, X⁻¹]`, in terms of the coproduct, the counit and the antipode of `x` in `U_q(𝔤)`.
* the values on the generators: `RestrictedUq.comul_K`, `RestrictedUq.counit_K`,
  `RestrictedUq.antipode_K`, `RestrictedUq.counit_E`, `RestrictedUq.counit_F`,
  `RestrictedUq.comul_E_one`, `RestrictedUq.comul_F_one`, `RestrictedUq.antipode_E_one`,
  `RestrictedUq.antipode_F_one`, and `RestrictedUq.counit_kBinomial`: the counit sends
  `[K_i; c choose t]` to the Gaussian binomial coefficient `[c choose t]` at `ζ ^ d i`.
* `RestrictedUq.antipode_antipode_eq_conj`, `RestrictedUq.isPivotalElem_K`: the square of the
  antipode is the conjugation by `K_μ` for every `μ` with `(μ, α_i) = (α_i, α_i)` for all `i`,
  such as `μ = 2ρ`; so `K_μ` is then a pivotal element.
-/

namespace QuantumGroup

open scoped TensorProduct

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section KBinom

variable {k : Type*} [Field k]

/-- In the ground field, with `K = K' = 1`, the binomial element `[K; c choose t]` is the
Gaussian binomial coefficient `[c choose t]` with integer upper argument, when `v` is not a root
of unity. -/
theorem kBinom_one_one {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (c : ℤ) (t : ℕ) :
    kBinom v (1 : k) 1 c t = qBinomialInt v c t := by
  have h := KBinomial.kBinom_smul_eq (K := (1 : k)) (K' := (1 : k)) hv (x := (1 : k)) 0
    (by rw [zpow_zero]) (by rw [neg_zero, zpow_zero]) c t
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_one, zero_add, KBinomial.prod_qInt_eq_ite hv] at h
  exact h

end KBinom

/-- Ring homomorphisms carry Gaussian binomial coefficients with integer upper argument to
Gaussian binomial coefficients. -/
theorem map_qBinomialInt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ) (m : ℤ)
    (t : ℕ) : f (qBinomialInt v m t) = qBinomialInt (Units.map (f : R →* S) v) m t := by
  unfold qBinomialInt
  split_ifs
  · rw [map_qBinomial]
  · rw [map_mul, map_pow, map_neg, map_one, map_qBinomial]

/-- The Gaussian binomial coefficient `[0 choose t]` is `1` for `t = 0` and `0` otherwise. -/
theorem qBinomialInt_zero {R : Type*} [CommRing R] (v : Rˣ) (t : ℕ) :
    qBinomialInt v 0 t = if t = 0 then 1 else 0 := by
  rw [qBinomialInt, if_pos le_rfl, Int.toNat_zero]
  rcases t with _ | t
  · rw [qBinomial_zero_right, if_pos rfl]
  · rw [qBinomial_zero_succ, if_neg (Nat.succ_ne_zero t)]

namespace Uq

section DividedPower

variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}

/-- The antipode of a divided power: `S E_i^(n) = (-1)^n q_i^(-n (n - 1)) E_i^(n) K_i^(-n)`. -/
theorem antipode_dividedPower_E (i : I) (n : ℕ) :
    HopfAlgebra.antipode k (dividedPowerB (q ^ C.d i) (E k q R i) n) =
      ((-1 : k) ^ n * (((q ^ C.d i)⁻¹ : kˣ) : k) ^ (n * (n - 1))) •
        (dividedPowerB (q ^ C.d i) (E k q R i) n * K k q R (-R.root i) ^ n) := by
  change (Uq.antipode k q R _).unop = _
  rw [map_dividedPower, Uq.antipode_E, dividedPower_eq_inv_smul, ← MulOpposite.op_pow,
    MulOpposite.unop_smul, MulOpposite.unop_op, neg_pow,
    mul_pow_of_qcomm (q ^ C.d i)⁻¹ (K_neg_root_mul_E i) n, dividedPower_eq_inv_smul]
  have h1 : ∀ z : Uq k q R, (-1 : Uq k q R) ^ n * z = ((-1 : k) ^ n) • z := fun z => by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  rw [mul_smul_comm, h1, smul_mul_assoc, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- The antipode of a divided power: `S F_i^(n) = (-1)^n q_i^(n (n - 1)) K_i^n F_i^(n)`. -/
theorem antipode_dividedPower_F (i : I) (n : ℕ) :
    HopfAlgebra.antipode k (dividedPowerB (q ^ C.d i) (F k q R i) n) =
      ((-1 : k) ^ n * ((q ^ C.d i : kˣ) : k) ^ (n * (n - 1))) •
        (K k q R (R.root i) ^ n * dividedPowerB (q ^ C.d i) (F k q R i) n) := by
  change (Uq.antipode k q R _).unop = _
  rw [map_dividedPower, Uq.antipode_F, dividedPower_eq_inv_smul, ← MulOpposite.op_pow,
    MulOpposite.unop_smul, MulOpposite.unop_op, neg_pow,
    mul_pow_of_qcomm (q ^ C.d i) (F_mul_K_root i) n, dividedPower_eq_inv_smul]
  have h1 : ∀ z : Uq k q R, (-1 : Uq k q R) ^ n * z = ((-1 : k) ^ n) • z := fun z => by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  rw [mul_smul_comm, h1, mul_smul_comm, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

end DividedPower

section Restriction

variable (F : Type*) [Field F] (R : LatticeDatum C Λ)

/-- The antipode of the integral form over `F[X, X⁻¹]` is the restriction of the antipode of
the generic quantum group over `F(X)`. -/
theorem coe_antipode_lusztigForm
    (x : lusztigForm F F R) :
    ((HopfAlgebra.antipode (laurentSubalgebra F F) x :
        lusztigForm F F R) :
        Uq (RatFunc F) (genericParameter F) R) =
      HopfAlgebra.antipode (RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) :=
  rfl

/-- The counit of the integral form over `F[X, X⁻¹]` is the restriction of the counit of the
generic quantum group over `F(X)`. -/
theorem algebraMap_counit_lusztigForm
    (x : lusztigForm F F R) :
    algebraMap (laurentSubalgebra F F) (RatFunc F)
        (Coalgebra.counit (R := laurentSubalgebra F F) x) =
      Coalgebra.counit (R := RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) := by
  have := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
  exact Subalgebra.algebraMap_counitOfFractionRing
    (lusztigForm F F R)
    counit_mem_range_lusztigForm x

/-- The coproduct of the integral form over `F[X, X⁻¹]` is the restriction of the coproduct of
the generic quantum group over `F(X)`: the canonical map from the tensor square of the integral
form over `F[X, X⁻¹]` to the tensor square of the quantum group over `F(X)` carries one to the
other. -/
theorem tensorVal_comul_lusztigForm
    (x : lusztigForm F F R) :
    haveI := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
    (lusztigForm F F R).tensorVal
        (K := RatFunc F)
        (Coalgebra.comul (R := laurentSubalgebra F F) x) =
      Coalgebra.comul (R := RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) := by
  have := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc F)
    (lusztigForm F F R)
  exact Subalgebra.tensorVal_comulOfFractionRing
    (lusztigForm F F R)
    (comul_mem_range_tensorVal_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra F _)
      (val_inv_mem_range_algebraMap_laurentSubalgebra F _)) x

/-- A coproduct in the integral form over `F[X, X⁻¹]` can be read off in the generic quantum
group over `F(X)`: if the coproduct of `x` in `U_q(𝔤) ⊗ U_q(𝔤)` is `∑ i, u i ⊗ v i` with `u i`,
`v i` in the integral form, then this is its coproduct in the integral form. -/
theorem comul_lusztigForm_eq_sum {ι : Type*} (s : Finset ι)
    (u v : ι → lusztigForm F F R)
    (x : lusztigForm F F R)
    (h : Coalgebra.comul (R := RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc F) (genericParameter F) R) ⊗ₜ[RatFunc F]
        (v i : Uq (RatFunc F) (genericParameter F) R)) :
    Coalgebra.comul (R := laurentSubalgebra F F) x =
      ∑ i ∈ s, u i ⊗ₜ[laurentSubalgebra F F] v i := by
  have := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc F)
    (lusztigForm F F R)
  apply (lusztigForm F F R).tensorVal_injective (K := RatFunc F)
  rw [tensorVal_comul_lusztigForm F R, h, map_sum]
  rfl

end Restriction

section FractionField

variable (R₀ F : Type*) [CommRing R₀] [Field F] [Algebra R₀ F] [IsFractionRing R₀ F]
  (B : Type*) [CommRing B] [Algebra R₀ B] [Algebra F B] [IsScalarTower R₀ F B] (ζ : Bˣ)
  (R : LatticeDatum C Λ)

/-- For an element `x` of the integral form over `R₀[X, X⁻¹]` whose counit in the generic
quantum group is the Laurent polynomial `a` over `R₀`, the counit of `x` in the integral form
over `F[X, X⁻¹]`, evaluated at `X = ζ`, is the value of `a` at `X = ζ`. -/
theorem algebraMap_counit_of_fractionRing
    (x : lusztigForm R₀ F R)
    (a : laurentSubalgebra R₀ F)
    (h : Coalgebra.counit (R := RatFunc F) (x : Uq (RatFunc F) (genericParameter F) R) = a) :
    letI : Algebra (laurentSubalgebra R₀ F) B :=
      (adjoinUnitEval (genericParameter F) (transcendental_genericParameter R₀ F)
        ζ).toRingHom.toAlgebra
    letI := fieldSpecializationAlgebra F B ζ
    algebraMap (genericLaurent F) B (Coalgebra.counit (R := genericLaurent F)
        (⟨x.1, lusztigForm_le_of_algebra R₀ F R x.2⟩ :
          lusztigFormOver (genericLaurent F) (genericParameter F) R)) =
      algebraMap (laurentSubalgebra R₀ F) B a := by
  let _ : Algebra (laurentSubalgebra R₀ F) B :=
    (adjoinUnitEval (genericParameter F) (transcendental_genericParameter R₀ F)
      ζ).toRingHom.toAlgebra
  let _ := fieldSpecializationAlgebra F B ζ
  let _ := laurentSubalgebraAlgebra R₀ F
  have htower : IsScalarTower (laurentSubalgebra R₀ F) (genericLaurent F) B :=
    isScalarTower_specialization R₀ F B ζ
  have h1 : Coalgebra.counit (R := genericLaurent F)
      (⟨x.1, lusztigForm_le_of_algebra R₀ F R x.2⟩ :
        lusztigFormOver (genericLaurent F) (genericParameter F) R) =
      algebraMap (laurentSubalgebra R₀ F) (genericLaurent F) a :=
    Subtype.ext (((algebraMap_counit_lusztigForm F R _).trans h).trans
      (Subalgebra.coe_inclusionOfMem _ a).symm)
  rw [h1, ← IsScalarTower.algebraMap_apply]

end FractionField

end Uq

namespace RestrictedUq

variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The antipode of the restricted quantum group on `b ⊗ x`: it is `b ⊗ y` as soon as `y` is the
antipode of `x` in `U_q(𝔤)`. -/
theorem antipode_tmul (b : B)
    (x y : Uq.lusztigForm ℤ ℚ R)
    (h : HopfAlgebra.antipode (RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = y) :
    letI := specializationAlgebra B ζ
    HopfAlgebra.antipode B (A := RestrictedUq R B ζ)
        (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      b ⊗ₜ[laurentSubalgebra ℤ ℚ] y := by
  let _ := specializationAlgebra B ζ
  let _ := fieldSpecializationAlgebra ℚ B ζ
  rw [← rationalEquiv_symm_tmul R B ζ b x, ← rationalEquiv_symm_tmul R B ζ b y]
  refine (HopfAlgebra.antipode_ofAlgEquiv_tmul (rationalEquiv R B ζ).symm b _).trans ?_
  congr 2
  exact Subtype.ext h

/-- The counit of the restricted quantum group on `b ⊗ x`: it is `b` times the value at `X = ζ`
of the counit of `x` in `U_q(𝔤)`, which is a Laurent polynomial `a` with integer
coefficients. -/
theorem counit_tmul (b : B)
    (x : Uq.lusztigForm ℤ ℚ R)
    (a : laurentSubalgebra ℤ ℚ)
    (h : Coalgebra.counit (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = a) :
    letI := specializationAlgebra B ζ
    Coalgebra.counit (R := B) (A := RestrictedUq R B ζ)
        (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      algebraMap (laurentSubalgebra ℤ ℚ) B a * b := by
  let _ := specializationAlgebra B ζ
  let _ := fieldSpecializationAlgebra ℚ B ζ
  rw [← rationalEquiv_symm_tmul R B ζ b x]
  refine (HopfAlgebra.counit_ofAlgEquiv_tmul (rationalEquiv R B ζ).symm b _).trans ?_
  rw [Algebra.smul_def]
  exact congrArg (· * b) (Uq.algebraMap_counit_of_fractionRing ℤ ℚ B ζ R x a h)

/-- The coproduct of the restricted quantum group on `b ⊗ x`: if the coproduct of `x` in
`U_q(𝔤) ⊗ U_q(𝔤)` is `∑ i, u i ⊗ v i` with `u i`, `v i` in the integral form, then the coproduct
of `b ⊗ x` is `∑ i, (b ⊗ u i) ⊗ (1 ⊗ v i)`. -/
theorem comul_tmul {ι : Type*} (s : Finset ι)
    (u v : ι → Uq.lusztigForm ℤ ℚ R)
    (b : B)
    (x : Uq.lusztigForm ℤ ℚ R)
    (h : Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    letI := specializationAlgebra B ζ
    Coalgebra.comul (R := B) (A := RestrictedUq R B ζ)
        (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      ∑ i ∈ s, (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u i : RestrictedUq R B ζ) ⊗ₜ[B]
        ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] v i : RestrictedUq R B ζ) := by
  let _ := specializationAlgebra B ζ
  let _ := fieldSpecializationAlgebra ℚ B ζ
  rw [← rationalEquiv_symm_tmul R B ζ b x]
  refine (HopfAlgebra.comul_ofAlgEquiv_tmul (rationalEquiv R B ζ).symm s
    (fun i => ⟨(u i).1, Uq.lusztigForm_le_of_algebra ℤ ℚ R (u i).2⟩)
    (fun i => ⟨(v i).1, Uq.lusztigForm_le_of_algebra ℤ ℚ R (v i).2⟩)
    (Uq.comul_lusztigForm_eq_sum ℚ R s _ _ _ h) b).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rationalEquiv_symm_tmul R B ζ b (u i), rationalEquiv_symm_tmul R B ζ 1 (v i)]
  rfl

/-! ### Values on the generators -/

/-- `K_μ` is group-like in the restricted quantum group: `Δ K_μ = K_μ ⊗ K_μ`. -/
@[simp]
theorem comul_K (μ : Λ) :
    Coalgebra.comul (R := B) (K R B ζ μ) = K R B ζ μ ⊗ₜ[B] K R B ζ μ := by
  have h := comul_tmul R B ζ {()}
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩)
    (fun _ => ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩) 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
    (by rw [Finset.sum_singleton]; exact Uq.comul_K μ)
  rw [Finset.sum_singleton] at h
  exact h

/-- The counit of the restricted quantum group sends `K_μ` to `1`. -/
@[simp]
theorem counit_K (μ : Λ) : Coalgebra.counit (R := B) (K R B ζ μ) = 1 := by
  have h := counit_tmul R B ζ 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩ 1 (Uq.counit_K μ)
  rw [map_one, mul_one] at h
  exact h

/-- The antipode of the restricted quantum group sends `K_μ` to `K_(-μ)`. -/
@[simp]
theorem antipode_K (μ : Λ) : HopfAlgebra.antipode B (K R B ζ μ) = K R B ζ (-μ) := by
  refine antipode_tmul R B ζ 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-μ), Uq.K_mem_lusztigForm (-μ)⟩ ?_
  change (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R (Uq.K _ _ R μ)).unop = _
  rw [Uq.antipode_K, MulOpposite.unop_op]

/-- The counit of the restricted quantum group kills the divided powers `E_i^(n)`, `n > 0`, and
sends `E_i^(0) = 1` to `1`. -/
theorem counit_E (i : I) (n : ℕ) :
    Coalgebra.counit (R := B) (E R B ζ i n) = if n = 0 then 1 else 0 := by
  have h := counit_tmul R B ζ 1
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

/-- The counit of the restricted quantum group kills the divided powers `F_i^(n)`, `n > 0`, and
sends `F_i^(0) = 1` to `1`. -/
theorem counit_F (i : I) (n : ℕ) :
    Coalgebra.counit (R := B) (F R B ζ i n) = if n = 0 then 1 else 0 := by
  have h := counit_tmul R B ζ 1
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

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` in the restricted quantum group, where `E_i = E_i^(1)`. -/
theorem comul_E_one (i : I) :
    Coalgebra.comul (R := B) (E R B ζ i 1) =
      E R B ζ i 1 ⊗ₜ[B] K R B ζ (R.root i) + 1 ⊗ₜ[B] E R B ζ i 1 := by
  have h := comul_tmul R B ζ Finset.univ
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

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` in the restricted quantum group, where `F_i = F_i^(1)`. -/
theorem comul_F_one (i : I) :
    Coalgebra.comul (R := B) (F R B ζ i 1) =
      F R B ζ i 1 ⊗ₜ[B] 1 + K R B ζ (-R.root i) ⊗ₜ[B] F R B ζ i 1 := by
  have h := comul_tmul R B ζ Finset.univ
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

/-- `S E_i = -E_i K_i⁻¹` in the restricted quantum group, where `E_i = E_i^(1)`. -/
theorem antipode_E_one (i : I) :
    HopfAlgebra.antipode B (E R B ζ i 1) = -(E R B ζ i 1 * K R B ζ (-R.root i)) := by
  let _ := specializationAlgebra B ζ
  refine (antipode_tmul R B ζ 1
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

/-- `S F_i = -K_i F_i` in the restricted quantum group, where `F_i = F_i^(1)`. -/
theorem antipode_F_one (i : I) :
    HopfAlgebra.antipode B (F R B ζ i 1) = -(K R B ζ (R.root i) * F R B ζ i 1) := by
  let _ := specializationAlgebra B ζ
  refine (antipode_tmul R B ζ 1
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

/-- The coproduct of the restricted quantum group on a divided power:
`Δ E_i^(n) = ∑ s, ζ_i ^ (-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)`, with `ζ_i = ζ ^ d_i`. -/
theorem comul_E (i : I) (n : ℕ) :
    Coalgebra.comul (R := B) (E R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (n - s))) •
        (E R B ζ i s ⊗ₜ[B] (K R B ζ (R.root i) ^ s * E R B ζ i (n - s))) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := comul_tmul R B ζ (Finset.range (n + 1))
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

/-- The coproduct of the restricted quantum group on a divided power:
`Δ F_i^(n) = ∑ s, ζ_i ^ (s (n - s)) F_i^(s) K_i^(-(n - s)) ⊗ F_i^(n - s)`, with
`ζ_i = ζ ^ d_i`. -/
theorem comul_F (i : I) (n : ℕ) :
    Coalgebra.comul (R := B) (F R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), (((ζ ^ C.d i : Bˣ) : B) ^ (s * (n - s))) •
        ((F R B ζ i s * K R B ζ (-R.root i) ^ (n - s)) ⊗ₜ[B] F R B ζ i (n - s)) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h := comul_tmul R B ζ (Finset.range (n + 1))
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

/-- The antipode of the restricted quantum group on a divided power:
`S E_i^(n) = (-1)^n ζ_i^(-n (n - 1)) E_i^(n) K_i^(-n)`. -/
theorem antipode_E (i : I) (n : ℕ) :
    HopfAlgebra.antipode B (E R B ζ i n) =
      ((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) •
        (E R B ζ i n * K R B ζ (-R.root i) ^ n) := by
  have h := antipode_tmul R B ζ 1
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

/-- The antipode of the restricted quantum group on a divided power:
`S F_i^(n) = (-1)^n ζ_i^(n (n - 1)) K_i^n F_i^(n)`. -/
theorem antipode_F (i : I) (n : ℕ) :
    HopfAlgebra.antipode B (F R B ζ i n) =
      ((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) •
        (K R B ζ (R.root i) ^ n * F R B ζ i n) := by
  have h := antipode_tmul R B ζ 1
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

/-- The counit of the restricted quantum group sends Lusztig's binomial element
`[K_i; c choose t]` to the Gaussian binomial coefficient `[c choose t]` at `ζ_i = ζ ^ d i`. -/
theorem counit_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    Coalgebra.counit (R := B) (kBinomial R B ζ i c t) = qBinomialInt (ζ ^ C.d i) c t := by
  let _ := specializationAlgebra B ζ
  have hX : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ := Algebra.subset_adjoin (by simp)
  have hX' : (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ := Algebra.subset_adjoin (by simp)
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  have h := counit_tmul R B ζ 1
    ⟨kBinom ((genericParameter ℚ) ^ C.d i) (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c t⟩
    (qBinomialInt (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
      hX hX' ^ C.d i) c t) (by
      change Uq.counit (RatFunc ℚ) (genericParameter ℚ) R _ = _
      rw [map_kBinom, Uq.counit_K, Uq.counit_K, kBinom_one_one hv]
      have h1 := map_qBinomialInt (algebraMap (laurentSubalgebra ℤ ℚ)
        (RatFunc ℚ)) (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
          hX hX' ^ C.d i) c t
      rw [map_pow, map_unitOfMem] at h1
      exact h1.symm)
  rw [mul_one, map_qBinomialInt, map_pow] at h
  have e : Units.map ((algebraMap (laurentSubalgebra ℤ ℚ) B :
      laurentSubalgebra ℤ ℚ →+* B) :
        laurentSubalgebra ℤ ℚ →* B)
      (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ) hX hX') = ζ :=
    map_adjoinUnitEval_unitOfMem (genericParameter ℚ) transcendental_int_ratFunc_X ζ _ _
  rw [e] at h
  exact h

/-- The counit of the restricted quantum group sends `[K_i; 0 choose t]` to `1` for `t = 0` and
to `0` otherwise. -/
theorem counit_kBinomial_zero (i : I) (t : ℕ) :
    Coalgebra.counit (R := B) (kBinomial R B ζ i 0 t) = if t = 0 then 1 else 0 := by
  rw [counit_kBinomial, qBinomialInt_zero]

/-! ### The square of the antipode -/

/-- The generators `K_μ` of the restricted quantum group are group-like. -/
theorem isGroupLikeElem_K (μ : Λ) : IsGroupLikeElem B (K R B ζ μ) where
  counit_eq_one := counit_K R B ζ μ
  comul_eq_tmul_self := comul_K R B ζ μ

/-- The square of the antipode of the restricted quantum group on `b ⊗ x`: it is
`b ⊗ K_μ x K_μ⁻¹`, for every `μ` whose pairing with each simple root `α_i` is
`(α_i, α_i) = 2 d_i`. -/
theorem antipode_antipode_tmul (μ : Λ) (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) (b : B)
    (x : Uq.lusztigForm ℤ ℚ R) :
    letI := specializationAlgebra B ζ
    HopfAlgebra.antipode B (HopfAlgebra.antipode B (A := RestrictedUq R B ζ)
        (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x)) =
      b ⊗ₜ[laurentSubalgebra ℤ ℚ]
        (⟨Uq.K _ _ R μ, Uq.K_mem_lusztigForm μ⟩ * x *
          ⟨Uq.K _ _ R (-μ), Uq.K_mem_lusztigForm _⟩) := by
  have hq := val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hq' := val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  rw [antipode_tmul R B ζ b x ⟨_, Uq.antipode_mem_lusztigForm hq hq' x⟩ rfl]
  exact antipode_tmul R B ζ b ⟨_, Uq.antipode_mem_lusztigForm hq hq' x⟩ _
    (Uq.antipode_antipode_eq_conj μ hμ x.1)

/-- The square of the antipode of the restricted quantum group is the conjugation by `K_μ`,
for every `μ` whose pairing with each simple root `α_i` is `(α_i, α_i) = 2 d_i`; the sum `2ρ`
of the positive roots is such a `μ`. -/
theorem antipode_antipode_eq_conj (μ : Λ) (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ))
    (x : RestrictedUq R B ζ) :
    HopfAlgebra.antipode B (HopfAlgebra.antipode B x) = K R B ζ μ * x * K R B ζ (-μ) := by
  let _ := specializationAlgebra B ζ
  have hzero : HopfAlgebra.antipode B (HopfAlgebra.antipode B (0 : RestrictedUq R B ζ)) =
      K R B ζ μ * 0 * K R B ζ (-μ) := by
    rw [map_zero, map_zero, mul_zero, zero_mul]
  have hadd : ∀ y z : RestrictedUq R B ζ,
      HopfAlgebra.antipode B (HopfAlgebra.antipode B y) = K R B ζ μ * y * K R B ζ (-μ) →
      HopfAlgebra.antipode B (HopfAlgebra.antipode B z) = K R B ζ μ * z * K R B ζ (-μ) →
      HopfAlgebra.antipode B (HopfAlgebra.antipode B (y + z)) =
        K R B ζ μ * (y + z) * K R B ζ (-μ) := by
    intro y z hy hz
    rw [map_add, map_add, hy, hz, mul_add, add_mul]
  refine TensorProduct.induction_on (motive := fun y : RestrictedUq R B ζ =>
    HopfAlgebra.antipode B (HopfAlgebra.antipode B y) = K R B ζ μ * y * K R B ζ (-μ)) x hzero
    (fun b y => ?_) hadd
  refine (antipode_antipode_tmul R B ζ μ hμ b y).trans ?_
  refine Eq.trans ?_ (congrArg (· * K R B ζ (-μ)) ((Algebra.TensorProduct.tmul_mul_tmul
    (R := laurentSubalgebra ℤ ℚ) (1 : B) b
    (⟨Uq.K _ _ R μ, Uq.K_mem_lusztigForm μ⟩ :
      Uq.lusztigForm ℤ ℚ R)
    y).trans (by rw [one_mul])).symm)
  refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul
    (R := laurentSubalgebra ℤ ℚ) b (1 : B) _ _).symm
  rw [mul_one]

/-- For every `μ` whose pairing with each simple root `α_i` is `(α_i, α_i) = 2 d_i`, such as
the sum `2ρ` of the positive roots, `K_μ` is a pivotal element of the restricted quantum group:
it is group-like and its conjugation is the square of the antipode. -/
theorem isPivotalElem_K (μ : Λ) (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) :
    Hopf.IsPivotalElem B (K R B ζ μ) where
  isGroupLikeElem := isGroupLikeElem_K R B ζ μ
  antipode_antipode x := by rw [antipode_antipode_eq_conj R B ζ μ hμ x, antipode_K]

end RestrictedUq

end QuantumGroup
