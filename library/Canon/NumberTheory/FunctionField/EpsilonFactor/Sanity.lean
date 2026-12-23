import Canon.NumberTheory.FunctionField.EpsilonFactor
import Mathlib.FieldTheory.Finite.GaloisField

universe u

open CategoryTheory MonoidalCategory FiniteField

noncomputable section

namespace EpsilonFactorSanity

variable {E K Ω : Type u} [Field E] [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- The zero representation, on `Fin 0 → E`. -/
abbrev zeroRep : FDRep E Gal(Ω/K) := FDRep.of (Representation.trivial E Gal(Ω/K) (Fin 0 → E))

/-- `V` placed in degree `n`, zero elsewhere. -/
def single (V : FDRep E Gal(Ω/K)) (n : ℤ) : CochainComplex (FDRep E Gal(Ω/K)) ℤ where
  X i := if i = n then V else zeroRep
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
lemma single_X_self (V : FDRep E Gal(Ω/K)) (n : ℤ) : (single V n).X n = V := if_pos rfl

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
lemma single_X_ne (V : FDRep E Gal(Ω/K)) {n i : ℤ} (h : i ≠ n) :
    (single V n).X i = zeroRep := if_neg h

lemma trace_lmul (c : E) : LinearMap.trace E E (Algebra.lmul E E c) = c := by
  rw [LinearMap.trace_eq_matrix_trace E (Module.Basis.singleton Unit E)]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

lemma det_neg_lmul (c : E) : LinearMap.det (-(Algebra.lmul E E c)) = -c := by
  have h : -(Algebra.lmul E E c) = (-c) • LinearMap.id := LinearMap.ext fun x => by simp
  rw [h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
lemma trace_tensor_ofCharacter (W : FDRep E Gal(Ω/K)) (ψ : Gal(Ω/K) →* Eˣ) (g : Gal(Ω/K)) :
    LinearMap.trace E _ ((W ⊗ FDRep.ofCharacter ψ).ρ g) = LinearMap.trace E _ (W.ρ g) * ψ g := by
  change LinearMap.trace E _ (TensorProduct.map (W.ρ g) (Algebra.lmul E E (ψ g : E))) = _
  rw [LinearMap.trace_tensorProduct', trace_lmul]

/-- The super-trace sum is unchanged by reindexing parity and degree by `b` together. -/
lemma sum_reindex (T : ZMod 2 → ℤ → E) (b : ℤ) :
    ∑ p : ZMod 2, ((((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) : E) *
        ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) * T (p + b) (i + b) =
      ∑ p : ZMod 2, ((((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) : E) *
        ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) * T p i := by
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (b : ZMod 2))]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.coe_addRight]
  conv_rhs => rw [← finsum_comp_equiv (Equiv.addRight b)
    (f := fun i => ((i.negOnePow : ℤ) : E) * T (p + b) i)]
  simp only [Equiv.coe_addRight, Int.negOnePow_add, uzpow_add, uzpow_intCast, Units.val_mul,
    Int.cast_mul, mul_assoc]
  have hS : ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) * (((b.negOnePow : ℤ) : E) * T (p + b) (i + b)) =
      ((b.negOnePow : ℤ) : E) * ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) * T (p + b) (i + b) := by
    rw [mul_finsum]
    exact finsum_congr fun i => mul_left_comm _ _ _
  rw [hS]
  have hu : ((b.negOnePow : ℤ) : E) * ((((-1 : ℤˣ) ^ b : ℤˣ) : ℤ) : E) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, show ((-1 : ℤˣ) ^ b) = b.negOnePow from rfl,
      Int.units_mul_self]
    simp
  linear_combination (-(((((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) : E) *
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) * T (p + b) (i + b))) * hu

/-- On the line `E(ψ)`, `[E(ψ)] = ψ(φ)⁻¹`, `φ` the arithmetic Frobenius `x ↦ x^q`.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem geomFrobeniusTrace_ofCharacter (ψ : Gal(Ω/K) →* Eˣ) :
    Representation.geomFrobeniusTrace (FDRep.ofCharacter ψ).ρ =
      ((ψ (frobeniusAlgEquivOfAlgebraic K Ω) : E))⁻¹ := by
  change LinearMap.trace E E (Algebra.lmul E E (ψ (geomFrobenius K Ω) : E)) = _
  rw [trace_lmul, geomFrobenius, map_inv, Units.val_inv_eq_inv_val]

/-- On the trivial representation `Eⁿ`, `[Eⁿ] = n`.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem geomFrobeniusTrace_trivial (n : ℕ) :
    (Representation.trivial E Gal(Ω/K) (Fin n → E)).geomFrobeniusTrace = n := by
  change LinearMap.trace E (Fin n → E) 1 = n
  simp

/-- `[Π^b V[b]] = [V]`: the parity shift cancels the sign of the shift.
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
theorem superTrace_superShift (b : ℤ)
    (V : GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ)) :
    superTrace (superShift b V) = superTrace V :=
  sum_reindex (fun p i => Representation.geomFrobeniusTrace ((V p).X i).ρ) b

/-- (2.6): `[V⟨b⟩] = χ(F)^b [V]`, i.e. `q^{-b/2}[V]`, with no sign.
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
theorem superTrace_superTwist (χ : HalfTateCharacter E K Ω) (b : ℤ)
    (V : GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ)) :
    superTrace (superTwist χ b V) =
      (χ.toMonoidHom (geomFrobenius K Ω) : E) ^ b * superTrace V := by
  have key (W : CochainComplex (FDRep E Gal(Ω/K)) ℤ) (i : ℤ) :
      LinearMap.trace E _ ((((Functor.mapHomologicalComplex
        (tensorRight (FDRep.ofCharacter (χ.toMonoidHom ^ b))) (ComplexShape.up ℤ)).obj W).X i).ρ
          (geomFrobenius K Ω)) =
        LinearMap.trace E _ ((W.X i).ρ (geomFrobenius K Ω)) *
          (χ.toMonoidHom (geomFrobenius K Ω) : E) ^ b := by
    rw [← Units.val_zpow_eq_zpow_val, ← MonoidHom.zpow_apply]
    exact trace_tensor_ofCharacter (W.X i) _ _
  have h : superTrace (superTwist χ b V) = superTrace (superShift b V) *
      (χ.toMonoidHom (geomFrobenius K Ω) : E) ^ b := by
    simp only [superTrace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_rhs => rw [mul_assoc, finsum_mul]
    congr 1
    refine finsum_congr fun i => ?_
    rw [mul_assoc]
    congr 1
    exact key (superShift b V p) i
  rw [h, superTrace_superShift, mul_comm]

/-- `[V⟨2⟩] = q⁻¹ [V]`.
Catalogue: rt-not-sign-free-twist-notation-v-b. -/
theorem superTrace_superTwist_two (χ : HalfTateCharacter E K Ω)
    (V : GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ)) :
    superTrace (superTwist χ 2 V) = (Fintype.card K : E)⁻¹ * superTrace V := by
  rw [superTrace_superTwist, zpow_ofNat, χ.sq_geomFrobenius]

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- `χ(V[-n]) = (-1)^n dim V`.
Catalogue: rt-def-euler-characteristic. -/
theorem eulerChar_single (V : FDRep E Gal(Ω/K)) (n : ℤ) :
    FDRep.eulerChar (single V n) = n.negOnePow * Module.finrank E V := by
  rw [FDRep.eulerChar, GradedObject.eulerChar, finsum_eq_single _ n fun i hi => ?_]
  · rw [single_X_self]; rfl
  · rw [single_X_ne V hi]
    change _ * (Module.finrank E (Fin 0 → E) : ℤ) = 0
    simp

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- `χ(V[-n]) + χ(V[-n-1]) = 0`: the signs alternate with the degree.
Catalogue: rt-def-euler-characteristic. -/
theorem eulerChar_single_succ_add (V : FDRep E Gal(Ω/K)) (n : ℤ) :
    FDRep.eulerChar (single V n) + FDRep.eulerChar (single V (n + 1)) = 0 := by
  rw [eulerChar_single, eulerChar_single, Int.negOnePow_succ, Units.val_neg, neg_mul,
    add_neg_cancel]

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- `a` of a line in degree `1` is `1`.
Catalogue: rt-def-epsilon-factor-conductor-galois-representation. -/
theorem conductor_single_one (ψ : Gal(Ω/K) →* Eˣ) :
    conductor (single (FDRep.ofCharacter ψ) 1) = 1 := by
  rw [conductor, eulerChar_single]
  change -(((1 : ℤ).negOnePow : ℤ) * (Module.finrank E E : ℤ)) = 1
  simp

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- `a` of a line in degree `0` is `-1`.
Catalogue: rt-def-epsilon-factor-conductor-galois-representation. -/
theorem conductor_single_zero (ψ : Gal(Ω/K) →* Eˣ) :
    conductor (single (FDRep.ofCharacter ψ) 0) = -1 := by
  rw [conductor, eulerChar_single]
  change -(((0 : ℤ).negOnePow : ℤ) * (Module.finrank E E : ℤ)) = -1
  simp

/-- `ε(V[-n]) = det(-F | V)^{-(-1)^n}` for `V` placed in degree `n`.
Catalogue: rt-def-epsilon-factor-conductor-galois-representation. -/
theorem epsilonFactor_single (V : FDRep E Gal(Ω/K)) (n : ℤ) :
    epsilonFactor (single V n) =
      (LinearMap.det (-V.ρ (geomFrobenius K Ω)) ^ (n.negOnePow : ℤ))⁻¹ := by
  rw [epsilonFactor, finprod_eq_single _ n fun i hi => ?_]
  · rw [single_X_self]
  · rw [single_X_ne V hi, LinearMap.det_eq_one_of_subsingleton, one_zpow]

/-- `ε` of a line `E(ψ)` in degree `0` is `det(-F)⁻¹ = -ψ(F)⁻¹`.
Catalogue: rt-def-epsilon-factor-conductor-galois-representation. -/
theorem epsilonFactor_single_zero (ψ : Gal(Ω/K) →* Eˣ) :
    epsilonFactor (single (FDRep.ofCharacter ψ) 0) = -((ψ (geomFrobenius K Ω) : E))⁻¹ := by
  rw [epsilonFactor_single]
  change (LinearMap.det (-(Algebra.lmul E E (ψ (geomFrobenius K Ω) : E))) ^ (1 : ℤ))⁻¹ = _
  rw [det_neg_lmul, zpow_one, inv_neg]

/-- `ε` of a line `E(ψ)` in degree `1` is `det(-F) = -ψ(F)`.
Catalogue: rt-def-epsilon-factor-conductor-galois-representation. -/
theorem epsilonFactor_single_one (ψ : Gal(Ω/K) →* Eˣ) :
    epsilonFactor (single (FDRep.ofCharacter ψ) 1) = -(ψ (geomFrobenius K Ω) : E) := by
  rw [epsilonFactor_single]
  change (LinearMap.det (-(Algebra.lmul E E (ψ (geomFrobenius K Ω) : E))) ^ (-1 : ℤ))⁻¹ = _
  rw [det_neg_lmul, zpow_neg_one, inv_inv]

end EpsilonFactorSanity

namespace EpsilonFactorSanity

open FunctionField

variable {P : Type*} [CommGroup P]

/-- `ξ^norm(0, χ) = χ(B)^{-1/2} q^{(1-g)/2} ξ(0, χ)`.
Catalogue: rt-not-normalized-completed-l-function-norm. -/
theorem normalizedCompletedLFunction_zero (q g : ℕ) (θ : P) (ξ : (P →* ℂˣ) → ℂ → ℂ)
    (χ : P →* ℂˣ) :
    normalizedCompletedLFunction q g θ ξ χ 0 =
      (χ θ : ℂ)⁻¹ * (q : ℂ) ^ ((1 - (g : ℂ)) / 2) * ξ χ 0 := by
  rw [normalizedCompletedLFunction]
  congr 3
  ring

/-- `ξ^norm(1, χ) = χ(B)^{-1/2} q^{(g-1)/2} ξ(1, χ)`.
Catalogue: rt-not-normalized-completed-l-function-norm. -/
theorem normalizedCompletedLFunction_one (q g : ℕ) (θ : P) (ξ : (P →* ℂˣ) → ℂ → ℂ)
    (χ : P →* ℂˣ) :
    normalizedCompletedLFunction q g θ ξ χ 1 =
      (χ θ : ℂ)⁻¹ * (q : ℂ) ^ (((g : ℂ) - 1) / 2) * ξ χ 1 := by
  rw [normalizedCompletedLFunction]
  congr 3
  ring

/-- `ξ^norm(χ'') = ξ^norm(χ)` for `χ'' = |·|χ⁻¹`, given the functional equation
`ξ(0, χ) = χ(B) q^{g-1} ξ(1, χ⁻¹)`, `ξ(s, |·|χ) = ξ(s + 1, χ)` and `|θ| = q^{1-g}`.
Catalogue: rt-not-normalized-completed-l-function-norm. -/
theorem normalizedCompletedLFunction_dual (q g : ℕ) (hq : q ≠ 0) (θ : P)
    (ξ : (P →* ℂˣ) → ℂ → ℂ) (nrm : P →* ℂˣ)
    (hnrm : (nrm θ : ℂ) = ((q : ℂ) ^ ((g : ℤ) - 1))⁻¹)
    (hshift : ∀ χ s, ξ (nrm * χ) s = ξ χ (s + 1))
    (hfe : ∀ χ : P →* ℂˣ, ξ χ 0 = (χ (θ ^ 2) : ℂ) * (q : ℂ) ^ ((g : ℤ) - 1) * ξ χ⁻¹ 1)
    (χ : P →* ℂˣ) :
    normalizedCompletedLFunction q g θ ξ (nrm * χ⁻¹) 0 =
      normalizedCompletedLFunction q g θ ξ χ 0 := by
  simp only [normalizedCompletedLFunction, hshift, zero_add, hfe χ, MonoidHom.mul_apply,
    MonoidHom.inv_apply, map_pow, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, hnrm]
  have hχ : (χ θ : ℂ) ≠ 0 := Units.ne_zero _
  have hQ : (q : ℂ) ^ ((g : ℤ) - 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hq)
  field_simp

end EpsilonFactorSanity

namespace EpsilonFactorSanity

open Polynomial

variable (K Ω : Type) [Field K] [Fintype K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- `Gal(Ω/K)` is commutative for `Ω` algebraic over the finite field `K`. -/
theorem gal_mul_comm (σ τ : Gal(Ω/K)) : σ * τ = τ * σ := by
  ext x
  let L := IntermediateField.adjoin K {x}
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite K
  let x' : L := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have key (ρ : Gal(Ω/K)) (y : L) : ρ (y : Ω) = ((ρ.restrictNormal L y : L) : Ω) :=
    (AlgEquiv.restrictNormal_commutes ρ L y).symm
  let : CommGroup Gal(L/K) := IsCyclic.commGroup
  have hc : σ.restrictNormal L * τ.restrictNormal L = τ.restrictNormal L * σ.restrictNormal L :=
    mul_comm _ _
  change σ (τ (x' : Ω)) = τ (σ (x' : Ω))
  rw [key τ, key σ, key σ, key τ]
  exact congrArg (fun e : Gal(L/K) => ((e x' : L) : Ω)) hc

/-- `Gal(Ω/K)` as a commutative group. -/
abbrev galCommGroup : CommGroup Gal(Ω/K) :=
  { (inferInstance : Group Gal(Ω/K)) with mul_comm := gal_mul_comm K Ω }

/-- The geometric Frobenius has infinite order when `Ω` is infinite. -/
theorem geomFrobenius_zpow_injective [Infinite Ω] :
    Function.Injective fun n : ℤ => geomFrobenius K Ω ^ n := by
  rw [injective_zpow_iff_not_isOfFinOrder, geomFrobenius, isOfFinOrder_inv_iff,
    isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  set P : Polynomial Ω := X ^ Fintype.card K ^ n - X
  have hP : P ≠ 0 := X_pow_card_pow_sub_X_ne_zero Ω hn.ne' hq
  have hmem (y : Ω) : y ∈ (P.roots.toFinset : Set Ω) := by
    have hy := congrArg (fun e : Gal(Ω/K) => e y) h
    simp only [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate,
      AlgEquiv.one_apply] at hy
    simp [P, mem_roots hP, hy]
  have : Finite Ω := Set.finite_univ_iff.mp (P.roots.toFinset.finite_toSet.subset fun y _ => hmem y)
  exact _root_.not_finite Ω

/-- `x ↦ xⁿ` is onto `ℂˣ` for `n ≠ 0`. -/
theorem units_complex_pow_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective fun z : ℂˣ => z ^ n := by
  intro z
  have hr := Complex.cpow_nat_inv_pow (z : ℂ) hn
  have hw : (z : ℂ) ^ ((n : ℂ)⁻¹) ≠ 0 := fun h => by
    rw [h, zero_pow hn] at hr
    exact z.ne_zero hr.symm
  exact ⟨Units.mk0 _ hw, Units.ext (by simpa using hr)⟩

/-- `ℂˣ` is divisible. -/
instance : DivisibleBy (Additive ℂˣ) ℤ :=
  letI : RootableBy ℂˣ ℕ := rootableByOfPowLeftSurj _ _ fun hn => units_complex_pow_surjective hn
  letI : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat ℂˣ
  divisibleByOfSMulRightSurj _ _ fun hn => RootableBy.surjective_pow ℂˣ ℤ hn

/-- `q^{-1/2}`, the value of the half Tate twist on the geometric Frobenius. -/
def invSqrtCard : ℂˣ :=
  Units.mk0 ((Real.sqrt (Fintype.card K) : ℂ))⁻¹
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by
      exact_mod_cast Fintype.card_pos))))

theorem invSqrtCard_sq : ((invSqrtCard K : ℂˣ) : ℂ) ^ 2 = (Fintype.card K : ℂ)⁻¹ := by
  rw [invSqrtCard, Units.val_mk0, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The existence of a character of `Gal(Ω/K)` with `F ↦ q^{-1/2}`. -/
theorem exists_halfTate [Infinite Ω] :
    ∃ χ : Gal(Ω/K) →* ℂˣ, χ (geomFrobenius K Ω) = invSqrtCard K := by
  let := galCommGroup K Ω
  let f : ℤ →+ Additive Gal(Ω/K) := zmultiplesHom _ (Additive.ofMul (geomFrobenius K Ω))
  have hf : Function.Injective f := fun m n hmn =>
    geomFrobenius_zpow_injective K Ω (by simpa [f] using congrArg Additive.toMul hmn)
  let g : ℤ →+ Additive ℂˣ := zmultiplesHom _ (Additive.ofMul (invSqrtCard K))
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom f hf g
  refine ⟨MonoidHom.toAdditive.symm h, ?_⟩
  have := DFunLike.congr_fun hh 1
  simpa [f, g] using congrArg Additive.toMul this

/-- The half Tate twist `Q̄_ℓ(1/2)` over `K = F_q`, with coefficients `ℂ ≅ Q̄_ℓ`: the unramified
character of `Gal(Ω/K)` sending the geometric Frobenius `F` to `q^{-1/2} = 1/√q`. -/
def halfTateCharacter [Infinite Ω] : HalfTateCharacter ℂ K Ω where
  toMonoidHom := (exists_halfTate K Ω).choose
  sq_geomFrobenius := by rw [(exists_halfTate K Ω).choose_spec, invSqrtCard_sq]

/-- The half Tate twist `Q̄_ℓ(1/2)` of `Gal(F̄₂/F₂)` (coefficients `ℂ ≅ Q̄_ℓ`): the character
with `χ(F) = 2^{-1/2}`, `F` the geometric Frobenius, so `χ(F)² = 1/2 = q⁻¹`. -/
def halfTateCharacterF2 : HalfTateCharacter ℂ (ZMod 2) (AlgebraicClosure (ZMod 2)) :=
  halfTateCharacter (ZMod 2) (AlgebraicClosure (ZMod 2))

end EpsilonFactorSanity

