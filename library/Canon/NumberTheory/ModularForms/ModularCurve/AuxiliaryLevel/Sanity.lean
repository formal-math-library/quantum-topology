import Canon.NumberTheory.ModularForms.ModularCurve.AuxiliaryLevel
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ZMod

open Matrix OnePoint CongruenceSubgroup ExtendedUpperHalfPlane Polynomial NumberField
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace ModularForms.AuxiliaryLevelSanity

/-- `(2 1; 7 4) ∈ SL(2, ℤ)`: in `Γ₀(7)`, lower-right entry `4 ∈ H`, upper-left `2 ≢ 1 mod 7`. -/
def gA : SL(2, ℤ) := ⟨!![2, 1; 7, 4], by rw [det_fin_two_of]; norm_num⟩

/-- `(5 2; 7 3) ∈ SL(2, ℤ)`: in `Γ₀(7)`, lower-right entry `3 ∉ H`. -/
def gB : SL(2, ℤ) := ⟨!![5, 2; 7, 3], by rw [det_fin_two_of]; norm_num⟩

/-- `(1 0; 5 1) ∈ SL(2, ℤ)`. -/
def gC : SL(2, ℤ) := ⟨!![1, 0; 5, 1], by rw [det_fin_two_of]; norm_num⟩

lemma level_three_one : TaylorWiles.level 3 1 True ∅ = 1 := by decide

lemma auxModulus_three_seven : TaylorWiles.auxModulus 3 {7} = 7 := by decide

/-- The powers `3^(3^n)` in `ZMod 7` are `3` or `6`, never `1`. -/
lemma three_pow_three_pow (n : ℕ) : (3 : ZMod 7) ^ 3 ^ n = 3 ∨ (3 : ZMod 7) ^ 3 ^ n = 6 := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Every prime number has a prime of `𝓞 ℚ̄` above it. -/
lemma exists_prime_over (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  have hle : Ideal.comap (algebraMap ℤ (𝓞 (AlgebraicClosure ℚ))) ⊥ ≤ Ideal.span {(p : ℤ)} := by
    change RingHom.ker _ ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).1
      (FaithfulSMul.algebraMap_injective ℤ (𝓞 (AlgebraicClosure ℚ)))]
    exact bot_le
  obtain ⟨Q, -, hQ, hQp⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(p : ℤ)}) ⊥ hle
  exact ⟨Q, hQ, hQp⟩

/-- The trivial representation is unramified at every prime. -/
lemma isUnramifiedAt_one {k : Type*} [Field k] [TopologicalSpace k] {p : ℕ} (hp : p.Prime) :
    (1 : GaloisRepresentation k 2).IsUnramifiedAt p := by
  obtain ⟨P, hPp, hP⟩ := exists_prime_over p hp
  exact ⟨hp, P, hPp, hP, fun _ _ => rfl⟩

/-- Degenerate `Σ = ∅`: `N_∅ = ℓ N(ρ̄)` if `ρ̄` is not good, `N_∅ = N(ρ̄)` if it is.
Catalogue: nt-con-the-level-n-and-group-0-n-attached-to-a-set-of-primes. -/
theorem level_empty : TaylorWiles.level 3 5 False ∅ = 15 ∧ TaylorWiles.level 3 5 True ∅ = 5 := by
  decide

/-- `ℓ ∈ Σ` forces `δ = 1` even for good `ρ̄`, and `ℓ` is not squared: `N_{3} = 3 · 5`.
Catalogue: nt-con-the-level-n-and-group-0-n-attached-to-a-set-of-primes. -/
theorem level_ell_mem : TaylorWiles.level 3 5 True {3} = 15 := by decide

/-- `ℓ = 3`, `N(ρ̄) = 1`, `Σ = {3, 7}`: `N_Σ = 3 · 7² = 147`.
Catalogue: nt-con-the-level-n-and-group-0-n-attached-to-a-set-of-primes. -/
theorem level_test : TaylorWiles.level 3 1 True {3, 7} = 147 := by decide

/-- `(1 0; 5 1) ∈ Γ₀(N_∅)` for good `ρ̄` (`N_∅ = 5`) but not for bad `ρ̄` (`N_∅ = 15`).
Catalogue: nt-con-the-level-n-and-group-0-n-attached-to-a-set-of-primes. -/
theorem gamma0Level_mem :
    gC ∈ TaylorWiles.gamma0Level 3 5 True ∅ ∧ gC ∉ TaylorWiles.gamma0Level 3 5 False ∅ := by
  rw [TaylorWiles.gamma0Level, TaylorWiles.gamma0Level, (level_empty).1, (level_empty).2,
    Gamma0_mem, Gamma0_mem, show gC 1 0 = 5 from rfl]
  decide

/-- Characterisation on a diagonal `g = diag(α, β)`: (4.2.2) holds at `p` iff `β ≠ pα` and
`α ≠ pβ`, i.e. `α/β ≠ p^{±1}`.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
theorem isAdmissibleFrobenius_diagonal {k : Type*} [Field k] (p : ℕ) (α β : k)
    (g : GL (Fin 2) k) (hg : (g : Matrix (Fin 2) (Fin 2) k) = !![α, 0; 0, β]) :
    TaylorWiles.IsAdmissibleFrobenius p g ↔ β ≠ p * α ∧ α ≠ p * β := by
  have key : (p : k) * (α + β) ^ 2 - ((p : k) + 1) ^ 2 * (α * β - 0 * 0) =
      ((p : k) * α - β) * (α - p * β) := by ring
  rw [TaylorWiles.IsAdmissibleFrobenius, hg, trace_fin_two_of, det_fin_two_of, Ne,
    ← sub_eq_zero, key, mul_eq_zero, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by rw [h]; ring), fun h => h2 (by rw [h]; ring)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by linear_combination -h), fun h => h2 (by linear_combination h)⟩

/-- `Q = {q ∈ Σ : q ≡ 1 mod ℓ}`; for `ℓ = 3`, `Σ = {5, 7, 13}`, `Q = {7, 13}`.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
theorem auxPrimes_test : TaylorWiles.auxPrimes 3 {5, 7, 13} = {7, 13} := by decide

/-- Non-instance: `Σ` may not contain `ℓ`, nor a non-prime.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
theorem not_isAdmissible {k : Type*} [Field k] [TopologicalSpace k]
    (ρ : GaloisRepresentation k 2) :
    ¬ TaylorWiles.IsAdmissible 3 {3} ρ ∧ ¬ TaylorWiles.IsAdmissible 3 {4} ρ := by
  refine ⟨fun h => (h 3 (by simp)).1 rfl, fun h => ?_⟩
  exact (by decide : ¬ (4 : ℕ).Prime) (h 4 (by simp)).2.1.1

/-- Instance: for the trivial `ρ̄ : G_ℚ → GL₂(𝔽₃)`, `Σ = {5}` is admissible (`5 ≢ 1 mod 3`:
the eigenvalues `1, 1` lie in `𝔽₃` and `5 · 2² ≠ 6² · 1` in `𝔽₃`).
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
theorem isAdmissible_trivial :
    TaylorWiles.IsAdmissible 3 {5} (1 : GaloisRepresentation (ZMod 3) 2) := by
  intro p hp
  rw [Finset.mem_singleton] at hp
  subst hp
  refine ⟨by decide, isUnramifiedAt_one Nat.prime_five, fun _ _ _ _ _ => ⟨?_, ?_⟩⟩
  · show (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).charpoly.Splits
    rw [charpoly_one, ← C_1]
    exact (Splits.X_sub_C 1).pow _
  show (5 : ZMod 3) * (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) ^ 2 ≠
    ((5 : ZMod 3) + 1) ^ 2 * Matrix.det (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
  rw [trace_one, det_one, Fintype.card_fin]
  decide

/-- The eigenvalues must lie in `k`: `g = (0 1; 2 0)` over `𝔽₃` satisfies (4.2.2) at `p = 7`
(`7 · 0² ≠ 8² · (−2)`), but its characteristic polynomial `X² + 1` has no root in `𝔽₃`, so the
splitting clause of `IsAdmissible` fails at any Frobenius with image `g`.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
theorem isAdmissibleFrobenius_not_splits (g : GL (Fin 2) (ZMod 3))
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![0, 1; 2, 0]) :
    TaylorWiles.IsAdmissibleFrobenius 7 g ∧
      ¬ (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).charpoly.Splits := by
  refine ⟨?_, fun h => ?_⟩
  · rw [TaylorWiles.IsAdmissibleFrobenius, hg, trace_fin_two_of, det_fin_two_of]
    decide
  have hdeg : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).charpoly.degree ≠ 0 := by
    rw [charpoly_degree_eq_dim, Fintype.card_fin]; decide
  have hr := eval_rootOfSplits h hdeg
  generalize rootOfSplits h hdeg = r at hr
  rw [charpoly_fin_two, hg, trace_fin_two_of, det_fin_two_of] at hr
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hr
  revert r
  decide

namespace Frobenius

open IntermediateField
open scoped Pointwise

/-- `ℚ̄`. -/
abbrev Qb := AlgebraicClosure ℚ

/-- `G_ℚ = Gal(ℚ̄/ℚ)`, for the `ℚ`-algebra structure found by instance search. -/
abbrev G := Qb ≃ₐ[ℚ] Qb

/-- `B = 𝓞 ℚ̄`, the integral closure of `ℤ` in `ℚ̄`. -/
abbrev B := 𝓞 Qb

/-- The two `ℚ`-algebra structures on `ℚ̄` agree. -/
theorem algebra_eq :
    (DivisionRing.toRatAlgebra : Algebra ℚ Qb) = AlgebraicClosure.instAlgebra ℚ :=
  Algebra.algebra_ext _ _ fun r => (eq_ratCast (algebraMap ℚ Qb) r).trans
    (eq_ratCast (@algebraMap ℚ Qb _ _ (AlgebraicClosure.instAlgebra ℚ)) r).symm

/-- `ℚ̄/ℚ` is algebraic. -/
theorem isAlgebraic : Algebra.IsAlgebraic ℚ Qb := by
  rw [algebra_eq]; exact AlgebraicClosure.isAlgebraic ℚ

attribute [local instance] isAlgebraic

/-- `ℚ̄` is an algebraic closure of `ℚ`. -/
theorem isAlgClosure : IsAlgClosure ℚ Qb := ⟨inferInstance, inferInstance⟩

attribute [local instance] isAlgClosure

/-- `ℚ̄/ℚ` is Galois. -/
theorem isGalois : IsGalois ℚ Qb := isGalois_iff.2
  ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, IsAlgClosure.normal ℚ Qb⟩

/-- The discrete topology on `B`. -/
abbrev topB : TopologicalSpace B := ⊥

attribute [local instance] isGalois topB

/-- `B` is discrete. -/
theorem discreteB : DiscreteTopology B := ⟨rfl⟩

attribute [local instance] discreteB

/-- `G_ℚ` acts continuously on the discrete ring `B`: stabilisers are open. -/
theorem continuousSMul : ContinuousSMul G B := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro b
  refine Subgroup.isOpen_mono ?_ (stabilizer_isOpen_of_isIntegral (K := ℚ) (b : Qb))
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  exact Subtype.ext hg

/-- `B^{G_ℚ} = ℤ`. -/
theorem isInvariant : Algebra.IsInvariant ℤ B G := by
  refine ⟨fun b hb => ?_⟩
  have h : (b : Qb) ∈ (⊥ : IntermediateField ℚ Qb) :=
    (InfiniteGalois.mem_bot_iff_fixed _).2 fun f => congrArg Subtype.val (hb f)
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 h
  have hqi : IsIntegral ℤ q := by
    have : IsIntegral ℤ (algebraMap ℚ Qb q) := hq ▸ b.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ Qb)
      (algebraMap ℚ Qb).injective).1 this
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqi
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [← hq, algebraMap_int_eq, eq_intCast]
  simp

/-- `7` is prime. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

attribute [local instance] continuousSMul isInvariant fact_prime_seven

/-- The prime `7ℤ`. -/
abbrev P7 : Ideal ℤ := Ideal.span {((7 : ℕ) : ℤ)}

/-- `7ℤ` is maximal. -/
theorem isMaximal_P7 : P7.IsMaximal := Int.ideal_span_isMaximal_of_prime 7

/-- `ℤ/7ℤ` is finite. -/
theorem finite_P7 : Finite (ℤ ⧸ P7) := .of_equiv _ (Int.quotientSpanNatEquivZMod 7).symm.toEquiv

attribute [local instance] isMaximal_P7 Ideal.Quotient.field finite_P7

/-- A Frobenius of `G_ℚ` at a maximal ideal `Q` of `B` over `7`, from the surjectivity of the
stabiliser of `Q` onto `Aut((B/Q)/𝔽₇)` (Mathlib, profinite version). -/
theorem exists_frob (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver P7] :
    ∃ σ : G, σ ∈ MulAction.stabilizer G Q ∧ ∀ b : B, σ • b - b ^ 7 ∈ Q := by
  have h7 : ((7 : ℕ) : B ⧸ Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    have : ((7 : ℕ) : ℤ) ∈ Q.under ℤ := by
      rw [← Ideal.over_def Q P7]; exact Ideal.subset_span rfl
    simpa using this
  have : CharP (B ⧸ Q) 7 := (CharP.charP_iff_prime_eq_zero (by decide)).2 h7
  have : ExpChar (B ⧸ Q) 7 := .prime (by decide)
  have : PerfectField (B ⧸ Q) := Algebra.IsAlgebraic.perfectField (ℤ ⧸ P7)
  let l : (B ⧸ Q) ≃ₐ[ℤ ⧸ P7] B ⧸ Q :=
    { __ := frobeniusEquiv (B ⧸ Q) 7,
      commutes' r := by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective r
        rw [eq_intCast, map_intCast]
        exact map_intCast (frobenius (B ⧸ Q) 7) n }
  obtain ⟨⟨σ, hσs⟩, hσ⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P7 Q l
  refine ⟨σ, hσs, fun b => ?_⟩
  rw [← Ideal.Quotient.eq]
  have := DFunLike.congr_fun hσ (Ideal.Quotient.mk Q b)
  rw [Ideal.Quotient.stabilizerHom_apply] at this
  change Ideal.Quotient.mk Q (σ • b) = _ at this
  rw [this, map_pow]
  rfl

/-- Characterisation 3 at `p = 7`: there are a prime `P` of `𝓞 ℚ̄` over `7` and an arithmetic
Frobenius `σ ∈ G_ℚ` at `P` (Mathlib's `IsArithFrobAt`).
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
theorem exists_isArithFrobAt_seven :
    ∃ (P : Ideal (𝓞 (AlgebraicClosure ℚ))) (σ : Gal(AlgebraicClosure ℚ/ℚ)), P.IsPrime ∧
      P.under ℤ = Ideal.span {((7 : ℕ) : ℤ)} ∧ IsArithFrobAt ℤ σ P := by
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) P7
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ B)];
        exact bot_le)
  have : Q.LiesOver P7 := ⟨hQ.symm⟩
  obtain ⟨σ, -, hσ⟩ := exists_frob Q
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = 7 := by
    rw [← Ideal.over_def Q P7, Nat.card_congr (Int.quotientSpanNatEquivZMod 7).toEquiv,
      Nat.card_zmod]
  refine ⟨Q, σ, hQm.isPrime, (Ideal.over_def Q P7).symm, fun x => ?_⟩
  rw [hcard]
  exact hσ x

/-- Non-instance reached only through a Frobenius: for the trivial `ρ̄ : G_ℚ → GL₂(𝔽₃)`,
`Σ = {7}` is not admissible, since `7 ≡ 1 mod 3` gives `α/β = 1 = 7` in `𝔽₃`.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
theorem not_isAdmissible_seven :
    ¬ TaylorWiles.IsAdmissible 3 {7} (1 : GaloisRepresentation (ZMod 3) 2) := by
  intro h
  obtain ⟨P, σ, hP, hP7, hσ⟩ := exists_isArithFrobAt_seven
  have := ((h 7 (by simp)).2.2 P σ hP hP7 hσ).2
  apply this
  show ((7 : ℕ) : ZMod 3) * (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) ^ 2 =
    (((7 : ℕ) : ZMod 3) + 1) ^ 2 * Matrix.det (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
  rw [Matrix.trace_one, Matrix.det_one, Fintype.card_fin]
  decide

end Frobenius

/-- `ℓ = 3`, `Σ = {5, 7}`: `Q = {7}`, `M = 5² · 7 = 175`.
Catalogue: nt-con-the-group-0-n-1-m-for-the-twisted-variant. -/
theorem auxModulus_test : TaylorWiles.auxModulus 3 {5, 7} = 175 := by decide

/-- Degenerate `Σ = ∅`: `M = 1` and `Γ = Γ₀(N_∅)`.
Catalogue: nt-con-the-group-0-n-1-m-for-the-twisted-variant. -/
theorem gammaTwisted_empty (ℓ N : ℕ) (good : Prop) [Decidable good] :
    TaylorWiles.gammaTwisted ℓ N good ∅ = Gamma0 (TaylorWiles.level ℓ N good ∅) := by
  have hM : TaylorWiles.auxModulus ℓ ∅ = 1 := by
    simp [TaylorWiles.auxModulus, TaylorWiles.auxPrimes]
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
  rw [TaylorWiles.gammaTwisted, Gamma1Gamma0, hM]
  exact inf_eq_right.mpr fun γ _ => (Gamma1_mem 1 γ).2
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- `(2 1; 7 4) ∉ Γ₀(N_∅) ∩ Γ₁(7)` (`2 ≢ 1 mod 7`).
Catalogue: nt-con-the-group-0-n-1-m-for-the-twisted-variant. -/
theorem gA_not_mem_gammaTwisted : gA ∉ TaylorWiles.gammaTwisted 3 1 True {7} := by
  intro h
  have h1 : gA ∈ Gamma1 7 := by
    rw [← auxModulus_three_seven]; exact (Subgroup.mem_inf.mp h).1
  rw [Gamma1_mem, show gA 0 0 = 2 from rfl] at h1
  exact absurd h1.1 (by decide)

/-- `(2 1; 7 4) ∈ Γ' = Γ₀(N_∅) ∩ Γ_H(7)`: its lower-right entry `4` has order `3` mod `7`.
Catalogue: nt-con-the-group-0-n-h-m-auxiliary-primes. -/
theorem gA_mem_gammaAux : gA ∈ TaylorWiles.gammaAux 3 1 True {7} := by
  rw [TaylorWiles.gammaAux, level_three_one, auxModulus_three_seven]
  have h0 : gA ∈ Gamma0 7 := by rw [Gamma0_mem, show gA 1 0 = 7 from rfl]; decide
  refine Subgroup.mem_inf.mpr ⟨?_, Subgroup.mem_map.mpr ⟨⟨gA, h0⟩, ?_, rfl⟩⟩
  · rw [Gamma0_mem]; exact Subsingleton.elim (h := ZMod.subsingleton_iff.2 rfl) _ _
  · rw [Subgroup.mem_comap]
    refine (CommMonoid.mem_primaryComponent (G := (ZMod 7)ˣ) (p := 3)).2 ⟨1, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits, Units.val_one]
    show ((gA 1 1 : ℤ) : ZMod 7) ^ 3 ^ 1 = 1
    rw [show gA 1 1 = 4 from rfl]
    decide

/-- Non-instance: `(5 2; 7 3) ∈ Γ₀(7)` is not in `Γ'`, as `3` has order `6` mod `7`, so
`Γ' ≠ Γ₀(N_∅) ∩ Γ₀(M)`.
Catalogue: nt-con-the-group-0-n-h-m-auxiliary-primes. -/
theorem gB_not_mem_gammaAux : gB ∈ Gamma0 7 ∧ gB ∉ TaylorWiles.gammaAux 3 1 True {7} := by
  refine ⟨by rw [Gamma0_mem, show gB 1 0 = 7 from rfl]; decide, fun h => ?_⟩
  rw [TaylorWiles.gammaAux, level_three_one, auxModulus_three_seven] at h
  obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp (Subgroup.mem_inf.mp h).2
  obtain ⟨n, hn⟩ := (CommMonoid.mem_primaryComponent (G := (ZMod 7)ˣ) (p := 3)).1
    (Subgroup.mem_comap.mp hx)
  have hv := congrArg Units.val hn
  rw [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits, Units.val_one] at hv
  have hx11 : ((x : SL(2, ℤ)) 1 1 : ℤ) = 3 := by
    rw [show (x : SL(2, ℤ)) = gB from hxe]; rfl
  have hv' : ((3 : ℤ) : ZMod 7) ^ 3 ^ n = 1 := by rw [← hx11]; exact hv
  rw [Int.cast_ofNat] at hv'
  rcases three_pow_three_pow n with h3 | h3 <;> rw [h3] at hv' <;> exact absurd hv' (by decide)

/-- `Γ ≤ Γ'`: `Γ₁(M) ≤ Γ_H(M)` (the inclusion along which `X → X'` is defined).
Catalogue: nt-con-the-group-0-n-h-m-auxiliary-primes. -/
theorem gammaTwisted_le_gammaAux (ℓ N : ℕ) (good : Prop) [Decidable good] (S : Finset ℕ) :
    TaylorWiles.gammaTwisted ℓ N good S ≤ TaylorWiles.gammaAux ℓ N good S := by
  intro γ hγ
  obtain ⟨h1, h0⟩ := Subgroup.mem_inf.mp hγ
  refine Subgroup.mem_inf.mpr ⟨h0, ?_⟩
  obtain ⟨γ', -, rfl⟩ := h1
  refine ⟨γ'.1, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  convert Subgroup.one_mem _
  exact Units.ext (Gamma1_mem'.1 γ'.2)

/-- In `X'` (`ℓ = 3`, `Σ = {7}`) the cusps `2/7` and `∞` coincide (via `(2 1; 7 4) ∈ Γ'`).
Catalogue: nt-con-the-modular-curves-x-and-x-associated-to-and. -/
theorem auxCurve_cusp_eq :
    (Quotient.mk _ (cusp ((2 / 7 : ℚ) : OnePoint ℚ)) : TaylorWiles.auxCurve 3 1 True {7}) =
      Quotient.mk _ (cusp ∞) := by
  refine Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨gA, gA_mem_gammaAux⟩, ?_⟩))
  change (Sum.inr (SpecialLinearGroup.mapGL ℚ gA • ∞) : ℍ ⊕ OnePoint ℚ) =
    Sum.inr ((2 / 7 : ℚ) : OnePoint ℚ)
  have h10 : (SpecialLinearGroup.mapGL ℚ gA) 1 0 = ((7 : ℤ) : ℚ) := rfl
  have h00 : (SpecialLinearGroup.mapGL ℚ gA) 0 0 = ((2 : ℤ) : ℚ) := rfl
  rw [smul_infty_eq_ite, h10, h00, if_neg (by norm_num)]
  norm_num

/-- In `X` (`ℓ = 3`, `Σ = {7}`) the cusps `2/7` and `∞` are distinct: no `γ ∈ Γ₁(7)` has first
column `±(2, 7)`.
Catalogue: nt-con-the-modular-curves-x-and-x-associated-to-and. -/
theorem curve_cusp_ne :
    (Quotient.mk _ (cusp ((2 / 7 : ℚ) : OnePoint ℚ)) : TaylorWiles.curve 3 1 True {7}) ≠
      Quotient.mk _ (cusp ∞) := by
  intro h
  obtain ⟨⟨g, hg⟩, hg0⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  have h2 : (Sum.inr (SpecialLinearGroup.mapGL ℚ g • (∞ : OnePoint ℚ)) : ℍ ⊕ OnePoint ℚ) =
      Sum.inr ((2 / 7 : ℚ) : OnePoint ℚ) := hg0
  have h3 := Sum.inr_injective h2
  rw [smul_infty_eq_ite] at h3
  split_ifs at h3 with h10
  · exact infty_ne_coe _ h3
  have e00 : (SpecialLinearGroup.mapGL ℚ g) 0 0 = ((g 0 0 : ℤ) : ℚ) := rfl
  have e10 : (SpecialLinearGroup.mapGL ℚ g) 1 0 = ((g 1 0 : ℤ) : ℚ) := rfl
  have h4 := coe_injective h3
  rw [e00, e10] at h4
  rw [e10] at h10
  rw [div_eq_div_iff h10 (by norm_num)] at h4
  have h5 : g 0 0 * 7 = 2 * g 1 0 := by exact_mod_cast h4
  have h1 : g ∈ Gamma1 7 := by
    rw [← auxModulus_three_seven]; exact (Subgroup.mem_inf.mp hg).1
  have ha := ((Gamma1_mem 7 g).1 h1).1
  have ha' : (7 : ℤ) ∣ g 0 0 - 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (g 0 0) 7).1 (by rw [Int.cast_one]; exact ha.symm)
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  have he : g 0 0 * (2 * g 1 1 - 7 * g 0 1) = 2 := by linear_combination 2 * hdet - g 0 1 * h5
  have hdvd : g 0 0 ∣ 2 := ⟨_, he.symm⟩
  have hle := Int.le_of_dvd (by norm_num) hdvd
  have hge := Int.le_of_dvd (by norm_num) (neg_dvd.2 hdvd)
  have hne : g 0 0 ≠ 0 := by rintro h0; rw [h0, zero_mul] at he; norm_num at he
  omega

/-- The projection `X → X'` is surjective.
Catalogue: nt-con-the-modular-curves-x-and-x-associated-to-and. -/
theorem toAuxCurve_surjective (ℓ N : ℕ) (good : Prop) [Decidable good] (S : Finset ℕ) :
    Function.Surjective (TaylorWiles.curve.toAuxCurve ℓ N good S
      (gammaTwisted_le_gammaAux ℓ N good S)) :=
  fun y => Quotient.inductionOn' y fun z => ⟨Quotient.mk'' z, rfl⟩

end ModularForms.AuxiliaryLevelSanity
