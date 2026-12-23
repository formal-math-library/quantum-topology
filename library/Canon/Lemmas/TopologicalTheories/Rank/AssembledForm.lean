/-
The signature of the assembled form of the closed manifold, and its non-vanishing.
-/
import Canon.Lemmas.TopologicalTheories.Rank.OrthogonalPart
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.Count
import Canon.Lemmas.TopologicalFour.InfiniteRank.Base.CircleSignature
import Mathlib.Data.Matrix.Block
import Mathlib.NumberTheory.PrimeCounting

/-!
# The assembled form

The form of the closed manifold of the argument contains the forms `± baseForm m g` of the copies
of the base knots, pairwise orthogonal, and an isotropic half of the rest orthogonal to them.  So
its `L²`-signature is the signed sum of the numbers `2θ/π - 2` of the copies whose element `g`
survives.  For the base parameters `basePrime i` these numbers are independent, so the signature is
not zero as soon as one copy of a knot all of whose copies enter with one sign survives.

## Main definitions

* `FarTopology.Rank.baseNumber m`: the number of the base knot with parameter `m`.
* `FarTopology.Rank.basePrime i`: the parameter of the base knot with index `i`.

## Main results

* `FarTopology.Rank.hasPairingSignature_of_copies`: the signature.
* `FarTopology.Rank.sum_baseNumber_ne_zero`: the signed sum is not zero.
-/

open MeasureTheory Set GroupRing TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open scoped Matrix

noncomputable section

namespace FarTopology.Rank

/-- The number `2θ/π - 2`, `cos θ = 1 - 1/(4m)`, of the base knot with parameter `m`. -/
def baseNumber (m : ℕ) : ℝ := 2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi - 2

/-- The parameter of the base knot with index `i`: the `i`-th odd prime. -/
def basePrime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 1)

/-- The parameters are primes. -/
theorem prime_basePrime (i : ℕ) : (basePrime i).Prime := Nat.prime_nth_prime _

/-- The parameters are greater than `2`. -/
theorem two_lt_basePrime (i : ℕ) : 2 < basePrime i := by
  have h := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.succ_pos i)
  rwa [Nat.nth_prime_zero_eq_two] at h

/-- Different indices have different parameters. -/
theorem basePrime_injective : Function.Injective basePrime := fun _ _ h =>
  Nat.succ_injective (Nat.nth_injective Nat.infinite_setOfPred_prime h)

variable {Γ : Type} [Group Γ]

/-- The negative of a matrix has the negative signature. -/
theorem isL2Signature_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)} {s : ℝ}
    (h : IsL2Signature A s) : IsL2Signature (-A) (-s) := by
  obtain ⟨hA, μ, hμ, ⟨R, hR⟩, hm, rfl⟩ := h
  obtain ⟨hn, hRn⟩ := powerTrace_neg_of_moments hR hm
  refine ⟨fun i j => ?_, μ.map (fun x => -x), inferInstance, ⟨R, hRn⟩, hn, ?_⟩
  · rw [Matrix.neg_apply, Matrix.neg_apply, hA i j]
    exact (map_neg (AddMonoidHom.mk' adjointElement adjointElement_add) (A j i)).symm
  · rw [Measure.map_apply measurable_neg measurableSet_Ioi,
      Measure.map_apply measurable_neg measurableSet_Iio,
      show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp,
      show (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 by ext x; simp]
    ring

/-- The form over the trivial element has signature zero. -/
theorem isL2Signature_baseForm_one (m : ℕ) : IsL2Signature (baseForm m (1 : Γ)) 0 := by
  rw [baseForm_one]
  refine isL2Signature_zero_of_vanishes_on_half (fun i j => ?_) (s := {0}) (fun i hi j hj => ?_)
    (by simp) ?_
  · fin_cases i <;> fin_cases j <;> simp
  · simp only [Finset.mem_singleton] at hi hj
    subst hi hj
    simp
  · have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ)) * !![0, 1; 1, 0] = 1
    := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    refine Function.LeftInverse.injective
      (g := regularOperator !![(0 : MonoidAlgebra ℂ Γ), 1; 1, 0]) fun v => ?_
    have hop := congrArg regularOperator h
    rw [regularOperator_mul, regularOperator_one] at hop
    exact congrArg (fun T => T v) hop

/-- In a torsion-free solvable group the signature of the form of a base knot is its number, or
zero over the trivial element. -/
theorem isL2Signature_baseForm' (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {m : ℕ} (hm : 1 ≤ m)
    (g : Γ) [Decidable (g = 1)] :
    IsL2Signature (baseForm m g) (if g = 1 then 0 else baseNumber m) := by
  split_ifs with hg
  · subst hg
    exact isL2Signature_baseForm_one m
  · refine isL2Signature_baseForm hm fun a b hab => ?_
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
    have := TopologicalFour.uniqueProds_of_isPolyTorsionFreeAbelian hΓ
    by_contra hne
    have hne' : a - b ≠ 0 := fun h => hne (congrArg _ (sub_eq_zero.1 h))
    have hpow : g ^ (a - b) = 1 := by
      rw [zpow_sub, show g ^ a = g ^ b from hab, mul_inv_cancel]
    obtain ⟨N, H, h0, hN, -, -, -, htf⟩ := exists_series_of_isPolyTorsionFreeAbelian hΓ
    have hmem : ∀ i ≤ N, g ∈ H i := by
      intro i hi
      induction i with
      | zero => rw [h0]; exact Subgroup.mem_top g
      | succ i ih =>
        refine htf i hi g (ih (by omega)) (a - b).natAbs (Int.natAbs_ne_zero.2 hne') ?_
        rcases Int.natAbs_eq (a - b) with e | e <;> rw [e] at hpow
        · rw [zpow_natCast] at hpow
          rw [hpow]
          exact one_mem _
        · rw [zpow_neg, zpow_natCast, inv_eq_one] at hpow
          rw [hpow]
          exact one_mem _
    exact hg (Subgroup.mem_bot.1 (hN ▸ hmem N le_rfl))

/-- The form of a base knot kills no row. -/
theorem vecMul_baseForm_eq_zero (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {m : ℕ} (hm : 1 ≤ m) (g : Γ)
    {x : Fin 2 → MonoidAlgebra ℂ Γ} (hx : Matrix.vecMul x (baseForm m g) = 0) : x = 0 := by
  have hstar : ∀ i j, adjointElement (baseForm m g i j) = baseForm m g j i := fun i j => by
    classical
    exact ((isL2Signature_baseForm' hΓ hm g).1 j i).symm
  have hx' : baseForm m g *ᵥ (fun i => adjointElement (x i)) = 0 := funext fun i => by
    have h := congrArg adjointElement (congrFun hx i)
    simp only [Matrix.vecMul, dotProduct, adjointElement_finsetSum, adjointElement_mul, hstar,
      Pi.zero_apply, adjointElement_zero] at h
    exact h
  have h := (augmentationInjective_of_isPolyTorsionFreeAbelian ℂ hΓ).eq_zero _ (fun v hv => ?_) hx'
  · exact funext fun i => adjointElement_eq_zero.1 (congrFun h i)
  · have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp [baseForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat,
      one_add_one_eq_two] at h0 h1
    funext i
    fin_cases i
    · exact h1
    · exact h0

/-- The signature of a block diagonal matrix is the sum of those of the blocks. -/
theorem isL2Signature_blockDiagonal {k N q : ℕ} {M : Fin N → Matrix (Fin k) (Fin k)
    (MonoidAlgebra ℂ Γ)} {s : Fin N → ℝ} (h : ∀ i, IsL2Signature (M i) (s i))
    (e : Fin k × Fin N ≃ Fin q) :
    IsL2Signature ((Matrix.blockDiagonal M).reindex e e) (∑ i, s i) := by
  classical
  choose hA μ hμ hR hm hs using h
  choose R hR using hR
  set S : ℝ := ∑ i, |R i|
  have hS : ∀ i, μ i (Icc (-S) S)ᶜ = 0 := fun i => by
    have hle : R i ≤ S := (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) (Finset.mem_univ i))
    exact measure_mono_null
      (compl_subset_compl.2 (Icc_subset_Icc (neg_le_neg hle) hle)) (hR i)
  refine ⟨fun u v => ?_, ∑ i, μ i, inferInstance, ⟨S, by simp [hS]⟩, fun n => ?_, ?_⟩
  · obtain ⟨⟨u, i⟩, rfl⟩ := e.surjective u
    obtain ⟨⟨v, j⟩, rfl⟩ := e.surjective v
    rcases eq_or_ne i j with rfl | hne
    · simpa using hA i u v
    · simp [Matrix.blockDiagonal_apply, hne, hne.symm]
  · have hpow : (Matrix.blockDiagonal M).reindex e e ^ n =
        (Matrix.blockDiagonal fun i => M i ^ n).reindex e e := by
      induction n with
      | zero =>
        simp only [pow_zero, Matrix.reindex_apply]
        rw [show (fun _ : Fin N => (1 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ))) = 1 from rfl,
          Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]
      | succ n ih =>
        rw [pow_succ, ih, Matrix.reindex_apply, Matrix.reindex_apply,
          Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
        simp [pow_succ]
    have hint : ∀ i, Integrable (fun x : ℝ => x ^ n) (μ i) := fun i => by
      rw [← Measure.restrict_eq_self_of_ae_mem (μ := μ i) (s := Icc (-S) S) (mem_ae_iff.2 (hS i))]
      exact (continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_finsetSum_measure fun i _ => hint i, Complex.ofReal_sum]
    simp only [hm]
    simp only [GroupRing.powerTrace, hpow, MonoidAlgebra.coeff_sum, Finset.sum_apply']
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Matrix.blockDiagonal_apply]
  · rw [Measure.finsetSum_apply, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun i _ => measure_ne_top _ _,
      ENNReal.toReal_sum fun i _ => measure_ne_top _ _, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hs i

variable {α : Type*} {B : α → α → MonoidAlgebra ℂ Γ}

/-- **The signature of the assembled form.**  Let `N` copies of base knots, with parameters `m k`,
signs `ε k` and elements `g k`, have classes `C k` with the forms `ε k • baseForm (m k) (g k)`,
those of different copies orthogonal, and let `r` further classes be independent, isotropic and
orthogonal to them, in a pairing of rank at most `2 N + 2 r`.  The signature is the sum of
`ε k` times the numbers of the copies whose element is not trivial. -/
theorem hasPairingSignature_of_copies (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (hB : ∀ x y, B x y = adjointElement (B y x)) {N r : ℕ} (m : Fin N → ℕ) (hm : ∀ k, 1 ≤ m k)
    (ε : Fin N → ℤ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) (g : Fin N → Γ) [∀ k, Decidable (g k = 1)]
    (hrank : ∀ x : Fin (2 * N + 2 * r + 1) → α, ¬RowsIndependent B x)
    (C : Fin N → Fin 2 → α) (hC : ∀ k a b, B (C k a) (C k b) = ε k • baseForm (m k) (g k) a b)
    (hCC : ∀ k l a b, k ≠ l → B (C k a) (C l b) = 0)
    (L : Fin r → α) (hL : RowsIndependent B L) (hiso : ∀ i j, B (L i) (L j) = 0)
    (horth : ∀ i k a, B (L i) (C k a) = 0) :
    HasPairingSignature B (∑ k, (ε k : ℝ) * if g k = 1 then 0 else baseNumber (m k)) := by
  classical
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  set M : Fin N → Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ) :=
    fun k => Matrix.of fun a b => B (C k a) (C k b)
  have hM : ∀ k, M k = ε k • baseForm (m k) (g k) := fun k => Matrix.ext fun a b => hC k a b
  have hsig : ∀ k, IsL2Signature (M k) ((ε k : ℝ) * if g k = 1 then 0 else baseNumber (m k)) :=
    fun k => by
      have h := isL2Signature_baseForm' hΓ (hm k) (g k)
      rcases hε k with e | e <;> rw [hM k, e]
      · simpa using h
      · split_ifs at h ⊢ <;> simpa using isL2Signature_neg h
  set e : Fin 2 × Fin N ≃ Fin (2 * N) := finProdFinEquiv
  set C' : Fin (2 * N) → α := fun u => C (e.symm u).2 (e.symm u).1
  have hgram : Matrix.of (fun u v => B (C' u) (C' v)) = (Matrix.blockDiagonal M).reindex e e := by
    refine Matrix.ext fun u v => ?_
    obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective u
    obtain ⟨⟨b, l⟩, rfl⟩ := e.surjective v
    rcases eq_or_ne k l with rfl | hne
    · simp [C', M]
    · simp [C', Matrix.blockDiagonal_apply, hne, hCC k l a b hne]
  refine hasPairingSignature_of_orthogonal (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) hB
    (c := 2 * N) hrank C' (fun d hd => ?_) L hL hiso (fun i u => horth i _ _) ?_
  · rw [hgram] at hd
    refine funext fun u => ?_
    obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective u
    refine congrFun (vecMul_baseForm_eq_zero hΓ (hm k) (g k) (x := fun b => d (e (b, k))) ?_) a
    funext b
    have h := congrFun hd (e (b, k))
    simp only [Matrix.vecMul, dotProduct, ← e.sum_comp, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Pi.zero_apply, hM, Matrix.smul_apply, mul_smul_comm, ← Finset.smul_sum] at h ⊢
    rcases hε k with e' | e' <;> rw [e'] at h <;>
      simp only [one_smul, neg_smul, neg_eq_zero] at h <;>
      exact h
  · rw [hgram]
    exact isL2Signature_blockDiagonal hsig e

/-- **The signed sum of the copies is not zero**, if the parameters are `basePrime` of indices
`j k`, the copies with the index `i` have one sign, and one of them survives. -/
theorem sum_baseNumber_ne_zero {N : ℕ} (j : Fin N → ℕ) (ε : Fin N → ℤ) (g : Fin N → Γ)
    [∀ k, Decidable (g k = 1)] (i : ℕ) (hs : ∀ k, j k = i → 0 < ε k) {k₀ : Fin N}
    (hk₀ : j k₀ = i) (hg : g k₀ ≠ 1) :
    (∑ k, (ε k : ℝ) * if g k = 1 then 0 else baseNumber (basePrime (j k))) ≠ 0 := by
  rw [show (∑ k, (ε k : ℝ) * if g k = 1 then 0 else baseNumber (basePrime (j k))) =
      ∑ k, ((if g k = 1 then 0 else ε k : ℤ) : ℝ) * baseNumber (basePrime (j k)) from
    Finset.sum_congr rfl fun k _ => by split_ifs <;> simp]
  refine sum_copies_ne_zero (f := fun p => baseNumber (basePrime p)) (fun t n h => ?_) j
    (fun k => if g k = 1 then 0 else ε k) i (s := 1) (fun k hk => ?_) hk₀ ?_
  · refine eq_zero_of_sum_mul_signature_eq_zero (m := fun p : t => basePrime p)
      (p := fun p : t => basePrime p) (fun p => (prime_basePrime _).ne_zero)
      (fun p => (prime_basePrime _).two_le) (fun p => dvd_rfl) (fun p q hpq => ?_) h
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes (prime_basePrime _) (prime_basePrime _)).2
      fun e => hpq (Subtype.ext (basePrime_injective e)))
    exact (Nat.coprime_primes (prime_basePrime _) Nat.prime_two).2 (two_lt_basePrime _).ne'
  · rw [one_mul]
    split_ifs with h
    · exact le_rfl
    · exact (hs k hk).le
  · simp [hg, hs k₀ hk₀]

end FarTopology.Rank

end
