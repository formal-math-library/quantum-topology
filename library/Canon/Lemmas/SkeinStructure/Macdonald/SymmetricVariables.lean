/-
Symmetric functions in finitely many variables and their Schur coefficients.
-/
import Canon.Lemmas.SkeinStructure.Deformation.Projection
import Canon.Lemmas.SkeinStructure.Macdonald.Variables
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.DAHA.TypeA.Macdonald
import Mathlib.Algebra.Order.Group.Int.Sum

/-!
# Symmetric functions in `N = n + 1` variables

The map `h_k ↦ h_k(X_1, …, X_N)` is injective in the degrees up to `N`.  When every exponent of
the value of a symmetric function is dominated by a partition with at most `N` parts, so is every
Schur function in it, and the coefficient of the Schur function of that partition is the leading
coefficient of the value.

## Main results

* `SkeinStructure.Macdonald.eq_zero_of_projection_eq_zero_of_degree`: injectivity.
* `SkeinStructure.Macdonald.dominanceLE_of_repr_ne_zero`,
  `SkeinStructure.Macdonald.repr_eq_coeff`: triangularity.
-/

noncomputable section

open MvPolynomial SymmetricFunction DAHA.TypeA JacobiTrudi TopologicalVertex
open SkeinStructure.Deformation (laurentOfPolynomial projection projection_eq_laurentOfPolynomial
  projection_eq_zero_iff)

namespace SkeinStructure.Macdonald

variable {K : Type*} [Field K] {n : ℕ}

/-- The value of a monomial. -/
theorem laurentOfPolynomial_monomial (β : Fin (n + 1) →₀ ℕ) (c : K) :
    laurentOfPolynomial (K := K) n (monomial β c) =
      AddMonoidAlgebra.single (fun j => (β j : ℤ)) c := by
  induction β using Finsupp.induction generalizing c with
  | zero =>
    rw [monomial_zero', laurentOfPolynomial, aeval_C]
    exact congrArg (AddMonoidAlgebra.single · c) (funext fun j => by simp)
  | single_add a m β _ _ ih =>
    rw [show monomial (Finsupp.single a m + β) c = monomial β c * X a ^ m by
        rw [← monomial_add_single, add_comm (Finsupp.single a m) β], map_mul, map_pow, ih,
      laurentOfPolynomial, aeval_X, mon,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
    refine congrArg (AddMonoidAlgebra.single · c) (funext fun j => ?_)
    simp only [Pi.add_apply, Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add]
    rw [add_comm, show (m • eps a : Exponent n) j = (m : ℤ) * eps a j from by simp, eps,
      Pi.single_apply]
    simp only [eq_comm (a := j)]
    split_ifs <;> simp

/-- The coefficient at a non-negative exponent. -/
theorem coeff_laurentOfPolynomial (p : MvPolynomial (Fin (n + 1)) K) (β : Fin (n + 1) →₀ ℕ) :
    (laurentOfPolynomial (K := K) n p).coeff (fun j => (β j : ℤ)) = coeff β p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial γ c =>
    rw [laurentOfPolynomial_monomial, AddMonoidAlgebra.coeff_single, coeff_monomial,
      Finsupp.single_apply]
    exact if_congr ⟨fun h => Finsupp.ext fun j => by simpa using congrFun h j,
      fun h => by rw [h]⟩ rfl rfl
  | add p p' hp hp' =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hp', coeff_add]

/-- The projection through the expansion in power sums. -/
theorem powerVariables_powerSumCoords [CharZero K] (f : MvPolynomial ℕ K) :
    powerVariables K n (powerSumCoords K f) = projection K n f := by
  refine AlgHom.congr_fun (φ₁ := (powerVariables K n).comp (powerSumCoords K).toAlgHom)
    (φ₂ := projection K n) (algHom_ext fun m => ?_) f
  have h : powerSumEquiv (X m) =
      completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) (m + 1) := by
    simp [powerSumEquiv, specializePowerSum]
  have hp : powerSumCoords K (X m) = rationalMap (powerSumEquiv (X m)) := by
    simp [powerSumCoords]
  rw [AlgHom.comp_apply, projection, aeval_X, completeHom_eq_completeOfPowerSum]
  show powerVariables K n (powerSumCoords K (X m)) = _
  rw [hp, h]
  refine (ringHom_completeOfPowerSum ((powerVariables K n).toRingHom.comp rationalMap) _ _).trans ?_
  refine completeOfPowerSum_congr (fun j hj => ?_) _
  simp [powerVariables, Nat.sub_add_cancel hj]

/-- The exponent `(n, n - 1, …, 0)` moved by a permutation. -/
def staircase (σ : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => n - (σ i : ℕ)

/-- The alternant of the variables as a sum over permutations. -/
theorem alternantPoly_zero_eq_sum :
    alternantPoly K (fun _ : Fin (n + 1) => 0) = ∑ σ : Equiv.Perm (Fin (n + 1)),
      monomial (staircase σ) ((Equiv.Perm.sign σ : ℤ) : K) := by
  rw [alternantPoly, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : ∏ i, Matrix.of (fun i j : Fin (n + 1) => (X j : MvPolynomial (Fin (n + 1)) K) ^
      betaSeq (fun _ => 0) i) (σ i) i = monomial (staircase σ) 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    exact Finset.prod_congr rfl fun i _ => by simp [staircase, betaSeq]
  rw [hp, ← map_intCast (C : K →+* MvPolynomial (Fin (n + 1)) K), C_mul_monomial, mul_one]

/-- A Schur coefficient as an alternating sum of coefficients. -/
theorem repr_eq_sum (f : MvPolynomial ℕ K) (a : YoungDiagram) (ha : a.colLen 0 ≤ n + 1) :
    (schurBasis K).repr f a = ∑ σ : Equiv.Perm (Fin (n + 1)),
      if ∀ i : Fin (n + 1), n - (σ i : ℕ) ≤ a.rowLen i + (n - (i : ℕ)) then
        ((Equiv.Perm.sign σ : ℤ) : K) * (projection K n f).coeff fun i =>
          ((a.rowLen i + (n - (i : ℕ)) - (n - (σ i : ℕ)) : ℕ) : ℤ)
      else 0 := by
  classical
  set c := (schurBasis K).repr f with hc
  have hf : f = c.sum fun μ r => r • schur K μ := by
    conv_lhs => rw [← (schurBasis K).linearCombination_repr f]
    simp [Finsupp.linearCombination_apply, hc]
  rw [← coeff_toVariables_sum_mul_alternantPoly c a ha, ← hf, alternantPoly_zero_eq_sum,
    Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_mul_monomial', projection_eq_laurentOfPolynomial]
  have hle : staircase σ ≤ Finsupp.equivFunOnFinite.symm
      (betaSeq fun i : Fin (n + 1) => a.rowLen i) ↔
      ∀ i : Fin (n + 1), n - (σ i : ℕ) ≤ a.rowLen i + (n - (i : ℕ)) := by
    simp [Finsupp.le_def, staircase, betaSeq]
  simp only [hle]
  split_ifs with h
  · rw [mul_comm, ← coeff_laurentOfPolynomial]
    congr 2
  · rfl

/-- The first `k` of `n + 1` places. -/
def firstPlaces (n k : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => (i : ℕ) < k

/-- A sum over the first places. -/
theorem sum_firstPlaces {M : Type*} [AddCommMonoid M] (g : ℕ → M) {k : ℕ} (hk : k ≤ n + 1) :
    ∑ i ∈ firstPlaces n k, g i = ∑ i ∈ Finset.range k, g i :=
  Finset.sum_bij (fun i _ => (i : ℕ)) (fun i hi => by simpa [firstPlaces] using hi)
    (fun _ _ _ _ h => Fin.ext h) (fun b hb => ⟨⟨b, by simp at hb; omega⟩,
      by simpa [firstPlaces] using Finset.mem_range.1 hb, rfl⟩) fun _ _ => rfl

/-- A permutation does not lower the sum of the first places. -/
theorem sum_range_le_sum_perm (σ : Equiv.Perm (Fin (n + 1))) {k : ℕ} (hk : k ≤ n + 1) :
    ∑ i ∈ Finset.range k, (i : ℤ) ≤ ∑ i ∈ firstPlaces n k, ((σ i : ℕ) : ℤ) := by
  classical
  have hinj : Function.Injective fun i : Fin (n + 1) => ((σ i : ℕ) : ℤ) := fun a b h =>
    σ.injective (Fin.ext (Nat.cast_injective h))
  have hcard : (firstPlaces n k).card = k := by
    rw [Finset.card_eq_sum_ones, sum_firstPlaces (fun _ => 1) hk]
    simp
  have h := Finset.sum_range_le_sum (s := (firstPlaces n k).image fun i => ((σ i : ℕ) : ℤ))
    (c := 0) fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      positivity
  rw [Finset.card_image_of_injective _ hinj, Finset.sum_image fun a _ b _ e => hinj e, hcard] at h
  simpa using h

variable {f : MvPolynomial ℕ K} {μ : YoungDiagram}
  (hf : ∀ b, (projection K n f).coeff b ≠ 0 → IsDominated b μ)

include hf in
/-- A term of a Schur coefficient bounds the first parts. -/
theorem partialSum_add_le {a : YoungDiagram} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : ∀ i : Fin (n + 1), n - (σ i : ℕ) ≤ a.rowLen i + (n - (i : ℕ)))
    (h : (projection K n f).coeff (fun i =>
      ((a.rowLen i + (n - (i : ℕ)) - (n - (σ i : ℕ)) : ℕ) : ℤ)) ≠ 0) {k : ℕ} (hk : k ≤ n + 1) :
    (∑ i ∈ Finset.range k, (a.rowLen i : ℤ)) +
        (∑ i ∈ firstPlaces n k, ((σ i : ℕ) : ℤ) - ∑ i ∈ Finset.range k, (i : ℤ)) ≤
      partialSum μ k ∧ (∑ i ∈ Finset.range (n + 1), (a.rowLen i : ℤ)) = partialSum μ (n + 1) := by
  have hcard : (firstPlaces n k).card = k := by
    rw [Finset.card_eq_sum_ones, sum_firstPlaces (fun _ => 1) hk]
    simp
  have he : ∀ i : Fin (n + 1), ((a.rowLen i + (n - (i : ℕ)) - (n - (σ i : ℕ)) : ℕ) : ℤ) =
      (a.rowLen i : ℤ) + (σ i : ℕ) - (i : ℕ) := fun i => by
    have := hσ i
    omega
  obtain ⟨h1, h2⟩ := hf _ h
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
  have h3 := h1 (firstPlaces n k)
  rw [hcard, sum_firstPlaces (fun i => (a.rowLen i : ℤ)) hk,
    sum_firstPlaces (fun i => (i : ℤ)) hk] at h3
  refine ⟨by linarith, ?_⟩
  rw [← h2, ← Fin.sum_univ_eq_sum_range fun i => (a.rowLen i : ℤ)]
  simp [Equiv.sum_comp σ fun i : Fin (n + 1) => ((i : ℕ) : ℤ)]

include hf in
/-- Every Schur function that occurs is dominated. -/
theorem dominanceLE_of_repr_ne_zero (hμ : μ.colLen 0 ≤ n + 1) {a : YoungDiagram}
    (ha : a.colLen 0 ≤ n + 1) (hne : (schurBasis K).repr f a ≠ 0) : DominanceLE a μ := by
  rw [repr_eq_sum f a ha] at hne
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hσ with hle
  · have hstab : ∀ (ν : YoungDiagram), ν.colLen 0 ≤ n + 1 → ∀ k,
        ∑ i ∈ Finset.range k, ν.rowLen i =
          ∑ i ∈ Finset.range (min k (n + 1)), ν.rowLen i := fun ν hν k => by
      refine (Finset.sum_subset (Finset.range_subset_range.2 (min_le_left _ _))
        fun i hi hi' => ?_).symm
      rw [Finset.mem_range] at hi hi'
      exact rowLen_eq_zero_of_colLen_le ν (by omega)
    have key : ∀ k ≤ n + 1, ∑ i ∈ Finset.range k, a.rowLen i ≤
        ∑ i ∈ Finset.range k, μ.rowLen i := fun k hk => by
      have h := (partialSum_add_le hf hle (right_ne_zero_of_mul hσ) hk).1
      have h' := sum_range_le_sum_perm σ hk
      rw [← Nat.cast_le (α := ℤ)]
      push_cast
      rw [partialSum] at h
      linarith
    refine ⟨?_, fun k => ?_⟩
    · have h := (partialSum_add_le hf hle (right_ne_zero_of_mul hσ) (k := 0) (Nat.zero_le _)).2
      rw [partialSum] at h
      have h' : ∑ i ∈ Finset.range (n + 1), a.rowLen i = ∑ i ∈ Finset.range (n + 1), μ.rowLen i :=
        by exact_mod_cast h
      exact (YoungDiagram.sum_rowLen ha).symm.trans (h'.trans (YoungDiagram.sum_rowLen hμ))
    · rw [hstab a ha, hstab μ hμ]
      exact key _ (min_le_right _ _)
  · exact absurd rfl hσ

include hf in
/-- The Schur coefficient at the partition is the leading coefficient. -/
theorem repr_eq_coeff (hμ : μ.colLen 0 ≤ n + 1) :
    (schurBasis K).repr f μ = (projection K n f).coeff (partitionExponent n μ) := by
  rw [repr_eq_sum f μ hμ, Finset.sum_eq_single 1]
  · rw [if_pos fun i => by simp]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    congr 1
    funext i
    simp [partitionExponent]
  · intro σ _ hσ
    split_ifs with hle
    · by_contra hne
      refine hσ (Equiv.ext fun i => ?_)
      have h0 : ∀ k ≤ n + 1, ∑ i ∈ firstPlaces n k, ((σ i : ℕ) : ℤ) =
          ∑ i ∈ Finset.range k, (i : ℤ) := fun k hk => by
        have h := (partialSum_add_le hf hle (right_ne_zero_of_mul hne) hk).1
        rw [partialSum] at h
        exact le_antisymm (by linarith) (sum_range_le_sum_perm σ hk)
      have hi := i.2
      have hins : firstPlaces n ((i : ℕ) + 1) = insert i (firstPlaces n (i : ℕ)) := by
        ext j
        simp [firstPlaces, Fin.ext_iff]
        omega
      have h1 := h0 ((i : ℕ) + 1) (by omega)
      rw [hins, Finset.sum_insert (by simp [firstPlaces]), h0 i (by omega),
        Finset.sum_range_succ, add_comm, add_left_cancel_iff] at h1
      exact Fin.ext (Nat.cast_injective h1)
    · rfl
  · simp

omit hf in
/-- The projection is injective in the degrees up to the number of variables. -/
theorem eq_zero_of_projection_eq_zero_of_degree {d : ℕ}
    (hfd : IsWeightedHomogeneous partWeight f d) (hd : d ≤ n + 1)
    (h : projection K n f = 0) : f = 0 := by
  rw [← hfd.weightedHomogeneousComponent_same, ← (schurBasis K).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul, schurBasis_apply]
  by_cases ha : a.colLen 0 ≤ n + 1
  · rw [(projection_eq_zero_iff f).1 h a ha, zero_smul]
  · rw [(isWeightedHomogeneous_schur K a).weightedHomogeneousComponent_ne d ?_, smul_zero]
    intro e
    have : a.colLen 0 ≤ a.card := by
      rw [YoungDiagram.colLen_eq_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    omega

end SkeinStructure.Macdonald

end
