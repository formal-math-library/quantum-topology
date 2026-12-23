import Canon.Lemmas.WRT.LarsenWang.Chain
import Canon.Lemmas.WRT.LarsenWang.Density
import Canon.Lemmas.WRT.LarsenWang.Pure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Density from linked chains

For `r = 5` a closed group of unitary matrices contains twists `1 + (ω - 1) p` along orthogonal
projections `p` with scalar commutant, and the projections contain three-chains with the
Temperley–Lieb relations. Each chain gives a seed with a pure element. When the chains are linked
by their ends and their ends cover all projections, the group is the unitary group.

## Main results

* `WRT.LarsenWang.forall_unitary_mem_of_chains`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep Polynomial
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The powers of a twist along an idempotent. -/
lemma one_add_smul_pow {p : Matrix n n ℂ} (hp : p * p = p) (ω : ℂ) :
    ∀ k : ℕ, (1 + (ω - 1) • p) ^ k = 1 + (ω ^ k - 1) • p
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, one_add_smul_pow hp ω k, mul_add, add_mul, add_mul, one_mul, mul_one,
      smul_mul_smul_comm, hp, one_mul, add_assoc, ← add_smul, ← add_smul]
    congr 2
    ring

/-- A twist along an idempotent is killed by a quadratic polynomial. -/
lemma aeval_one_add_smul {p : Matrix n n ℂ} (hp : p * p = p) (ω : ℂ) :
    aeval (1 + (ω - 1) • p) ((X - C 1) * (X - C ω)) = 0 := by
  rw [map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C, map_one, Algebra.algebraMap_eq_smul_one,
    add_sub_cancel_left, mul_sub, mul_add, mul_one, smul_mul_smul_comm, hp, smul_mul_smul_comm,
    mul_one, ← add_smul, ← sub_smul]
  convert zero_smul ℂ p using 2
  ring

/-- A twist along a projection commutes with what the projection commutes with, and conversely. -/
lemma mul_comm_of_one_add_smul {ω : ℂ} (hω : ω ≠ 1) {p M : Matrix n n ℂ}
    (h : M * (1 + (ω - 1) • p) = (1 + (ω - 1) • p) * M) : M * p = p * M := by
  rw [mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, add_right_inj] at h
  exact smul_right_injective _ (sub_ne_zero.2 hω) h

/-- **Density from linked chains.** A closed multiplicative star-stable set of unitary matrices
that contains the scalars and, for a primitive fifth root `ω`, the twists `1 + (ω - 1) p i` along
projections with scalar commutant, with three-chains among them that are linked by their ends and
whose ends are all projections, is the unitary group. -/
theorem forall_unitary_mem_of_chains {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H)
    (hsc : ∀ c : ℂ, ‖c‖ = 1 → c • (1 : Matrix n n ℂ) ∈ H)
    {ω τ : ℂ} (hω : IsPrimitiveRoot ω 5) (hτ : τ * (2 - ω - ω⁻¹) = 1)
    {κ : Type*} {p : κ → Matrix n n ℂ} (hps : ∀ i, star (p i) = p i)
    (hpp : ∀ i, p i * p i = p i) (hT : ∀ i, 1 + (ω - 1) • p i ∈ H)
    (hirr : ∀ M, (∀ i, M * p i = p i * M) → ∃ s : ℂ, M = s • 1)
    {ι : Type*} [Nonempty ι] (c : ι → Fin 3 → κ)
    (h121 : ∀ a, p (c a 0) * p (c a 1) * p (c a 0) = τ • p (c a 0))
    (h212 : ∀ a, p (c a 1) * p (c a 0) * p (c a 1) = τ • p (c a 1))
    (h323 : ∀ a, p (c a 2) * p (c a 1) * p (c a 2) = τ • p (c a 2))
    (hcomm : ∀ a, p (c a 0) * p (c a 2) = p (c a 2) * p (c a 0))
    (hne : ∀ a, p (c a 2) * p (c a 0) ≠ p (c a 2))
    (hlink : ∀ a b, Relation.EqvGen
      (fun a b => c a 0 = c b 1 ∨ c a 0 = c b 2 ∨ c a 2 = c b 1 ∨ c a 2 = c b 2) a b)
    (hcover : ∀ i, ∃ a, c a 0 = i ∨ c a 2 = i)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : U ∈ H := by
  choose A B E hseed hA h1A hA1 h1B hB1 h3A hA3 h3B hB3 h2E h3E using fun a =>
    exists_seed_of_chain hcl hmul hu hstar hsc hω hτ (hps (c a 0)) (hps (c a 2))
      (hpp (c a 0)) (hpp (c a 1)) (hpp (c a 2)) (h121 a) (h212 a) (h323 a) (hcomm a)
      (hne a) (fun q hq => by rcases hq with rfl | rfl | rfl <;> exact hT _)
  have h1 : ω ≠ 1 := hω.ne_one (by norm_num)
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hτ
  set T := Set.range fun i => 1 + (ω - 1) • p i
  have hTH : T ⊆ H := Set.range_subset_iff.2 hT
  have hord : ∀ t ∈ T, ∃ s : ℂ, s ≠ 0 ∧ t ^ 5 = s • 1 := by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_ne_zero, by rw [one_add_smul_pow (hpp i), hω.pow_eq_one, sub_self, zero_smul,
      add_zero, one_smul]⟩
  have hpoly : ∀ t ∈ T, ∃ q : ℂ[X], q ≠ 0 ∧ q.natDegree < 5 ∧ aeval t q = 0 := by
    rintro _ ⟨i, rfl⟩
    refine ⟨(X - C 1) * (X - C ω), mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero ω), ?_,
      aeval_one_add_smul (hpp i) ω⟩
    rw [natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero ω), natDegree_X_sub_C,
      natDegree_X_sub_C]
    norm_num
  have hirrT : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ s : ℂ, M = s • 1 := fun M hM =>
    hirr M fun i => mul_comm_of_one_add_smul h1 (hM _ ⟨i, rfl⟩)
  have hW := isTwisted_span_lieSet hcl hmul hu hstar Nat.prime_five hTH hirrT hord hpoly
  -- the twists along both ends are scalars on the seed of their chain
  have hfirst : ∀ a, IsScalarOn (1 + (ω - 1) • p (c a 0)) (A a) (B a) := fun a =>
    ⟨1, 1, by simp [add_mul, h1A], by simp [mul_add, hA1], by simp [add_mul, h1B],
      by simp [mul_add, hB1]⟩
  have hlast : ∀ a, IsScalarOn (1 + (ω - 1) • p (c a 2)) (A a) (B a) := fun a =>
    ⟨ω, 1, by rw [add_mul, smul_mul_assoc, h3A, one_mul, sub_smul, one_smul, add_sub_cancel],
      by rw [mul_add, mul_smul_comm, hA3, mul_one, sub_smul, one_smul, add_sub_cancel],
      by simp [add_mul, h3B], by simp [mul_add, hB3]⟩
  refine forall_unitary_mem_of_seeds hcl hmul hu hstar hsc Nat.prime_five hTH hirrT hord hpoly
    hseed (fun a => ?_) (fun a b => ?_) ?_ hU
  · -- the first projection gives the pure element
    refine (hseed a).exists_pure hW (hA a) (t := 1 + (ω - 1) • p (c a 0)) ⟨_, rfl⟩
      (a := 1) (b := 1) (by simp [add_mul, h1A]) (by simp [mul_add, hA1])
      (by simp [add_mul, h1B]) (by simp [mul_add, hB1]) (lam := ![ω, 1])
      (P := ![p (c a 0), 1 - p (c a 0)]) ?_ ?_ (by simp [Fin.sum_univ_two])
      (by simp [Fin.sum_univ_two, sub_smul]; abel) (l := 0) ?_ (h1A a) (h1B a) ?_
    · intro k
      fin_cases k <;> simp [hps]
    · intro j k
      fin_cases j <;> fin_cases k <;> simp [mul_sub, sub_mul, hpp]
    · intro h0
      have h0' : p (c a 0) = 0 := h0
      have e2 := h212 a
      rw [h0', mul_zero, zero_mul] at e2
      have e3 := h323 a
      rw [(smul_eq_zero.1 e2.symm).resolve_left hτ0, mul_zero, zero_mul] at e3
      exact hne a (by rw [(smul_eq_zero.1 e3.symm).resolve_left hτ0, zero_mul])
    · intro k _
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, div_one]
        intro h
        refine hω.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num) ?_
        rw [pow_two]
        nth_rewrite 1 [← h]
        rw [one_div, inv_mul_cancel₀ (hω.ne_zero (by norm_num))]
      · simpa using h1
  · refine (hlink a b).mono fun a b h => Or.inr (Or.inr ?_)
    have key : ∀ q, q = p (c b 1) ∨ q = p (c b 2) →
        (1 + (ω - 1) • q) * E b ≠ E b * (1 + (ω - 1) • q) := by
      intro q hq he
      have he' := mul_comm_of_one_add_smul h1 he.symm
      rcases hq with rfl | rfl
      exacts [h2E b he'.symm, h3E b he'.symm]
    rcases h with h | h | h | h
    · exact ⟨_, ⟨_, rfl⟩, hfirst a, h ▸ key _ (Or.inl rfl)⟩
    · exact ⟨_, ⟨_, rfl⟩, hfirst a, h ▸ key _ (Or.inr rfl)⟩
    · exact ⟨_, ⟨_, rfl⟩, hlast a, h ▸ key _ (Or.inl rfl)⟩
    · exact ⟨_, ⟨_, rfl⟩, hlast a, h ▸ key _ (Or.inr rfl)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, rfl | rfl⟩ := hcover i
    exacts [⟨a, hfirst a⟩, ⟨a, hlast a⟩]

end WRT.LarsenWang

end
