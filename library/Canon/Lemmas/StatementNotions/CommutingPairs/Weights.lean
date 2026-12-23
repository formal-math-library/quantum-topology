import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# From a Cartan subalgebra to a Borel subalgebra

Let `ρ` and `σ` be commuting representations of a Lie algebra `L` in an algebra `U`, and let `φ` be
a linear form on `U`.  Let `h` be an element of an abelian subalgebra `H`, with `φ` invariant under
the commutator with `ρ h + σ h`, and let the `f` be eigenvectors of `h` with negative weights.  If
`φ` vanishes on the products of a power of some `ρ x` and a power of some `σ y`, for `x` and `y` in
`H`, then it vanishes on all products of elements `ρ x` and `σ y` for `x` and `y` in the sum of `H`
and the span of the `f`.

## Main results

* `StatementNotions.CommutingPairs.map_prod_eq_zero_of_pow`: a linear form that vanishes on powers
  vanishes on products.
* `StatementNotions.CommutingPairs.map_prod_eq_zero_of_mem_sup`: from `H` to the sum of `H` and the
  span of the `f`.
-/

namespace StatementNotions.CommutingPairs

open Polynomial in
/-- A linear form that vanishes on the powers of commuting elements vanishes on their products. -/
theorem map_prod_eq_zero_of_pow {K U : Type*} [Field K] [CharZero K] [Ring U] [Algebra K U]
    {V : Submodule K U} (hV : ∀ x ∈ V, ∀ y ∈ V, Commute x y) {l : List U} (hl : ∀ x ∈ l, x ∈ V)
    {φ : U →ₗ[K] K} (hφ : ∀ x ∈ V, φ (x ^ l.length) = 0) : φ l.prod = 0 := by
  induction l generalizing φ with
  | nil => simpa using hφ 0 V.zero_mem
  | cons x l ih =>
    rw [List.forall_mem_cons] at hl
    have key := @ih hl.2 (φ ∘ₗ LinearMap.mulLeft K x) fun y hy ↦ ?_
    · simpa using key
    have hp : ∑ m ∈ Finset.range (l.length + 1 + 1),
        C ((l.length + 1).choose m * φ (x ^ m * y ^ (l.length + 1 - m))) * X ^ m = 0 := by
      refine Polynomial.funext fun t ↦ ?_
      have := hφ (t • x + y) (V.add_mem (V.smul_mem _ hl.1) hy)
      rw [List.length_cons, (hV _ (V.smul_mem _ hl.1) _ hy).add_pow, map_sum] at this
      rw [eval_finsetSum, eval_zero, ← this]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← nsmul_eq_mul', map_nsmul, nsmul_eq_mul, smul_pow, smul_mul_assoc, map_smul, eval_C_mul,
        eval_X_pow, smul_eq_mul, mul_assoc, mul_comm (φ _)]
    have h1 := congrArg (coeff · 1) hp
    simp only [finsetSum_coeff, coeff_C_mul_X_pow] at h1
    simpa [Nat.cast_add_one_ne_zero] using h1

/-- Products of elements of `A + N` are, modulo `N`, products of elements of `A`. -/
theorem prod_sub_prod_mem {K U : Type*} [Field K] [Ring U] [Algebra K U] {A N : Submodule K U}
    (h1 : 1 ∈ A) (hA : A * A ≤ A) (hAN : A * N ≤ N) (hNA : N * A ≤ N) (hN : N * N ≤ N)
    {l : List (U × U)} (hl : ∀ p ∈ l, p.2 ∈ A ∧ p.1 - p.2 ∈ N) :
    (l.map Prod.snd).prod ∈ A ∧ (l.map Prod.fst).prod - (l.map Prod.snd).prod ∈ N := by
  induction l with
  | nil => simpa using h1
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨h2, h3⟩ := ih hl.2
    refine ⟨?_, ?_⟩
    · simpa using hA (Submodule.mul_mem_mul hl.1.1 h2)
    · have := add_mem (add_mem (hNA (Submodule.mul_mem_mul hl.1.2 h2))
        (hN (Submodule.mul_mem_mul hl.1.2 h3))) (hAN (Submodule.mul_mem_mul hl.1.1 h3))
      convert this using 1
      simp only [List.map_cons, List.prod_cons]
      noncomm_ring

/-- An invariant linear form that vanishes on the powers of elements of a Cartan subalgebra `H`
vanishes on the products of elements of a Borel subalgebra. -/
theorem map_prod_eq_zero_of_mem_sup {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] {H : LieSubalgebra K L} (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) {h : L}
    (hh : h ∈ H) {n : ℕ} {f : Fin n → L} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (hf : ∀ i, ⁅h, f i⁆ = -(m i : K) • f i) {U : Type*} [Ring U] [Algebra K U] {ρ σ : L →ₗ[K] U}
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) (hσ : ∀ x y, σ ⁅x, y⁆ = σ x * σ y - σ y * σ x)
    (hρσ : ∀ x y, ρ x * σ y = σ y * ρ x) {φ : U →ₗ[K] K}
    (hφ : ∀ u, φ ((ρ h + σ h) * u) = φ (u * (ρ h + σ h)))
    (h0 : ∀ x ∈ H, ∀ y ∈ H, ∀ k l : ℕ, φ (ρ x ^ k * σ y ^ l) = 0) {k l : ℕ} {x : Fin k → L}
    {y : Fin l → L} (hx : ∀ i, x i ∈ H.toSubmodule ⊔ Submodule.span K (Set.range f))
    (hy : ∀ i, y i ∈ H.toSubmodule ⊔ Submodule.span K (Set.range f)) :
    φ ((List.ofFn (ρ ∘ x)).prod * (List.ofFn (σ ∘ y)).prod) = 0 := by
  -- the eigenspaces of the commutator with `ρ h + σ h`
  let E (c : ℕ) : Submodule K U := Module.End.eigenspace
    (LinearMap.mulLeft K (ρ h + σ h) - LinearMap.mulRight K (ρ h + σ h)) (-(c : K))
  have hE {c : ℕ} {u : U} : u ∈ E c ↔ (ρ h + σ h) * u - u * (ρ h + σ h) = -(c : K) • u :=
    Module.End.mem_eigenspace_iff
  have hmul (a b : ℕ) : E a * E b ≤ E (a + b) := by
    refine Submodule.mul_le.2 fun u hu v hv ↦ ?_
    rw [hE] at *
    have : (ρ h + σ h) * (u * v) - u * v * (ρ h + σ h) =
      ((ρ h + σ h) * u - u * (ρ h + σ h)) * v + u * ((ρ h + σ h) * v - v * (ρ h + σ h)) := by
      noncomm_ring
    rw [this, hu, hv, smul_mul_assoc, mul_smul_comm, ← add_smul, Nat.cast_add, neg_add]
  let N : Submodule K U := ⨆ c, E (c + 1)
  have hEN (c : ℕ) : E (c + 1) ≤ N := le_iSup (fun c ↦ E (c + 1)) c
  have hN0 : N * E 0 ≤ N := by
    rw [Submodule.iSup_mul]
    exact iSup_mono fun c ↦ hmul (c + 1) 0
  have h0N : E 0 * N ≤ N := by
    rw [Submodule.mul_iSup]
    exact iSup_mono fun c ↦ (hmul 0 (c + 1)).trans_eq (by rw [zero_add])
  have hNN : N * N ≤ N := by
    simp_rw [N, Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun c d ↦ (hmul (c + 1) (d + 1)).trans (hEN (c + 1 + d))
  have h1 : 1 ∈ E 0 := hE.2 (by simp)
  have hφN : N ≤ LinearMap.ker φ := by
    refine iSup_le fun c u hu ↦ ?_
    have := congrArg φ (hE.1 hu)
    rw [map_sub, hφ, sub_self, map_smul, eq_comm, smul_eq_zero, neg_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 c.succ_ne_zero)
  have key {τ : L →ₗ[K] U} (hτ : ∀ z, (ρ h + σ h) * τ z - τ z * (ρ h + σ h) = τ ⁅h, z⁆) {z : L}
      (hz : z ∈ H.toSubmodule ⊔ Submodule.span K (Set.range f)) :
      ∃ a ∈ H, τ a ∈ E 0 ∧ τ z - τ a ∈ N := by
    obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.1 hz
    refine ⟨a, ha, hE.2 (by simp [hτ, hH h hh a ha]), ?_⟩
    rw [map_add, add_sub_cancel_left]
    refine (Submodule.span_le (p := N.comap τ)).2 ?_ hg
    rintro _ ⟨i, rfl⟩
    refine hEN (m i - 1) ?_
    rw [hE, hτ, hf, map_smul, Nat.sub_add_cancel (hm i)]
  choose a ha ha0 haN using fun i ↦ key (τ := ρ) (fun z ↦ by
    rw [add_mul, mul_add, hρ, hρσ]; abel) (hx i)
  choose b hb hb0 hbN using fun i ↦ key (τ := σ) (fun z ↦ by
    rw [add_mul, mul_add, hσ, hρσ]; abel) (hy i)
  have := hφN (prod_sub_prod_mem (l := List.ofFn (fun i ↦ (ρ (x i), ρ (a i))) ++
    List.ofFn (fun i ↦ (σ (y i), σ (b i)))) h1 (hmul 0 0) h0N hN0 hNN ?_).2
  · simp only [List.map_append, List.map_ofFn, List.prod_append, LinearMap.mem_ker, map_sub,
      sub_eq_zero] at this
    refine this.trans ?_
    have hcomm {τ : L →ₗ[K] U} (hτ : ∀ x y, τ ⁅x, y⁆ = τ x * τ y - τ y * τ x) :
        ∀ u ∈ H.toSubmodule.map τ, ∀ v ∈ H.toSubmodule.map τ, Commute u v := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact sub_eq_zero.1 ((hτ u v).symm.trans (by rw [hH u hu v hv, map_zero]))
    refine map_prod_eq_zero_of_pow (hcomm hρ) (l := List.ofFn fun i ↦ ρ (a i))
      (φ := φ ∘ₗ LinearMap.mulRight K (List.ofFn fun i ↦ σ (b i)).prod) ?_ ?_
    · simpa [List.forall_mem_ofFn_iff] using fun i ↦ ⟨a i, ha i, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    refine map_prod_eq_zero_of_pow (hcomm hσ) (l := List.ofFn fun i ↦ σ (b i))
      (φ := φ ∘ₗ LinearMap.mulLeft K (ρ u ^ _)) ?_ ?_
    · simpa [List.forall_mem_ofFn_iff] using fun i ↦ ⟨b i, hb i, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact h0 u hu v hv _ _
  · simp only [List.mem_append, List.mem_ofFn]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨ha0 i, haN i⟩, ⟨hb0 i, hbN i⟩]

end StatementNotions.CommutingPairs
