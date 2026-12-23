/-
The state sum of a kink in a sum of highest weight modules.
-/
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.AddKink
import Canon.Lemmas.QuantumInvariant.WordTrace

/-!
# The unknots with framing `±1` in a sum of highest weight modules

On a sum of highest weight modules a kink acts on the block of colour `μ` by the twist scalar
`v ^ (μ, μ + 2ρ)`, so the state sum of a one-letter word on two strands, with the colour
`∑ μ, κ μ • V_μ` on its closure, is `∑ μ, κ μ * v ^ (±(μ, μ + 2ρ)) * dim_q (V_μ)`.  When the
coefficients are the quantum dimensions of the modules of a finite set of weights this is the
sum over the set of `dim_q (V_μ) ^ 2 * v ^ (±(μ, μ + 2ρ))`, a Gauss sum weighted by quantum
dimensions.

## Main results

* `QuantumInvariant.braidValue_kink_of_isHighestWeightSum`: the state sum of a one-letter word
  on two strands.
* `QuantumInvariant.braidValue_kink_eq_sum_sq`: the same for the colour whose coefficients are
  the quantum dimensions on a finite set of weights.
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup IsLinkValue CartanDatum

section Kink

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The trace over the second factor of a matrix on the tensor square, twisted by `G ⊗ G`, when
its partial trace twisted by `G` is the scalar `t x` on the basis vector `x`. -/
theorem sum_kronecker_mul_apply_of_partialTrace (G : Matrix ι ι K)
    (X : Matrix (ι × ι) (ι × ι) K) (t : ι → K)
    (h : ∀ x y, ∑ u, ∑ v, G v u * X (x, u) (y, v) = t x * (1 : Matrix ι ι K) x y) (a : ι) :
    ∑ a', ((G ⊗ₖ G) * X) (a, a') (a, a') = t a * G a a := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ x, ∑ a', ∑ y, G a x * G a' y * X (x, y) (a, a') =
      G a x * (t x * (1 : Matrix ι ι K) x a) := fun x => by
    rw [← h x a, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_eq_single a]
  · rw [Matrix.one_apply_eq]
    ring
  · intro x _ hx
    rw [Matrix.one_apply_ne hx, mul_zero, mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- **The unknots with framing `±1` in a sum of highest weight modules.**  The state sum of the
word `σ₀` (for `b` true) or `σ₀⁻¹` (for `b` false) on two strands, with the colour
`∑ μ, ω μ • V_μ` on the one component of its closure, is the sum over the basis vectors `a` of
`ω (col a)` times the twist scalar `v ^ (±(μ, μ + 2ρ))` of the colour `μ = col a` times the
diagonal entry of `K_{-2ρ}`. -/
theorem braidValue_kink_of_isHighestWeightSum
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    (b : Bool)
    (ω : ReshetikhinTuraev.Component ([(0, b)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col (braiding C s ρ ρ w₀) ([(0, b)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ω (ReshetikhinTuraev.Component.mk [(0, b)] 0) (col a) *
        (((s ^ ((if b then 1 else -1) * IsKnotValue.scaledCasimir C (col a)) : Kˣ) : K) *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a) := by
  rw [braidValue_two_strands_singleton]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  cases b
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, neg_one_mul]
    exact sum_kronecker_mul_apply_of_partialTrace _ _
      (fun x => ((s ^ (-IsKnotValue.scaledCasimir C (col x)) : Kˣ) : K))
      (fun x y => (partialTrace_braiding_of_isHighestWeightSum C s ρ hq hρ w₀ hw₀ x y).2) a
  · rw [if_pos rfl, if_pos rfl, one_mul]
    exact sum_kronecker_mul_apply_of_partialTrace _ _
      (fun x => ((s ^ IsKnotValue.scaledCasimir C (col x) : Kˣ) : K))
      (fun x y => (partialTrace_braiding_of_isHighestWeightSum C s ρ hq hρ w₀ hw₀ x y).1) a

open Classical in
/-- **The unknots with framing `±1` and a colour of quantum dimensions.**  Let the colour have
the coefficient `dim_q (V_μ)`, the trace of `K_{-2ρ}` on the block of colour `μ`, at the weights
`μ` of a finite set `T`, and `0` at the other weights.  Then the state sum of `σ₀` (for `b`
true) or `σ₀⁻¹` (for `b` false) on two strands is the sum over `T` of
`dim_q (V_μ) ^ 2 * v ^ (±(μ, μ + 2ρ))`. -/
theorem braidValue_kink_eq_sum_sq
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    (b : Bool) (T : Finset (I → ℤ)) (κ : (I → ℤ) → K)
    (hκ : ∀ μ, κ μ = if μ ∈ T then
      ∑ a, (if μ = col a then
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a else 0) else 0) :
    braidValue C s ρ col (braiding C s ρ ρ w₀) ([(0, b)] : List (Fin (2 - 1) × Bool))
        (fun _ => κ) =
      ∑ μ ∈ T, (∑ a, if μ = col a then
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a else 0) ^ 2 *
        ((s ^ ((if b then 1 else -1) * IsKnotValue.scaledCasimir C μ) : Kˣ) : K) := by
  rw [braidValue_kink_of_isHighestWeightSum C s ρ hq hρ hw₀ b]
  have h1 : ∀ μ ∈ T, (∑ a, if μ = col a then
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a else 0) ^ 2 *
      ((s ^ ((if b then 1 else -1) * IsKnotValue.scaledCasimir C μ) : Kˣ) : K) =
      ∑ a, if μ = col a then κ μ *
        (((s ^ ((if b then 1 else -1) * IsKnotValue.scaledCasimir C μ) : Kˣ) : K) *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a)
        else 0 := fun μ hμ => by
    rw [hκ μ, if_pos hμ, pow_two, mul_assoc, mul_comm (∑ a, _) ((s ^ _ : Kˣ) : K),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hμa : μ = col a
    · rw [if_pos hμa, if_pos hμa]
    · rw [if_neg hμa, if_neg hμa, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq' T (col a)]
  by_cases ha : col a ∈ T
  · rw [if_pos ha]
  · rw [if_neg ha, hκ (col a), if_neg ha, zero_mul]

end Kink

end QuantumInvariant
