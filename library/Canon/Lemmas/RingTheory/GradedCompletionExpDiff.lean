import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The exponentials of series that agree below a degree

If two series without constant term agree below degree `d`, their exponentials agree below
degree `d` and differ in degree `d` by the difference of the series.

## Main statements

* `GradedCompletion.component_exp_sub_component_exp`.
-/

namespace GradedCompletion

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜] {x y : GradedCompletion 𝒜} {d : ℕ}

theorem pow_succ_sub_pow_succ_mem_degreeGE (hx : x ∈ degreeGE 𝒜 1) (hy : y ∈ degreeGE 𝒜 1)
    (h : x - y ∈ degreeGE 𝒜 d) (m : ℕ) :
    x ^ (m + 1) - y ^ (m + 1) ∈ degreeGE 𝒜 (d + m) := by
  have hpow : ∀ i, y ^ i ∈ degreeGE 𝒜 i := fun i => by
    induction i with
    | zero => rw [degreeGE_zero]; exact Submodule.mem_top
    | succ i ih => rw [pow_succ]; exact mul_mem_degreeGE ih hy
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ x, pow_succ y, show x ^ (m + 1) * x - y ^ (m + 1) * y =
      (x ^ (m + 1) - y ^ (m + 1)) * x + y ^ (m + 1) * (x - y) by rw [sub_mul, mul_sub]; abel]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 := mul_mem_degreeGE ih hx
      exact h1
    · exact degreeGE_antitone 𝒜 (show d + (m + 1) ≤ m + 1 + d by omega)
        (mul_mem_degreeGE (hpow _) h)

variable [CharZero k]

/-- Exponentials of series that agree below degree `d`, compared in degree `d`. -/
theorem component_exp_sub_component_exp (hx : x ∈ degreeGE 𝒜 1) (hy : y ∈ degreeGE 𝒜 1)
    (h : x - y ∈ degreeGE 𝒜 d) :
    component 𝒜 d (exp x) - component 𝒜 d (exp y) = component 𝒜 d x - component 𝒜 d y := by
  rcases d with _ | d
  · rw [component_zero_exp, component_zero_exp, mem_degreeGE.1 hx 0 Nat.one_pos,
      mem_degreeGE.1 hy 0 Nat.one_pos, sub_self, sub_self]
  rw [component_exp, component_exp, ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · simp
  · intro m _ hm
    rcases m with _ | _ | m
    · simp
    · exact absurd rfl hm
    · rw [← smul_sub, ← map_sub, mem_degreeGE.1
        (pow_succ_sub_pow_succ_mem_degreeGE hx hy h (m + 1)) _ (by omega), smul_zero]
  · intro h'
    exact absurd (Finset.mem_range.2 (by omega)) h'

/-- The exponentials of series that agree below a degree agree below it. -/
theorem exp_sub_exp_mem_degreeGE (hx : x ∈ degreeGE 𝒜 1) (hy : y ∈ degreeGE 𝒜 1)
    (h : x - y ∈ degreeGE 𝒜 d) : exp x - exp y ∈ degreeGE 𝒜 d :=
  mem_degreeGE.2 fun e he => by
    rw [map_sub, component_exp_sub_component_exp hx hy (degreeGE_antitone 𝒜 he.le h), ← map_sub,
      mem_degreeGE.1 h e he]

end GradedCompletion
