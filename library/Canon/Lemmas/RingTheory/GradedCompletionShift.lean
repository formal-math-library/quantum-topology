import Canon.Lemmas.RingTheory.GradedCompletionFlow

/-!
# Operators on a graded completion given by homogeneous maps

A sequence of linear maps `E 0, E 1, E 2, …` of a graded algebra, of which `E i` raises the
degree by `i`, defines an operator `∑ E i` on the graded completion: the term of degree `d` of
the value at `h` is the sum of the `E i (h_j)` with `i + j = d`.

## Main definitions

* `GradedCompletion.shiftOp E hE`: the operator `∑ E i` on the completion.

## Main statements

* `GradedCompletion.shiftOp_mul`: if every `E i` has the Leibniz rule on homogeneous elements,
  the operator is a derivation of the completion.
* `GradedCompletion.raisesDegree_shiftOp`: if `E 0` vanishes, the operator raises the degree.
* `GradedCompletion.component_expOp_sub_mem`: if the terms of the values of an operator lie in
  a submodule, so do the terms of `exp E (h) - h`.
-/

open Finset

namespace GradedCompletion

open PowerSeries

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜]

/-- The operator `∑ E i` on a graded completion, for a sequence of linear maps of which `E i`
raises the degree by `i`: the term of degree `d` of its value at `h` is the sum of the
`E i (h_j)` over `i + j = d`. -/
noncomputable def shiftOp (E : ℕ → A →ₗ[k] A) (hE : ∀ i j, ∀ a ∈ 𝒜 j, E i a ∈ 𝒜 (i + j)) :
    Module.End k (GradedCompletion 𝒜) where
  toFun h := ⟨PowerSeries.mk fun d => ∑ p ∈ antidiagonal d, E p.1 (component 𝒜 p.2 h),
    fun d => by
      rw [coeff_mk]
      refine Submodule.sum_mem _ fun p hp => ?_
      have h1 := hE p.1 p.2 _ (component_mem p.2 h)
      rwa [mem_antidiagonal.mp hp] at h1⟩
  map_add' f g := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_add]
    simp only [component_apply, coeff_mk, map_add, sum_add_distrib]
  map_smul' r f := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_smul]
    simp only [component_apply, coeff_mk, map_smul, RingHom.id_apply, smul_sum]

/-- The term of degree `d` of the value of the operator `∑ E i`. -/
theorem component_shiftOp (E : ℕ → A →ₗ[k] A) (hE : ∀ i j, ∀ a ∈ 𝒜 j, E i a ∈ 𝒜 (i + j))
    (h : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 d (shiftOp E hE h) = ∑ p ∈ antidiagonal d, E p.1 (component 𝒜 p.2 h) :=
  coeff_mk d fun d => ∑ p ∈ antidiagonal d, E p.1 (component 𝒜 p.2 h)

/-- If every `E i` has the Leibniz rule on homogeneous elements, the operator `∑ E i` is a
derivation of the completion. -/
theorem shiftOp_mul {E : ℕ → A →ₗ[k] A} (hE : ∀ i j, ∀ a ∈ 𝒜 j, E i a ∈ 𝒜 (i + j))
    (hL : ∀ i p q, ∀ a ∈ 𝒜 p, ∀ b ∈ 𝒜 q, E i (a * b) = E i a * b + a * E i b)
    (f g : GradedCompletion 𝒜) :
    shiftOp E hE (f * g) = shiftOp E hE f * g + f * shiftOp E hE g := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, component_shiftOp, component_mul, component_mul]
  simp only [component_shiftOp, component_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ p ∈ antidiagonal d, ∑ q ∈ antidiagonal p.2,
      E p.1 (component 𝒜 q.1 f * component 𝒜 q.2 g) =
      ∑ q ∈ antidiagonal p.2, E p.1 (component 𝒜 q.1 f) * component 𝒜 q.2 g +
        ∑ q ∈ antidiagonal p.2, component 𝒜 q.1 f * E p.1 (component 𝒜 q.2 g) := by
    intro p _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ => hL p.1 q.1 q.2 _ (component_mem q.1 f) _ (component_mem q.2 g)
  rw [sum_congr rfl h1, sum_add_distrib]
  congr 1
  · simp only [Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨i, _j⟩, ⟨a, b⟩⟩ ↦ ⟨(i + a, b), (i, a)⟩)
      (fun ⟨⟨_p, q⟩, ⟨i, a⟩⟩ ↦ ⟨(i, a + q), (a, q)⟩) <;> aesop (add simp [add_assoc])
  · simp only [Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨i, _j⟩, ⟨a, b⟩⟩ ↦ ⟨(a, i + b), (i, b)⟩)
      (fun ⟨⟨p, _q⟩, ⟨i, b⟩⟩ ↦ ⟨(i, p + b), (p, b)⟩) <;> aesop (add simp [add_left_comm])

/-- If `E 0` vanishes on the homogeneous elements, the operator `∑ E i` raises the degree. -/
theorem raisesDegree_shiftOp {E : ℕ → A →ₗ[k] A} (hE : ∀ i j, ∀ a ∈ 𝒜 j, E i a ∈ 𝒜 (i + j))
    (h0 : ∀ j, ∀ a ∈ 𝒜 j, E 0 a = 0) : RaisesDegree (shiftOp E hE) := by
  intro n x hx
  rw [mem_degreeGE] at hx ⊢
  intro d hd
  rw [component_shiftOp]
  refine sum_eq_zero fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  by_cases h : p.2 < n
  · rw [hx p.2 h, map_zero]
  · obtain h1 : p.1 = 0 := by omega
    rw [h1]
    exact h0 p.2 _ (component_mem p.2 x)

/-- The value of the operator `∑ E i` at a homogeneous element `a` of degree `j`: its term of
degree `d ≥ j` is `E (d - j) a`, and the terms of lower degree vanish. -/
theorem component_shiftOp_ofHomogeneous (E : ℕ → A →ₗ[k] A)
    (hE : ∀ i j, ∀ a ∈ 𝒜 j, E i a ∈ 𝒜 (i + j)) (j : ℕ) (a : 𝒜 j) (d : ℕ) :
    component 𝒜 d (shiftOp E hE (ofHomogeneous 𝒜 j a)) =
      if j ≤ d then E (d - j) (a : A) else 0 := by
  rw [component_shiftOp]
  split_ifs with hjd
  · rw [sum_eq_single (d - j, j)]
    · rw [component_ofHomogeneous_self]
    · intro p hp hne
      have hp' := mem_antidiagonal.mp hp
      have h2 : p.2 ≠ j := by
        rintro rfl
        exact hne (Prod.ext (by simp only; omega) rfl)
      rw [component_ofHomogeneous, if_neg h2, map_zero]
    · intro h
      exact absurd (mem_antidiagonal.mpr (Nat.sub_add_cancel hjd)) h
  · refine sum_eq_zero fun p hp => ?_
    have hp' := mem_antidiagonal.mp hp
    rw [component_ofHomogeneous, if_neg (by omega), map_zero]

/-- If all the terms of the values of an operator `E` lie in a submodule `L` of the algebra,
then so do the terms of `exp E (h) - h`, for every `h`. -/
theorem component_expOp_sub_mem {E : Module.End k (GradedCompletion 𝒜)} {L : Submodule k A}
    (hL : ∀ (h : GradedCompletion 𝒜) (d : ℕ), component 𝒜 d (E h) ∈ L)
    (h : GradedCompletion 𝒜) (d : ℕ) : component 𝒜 d (expOp E h) - component 𝒜 d h ∈ L := by
  rw [component_expOp, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, Module.End.one_apply, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
  rw [pow_succ', Module.End.mul_apply]
  exact hL _ d

end GradedCompletion
