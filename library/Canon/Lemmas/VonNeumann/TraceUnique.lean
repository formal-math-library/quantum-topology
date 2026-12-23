import Canon.Lemmas.VonNeumann.RadonNikodym
import Canon.Lemmas.VonNeumann.Trace

/-!
# Uniqueness of the trace on a factor

Let `M` be a factor on a Hilbert space `H` carrying a faithful normal trace `τ`
(`VonNeumannAlgebra.IsTrace`).

* `VonNeumannAlgebra.vecSum_one_mul_vecSum_eq_of_isFactor`: a normal positive tracial functional
  on `M`, given as a vector-sum functional, is proportional to any faithful one;
* `VonNeumannAlgebra.IsTrace.vecSum_eq_of_isFactor`: such a functional `φ` equals `φ 1 • τ` on `M`;
* `VonNeumannAlgebra.IsTrace.eq_of_isFactor`: two traces of a factor agree on it.

The proof applies the Radon–Nikodym lemma `VonNeumannAlgebra.exists_radonNikodym` to the sum of the
two functionals, realised as the vector-sum functional of the concatenated family
`VonNeumannAlgebra.lpSumElim`; the Radon–Nikodym derivative is central, hence a scalar.
-/

open scoped InnerProductSpace ComplexOrder ENNReal

namespace VonNeumannAlgebra

variable {ι ι' : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Concatenation of two square-summable families, indexed by the disjoint union. -/
noncomputable def lpSumElim (ξ : lp (fun _ : ι => H) 2) (ζ : lp (fun _ : ι' => H) 2) :
    lp (fun _ : ι ⊕ ι' => H) 2 :=
  ⟨Sum.elim ξ ζ, by
    apply memℓp_gen
    refine Summable.sum _ ?_ ?_
    · simpa [Function.comp_def] using (lp.memℓp ξ).summable (by norm_num)
    · simpa [Function.comp_def] using (lp.memℓp ζ).summable (by norm_num)⟩

omit [InnerProductSpace ℂ H] in
/-- Coordinates of a concatenated family on the left summand. -/
@[simp] theorem lpSumElim_inl (ξ : lp (fun _ : ι => H) 2) (ζ : lp (fun _ : ι' => H) 2) (i : ι) :
    lpSumElim ξ ζ (Sum.inl i) = ξ i := rfl

omit [InnerProductSpace ℂ H] in
/-- Coordinates of a concatenated family on the right summand. -/
@[simp] theorem lpSumElim_inr (ξ : lp (fun _ : ι => H) 2) (ζ : lp (fun _ : ι' => H) 2) (i : ι') :
    lpSumElim ξ ζ (Sum.inr i) = ζ i := rfl

/-- The `ℓ²` inner product of concatenated families is the sum of the inner products. -/
theorem inner_lpSumElim (ξ ξ' : lp (fun _ : ι => H) 2) (ζ ζ' : lp (fun _ : ι' => H) 2) :
    ⟪lpSumElim ξ ζ, lpSumElim ξ' ζ'⟫_ℂ = ⟪ξ, ξ'⟫_ℂ + ⟪ζ, ζ'⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact Summable.tsum_sum (f := fun i => ⟪lpSumElim ξ ζ i, lpSumElim ξ' ζ' i⟫_ℂ)
    (lp.summable_inner ξ ξ') (lp.summable_inner ζ ζ')

/-- Applying an operator coordinatewise commutes with concatenation. -/
theorem ampApply_lpSumElim (ξ : lp (fun _ : ι => H) 2) (ζ : lp (fun _ : ι' => H) 2)
    (a : H →L[ℂ] H) :
    ampApply (lpSumElim ξ ζ) a = lpSumElim (ampApply ξ a) (ampApply ζ a) := by
  ext i
  cases i <;> simp

/-- The vector-sum functional of a concatenated family is the sum of the two vector-sum
functionals. -/
theorem vecSum_lpSumElim (ξ : lp (fun _ : ι => H) 2) (ζ : lp (fun _ : ι' => H) 2)
    (a : H →L[ℂ] H) : vecSum (lpSumElim ξ ζ) a = vecSum ξ a + vecSum ζ a := by
  rw [vecSum, ampApply_lpSumElim, inner_lpSumElim]; rfl

variable [CompleteSpace H]

/-- Faithfulness of a vector-sum functional on `star`-closed sets in the form `ω (d * d⋆) = 0`
forces `d = 0`. -/
theorem eq_zero_of_vecSum_mul_star (N : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    (hf : ∀ a ∈ N, ampApply ξ a = 0 → a = 0) {d : H →L[ℂ] H} (hd : d ∈ N)
    (h : vecSum ξ (d * star d) = 0) : d = 0 := by
  have h1 : vecSum ξ (star (star d) * star d) = 0 := by rwa [star_star]
  rw [vecSum_star_mul_self] at h1
  have h2 : ‖ampApply ξ (star d)‖ = 0 := by
    have : ‖ampApply ξ (star d)‖ ^ 2 = 0 := by exact_mod_cast h1
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have h3 := hf _ (star_mem hd) (norm_eq_zero.mp h2)
  simpa using congrArg star h3

/-- **Proportionality of normal traces on a factor.** Let `M` be a factor on which the vector-sum
functional `ω` of `ξ` is tracial and faithful, and let the vector-sum functional `φ` of `ζ` be
tracial on `M`. Then `ω 1 * φ a = φ 1 * ω a` for all `a ∈ M`. -/
theorem vecSum_one_mul_vecSum_eq_of_isFactor (M : VonNeumannAlgebra H) (hM : M.IsFactorB)
    (ξ : lp (fun _ : ι => H) 2) (ζ : lp (fun _ : ι' => H) 2)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0)
    (htr' : ∀ a ∈ M, ∀ b ∈ M, vecSum ζ (a * b) = vecSum ζ (b * a))
    {a : H →L[ℂ] H} (ha : a ∈ M) :
    vecSum ξ 1 * vecSum ζ a = vecSum ζ 1 * vecSum ξ a := by
  set Θ := lpSumElim ξ ζ with hΘ
  have hω : ∀ b, vecSum Θ b = vecSum ξ b + vecSum ζ b := vecSum_lpSumElim ξ ζ
  have hΘtr : ∀ b ∈ M, ∀ c ∈ M, vecSum Θ (b * c) = vecSum Θ (c * b) := by
    intro b hb c hc
    rw [hω, hω, htr b hb c hc, htr' b hb c hc]
  have hΘf : ∀ b ∈ M, ampApply Θ b = 0 → b = 0 := by
    intro b hb h0
    apply hf b hb
    ext i
    have := congrArg (fun η : lp (fun _ : ι ⊕ ι' => H) 2 => η (Sum.inl i)) h0
    simpa [hΘ] using this
  have hφ : ∀ b, ⟪lpSumElim ξ (0 : lp (fun _ : ι' => H) 2), ampApply Θ b⟫_ℂ = vecSum ξ b := by
    intro b
    rw [hΘ, ampApply_lpSumElim, inner_lpSumElim, inner_zero_left, add_zero]; rfl
  obtain ⟨h, hhM, -, -, hh⟩ := exists_radonNikodym M Θ (lpSumElim ξ 0) hΘtr hΘf (by
    intro b hb hb0
    rw [hφ, hω]
    exact ⟨vecSum_nonneg ξ hb0, le_add_of_nonneg_right (vecSum_nonneg ζ hb0)⟩)
  simp only [hφ] at hh
  -- `h` is central
  have hcomm : ∀ b ∈ M, h * b = b * h := by
    intro b hb
    have key : ∀ c ∈ M, vecSum Θ ((h * b - b * h) * c) = 0 := by
      intro c hc
      rw [sub_mul, vecSum_sub, mul_assoc, ← hh _ (mul_mem hb hc), mul_assoc,
        hΘtr b hb (h * c) (mul_mem hhM hc), mul_assoc, ← hh _ (mul_mem hc hb), htr b hb c hc,
        sub_self]
    have hd : h * b - b * h ∈ M := sub_mem (mul_mem hhM hb) (mul_mem hb hhM)
    exact sub_eq_zero.mp (eq_zero_of_vecSum_mul_star M Θ hΘf hd (key _ (star_mem hd)))
  have hcent : h ∈ M.commutant := by
    rw [mem_commutant_iff]
    intro b hb
    exact (hcomm b hb).symm
  obtain ⟨c, hc⟩ := hM h hhM hcent
  have hval : ∀ b ∈ M, vecSum ξ b = c * (vecSum ξ b + vecSum ζ b) := by
    intro b hb
    calc vecSum ξ b = vecSum Θ (h * b) := hh b hb
      _ = c * (vecSum ξ b + vecSum ζ b) := by
        rw [hc, smul_mul_assoc, one_mul, vecSum_smul, hω]
  have h1 := hval 1 (one_mem M)
  have h2 := hval a ha
  linear_combination (vecSum ξ a + vecSum ζ a) * h1 - (vecSum ξ 1 + vecSum ζ 1) * h2

namespace IsTrace

variable {M N : VonNeumannAlgebra H} {τ τ' : (H →L[ℂ] H) → ℂ}

/-- A trace of `M` restricts to a trace of every von Neumann subalgebra of `M`. -/
theorem of_le (hτ : M.IsTrace τ) (hNM : N ≤ M) : N.IsTrace τ := by
  obtain ⟨⟨ξ, hξ, hval⟩, h1, htr, hf⟩ := hτ
  exact ⟨⟨ξ, hξ, fun x hx => hval x (hNM hx)⟩, h1, fun x hx y hy => htr x (hNM hx) y (hNM hy),
    fun x hx => hf x (hNM hx)⟩

/-- A trace of `M` is, on `M`, the vector-sum functional of a square-summable sequence `Ξ`, and
`a ↦ (a Ξ_n)_n` is injective on `M`. -/
theorem exists_vecSum (hτ : M.IsTrace τ) :
    ∃ Ξ : lp (fun _ : ℕ => H) 2, (∀ x ∈ M, τ x = vecSum Ξ x) ∧
      ∀ a ∈ M, ampApply Ξ a = 0 → a = 0 := by
  obtain ⟨⟨ξ, hξ, hval⟩, h1, htr, hf⟩ := hτ
  have hmem : Memℓp ξ 2 := memℓp_gen (by simpa using hξ)
  have hv : ∀ x ∈ M, τ x = vecSum (⟨ξ, hmem⟩ : lp (fun _ : ℕ => H) 2) x := by
    intro x hx
    rw [hval x hx, vecSum_eq_tsum]
  refine ⟨⟨ξ, hmem⟩, hv, fun a ha h0 => hf a ha ?_⟩
  rw [hv _ (mul_mem (star_mem ha) ha), vecSum_star_mul_self, h0]
  simp

/-- **Uniqueness of the trace on a factor**, in the strong form: a tracial vector-sum functional
`φ` on a factor `M` with trace `τ` is the multiple `φ 1 • τ` of the trace. -/
theorem vecSum_eq_of_isFactor (hM : M.IsFactorB) (hτ : M.IsTrace τ) (ζ : lp (fun _ : ι' => H) 2)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ζ (a * b) = vecSum ζ (b * a)) {a : H →L[ℂ] H} (ha : a ∈ M) :
    vecSum ζ a = vecSum ζ 1 * τ a := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have h := vecSum_one_mul_vecSum_eq_of_isFactor M hM Ξ ζ
    (fun a ha b hb => by
      rw [← hΞ _ (mul_mem ha hb), ← hΞ _ (mul_mem hb ha), hτ.mul_comm ha hb]) hΞf htr ha
  rwa [← hΞ 1 (one_mem M), ← hΞ a ha, hτ.map_one, one_mul] at h

/-- **Uniqueness of the trace on a factor**: two traces of a factor agree on it. -/
theorem eq_of_isFactor (hM : M.IsFactorB) (hτ : M.IsTrace τ) (hτ' : M.IsTrace τ')
    {a : H →L[ℂ] H} (ha : a ∈ M) : τ' a = τ a := by
  obtain ⟨Ξ', hΞ', -⟩ := hτ'.exists_vecSum
  have h := hτ.vecSum_eq_of_isFactor hM Ξ'
    (fun a ha b hb => by
      rw [← hΞ' _ (mul_mem ha hb), ← hΞ' _ (mul_mem hb ha), hτ'.mul_comm ha hb]) ha
  rwa [← hΞ' 1 (one_mem M), ← hΞ' a ha, hτ'.map_one, one_mul] at h

end IsTrace

end VonNeumannAlgebra
