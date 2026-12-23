import Canon.Lemmas.Subfactor.Bridge
import Canon.Lemmas.VonNeumann.BoundedVector
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Subfactor.PimsnerPopa

/-!
# The bridge theorem in the standard form of a factor

For von Neumann algebras `N ≤ M` on a Hilbert space `K`, with `M` a factor and `Ω` a cyclic
tracial unit vector for `M`, finite generation of `M` as a left `N`-module gives a finite
Pimsner–Popa basis of `M` for the conditional expectation onto `N` preserving the trace
`x ↦ ⟪Ω, x Ω⟫` (`TracialVector.exists_isQuasiBasis`).

This discharges the two hypotheses of `TracialVector.exists_pimsnerPopa_family`: the first by the
commutation theorem in vector form (`VonNeumannAlgebra.exists_mem_inner_apply_eq_of_mem_commutant`),
the second by uniqueness of the trace on the commutant of `M`, which is a factor with trace
`r ↦ ⟪Ω, r Ω⟫` (`VonNeumannAlgebra.IsTrace.vecSum_eq_of_isFactor`).
-/

open scoped InnerProductSpace

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {N M : VonNeumannAlgebra K} {Ω : K}

/-- A cyclic tracial vector for `M` is tracial for the commutant of `M`. -/
theorem IsTracial.commutant (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) :
    IsTracial M.commutant Ω := by
  intro r hr s hs
  have hbal := htr.isBalanced
  obtain ⟨m, hm, hmr⟩ := exists_mem_apply_eq hcyc hbal hr
  obtain ⟨m', hm', hms⟩ := exists_mem_apply_eq hcyc hbal hs
  have h1 : (r * s) Ω = (m' * m) Ω := by
    rw [mul_apply_eq_comp, ← hms, ← mul_apply_eq_comp,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hr m' hm', mul_apply_eq_comp, ← hmr,
      mul_apply_eq_comp]
  have h2 : (s * r) Ω = (m * m') Ω := by
    rw [mul_apply_eq_comp, ← hmr, ← mul_apply_eq_comp,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hs m hm, mul_apply_eq_comp, ← hms,
      mul_apply_eq_comp]
  rw [h1, h2]
  exact htr m' hm' m hm

/-- The commutant of a factor is a factor. -/
theorem isFactor_commutant (hM : M.IsFactorB) : M.commutant.IsFactorB := by
  intro z hz hz'
  rw [M.commutant_commutant] at hz'
  exact hM z hz' hz

/-- The vector functional of a cyclic tracial unit vector of `M` is a trace of the commutant of
`M`. -/
theorem isTrace_commutant (hΩ : ‖Ω‖ = 1) (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) :
    M.commutant.IsTrace (fun r => ⟪Ω, r Ω⟫_ℂ) := by
  refine ⟨⟨fun n => if n = 0 then Ω else 0, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : n ≠ 0 := by simpa using hn
    simp [this]
  · intro x hx
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp
  · show ⟪Ω, (1 : K →L[ℂ] K) Ω⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  · exact fun x hx y hy => IsTracial.commutant hcyc htr x hx y hy
  · intro x hx h
    refine hcyc.eq_zero_of_apply_eq_zero hx ?_
    have h' : ⟪Ω, (star x * x) Ω⟫_ℂ = 0 := h
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h'
    exact inner_self_eq_zero.mp h'

/-- **Bridge theorem in the standard form of a factor.** Let `N ≤ M` be von Neumann algebras
with `M` a factor, and `Ω` a cyclic tracial unit vector for `M`. If `M` is generated as a left
`N`-module by finitely many elements, then there are `u i` in `M` with `x = ∑ i, u i * c i`
whenever `x` is in `M` and `c i` in `N` satisfies `⟪Ω, c i a Ω⟫ = ⟪Ω, star (u i) x a Ω⟫` for all
`a` in `N`. -/
theorem exists_pimsnerPopa_family_of_isFactor (hNM : N ≤ M) (hM : M.IsFactorB) (hΩ : ‖Ω‖ = 1)
    (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) {n : ℕ} (b : Fin n → K →L[ℂ] K)
    (hb : ∀ i, b i ∈ M)
    (hgen : ∀ x ∈ M, ∃ a : Fin n → K →L[ℂ] K, (∀ i, a i ∈ N) ∧ ∑ i, a i * b i = x) :
    ∃ u : Fin n → K →L[ℂ] K, (∀ i, u i ∈ M) ∧ ∀ x ∈ M, ∀ c : Fin n → K →L[ℂ] K,
      (∀ i, c i ∈ N) →
      (∀ i, ∀ a ∈ N, ⟪Ω, (c i * a) Ω⟫_ℂ = ⟪Ω, (star (u i) * x * a) Ω⟫_ℂ) →
      ∑ i, u i * c i = x := by
  have hbal := htr.isBalanced
  have hcyc' := hcyc.commutant hbal
  refine exists_pimsnerPopa_family hNM hcyc htr b hb hgen ?_ ?_
  · intro T hT
    refine VonNeumannAlgebra.exists_mem_inner_apply_eq_of_mem_commutant N Ω
      (fun a ha b hb => htr a (hNM ha) b (hNM hb)) ?_ hT
    intro a ha h
    have : a ∈ M.commutant.commutant := by
      rw [M.commutant_commutant]
      exact hNM ha
    exact hcyc'.eq_zero_of_apply_eq_zero this h
  · intro ζ hζ r hr
    let Z : lp (fun _ : Fin n => K) 2 := ⟨ζ, memℓp_gen Summable.of_finite⟩
    have hZ : ∀ a : K →L[ℂ] K, VonNeumannAlgebra.vecSum Z a = ∑ i, ⟪ζ i, a (ζ i)⟫_ℂ := by
      intro a
      rw [VonNeumannAlgebra.vecSum_eq_tsum, tsum_fintype]
    have h := (isTrace_commutant hΩ hcyc htr).vecSum_eq_of_isFactor (isFactor_commutant hM) Z
      (fun a ha b hb => by rw [hZ, hZ]; exact hζ a ha b hb) hr
    rw [hZ, hZ] at h
    simpa using h

/-- The vector functional of a cyclic tracial unit vector of `M` is a trace of `M`. -/
theorem isTrace_of_isCyclic (hΩ : ‖Ω‖ = 1) (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) :
    M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) := by
  have hbal := htr.isBalanced
  have hcyc' := hcyc.commutant hbal
  refine ⟨⟨fun n => if n = 0 then Ω else 0, ?_, ?_⟩, ?_, htr, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : n ≠ 0 := by simpa using hn
    simp [this]
  · intro x hx
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp
  · show ⟪Ω, (1 : K →L[ℂ] K) Ω⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  · intro x hx h
    have hx' : x ∈ M.commutant.commutant := by
      rw [M.commutant_commutant]
      exact hx
    refine hcyc'.eq_zero_of_apply_eq_zero hx' ?_
    have h' : ⟪Ω, (star x * x) Ω⟫_ℂ = 0 := h
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h'
    exact inner_self_eq_zero.mp h'

/-- **Bridge theorem in the standard form of a factor, with the conditional expectation.** Let
`N ≤ M` be von Neumann algebras with `M` a factor and `Ω` a cyclic tracial unit vector for `M`.
If `M` is generated as a left `N`-module by finitely many elements, then `M` has a finite
Pimsner–Popa basis for the conditional expectation onto `N` that preserves the trace
`x ↦ ⟪Ω, x Ω⟫`. -/
theorem exists_isQuasiBasis (hNM : N ≤ M) (hM : M.IsFactorB) (hΩ : ‖Ω‖ = 1)
    (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) {n : ℕ} (b : Fin n → K →L[ℂ] K)
    (hb : ∀ i, b i ∈ M)
    (hgen : ∀ x ∈ M, ∃ a : Fin n → K →L[ℂ] K, (∀ i, a i ∈ N) ∧ ∑ i, a i * b i = x) :
    ∃ u : Fin n → K →L[ℂ] K, Subfactor.IsQuasiBasis M
      (VonNeumannAlgebra.traceExpectation N fun x => ⟪Ω, x Ω⟫_ℂ) u := by
  obtain ⟨u, hu, h⟩ := exists_pimsnerPopa_family_of_isFactor hNM hM hΩ hcyc htr b hb hgen
  have hτ := isTrace_of_isCyclic hΩ hcyc htr
  refine ⟨u, hu, fun x hx => ?_⟩
  have hux : ∀ i, star (u i) * x ∈ M := fun i => mul_mem (star_mem (hu i)) hx
  exact h x hx _ (fun i => hτ.traceExpectation_mem hNM (hux i))
    fun i a ha => hτ.traceExpectation_mul hNM (hux i) ha

end TracialVector
