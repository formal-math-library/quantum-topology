import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.TraceExpectation

/-!
# Reduction of the Jones index to the index of the trace-preserving expectation

For factors `N ≤ M` with a trace `τ` of `M`, the Jones index of `N` in `M` is the index of the
trace-preserving conditional expectation `VonNeumannAlgebra.traceExpectation N τ` as soon as a
finite Jones index yields a finite Pimsner–Popa basis of that expectation.  Under this
hypothesis (named `hbasis` below) the index is `1` exactly when `N = M` and it is multiplicative
along `N ≤ M ≤ P`.
-/

open scoped ENNReal NNReal

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {N M P : VonNeumannAlgebra H} {E E' : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {τ : (H →L[ℂ] H) → ℂ}

/-- The index of a map on `M` depends only on the values of the map on `M`. -/
theorem quasiBasisIndex_congr (h : ∀ x ∈ M, E x = E' x) :
    quasiBasisIndex M E = quasiBasisIndex M E' := by
  unfold quasiBasisIndex
  refine iInf_congr fun r => iInf_congr_Prop ⟨?_, ?_⟩ fun _ => rfl
  · rintro ⟨n, b, hb, hs⟩
    exact ⟨n, b, hb.congr h, hs⟩
  · rintro ⟨n, b, hb, hs⟩
    exact ⟨n, b, hb.congr fun x hx => (h x hx).symm, hs⟩

/-- A Hilbert space carrying a von Neumann algebra with a trace is nonzero. -/
theorem nontrivial_of_isTrace (hτ : M.IsTrace τ) : Nontrivial H := by
  by_contra hH
  rw [not_nontrivial_iff_subsingleton] at hH
  have h1 : (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
  have h2 := hτ.map_one
  rw [h1, hτ.map_zero] at h2
  exact zero_ne_one h2

/-- In a factor `M`, the sum `∑ i, b i * star (b i)` of a Pimsner–Popa basis for a conditional
expectation is a nonnegative real multiple of the identity. -/
theorem IsQuasiBasis.exists_sum_eq_smul_one [Nontrivial H] (hM : M.IsFactorB)
    (hE : IsExpectation N M E) {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) :
    ∃ r : ℝ≥0, ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) := by
  have hZ : ∑ i, b i * star (b i) ∈ M :=
    sum_mem fun i _ => mul_mem (hb.mem i) (star_mem (hb.mem i))
  obtain ⟨c, hc⟩ := hM _ hZ
    (VonNeumannAlgebra.mem_commutant_iff.mpr fun x hx => hb.sum_mul_star_comm hE hx)
  have hc0 : 0 ≤ c • (1 : H →L[ℂ] H) := by
    rw [← hc]
    exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg _
  obtain ⟨r, rfl⟩ := exists_nnreal_of_smul_one_nonneg hc0
  exact ⟨r, hc⟩

/-- A conditional expectation onto a subalgebra of a factor `M` that has a finite Pimsner–Popa
basis has finite index. -/
theorem IsQuasiBasis.quasiBasisIndex_ne_top [Nontrivial H] (hM : M.IsFactorB)
    (hE : IsExpectation N M E) {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) : quasiBasisIndex M E ≠ ⊤ := by
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM hE
  rw [quasiBasisIndex_eq hE hb hr]
  exact ENNReal.coe_ne_top

/-- The Jones index of an algebra with a trace in itself is `1`. -/
theorem jonesIndex_self (hN : ∃ τ, N.IsTrace τ) : VonNeumannAlgebra.jonesIndex N N = 1 := by
  have hd : VonNeumannAlgebra.IsDualBasis N N (fun _ : Fin 1 => (1 : H →L[ℂ] H))
      (fun _ x => x) :=
    ⟨fun _ => one_mem N, fun _ x hx => hx, fun _ x _ y _ => rfl, fun _ a _ x _ => rfl,
      fun x _ => by simp⟩
  have h := VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis le_rfl hN hd 1 fun τ hτ => by
    simp [hτ.map_one]
  simpa using h

section Reduction

variable (hbasis : ∀ (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ), N.IsFactorB →
  M.IsFactorB → N ≤ M → M.IsTrace τ → VonNeumannAlgebra.jonesIndex N M ≠ ⊤ →
  ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H),
    IsQuasiBasis M (VonNeumannAlgebra.traceExpectation N τ) b)

include hbasis

/-- Granted that a finite Jones index yields a finite Pimsner–Popa basis of the trace-preserving
expectation, the Jones index of factors `N ≤ M` with a trace `τ` of `M` is the index of the
trace-preserving conditional expectation. -/
theorem jonesIndex_eq_quasiBasisIndex_traceExpectation (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) :
    VonNeumannAlgebra.jonesIndex N M =
      quasiBasisIndex M (VonNeumannAlgebra.traceExpectation N τ) := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hNM
  have hτE : ∀ x ∈ M, τ (VonNeumannAlgebra.traceExpectation N τ x) = τ x :=
    fun x hx => hτ.traceExpectation_trace hNM hx
  by_cases h : quasiBasisIndex M (VonNeumannAlgebra.traceExpectation N τ) = ⊤
  · rw [h]
    by_contra hne
    obtain ⟨n, b, hb⟩ := hbasis N M τ hN hM hNM hτ hne
    exact hb.quasiBasisIndex_ne_top hM hE h
  · exact jonesIndex_eq_quasiBasisIndex hN hE hτ hτE h

/-- Granted that a finite Jones index yields a finite Pimsner–Popa basis of the trace-preserving
expectation, the Jones index of factors `N ≤ M` with a trace on `M` is `1` exactly when
`N = M`. -/
theorem jonesIndex_eq_one_iff_of_basis (hN : N.IsFactorB) (hM : M.IsFactorB) (hNM : N ≤ M)
    (hτ : M.IsTrace τ) : VonNeumannAlgebra.jonesIndex N M = 1 ↔ N = M := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  rw [jonesIndex_eq_quasiBasisIndex_traceExpectation hbasis hN hM hNM hτ]
  exact quasiBasisIndex_eq_one_iff (hτ.isExpectation_traceExpectation hNM)

/-- Granted that a finite Jones index yields a finite Pimsner–Popa basis of the trace-preserving
expectation, the Jones index is multiplicative along factors `N ≤ M ≤ P` with a trace on `P`. -/
theorem jonesIndex_mul_of_basis (hN : N.IsFactorB) (hM : M.IsFactorB) (hP : P.IsFactorB)
    (hNM : N ≤ M) (hMP : M ≤ P) (hτ : P.IsTrace τ) :
    VonNeumannAlgebra.jonesIndex N P =
      VonNeumannAlgebra.jonesIndex M P * VonNeumannAlgebra.jonesIndex N M := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hτM : M.IsTrace τ := hτ.of_le hMP
  have hE := hτM.isExpectation_traceExpectation hNM
  have hF := hτ.isExpectation_traceExpectation hMP
  rw [jonesIndex_eq_quasiBasisIndex_traceExpectation hbasis hN hP (hNM.trans hMP) hτ,
    jonesIndex_eq_quasiBasisIndex_traceExpectation hbasis hM hP hMP hτ,
    jonesIndex_eq_quasiBasisIndex_traceExpectation hbasis hN hM hNM hτM,
    ← quasiBasisIndex_comp hE hF fun z hz hc =>
      hM z hz (VonNeumannAlgebra.mem_commutant_iff.mpr hc)]
  exact quasiBasisIndex_congr fun x hx => (hτ.traceExpectation_traceExpectation hNM hMP hx).symm

end Reduction

end Subfactor
