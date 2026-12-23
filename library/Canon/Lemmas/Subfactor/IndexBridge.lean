import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# From a Pimsner–Popa basis to the Jones index

A Pimsner–Popa basis `b` of `M` for a conditional expectation `E` onto `N` gives the finite dual
basis `(star (b i), x ↦ E (x * b i))` of the left `N`-module `M`
(`Subfactor.IsQuasiBasis.isDualBasis`).  When `E` preserves a trace `τ` of `M` and the
trace of `N` is unique, the Hattori–Stallings rank of this dual basis is the scalar
`∑ i, b i * star (b i)`, so the Jones index of `N` in `M` is the index of `E`
(`Subfactor.jonesIndex_eq_of_isQuasiBasis`, `Subfactor.jonesIndex_eq_quasiBasisIndex`).
-/

open scoped ENNReal NNReal

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {τ : (H →L[ℂ] H) → ℂ}

/-- A Pimsner–Popa basis `b` of `M` for a conditional expectation `E` onto `N` gives the dual
basis `(star (b i), x ↦ E (x * b i))` of `M` as a left `N`-module. -/
theorem IsQuasiBasis.isDualBasis (hE : IsExpectation N M E) {n : ℕ}
    {b : Fin n → H →L[ℂ] H} (hb : IsQuasiBasis M E b) :
    VonNeumannAlgebra.IsDualBasis N M (fun i => star (b i)) (fun i x => E (x * b i)) := by
  refine ⟨fun i => star_mem (hb.mem i), fun i x hx => hE.map_mem (mul_mem hx (hb.mem i)),
    fun i x hx y hy => ?_, fun i a ha x hx => ?_, fun x hx => hb.expansion_right hE hx⟩
  · change E ((x + y) * b i) = E (x * b i) + E (y * b i)
    rw [add_mul, hE.map_add (mul_mem hx (hb.mem i)) (mul_mem hy (hb.mem i))]
  · change E (a * x * b i) = a * E (x * b i)
    rw [mul_assoc, hE.map_mul_left ha (mul_mem hx (hb.mem i))]

/-- The Hattori–Stallings rank of the dual basis attached to a Pimsner–Popa basis `b`, computed
with a trace `τ` of `M` that `E` preserves, is the scalar of `∑ i, b i * star (b i)`. -/
theorem IsQuasiBasis.sum_trace_map_star_mul
    (hτ : M.IsTrace τ) (hτE : ∀ x ∈ M, τ (E x) = τ x) {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) {c : ℂ}
    (hc : ∑ i, b i * star (b i) = c • (1 : H →L[ℂ] H)) :
    ∑ i, τ (E (star (b i) * b i)) = c := by
  have h1 : ∀ i, τ (E (star (b i) * b i)) = τ (b i * star (b i)) := fun i => by
    rw [hτE _ (mul_mem (star_mem (hb.mem i)) (hb.mem i)),
      hτ.mul_comm (star_mem (hb.mem i)) (hb.mem i)]
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    ← hτ.map_sum Finset.univ _ fun i _ => mul_mem (hb.mem i) (star_mem (hb.mem i)), hc,
    hτ.map_smul c (one_mem M), hτ.map_one, mul_one]

/-- **From the index of a trace-preserving expectation to the Jones index.** Let `E` be a
conditional expectation of `M` onto `N` preserving a trace `τ` of `M`, and suppose every trace of
`N` agrees with `τ` on `N`. If a Pimsner–Popa basis `b` of `M` for `E` has
`∑ i, b i * star (b i) = c • 1`, then the Jones index of `N` in `M` is `c`. -/
theorem jonesIndex_eq_of_isQuasiBasis (hE : IsExpectation N M E)
    (hτ : M.IsTrace τ) (hτE : ∀ x ∈ M, τ (E x) = τ x)
    (huniq : ∀ τ', N.IsTrace τ' → ∀ a ∈ N, τ' a = τ a) {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) {c : ℝ}
    (hc : ∑ i, b i * star (b i) = (c : ℂ) • (1 : H →L[ℂ] H)) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal c := by
  refine VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis hE.le ⟨τ, hτ.of_le hE.le⟩
    (hb.isDualBasis hE) c fun τ' hτ' => ?_
  rw [← hb.sum_trace_map_star_mul hτ hτE hc]
  exact Finset.sum_congr rfl fun i _ =>
    huniq τ' hτ' _ (hE.map_mem (mul_mem (star_mem (hb.mem i)) (hb.mem i)))

/-- For a factor `N` with a trace-preserving conditional expectation `E` of `M` onto `N`, a
Pimsner–Popa basis with `∑ i, b i * star (b i) = c • 1` gives Jones index `c`. -/
theorem jonesIndex_eq_of_isQuasiBasis_of_isFactor (hN : N.IsFactorB)
    (hE : IsExpectation N M E) (hτ : M.IsTrace τ) (hτE : ∀ x ∈ M, τ (E x) = τ x)
    {n : ℕ} {b : Fin n → H →L[ℂ] H} (hb : IsQuasiBasis M E b) {c : ℝ}
    (hc : ∑ i, b i * star (b i) = (c : ℂ) • (1 : H →L[ℂ] H)) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal c :=
  jonesIndex_eq_of_isQuasiBasis hE hτ hτE
    (fun _ hτ' _ ha => VonNeumannAlgebra.IsTrace.eq_of_isFactor hN (hτ.of_le hE.le) hτ' ha) hb hc

/-- **The Jones index is the index of the trace-preserving expectation**, when the latter is
finite: for a factor `N` and a conditional expectation `E` of `M` onto `N` that preserves a trace
of `M` and has finite index, the Jones index of `N` in `M` equals the index of `E`. -/
theorem jonesIndex_eq_quasiBasisIndex (hN : N.IsFactorB) (hE : IsExpectation N M E)
    (hτ : M.IsTrace τ) (hτE : ∀ x ∈ M, τ (E x) = τ x) (h : quasiBasisIndex M E ≠ ⊤) :
    VonNeumannAlgebra.jonesIndex N M = quasiBasisIndex M E := by
  obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top h
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hH : Nontrivial H := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    have h1 : (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    have h2 := hτ.map_one
    rw [h1, hτ.map_zero] at h2
    exact zero_ne_one h2
  rw [quasiBasisIndex_eq hE hb hr,
    jonesIndex_eq_of_isQuasiBasis_of_isFactor hN hE hτ hτE hb hr', ENNReal.ofReal_coe_nnreal]

end Subfactor
