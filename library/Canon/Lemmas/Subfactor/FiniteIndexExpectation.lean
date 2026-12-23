import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.IndexMultiplicative

/-!
# Finite index: conditional expectations and the index of Jones

For factors `N ≤ M` the index of a conditional expectation of `M` onto `N`
(`Subfactor.kosakiIndex`) needs no trace. When `M` has a trace, some conditional expectation of
`M` onto `N` has finite index exactly when the index `[M : N]` of Jones is finite
(`Subfactor.exists_isExpectation_kosakiIndex_ne_top_iff`): a finite basis for an expectation is a
finite dual basis of `M` over `N`, and the expectation that preserves the trace has the index of
Jones.
-/

open scoped ENNReal

namespace Subfactor

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → H →L[ℂ] H} {τ : (H →L[ℂ] H) → ℂ}

/-- A finite dual basis of `M` over `N` and a trace of `N` make the index of Jones finite. -/
theorem jonesIndex_ne_top_of_isDualBasis {n : ℕ} {b : Fin n → H →L[ℂ] H}
    {f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H} (hbf : IsDualBasis N M b f) (hτ : N.IsTrace τ) :
    jonesIndex N M ≠ ⊤ := by
  have hle : jonesIndex N M ≤ ENNReal.ofReal (∑ i, τ (f i (b i))).re :=
    iInf_le_of_le n (iInf_le_of_le b (iInf_le_of_le f (iInf_le_of_le τ
      (iInf_le_of_le hbf (iInf_le_of_le hτ le_rfl)))))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- A finite quasi-basis of `M` for a conditional expectation onto `N`, and a trace of `N`, make
the index of Jones finite. -/
theorem IsQuasiBasis.jonesIndex_ne_top {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) (hE : IsExpectation N M E) (hτ : N.IsTrace τ) :
    jonesIndex N M ≠ ⊤ :=
  jonesIndex_ne_top_of_isDualBasis ((hb.reindex (Fintype.equivFin ι).symm).isDualBasis hE) hτ

/-- For factors `N ≤ M` of type II₁, a finite quasi-basis for the conditional expectation of `M`
onto `N` that preserves the trace is a Pimsner–Popa basis: the index is finite. -/
theorem IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hE : IsConditionalExpectation N M τ E) : IsPimsnerPopaBasis N M τ E b := by
  obtain ⟨σ, hσ⟩ := hN.2.2
  exact hb.isPimsnerPopaBasis hN hM (hb.jonesIndex_ne_top hE.isExpectation hσ) hE

/-- If a conditional expectation of the factor `M` onto the factor `N` has finite index, then
`M` has a finite dual basis as a module over `N`. -/
theorem exists_isDualBasis_of_kosakiIndex_ne_top (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E) (h : kosakiIndex N M E ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H) (f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H),
      IsDualBasis N M b f := by
  have := nontrivial_of_kosakiIndex_ne_top h
  rw [kosakiIndex_eq_quasiBasisIndex hN hM hE] at h
  obtain ⟨n, b, -, hb, -⟩ := exists_basis_of_quasiBasisIndex_ne_top h
  exact ⟨n, _, _, hb.isDualBasis hE⟩

/-- For factors `N ≤ M` such that `M` has a trace, a finite index of Jones gives a conditional
expectation of `M` onto `N` of finite index: the expectation that preserves the trace. -/
theorem exists_isExpectation_kosakiIndex_ne_top (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) (h : jonesIndex N M ≠ ⊤) :
    ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤ := by
  have hE := hτ.isExpectation_traceExpectation hNM
  have := nontrivial_of_isTrace hτ
  refine ⟨traceExpectation N τ, hE, ?_⟩
  rwa [kosakiIndex_eq_quasiBasisIndex hN hM hE, ← jonesIndex_eq_quasiBasisIndex_traceExpectation
    (fun _ _ _ _ hM hNM hτ h => exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    hN hM hNM hτ]

/-- **Finite index is the finiteness of Jones's index.** For factors `N ≤ M` such that `M` has a
trace, some conditional expectation of `M` onto `N` has finite index exactly when the index
`[M : N]` of Jones is finite. -/
theorem exists_isExpectation_kosakiIndex_ne_top_iff (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) :
    (∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤) ↔
      jonesIndex N M ≠ ⊤ := by
  refine ⟨?_, exists_isExpectation_kosakiIndex_ne_top hN hM hNM hτ⟩
  rintro ⟨E, hE, hfin⟩
  obtain ⟨n, b, f, hbf⟩ := exists_isDualBasis_of_kosakiIndex_ne_top hN hM hE hfin
  exact jonesIndex_ne_top_of_isDualBasis hbf (hτ.of_le hNM)

end Subfactor
