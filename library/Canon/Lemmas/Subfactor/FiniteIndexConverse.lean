import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.TraceExpectation
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite generation gives finite index

Let `N ≤ M` be von Neumann algebras on one Hilbert space, `M` a factor with a trace. When `M` is
finitely generated as a left module over the subalgebra of its elements that lie in `N`, the
generators give a Pimsner–Popa basis, so the Jones index is finite
(`VonNeumannAlgebra.jonesIndex_ne_top_of_finite_comap`). With
`VonNeumannAlgebra.finite_and_projective_comap_of_jonesIndex_ne_top` this makes finite index and
being a finitely generated projective module the same condition.
-/

open scoped ENNReal

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- Finitely many generators of the factor `M` as a left module over `N` make the Jones index
finite, when `M` has a trace. -/
theorem jonesIndex_ne_top_of_finite_comap (hM : M.IsFactorB) (hNM : N ≤ M)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    (h : Module.Finite (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) M.toSubalgebra) :
    jonesIndex N M ≠ ⊤ := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := Subalgebra.comap M.toSubalgebra.val
    N.toSubalgebra) (M := M.toSubalgebra)
  obtain ⟨u, hu⟩ := hτ.exists_isQuasiBasis_of_generators hM hNM (fun i => (g i : H →L[ℂ] H))
    (fun i => (g i).2) fun x hx => by
      have hmem : (⟨x, hx⟩ : M.toSubalgebra) ∈ Submodule.span _ (Set.range g) :=
        hg ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 hmem
      refine ⟨fun i => ((a i : M.toSubalgebra) : H →L[ℂ] H), fun i => (a i).2, ?_⟩
      have hval := congrArg M.toSubalgebra.val ha
      rw [map_sum] at hval
      exact hval
  have hdual := hu.isDualBasis (hτ.isExpectation_traceExpectation hNM)
  have hle : jonesIndex N M ≤
      ENNReal.ofReal (∑ i, τ (N.traceExpectation τ (star (u i) * u i))).re :=
    iInf_le_of_le n (iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le τ
      (iInf_le_of_le hdual (iInf_le _ (hτ.of_le hNM))))))
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

end VonNeumannAlgebra
