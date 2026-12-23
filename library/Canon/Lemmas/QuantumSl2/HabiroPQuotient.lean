import Mathlib.Algebra.Polynomial.Sequence
import Canon.Lemmas.QuantumSl2.HabiroPSeparated
import Canon.RepresentationTheory.QuantumGroup.Habiro.PCompletion

/-!
# The quotients of Habiro's `P`

For `v` not a root of unity, Habiro's `P` is a free module over `ℤ[q, q⁻¹]` on the elements `P̃_n'`,
and its quotient `P/P_k` is free on the classes of the first `k` of them.

## Main results

* `QuantumSl2.exists_basis_pSubalgebra`
* `QuantumSl2.exists_basis_pQuotient`
-/

open Module Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v)

include hv in
/-- For `v` not a root of unity the `P̃_n'` are independent over `ℤ[q, q⁻¹]`: their degrees are
distinct. -/
theorem linearIndependent_habiroPTilde :
    LinearIndependent (qLaurentSubalgebra v) (habiroPTilde v) := by
  have h (n : ℕ) : (habiroPTilde v n).degree = n := by
    rw [degree_eq_natDegree (habiroPTilde_ne_zero v hv n), Nat.cast_inj]
    refine (natDegree_habiroPTilde_le v n).antisymm (le_of_not_gt fun hn => ?_)
    exact habiroPTilde_ne_zero v hv n (eq_zero_of_mem_pFiltration_of_natDegree_lt v hv
      (Submodule.subset_span ⟨n, Set.mem_Ici.2 le_rfl, rfl⟩) hn)
  exact (Polynomial.Sequence.linearIndependent ⟨habiroPTilde v, h⟩).restrict_scalars
    (by simp [Algebra.smul_def])

/-- **Habiro's `P` is free over `ℤ[q, q⁻¹]`** on the elements `P̃_n'`. -/
theorem exists_basis_pSubalgebra : ∃ b : Basis ℕ (qLaurentSubalgebra v) (pSubalgebra v hv),
    ∀ n, (b n : 𝕜[X]) = habiroPTilde v n :=
  ⟨Basis.span (linearIndependent_habiroPTilde v hv), fun n =>
    congrArg Subtype.val (Basis.span_apply (linearIndependent_habiroPTilde v hv) n)⟩

/-- **The quotient `P/P_k` is free over `ℤ[q, q⁻¹]` of rank `k`**, on the classes of the elements
`P̃_n'` with `n < k`. -/
theorem exists_basis_pQuotient (k : ℕ) :
    ∃ b : Basis (Fin k) (qLaurentSubalgebra v) (pQuotient v hv k), ∀ (i : Fin k)
      (x : pSubalgebra v hv), (x : 𝕜[X]) = habiroPTilde v i → b i = Ideal.Quotient.mk _ x := by
  obtain ⟨b, hb⟩ := exists_basis_pSubalgebra v hv
  let p := Ideal.Quotient.mkₐ (qLaurentSubalgebra v) (pIdeal v hv k)
  have hf : LinearIndependent (qLaurentSubalgebra v) fun i : Fin k => p (b i) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    simp_rw [← map_smul, ← map_sum] at hg
    have h := eq_zero_of_mem_pFiltration_of_natDegree_lt v hv (Ideal.Quotient.eq_zero_iff_mem.1 hg)
      (by
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Nat.lt_of_le_pred i.pos (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
        refine (natDegree_smul_le (g j : 𝕜) (b j : 𝕜[X])).trans ?_
        exact hb j ▸ (natDegree_habiroPTilde_le v j).trans (Nat.le_pred_of_lt j.2))
    exact Fintype.linearIndependent_iff.1 (b.linearIndependent.comp _ Fin.val_injective) g
      (Subtype.ext h) i
  have hs : ⊤ ≤ Submodule.span (qLaurentSubalgebra v) (Set.range fun i : Fin k => p (b i)) := by
    rintro x -
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    change p _ ∈ _
    rw [map_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases h : n < k
    · exact Submodule.subset_span ⟨⟨n, h⟩, rfl⟩
    · have h0 : (b n : 𝕜[X]) ∈ pFiltration v k :=
        hb n ▸ Submodule.subset_span ⟨n, not_lt.1 h, rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem.2 h0 : p (b n) = 0) ▸ zero_mem _
  exact ⟨.mk hf hs, fun i x hx => by
    rw [Basis.mk_apply, Subtype.ext (hx.trans (hb i).symm)]; rfl⟩

end QuantumSl2
