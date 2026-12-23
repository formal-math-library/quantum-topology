import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence

/-!
# The fundamental class of the fibre

When the second homology of the kernel of a surjection is a line over a field and a class takes
a nonzero value on a cycle of the fibre, this cycle freely generates the second homology of the
chains of the fibre.

## Main results

* `StableMappingClass.exists_fibreBoundary_eq_sub_smul`: every cycle is homologous to a multiple.
* `StableMappingClass.eq_zero_of_fibreBoundary_eq_smul`: no nonzero multiple bounds.
-/

universe u

open groupCohomology

namespace StableMappingClass

variable {k G E : Type u} [Field k] [Group G] [Group E] {p : E →* G}
  {e : groupCohomology (Rep.trivial k E k) 2} {z : FibreChain k G E 2} {r : k}

/-- A cycle of nonzero value generates: every cycle is homologous to a multiple of it. -/
theorem exists_fibreBoundary_eq_sub_smul (hp : Function.Surjective p)
    (e₂ : groupHomology (Rep.trivial k p.ker k) 2 ≃ₗ[k] k) (hr : r ≠ 0)
    (hz : IsFibreValue p e z r) {z' : FibreChain k G E 2} (hz' : fibreBoundary p 1 z' = 0) :
    ∃ (c : k) (b : FibreChain k G E 3), fibreBoundary p 2 b = z' - c • z := by
  obtain ⟨hz₀, f, -, hfz⟩ := hz
  refine ⟨chainEval (iCocycles (Rep.trivial k E k) 2 f) z' / r,
    exists_fibreBoundary_eq hp e₂ f hz₀ (hfz.symm ▸ hr) ?_ ?_⟩
  · rw [map_sub, map_smul, hz₀, hz', smul_zero, sub_zero]
  · rw [map_sub, map_smul, hfz, smul_eq_mul, div_mul_cancel₀ _ hr, sub_self]

/-- A cycle of nonzero value generates freely: only the zero multiple of it is a boundary. -/
theorem eq_zero_of_fibreBoundary_eq_smul (hr : r ≠ 0) (hz : IsFibreValue p e z r) {c : k}
    {b : FibreChain k G E 3} (hb : fibreBoundary p 2 b = c • z) : c = 0 := by
  obtain ⟨-, f, -, hfz⟩ := hz
  have h := chainEval_fibreBoundary p (iCocycles (Rep.trivial k E k) 2 f) b
  rw [hb, map_smul, hfz, TrivialCup.d_iCocycles] at h
  exact (mul_eq_zero.1 (h.trans (chainEval_zero b))).resolve_right hr

end StableMappingClass
