/-
Leading bases and central lattices under isomorphisms of algebras.
-/
import Canon.Lemmas.RingTheory.LeadingExponent.Lattice

/-!
# Leading bases and central lattices under isomorphisms

An isomorphism of algebras carries a leading basis to a leading basis, with the same leading
coefficients, and a central lattice to a central lattice.

* `LeadingExponent.IsLeadingBasis.map`, `LeadingExponent.IsCentralLattice.map`.
-/

namespace LeadingExponent

variable {k A A' P Γ : Type*} [Field k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  [AddCommMonoid P] {b : Module.Basis P k A} (e : A ≃ₐ[k] A')

/-- The image of a leading basis under an isomorphism is a leading basis. -/
theorem IsLeadingBasis.map [AddCommGroup Γ] [LinearOrder Γ] {ord : P →+ Γ} {c : P → P → k}
    (h : IsLeadingBasis b ord c) : IsLeadingBasis (b.map e.toLinearEquiv) ord c where
  ord_injective := h.ord_injective
  coeff_ne_zero := h.coeff_ne_zero
  mul_sub_mem p q := by
    have h1 := Submodule.mem_map_of_mem (f := e.toLinearMap) (h.mul_sub_mem p q)
    have h2 : (b.map e.toLinearEquiv : P → A') = e.toLinearMap ∘ b := funext fun _ => by simp
    rw [below, Submodule.map_span, ← Set.image_comp, ← h2] at h1
    simpa [below] using h1

/-- The image of a central lattice under an isomorphism is a central lattice. -/
theorem IsCentralLattice.map {G : Type*} [AddCommGroup G] {l : ℕ} {cl : P →+ G} {ρ : G → P}
    {div : P → P} (h : IsCentralLattice b l cl ρ div) :
    IsCentralLattice (b.map e.toLinearEquiv) l cl ρ div where
  cl_nsmul := h.cl_nsmul
  cl_rep := h.cl_rep
  nsmul_div_add := h.nsmul_div_add
  div_nsmul_add := h.div_nsmul_add
  basis_zero := by simp [h.basis_zero]
  nsmul_mul s p := by simp [← h.nsmul_mul]
  mul_nsmul s p := by simp [← h.mul_nsmul]

end LeadingExponent
