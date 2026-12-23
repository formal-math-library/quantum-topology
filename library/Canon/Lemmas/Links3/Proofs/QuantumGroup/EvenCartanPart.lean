import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRootVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanLattice
import Canon.Published3.QuantumGroup.DeConciniProcesiEven

/-!
# The even Cartan part of the integral form

In the quantum group over formal power series the elements `K_{2 γ}` span a module over the ring of
Laurent polynomials in `v = e^{ℏ / 2}`.  It is the even Cartan part of the integral form of
De Concini and Procesi.

## Main results

* `Published3.Links.EvenCartanPart.integerRing_eq_range`: the rings of Laurent polynomials.
* `Published3.Links.EvenCartanPart.equiv_mem_evenCartanPart_iff`: the modules.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum)
open QuantumGroup.UhB (halfParameter)

namespace Published3.Links.EvenCartanPart

/-- The parameter `v = e^{ℏ / 2}` in its two forms. -/
theorem q_halfParameter : QuantumGroup.UhB.q ℂ (halfParameter ℂ) =
    Canon.QuantumGroup.formalExp (algebraMap ℚ ℂ (1 / 2)) := by
  refine Units.ext ?_
  rw [QuantumGroup.UhB.q_val]
  change _ = rescale (algebraMap ℚ ℂ (1 / 2)) (exp ℂ)
  rw [rescale_eq_subst, smul_eq_C_mul, mul_comm]
  rfl

/-- The two rings of Laurent polynomials in `v` are the same. -/
theorem integerRing_eq_range :
    Published3.UhB.integerRing ℂ (halfParameter ℂ) = formalParameterHom.range := by
  rw [Published3.UhB.integerRing, q_halfParameter]
  set u := Canon.QuantumGroup.formalExp (algebraMap ℚ ℂ (1 / 2)) with hu
  have hT (n : ℤ) : formalParameterHom (LaurentPolynomial.T n) = ((u ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) := by
    rw [formalParameterHom, LaurentPolynomial.eval₂_T]
  refine le_antisymm (Subring.closure_le.2 ?_) ?_
  · rintro _ (rfl | rfl)
    · exact ⟨LaurentPolynomial.T 1, by rw [hT, zpow_one]⟩
    · exact ⟨LaurentPolynomial.T (-1), by rw [hT, zpow_neg_one]⟩
  · rintro _ ⟨p, rfl⟩
    set S := Subring.closure {(u : ℂ⟦X⟧), ((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)}
    have hn (n : ℤ) : ((u ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) ∈ S := by
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [zpow_natCast, Units.val_pow_eq_pow_val]
        exact S.pow_mem (Subring.subset_closure (Or.inl rfl)) n
      · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
        exact S.pow_mem (Subring.subset_closure (Or.inr rfl)) n
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | C_mul_T n a =>
      rw [map_mul, hT, eq_intCast LaurentPolynomial.C, map_intCast]
      exact mul_mem (intCast_mem S a) (hn n)

variable {I : Type*} [Fintype I] {C : CartanDatum I} {d : I → ℂˣ}

/-- **The even Cartan part.**  The isomorphism with the official quantum group takes the span of the
elements `K_{2 γ}` onto the even Cartan part of the integral form. -/
theorem equiv_mem_evenCartanPart_iff (hd : ∀ i, (d i : ℂ) = C.d i)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    FormalQuantumGroup.equiv C d hd x ∈ DeConciniProcesi.evenCartanPart ℂ C (halfParameter ℂ) ↔
      x ∈ evenCartanLattice C.toOther.a d := by
  classical
  have hK (γ : I →₀ ℤ) := FormalQuantumGroup.equiv_K hd (2 • γ)
  constructor
  · suffices h : ∀ y ∈ DeConciniProcesi.evenCartanPart ℂ C (halfParameter ℂ),
        (FormalQuantumGroup.equiv C d hd).symm y ∈ evenCartanLattice C.toOther.a d from
      fun hx => by simpa using h _ hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨γ, rfl⟩ := hy
      beta_reduce
      rw [← hK, AlgEquiv.symm_apply_apply]
      exact Submodule.subset_span ⟨γ, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have : (FormalQuantumGroup.equiv C d hd).symm (r • y) = (⟨r, integerRing_eq_range.le r.2⟩ :
          formalParameterHom.range) • (FormalQuantumGroup.equiv C d hd).symm y :=
        map_smul (FormalQuantumGroup.equiv C d hd).symm (r : ℂ⟦X⟧) y
      rw [this]
      exact Submodule.smul_mem _ _ hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      rw [hK]
      exact Submodule.subset_span ⟨γ, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have : FormalQuantumGroup.equiv C d hd (r • y) = (⟨r, integerRing_eq_range.ge r.2⟩ :
          Published3.UhB.integerRing ℂ (halfParameter ℂ)) • FormalQuantumGroup.equiv C d hd y :=
        map_smul (FormalQuantumGroup.equiv C d hd) (r : ℂ⟦X⟧) y
      rw [this]
      exact Submodule.smul_mem _ _ hy

end Published3.Links.EvenCartanPart
