import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedSlotValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.TwistPositive

/-!
# The twist forms on the even part of the mixed form

A twist form whose values at multiples by powers of `t = √ℏ` of the monomials are those powers
times Laurent polynomials in `v` gives a Laurent table. This applies to `T₊`, and shows that such
multiples of the monomials are in the core subalgebra.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorem 8.11 (f).

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.isLaurentTable_twistFormValue_one`: the table of `T₊`.
* `Canon.FormalQuantumGroup.IsStandardData.exists_X_pow_smul_evenMixedMonomial_mem`: the multiples
  in the core subalgebra.
-/

open PowerSeries
open scoped LaurentPolynomial

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)

/-- A twist form with values in `ℤ[v, v⁻¹]`, up to powers of `t`, is a Laurent table. -/
theorem isLaurentTable_twistFormValue {ι : Type*} {E : ι → FormalQuantumGroup D.a d} {ε : ℤˣ}
    {t : PBWIndex w → PowerSeries ℂ}
    (ht : ∀ K, IsTwistFormValue D d w ε (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) (t K))
    (hval : ∀ g, ∃ (N : ℕ) (v : ℤ[T;T⁻¹]), IsTwistFormValue D d w ε
      ((X : PowerSeries ℂ) ^ N • rootLeg D.a d 0 (E g)) (X ^ N * parameterHom v)) :
    IsLaurentTable h E t := fun g ↦
  let ⟨N, v, hv⟩ := hval g
  let ⟨b, hb, hsum, hz⟩ := h.exists_expansion_of_isTwistFormValue ht hv
  ⟨N, b, parameterHom v, ⟨v, rfl⟩, hb, hsum, hz⟩

include h in
/-- The values of `T₊` at the monomials of the even part of the mixed form. -/
theorem exists_isTwistFormValue_one_evenMixedMonomial (L : MixedIndex w) :
    ∃ (N : ℕ) (v : ℤ[T;T⁻¹]), IsTwistFormValue D d w 1
      ((X : PowerSeries ℂ) ^ N • rootLeg D.a d (0 : Fin 1) (evenMixedMonomial D d w L))
      (X ^ N * parameterHom v) := by
  obtain ⟨v, hv⟩ := h.exists_isTwistFormValue_one_mixed L.1 L.2.2 L.2.1 le_rfl
  refine ⟨∑ r, L.1 r + ∑ r, L.2.2 r, v, ?_⟩
  rw [evenMixedMonomial, mixedMonomial, mul_smul_comm, rootLeg_smul]
  exact hv

/-- The table of `T₊` is Laurent on the even part of the mixed form. -/
theorem isLaurentTable_twistFormValue_one {t : PBWIndex w → PowerSeries ℂ}
    (ht : ∀ K, IsTwistFormValue D d w 1 (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) (t K)) :
    IsLaurentTable h (evenMixedMonomial D d w) t :=
  h.isLaurentTable_twistFormValue ht h.exists_isTwistFormValue_one_evenMixedMonomial

/-- Multiples by powers of `t` of the monomials of the even part of the mixed form are in the
core subalgebra. -/
theorem exists_X_pow_smul_evenMixedMonomial_mem (L : MixedIndex w) :
    ∃ N : ℕ, (X : PowerSeries ℂ) ^ N • rootLeg D.a d (0 : Fin 1) (evenMixedMonomial D d w L) ∈
      coreTensorPower D d w h 1 := by
  obtain ⟨N, v, hv⟩ := h.exists_isTwistFormValue_one_evenMixedMonomial L
  obtain ⟨r, x, hr, hx, _, f, c, hf, hc, hsum, hz⟩ := hv
  let σ : (Fin 1 → PBWIndex w) ≃ PBWIndex w := Equiv.funUnique (Fin 1) (PBWIndex w)
  refine ⟨N, c ∘ σ, fun M ↦ (hc M).preimage σ.injective.injOn, ?_⟩
  convert hsum.comp_equiv σ using 2 with K
  simp only [Function.comp_apply]
  congr 2
  exact funext fun i ↦ congrArg K (Subsingleton.elim i 0)

end Canon.FormalQuantumGroup.IsStandardData

end
