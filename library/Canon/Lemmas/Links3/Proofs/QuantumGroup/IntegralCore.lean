import Canon.Lemmas.Links3.Proofs.QuantumGroup.EvenCartanPart
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.TwistedMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedWeights

/-!
# The integral core of the quantum group over formal power series

The proofs about the integral core multiply the PBW monomials by q-Pochhammer symbols, sort them by
their weights and move them through the antipode and its inverse.  The module that the multiples
span, the weights and the inverse antipode are expressed here by the official notions.

## Main results

* `Published3.Links.IntegralCore.pbwWeight_eq`: the weights.
* `Published3.Links.IntegralCore.equiv_mem_span_iff`: the module spanned over the Laurent
  polynomials in `v`.
* `Published3.Links.IntegralCore.rootAntipodeInv_antipode`, `antipode_rootAntipodeInv`: the inverse
  of the antipode.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB UhSqrt)
open QuantumGroup.UhB (halfParameter)
open Bridge.UhFormal (scaling single)

namespace Published3.Links.IntegralCore

variable {I : Type*} {C : CartanDatum I} {w : List I}

/-- A linear isomorphism takes the span of a set over a ring of scalars onto the span of its image
over the same ring. -/
theorem map_mem_span_iff {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A ≃ₗ[R] B) {S T : Subring R} (h : S = T) {ι : Type*}
    (a : ι → A) (x : A) :
    f x ∈ Submodule.span S (Set.range fun i => f (a i)) ↔ x ∈ Submodule.span T (Set.range a) := by
  subst h
  rw [show (fun i => f (a i)) = f.restrictScalars S ∘ a from rfl, Set.range_comp,
    ← LinearEquiv.coe_coe, ← Submodule.map_span]
  exact ⟨fun ⟨y, hy, e⟩ => f.injective e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- **The weights of the monomials.**  The weight of an index is a combination of the official roots
of the word. -/
theorem pbwWeight_eq (J : PBWIndex w) :
    pbwWeight C.toOther J = ∑ r, J.2.2 r • C.wordRoot w r - ∑ r, J.1 r • C.wordRoot w r := by
  simp only [pbwWeight, Bridge.UhFormal.wordRoot_toOther]

variable [Fintype I]

/-- **The span of the scaled monomials.**  The isomorphism with the official quantum group takes the
module that a scaled family spans over `ℤ[v, v⁻¹]` onto the module that its image spans over the
official ring. -/
theorem equiv_mem_span_iff {d : I → ℂˣ} (hd : ∀ i, (d i : ℂ) = C.d i)
    (e : PBWIndex w → Canon.FormalQuantumGroup C.toOther.a d)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    FormalQuantumGroup.equiv C d hd x ∈
        Submodule.span (Published3.UhB.integerRing ℂ (halfParameter ℂ)) (Set.range fun J =>
          formalParameterHom (pbwScale C.toOther J) • FormalQuantumGroup.equiv C d hd (e J)) ↔
      x ∈ scaledSpan C.toOther d e := by
  have h := map_mem_span_iff (FormalQuantumGroup.equiv C d hd).toLinearEquiv
    EvenCartanPart.integerRing_eq_range
    (fun J => formalParameterHom (pbwScale C.toOther J) • e J) x
  simpa [scaledSpan] using h

variable [DecidableEq I] (h : IsStandardData C.toOther (scaling ℂ C) w)

/-- **The inverse of the antipode**, from the left. -/
theorem rootAntipodeInv_antipode (x : UhB ℂ C (UhSqrt.parameter ℂ)) :
    rootAntipodeInv h (single ℂ C (UhB.antipode ℂ C (UhSqrt.parameter ℂ) x)) = single ℂ C x := by
  rw [Bridge.UhFormal.single_antipode h, rootAntipodeInv_rootAntipode]

/-- **The inverse of the antipode**, from the right. -/
theorem antipode_rootAntipodeInv (x : UhB ℂ C (UhSqrt.parameter ℂ)) :
    UhB.antipode ℂ C (UhSqrt.parameter ℂ)
      ((single ℂ C).symm (rootAntipodeInv h (single ℂ C x))) = x := by
  refine (single ℂ C).injective ?_
  rw [Bridge.UhFormal.single_antipode h, AlgEquiv.apply_symm_apply, rootAntipode_rootAntipodeInv]

end Published3.Links.IntegralCore
