import Canon.Lemmas.SharedLemmasB.Proofs.WeylGroup
import Canon.Lemmas.Links3.Proofs.QuantumGroup.DeConciniProcesiHalves
import Canon.Lemmas.Links3.Proofs.RootSystem.RootCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenDualAlgebra

/-!
# The even part of the integral form of De Concini and Procesi

In the quantum group over formal power series, `Canon.FormalQuantumGroup.evenDualLattice` is spanned
by the even monomials, multiplied by their factors `(q; q)_J`. For the datum of a simple Lie algebra
and a longest reduced word it is the official even part of the integral form.

## Main results

* `Published3.Links.DeConciniProcesiEvenForm.equiv_mem_evenForm_iff`
-/

noncomputable section

open Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum)
open QuantumGroup.UhB (constantCoeff_halfParameter_ne_zero halfParameter)

namespace Published3.Links.DeConciniProcesiEvenForm

/-- An isomorphism of algebras takes products of modules over a subring of scalars to products. -/
theorem equiv_mem_mul_iff {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] {S S' : Subring R} (h : S = S') (e : A ≃ₐ[R] B) {M M' : Submodule S' A}
    {N N' : Submodule S B} (hM : ∀ x, e x ∈ N ↔ x ∈ M) (hM' : ∀ x, e x ∈ N' ↔ x ∈ M') (x : A) :
    e x ∈ N * N' ↔ x ∈ M * M' := by
  subst h
  let f : A →ₐ[S] B := (e : A →ₐ[R] B).restrictScalars S
  have hf : Function.Injective f := e.injective
  have key {P : Submodule S A} {Q : Submodule S B} (hPQ : ∀ x, e x ∈ Q ↔ x ∈ P) :
      P.map f.toLinearMap = Q := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (hf.mem_set_image (s := (P : Set A))).trans (hPQ x).symm
  rw [← key hM, ← key hM', ← Submodule.map_mul]
  exact hf.mem_set_image (s := ((M * M' : Submodule S A) : Set A))

/-- **The even part.** For a longest reduced word of a simple Lie algebra, the isomorphism with the
official quantum group takes the span of the even monomials, multiplied by their factors `(q; q)_J`,
onto the even part of the integral form of De Concini and Procesi. -/
theorem equiv_mem_evenForm_iff {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {d : I → ℂˣ} {w : List I} (h : IsStandardData C.toOther d w)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    FormalQuantumGroup.equiv C d h.coe_scaling x ∈
        DeConciniProcesi.evenForm ℂ C (halfParameter ℂ) (RootCharacter.isFiniteType h.isFiniteType)
          (constantCoeff_halfParameter_ne_zero ℂ) ↔
      x ∈ evenDualLattice C.toOther d w := by
  rw [h.evenDualLattice_eq_mul, ← Subalgebra.mem_toSubmodule, DeConciniProcesi.evenForm_eq_mul]
  have hC := RootCharacter.isFiniteType h.isFiniteType
  have hw := (SharedLemmasB.WeylGroup.isLongestWord_toOther_iff C).1 h.isLongestWord
  exact equiv_mem_mul_iff EvenCartanPart.integerRing_eq_range _
    (equiv_mem_mul_iff EvenCartanPart.integerRing_eq_range _
      (DeConciniProcesiHalves.equiv_mem_evenNegativePart_iff h.coe_scaling hC hw)
      (EvenCartanPart.equiv_mem_evenCartanPart_iff h.coe_scaling))
    (DeConciniProcesiHalves.equiv_mem_positivePart_iff h.coe_scaling hC hw) x

end Published3.Links.DeConciniProcesiEvenForm
