import Canon.Lemmas.Links3.Proofs.QuantumGroup.EvenCartanPart
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Lemmas.Links3.QuantumGroup.DeConciniProcesiParts
import Canon.Lemmas.QuantumGroup.UhStandardRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.Halves

/-!
# The halves of the integral form of De Concini and Procesi

In the quantum group over formal power series the monomials in the divided powers of the root
vectors of a word, multiplied by the factors `(q; q)_n`, span a module over the ring of Laurent
polynomials in `v = e^{ℏ / 2}`.  For a longest reduced word and the positive root vectors this is
the positive part of the integral form of De Concini and Procesi, and for the negative ones, with
the elements `K`, it is the even negative part.

## Main results

* `Published3.Links.DeConciniProcesiHalves.equiv_mem_positivePart_iff`
* `Published3.Links.DeConciniProcesiHalves.equiv_mem_evenNegativePart_iff`
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open Canon.NegativeHalf (halfScale)
open QuantumGroup (CartanDatum)
open QuantumGroup.UhB (constantCoeff_halfParameter_ne_zero halfParameter)

namespace Published3.Links.DeConciniProcesiHalves

/-- An isomorphism of algebras that takes one family to another takes the spans over a subring of
scalars to one another. -/
theorem equiv_mem_span_iff {R A B ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] {S S' : Subring R} (h : S = S') (e : A ≃ₐ[R] B) {f : ι → A} {g : ι → B}
    (hfg : ∀ i, e (f i) = g i) (x : A) :
    e x ∈ Submodule.span S (Set.range g) ↔ x ∈ Submodule.span S' (Set.range f) := by
  subst h
  obtain rfl : e ∘ f = g := funext hfg
  rw [Set.range_comp]
  exact (congrArg (e x ∈ ·) (Submodule.map_span
    (e.toLinearEquiv.restrictScalars S).toLinearMap (Set.range f)).symm).to_iff.trans
      (e.injective.mem_set_image (s := (Submodule.span S (Set.range f) : Set A)))

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- The factors `(q; q)_n` are the same. -/
theorem formalParameterHom_halfScale (n : Fin w.length → ℕ) :
    formalParameterHom (halfScale C.toOther n) =
      DeConciniProcesi.pochhammer ℂ C (halfParameter ℂ) w n := by
  rw [halfScale, map_prod, DeConciniProcesi.pochhammer]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Canon.map_qPochhammer, qPochhammer_eq_qPochhammerSelf, EvenCartanPart.q_halfParameter,
    formalParameterHom, LaurentPolynomial.eval₂_T]
  rfl

omit [DecidableEq I] in
/-- The monomials in the Cartan elements of exponent zero. -/
theorem cartanMonomial_zero_eq (hd : ∀ i, (d i : ℂ) = C.d i) :
    QuantumGroup.UhB.cartanMonomial ℂ C (halfParameter ℂ) 0 = 1 := by
  rw [← FormalQuantumGroup.equiv_cartanMonomial hd 0, Finsupp.coe_zero, cartanMonomial_zero,
    map_one]

/-- The monomials in the positive root vectors. -/
theorem equiv_pbwMonomial_pos (hd : ∀ i, (d i : ℂ) = C.d i) (hC : C.IsFiniteType)
    (n : Fin w.length → ℕ) :
    FormalQuantumGroup.equiv C d hd (pbwMonomial C.toOther d w 0 0 n) =
      QuantumGroup.UhB.posDividedMonomial ℂ C (halfParameter ℂ) w n := by
  refine (FormalQuantumGroup.equiv_pbwMonomial hd hC w 0 0 n).trans ?_
  have hK : (QuantumGroup.UhB.rootK ℂ C (halfParameter ℂ) (0 : I →₀ ℤ) :
      QuantumGroup.UhB ℂ C (halfParameter ℂ)) = 1 := by
    rw [← FormalQuantumGroup.equiv_K hd, K_zero_eq_one, map_one]
  simp only [QuantumGroup.UhB.pbwElement, Pi.zero_apply, zero_smul, Finset.sum_const_zero, hK,
    cartanMonomial_zero_eq hd, mul_one]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  simp [QuantumGroup.pbwDividedF, QuantumGroup.dividedPowerB]

/-- The monomials in the negative root vectors, with the elements `K`. -/
theorem equiv_pbwMonomial_neg (hd : ∀ i, (d i : ℂ) = C.d i) (hC : C.IsFiniteType)
    (n : Fin w.length → ℕ) :
    FormalQuantumGroup.equiv C d hd (pbwMonomial C.toOther d w n 0 0) =
      QuantumGroup.UhB.negDividedMonomial ℂ C (halfParameter ℂ) w n *
        QuantumGroup.UhB.rootK ℂ C (halfParameter ℂ) (∑ r, n r • C.wordRoot w r) := by
  refine (FormalQuantumGroup.equiv_pbwMonomial hd hC w n 0 0).trans ?_
  simp only [QuantumGroup.UhB.pbwElement, cartanMonomial_zero_eq hd, mul_one]
  refine (congrArg (_ * ·) ?_).trans (mul_one _)
  simp [QuantumGroup.pbwDividedE, QuantumGroup.dividedPowerB]

/-- **The positive part.**  In finite type, the isomorphism with the official quantum group takes
the span of the elements `(q; q)_n E^(n)` of a longest reduced word onto the positive part of the
integral form. -/
theorem equiv_mem_positivePart_iff (hd : ∀ i, (d i : ℂ) = C.d i) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    FormalQuantumGroup.equiv C d hd x ∈ DeConciniProcesi.positivePart ℂ C (halfParameter ℂ) hC
        (constantCoeff_halfParameter_ne_zero ℂ) ↔
      x ∈ positiveHalf C.toOther d w := by
  rw [← Subalgebra.mem_toSubmodule, DeConciniProcesi.positivePart_eq_span hC _ hw]
  exact equiv_mem_span_iff EvenCartanPart.integerRing_eq_range _ (fun n => by
    rw [map_smul, equiv_pbwMonomial_pos hd hC, formalParameterHom_halfScale]) x

/-- **The even negative part.**  In finite type, the isomorphism with the official quantum group
takes the span of the elements `(q; q)_n F^(n) K_n` of a longest reduced word onto the even negative
part of the integral form. -/
theorem equiv_mem_evenNegativePart_iff (hd : ∀ i, (d i : ℂ) = C.d i) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    FormalQuantumGroup.equiv C d hd x ∈ DeConciniProcesi.evenNegativePart ℂ C (halfParameter ℂ) hC
        (constantCoeff_halfParameter_ne_zero ℂ) ↔
      x ∈ evenNegativeHalf C.toOther d w := by
  rw [← Subalgebra.mem_toSubmodule, DeConciniProcesi.evenNegativePart_eq_span hC _ hw]
  exact equiv_mem_span_iff EvenCartanPart.integerRing_eq_range _ (fun n => by
    rw [map_smul, equiv_pbwMonomial_neg hd hC, formalParameterHom_halfScale]) x

end Published3.Links.DeConciniProcesiHalves
