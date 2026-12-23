/-
Lemmas only: a minimal prime ideal is known from the closed points near a general point of its set.
-/
import Canon.Lemmas.RingTheory.OpenOrbit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Minimal prime ideals and closed points

Let an open subset of a component of an affine variety over `ℂ` be covered by finitely many
irreducible closed subsets, as far as closed points go.  Then the component is one of them.

* `StatementNotions.GenusOne.exists_eq_of_forall_point`
-/

namespace StatementNotions.GenusOne

/-- **A component from its closed points**: if finitely many prime ideals over `J` have all closed
points of `J` where `δ` is not zero, then one of them is the minimal prime ideal `p` without `δ`. -/
theorem exists_eq_of_forall_point {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [Finite ι] {J p : Ideal A} (hp : p ∈ J.minimalPrimes) {δ : A}
    (hδ : δ ∉ p) {K : ι → Ideal A} (hK : ∀ i, (K i).IsPrime) (hJ : ∀ i, J ≤ K i)
    (h : ∀ x : A →ₐ[ℂ] ℂ, (∀ a ∈ J, x a = 0) → x δ ≠ 0 → ∃ i, ∀ a ∈ K i, x a = 0) :
    ∃ i, K i = p := by
  have := Fintype.ofFinite ι
  have hp' : p.IsPrime := hp.1.1
  suffices h : ∃ i, K i ≤ p from h.imp fun i hi => hi.antisymm (hp.2 ⟨hK i, hJ i⟩ hi)
  by_contra! h1
  choose f hf hfp using fun i => SetLike.not_le_iff_exists.1 (h1 i)
  have h2 : δ * ∏ i, f i ∈ J.radical := by
    have := (Ideal.isRadical_iff_quotient_reduced _).1 J.radical_isRadical
    refine Ideal.Quotient.eq_zero_iff_mem.1 (OpenOrbit.eq_zero_of_forall_point (k := ℂ) _
      fun y => ?_)
    let x : A →ₐ[ℂ] ℂ := y.comp (Ideal.Quotient.mkₐ ℂ J.radical)
    have hx (a) (ha : a ∈ J) : x a = 0 :=
      (congrArg y (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical ha))).trans (map_zero y)
    show x (δ * ∏ i, f i) = 0
    rw [map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
    intro hxδ
    obtain ⟨i, hi⟩ := h x hx hxδ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hi _ (hf i))
  refine (hp'.mem_or_mem (hp'.radical_le_iff.2 hp.1.2 h2)).elim hδ fun h3 => ?_
  obtain ⟨i, -, hi⟩ := (hp'.prod_mem_iff).1 h3
  exact hfp i hi

end StatementNotions.GenusOne
