import Canon.NumberTheory.HabiroRing.Evaluation

noncomputable section

open Polynomial

namespace HabiroRing.TwoPointGeneral

/-- If a ring map `A[q] → B` to a nontrivial ring kills `q - a` and `q - b`, then `1 ≠ 0` in
`lim_{i,j} A[q]/((q - a)^i, (q - b)^j)`: the map factors through level `(1, 1)`.

See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.4, pdf p. 42.
Catalogue: qt-con-the-ring-r-containing-two-taylor-expansions. -/
theorem one_ne_zero_of_ringHom {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B] (a b : A)
    (φ : A[X] →+* B) (ha : φ (X - C a) = 0) (hb : φ (X - C b) = 0) :
    (1 : TwoPointCompletion a b) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : TwoPointCompletion a b => f.1 (1, 1)) h
  simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, Pi.one_apply, Pi.zero_apply] at h1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem] at h1
  have hle : twoPointIdeal a b (1, 1) ≤ RingHom.ker φ := by
    rw [twoPointIdeal, sup_le_iff, Ideal.span_le, Ideal.span_le]
    simp only [pow_one, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact ⟨ha, hb⟩
  have h2 := RingHom.mem_ker.1 (hle h1)
  rw [map_one] at h2
  exact one_ne_zero h2

/-- The declaration at the instance `A = ℤ`, `a = 0`, `b = 2`: the ring
`lim_{i,j} ℤ[q]/(q^i, (q - 2)^j)` is not zero; `q ↦ 0` into `ℤ/2` kills `q` and `q - 2`.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.4, pdf p. 42.
Catalogue: qt-con-the-ring-r-containing-two-taylor-expansions. -/
theorem twoPointCompletion_zero_two_one_ne_zero : (1 : TwoPointCompletion (0 : ℤ) 2) ≠ 0 :=
  one_ne_zero_of_ringHom 0 2 (eval₂RingHom (Int.castRingHom (ZMod 2)) 0)
    (by simp) (by simp; decide)

/-- The dropped assumption, negated at that instance: the print takes `a = ζ` a root of unity, and
`a = 0` is not one.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.4, pdf p. 42.
Catalogue: qt-con-the-ring-r-containing-two-taylor-expansions. -/
theorem not_isOfFinOrder_zero : ¬ IsOfFinOrder (0 : ℤ) := fun h => by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  rw [zero_pow hn.ne'] at h1
  exact zero_ne_one h1

/-- The declaration `TaylorRing` at `ζ = ξ = 1`: the ring `lim_{i,j} ℤ[q]/((q - 1)^i, (q - 1)^j)`
is not zero; evaluation at `q = 1` kills `q - 1`.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.4, pdf p. 42.
Catalogue: qt-con-the-ring-r-containing-two-taylor-expansions. -/
theorem taylorRing_one_one_one_ne_zero : (1 : TaylorRing 1 1) ≠ 0 :=
  one_ne_zero_of_ringHom _ _
    (evalRingHom ⟨((1 : CommGroup.torsion ℂˣ) : ℂˣ), Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    (by rw [coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self])
    (by rw [coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self])

/-- The omitted hypothesis fails at this instance: `ord(ζ/ξ) = ord(1) = 1`, which is not a prime
power `p^e` with `e ≥ 1`.
See more: Habiro, A unified WRT invariant for integral homology spheres, §12.3.4, p. 42.
Catalogue: qt-con-the-ring-r-containing-two-taylor-expansions. -/
theorem not_isPrimePow_orderOf_one_div_one :
    ¬ IsPrimePow (orderOf (((1 : CommGroup.torsion ℂˣ) / 1 : CommGroup.torsion ℂˣ) : ℂˣ)) := by
  simp [not_isPrimePow_one]

end HabiroRing.TwoPointGeneral
