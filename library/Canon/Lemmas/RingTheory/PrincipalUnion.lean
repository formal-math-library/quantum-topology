/-
The union of two principal divisors without common component.
-/
import Canon.Lemmas.RingTheory.UnionExtension
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# The union of two principal divisors

If `t` is regular modulo `c`, then `(c) ⊓ (t) = (c t)`, and on the union `R ⧸ (c t)` the kernel of
multiplication by `c` is the copy of `R ⧸ (c)` given by multiplication by `t`, while the cokernel is
`R ⧸ (c)`.  These are the two Tor groups of the union with the first divisor.  In a polynomial
ring this applies to a constant `c` and `t = X - a`: the union of the zero section of `a` and the
line over the zero locus of `c`, which is the local form of a crossing of Cautis and Kamnitzer.

## Main results

* `Ideal.span_singleton_inf_span_singleton`: the ideal of the union.
* `Ideal.exact_unionMap_lsmul`: the kernel of `c` on the union.
* `Ideal.exact_lsmul_factor`: the cokernel of `c` on the union.
* `Polynomial.isSMulRegular_quotient_C_X_sub_C`, `Polynomial.isSMulRegular_quotient_X_sub_C_C`:
  the local form.
-/

namespace Ideal

variable {R : Type*} [CommRing R] {c t : R}

/-- The union of the divisors of `c` and of `t` is the divisor of `c * t`. -/
theorem span_singleton_inf_span_singleton (h : IsSMulRegular (R ⧸ span {c}) t) :
    span {c} ⊓ span {t} = span {c * t} := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rintro x ⟨hc, ht⟩
    obtain ⟨y, rfl⟩ := mem_span_singleton'.1 ht
    have hy : y ∈ span {c} := by
      rw [mul_comm] at hc
      exact (mul_mem_inf_iff (mem_span_singleton_self t) h).1
        ⟨hc, mul_mem_right y _ (mem_span_singleton_self t)⟩
    obtain ⟨z, rfl⟩ := mem_span_singleton'.1 hy
    exact mem_span_singleton'.2 ⟨z, (mul_assoc _ _ _).symm⟩
  · exact span_singleton_le_span_singleton.2 (dvd_mul_right c t)
  · exact span_singleton_le_span_singleton.2 (dvd_mul_left t c)

/-- On the union, the kernel of multiplication by `c` is the image of `R ⧸ (c)` under
multiplication by `t`. -/
theorem exact_unionMap_lsmul (h : IsSMulRegular (R ⧸ span {t}) c) :
    Function.Exact (unionMap (span {c}) (mem_span_singleton_self t))
      (LinearMap.lsmul R (R ⧸ (span {c} ⊓ span {t})) c) := by
  intro y
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
  have hc : c ∈ span {c} := mem_span_singleton_self c
  constructor
  · intro hy
    have hy' : y * c ∈ span {t} ⊓ span {c} := by
      have := Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk _ (c * y) = 0 from hy)
      exact ⟨by rw [mul_comm]; exact this.2, by rw [mul_comm]; exact this.1⟩
    rw [mul_comm, mul_mem_inf_iff hc h] at hy'
    obtain ⟨q, rfl⟩ := mem_span_singleton'.1 hy'
    exact ⟨Quotient.mk _ q, by rw [unionMap_mk, mul_comm]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    rw [← hx, unionMap_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      ⟨mul_mem_right _ _ hc, mul_mem_left _ c (mul_mem_right x _ (mem_span_singleton_self t))⟩

/-- On the union, the cokernel of multiplication by `c` is `R ⧸ (c)`. -/
theorem exact_lsmul_factor :
    Function.Exact (LinearMap.lsmul R (R ⧸ (span {c} ⊓ span {t})) c)
      (Submodule.factor (inf_le_left : span {c} ⊓ span {t} ≤ span {c})) := by
  intro y
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
  constructor
  · intro hy
    obtain ⟨q, rfl⟩ := mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    exact ⟨Quotient.mk _ q, (congrArg (Quotient.mk _) (mul_comm c q) :)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    rw [← hx]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mul_mem_right x _ (mem_span_singleton_self c))

end Ideal

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The monic `X - a` is regular modulo a constant. -/
theorem isSMulRegular_quotient_C_X_sub_C (a c : R) :
    IsSMulRegular (R[X] ⧸ Ideal.span {C c}) (X - C a) := by
  refine IsSMulRegular.of_right_eq_zero_of_smul ?_
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : (X - C a) * p ∈ Ideal.span {C c} := Ideal.Quotient.eq_zero_iff_mem.1 hx
  have hmap : Ideal.span {C c} = Ideal.map C (Ideal.span {c}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap, ← Ideal.mk_ker (I := Ideal.span {c}), ← ker_mapRingHom, RingHom.mem_ker,
    coe_mapRingHom, Polynomial.map_mul] at hx'
  rw [Ideal.Quotient.eq_zero_iff_mem, hmap, ← Ideal.mk_ker (I := Ideal.span {c}), ← ker_mapRingHom,
    RingHom.mem_ker, coe_mapRingHom]
  rw [mul_comm] at hx'
  exact (((monic_X_sub_C a).map _).mul_left_eq_zero_iff).1 hx'

/-- A constant regular on the base is regular modulo `X - a`. -/
theorem isSMulRegular_quotient_X_sub_C_C {c : R} (hc : IsSMulRegular R c) (a : R) :
    IsSMulRegular (R[X] ⧸ Ideal.span {X - C a}) (C c) := by
  refine IsSMulRegular.of_right_eq_zero_of_smul ?_
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : C c * p ∈ Ideal.span {X - C a} := Ideal.Quotient.eq_zero_iff_mem.1 hx
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot, eval_mul, eval_C] at hx'
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot]
  exact hc (show c • eval a p = c • (0 : R) by rw [smul_eq_mul, hx', smul_zero])

end Polynomial
