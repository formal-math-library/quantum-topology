import Canon.Bridge.Proofs.HabiroRing.Basic

/-!
# The expansion of the Habiro ring at `q = 1`

`Canon.HabiroRing ℤ` and `HabiroRingB` are one ring of compatible families of classes modulo the
polynomials `(q; q)ₙ`. The expansion `Canon.HabiroRing.taylorOne` in powers of `q - 1` is the Taylor
expansion `HabiroRingB.taylor` at the root of unity `1` of the ring of integers. Over another ring
of coefficients it extends the Taylor expansion at the element `1` of that ring.

## Main results

* `Published3.Links.HabiroExpansion.taylorOne_eq_taylor`
* `Published3.Links.HabiroExpansion.taylorOne_eq_taylor_of_proj`
-/

open Polynomial

namespace Published3.Links.HabiroExpansion

/-- The expansion at `q = 1` of the ring `Canon.HabiroRing ℤ` is the Taylor expansion of the
Habiro ring at the root of unity `1`, the two rings being identified by the identity on families of
classes of polynomials. -/
theorem taylorOne_eq_taylor :
    (Canon.HabiroRing.taylorOne : Canon.HabiroRing ℤ →+* PowerSeries ℤ) =
      (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one).comp
        (HabiroRingB.toOther.symm : Canon.HabiroRing ℤ →+* HabiroRingB) :=
  RingHom.ext fun f => HabiroRingB.taylorOne_toOther (HabiroRingB.toOther.symm f)

/-- Over any ring `R` of coefficients: if the classes of `g` modulo `(q; q)ₙ` are those of the
polynomials with integer coefficients that represent `f`, then the expansion of `g` at `q = 1` is
the Taylor expansion of `f` at the element `1` of `R`. -/
theorem taylorOne_eq_taylor_of_proj {R : Type*} [CommRing R] {f : HabiroRingB}
    {g : Canon.HabiroRing R}
    (h : ∀ (n : ℕ) (p : ℤ[X]), HabiroRingB.proj n f = Ideal.Quotient.mk _ p →
      Canon.HabiroRing.proj n g = Ideal.Quotient.mk _ (p.map (Int.castRingHom R))) :
    Canon.HabiroRing.taylorOne g = HabiroRingB.taylor (1 : R) IsOfFinOrder.one f := by
  ext k
  obtain ⟨p, hp⟩ := HabiroRingB.exists_proj_eq_mk f (k + 1)
  rw [HabiroRingB.coeff_taylor_eq IsOfFinOrder.one (by simp) hp]
  simp only [Canon.HabiroRing.taylorOne, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  exact Canon.HabiroRing.taylorCoeff_proj g k.lt_succ_self (h _ _ hp)

end Published3.Links.HabiroExpansion
