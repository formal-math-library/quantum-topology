/-
The PBW family of the h-adic quantized enveloping algebra.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.UhCartan
import Canon.RootSystem.ReducedWord

/-!
# The PBW family of `U_h(𝔤)`

The family `F^(m) K_m H^κ E^(n)` of a word, the image of `q` in the field of fractions of the
ring of power series, and the height of the weight of an ordered monomial.

The family and the height are defined over every commutative `ℚ`-algebra `k`.  For `t` with
nonzero constant coefficient, over a field of characteristic `0`, no positive power of
`q = e^{t h}` is `1` in the field of fractions (`UhB.qFrac_pow_ne_one`): the linear coefficient
of `q ^ n` is `n` times the constant coefficient of `t`.  Over every commutative `ℚ`-algebra the
quantum factorials at the powers of `q` are units of the ring of power series
(`UhB.isUnit_qFactorial_q_pow`).
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The family `F^(m) K_m H^κ E^(n)` of elements of `U_h(𝔤)` attached to a word `w`: the
products of the ordered monomial in the divided powers of the root vectors `F_γ`, the
element `K_m = K_(∑ r, m r • γ_r)`, the monomial `H^κ` in the Cartan elements of the simple
roots and the ordered monomial in the divided powers of the root vectors `E_γ`. -/
noncomputable def pbwFamily (w : List I)
    (σ : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℕ)) : UhB k C t :=
  pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w σ.1 *
    (UhB.rootK k C t (∑ r, σ.1 r • C.wordRoot w r) : UhB k C t) *
    UhB.cartanMonomial k C t σ.2.2 *
    pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w σ.2.1

/-- The image of `q = e^{t h}` in the field of fractions of `k⟦X⟧`, for a field `k`. -/
noncomputable def qFrac (k : Type*) [Field k] [Algebra ℚ k] (t : k⟦X⟧) : (FractionRing k⟦X⟧)ˣ :=
  Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom (UhB.q k t)

/-- The height `∑ r, n r * ht γ_r` of the weight of the ordered monomial `E^(n)` of a word. -/
noncomputable def pbwDeg (w : List I) (n : Fin w.length → ℕ) : ℕ :=
  ∑ r, n r * ((C.wordRoot w r).sum fun _ a => a.toNat)

/-- For `t` with nonzero constant coefficient, over a field of characteristic `0`, no positive
power of the image of `q = e^{t h}` in the field of fractions of `k⟦X⟧` is `1`. -/
theorem qFrac_pow_ne_one (k : Type*) [Field k] [Algebra ℚ k] (t : k⟦X⟧)
    (ht : constantCoeff t ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    qFrac k t ^ n ≠ 1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  intro h
  have h1 : algebraMap k⟦X⟧ (FractionRing k⟦X⟧) ((UhB.q k t ^ n : (k⟦X⟧)ˣ) : k⟦X⟧) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) 1 := by
    have h2 := congrArg (fun u : (FractionRing k⟦X⟧)ˣ => (u : FractionRing k⟦X⟧)) h
    simpa [qFrac] using h2
  have h3 := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧) h1
  have h4 := coeff_one_q_zpow t (n : ℤ)
  rw [zpow_natCast, h3, coeff_one, if_neg one_ne_zero] at h4
  rcases mul_eq_zero.mp h4.symm with h5 | h5
  · exact hn (by exact_mod_cast h5)
  · exact ht h5

/-- The quantum factorials at the powers of `q = e^{t h}` are units of the ring of power
series: their constant coefficients are the factorials. -/
theorem isUnit_qFactorial_q_pow (d n : ℕ) : IsUnit (qFactorial (UhB.q k t ^ d) n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h1 : Units.map ((constantCoeff : k⟦X⟧ →+* k) : k⟦X⟧ →* k) (UhB.q k t ^ d) = 1 := by
    ext
    rw [Units.coe_map, Units.val_pow_eq_pow_val, map_pow]
    have h2 := q_coeff_zero k t
    rw [coeff_zero_eq_constantCoeff_apply] at h2
    simp [h2]
  rw [map_qFactorial, h1, qFactorial_one_unit]
  have h3 : ((n.factorial : ℕ) : k) = algebraMap ℚ k (n.factorial : ℚ) := (map_natCast _ _).symm
  rw [h3]
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)).isUnit.map (algebraMap ℚ k)

end UhB

end QuantumGroup
