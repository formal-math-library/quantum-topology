/-
The parity behind the sign of a joined graph.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.KernelSigns

/-!
# The parity of the signs of a joined graph

The sign of opening the crossings of a joined graph and integrating them is, up to the Koszul sign
of the parts, the signs of the seam fields of both pieces with Wick's sign, once the degrees of
the pieces complement each other.

## Main results

* `QuantisationTheory.BVBFV.joinedParity`
-/

open _root_.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **The parity.**  The pieces have `K₁`, `K₂` bulk and `B₁`, `B₂` boundary points, parameters of
degrees `T₁`, `T₂` and fibre integrals of degrees `D₁`, `D₂`; `A` collects the crossings, `cp` is
the exchange of the parts and `Sd` the weighted degrees of the crossings. -/
theorem joinedParity (n k K₁ K₂ : ℕ) (B₁ B₂ T₁ T₂ D₁ D₂ cp A Sd : ℤ) (hT : D₁ = k - T₁)
    (hD : D₁ + D₂ = (k : ℤ) * n) :
    let d₁ : ℤ := (K₁ : ℤ) * (n + 1) + B₁ * n
    let d₂ : ℤ := (K₂ : ℤ) * (n + 1) + B₂ * n
    let e : ℤ := (n : ℤ) * k
    ((n : ℤ) * Sd + e * (d₁ + d₂) + A +
          (e * (T₁ + T₂) + ((D₁ + d₁) * T₂ + cp + (d₂ + e) * T₁ + (d₁ + e) * T₂)) +
          ((n + 1 : ℤ) * (K₂ * k) + ((n : ℤ) - 1) * ((k + 1).choose 2 : ℕ)) +
          ((n : ℤ) * Sd + d₁ * D₂ + (k : ℤ) * n * (d₁ + d₂))).negOnePow =
      (A + cp + ((n + 1 : ℤ) * k) +
        kernelExponent n k K₁ K₂ T₁ T₁ T₂ (d₁ + e) (d₂ + e) ((k : ℤ) * n - D₁)).negOnePow := by
  intro d₁ d₂ e
  rw [Int.negOnePow_eq_iff, even_iff_two_dvd]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  obtain rfl : T₁ = k - D₁ := by omega
  obtain rfl : D₂ = (k : ℤ) * n - D₁ := by omega
  have hc : (((k + 1).choose 2 : ℕ) : ZMod 2) = k + (k.choose 2 : ℕ) := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add]
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp only [kernelExponent, d₁, d₂, e]
  push_cast [hc]
  have h3 : (3 : ZMod 2) = 1 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  have hpow : ∀ x : ZMod 2, x ^ 2 = x ∧ x ^ 3 = x := by decide
  ring_nf
  simp only [htwo, h3, h4, (hpow _).1, mul_zero, add_zero, sub_zero, mul_one, zero_add]
  ring_nf
  rw [htwo, mul_zero]

end QuantisationTheory.BVBFV
