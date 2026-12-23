/-
The Weyl alcove meets no wall, and Weyl's product does not vanish on it.
-/
import Canon.Lemmas.RootSystem.Voronoi
import Canon.Lemmas.RootSystem.WeylProductZeros

/-!
# The Weyl alcove meets no wall

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.  A weight `y` lies
on a wall at `ℓ` when `ℓ` divides `(β, y)` for some positive root `β`; here `(β, y) = C.form β y`
is the pairing of the root lattice with the weight lattice.  For `ℓ` prime to the lacing number
these are the hyperplanes `⟨y, β^∨⟩ ∈ ℓ ℤ`; when the lacing number `D` divides `ℓ` they are
`⟨y, β^∨⟩ ∈ (ℓ / D) ℤ` for the long roots and `⟨y, β^∨⟩ ∈ ℓ ℤ` for the short ones.

For a weight `x` of the Weyl alcove `C.alcove ℓ` the weight `x + ρ` lies on no wall
(`IsSimple.not_dvd_form_of_mem_alcove`), in both cases of the alcove: for a positive root `β`
with `(β, β) = 2 d` the number `(β, x + ρ)` is positive, a multiple of `d`, and less than the
least common multiple of `ℓ` and `d` (`IsSimple.form_lt_of_mem_alcove`).

Weyl's product `∏ β > 0, (ζ ^ (β, y) - ζ ^ (-(β, y)))` at a unit `ζ` of a field vanishes exactly
on the walls at the order of `ζ ^ 2` (`qWeylProduct_ne_zero_iff`).  So it does not vanish at
`x + ρ` for a weight `x` of the Weyl alcove at that order
(`qWeylProduct_add_rho_ne_zero_of_mem_alcove`): the quantum dimension of the Weyl module of
highest weight `x`, the quotient of the products at `x + ρ` and at `ρ`, is not zero.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable {C} in
/-- **The Weyl alcove meets no wall.**  For a weight `x` of the Weyl alcove at `ℓ` of the Cartan
datum of a simple Lie algebra and a positive root `β`, the number `ℓ` does not divide
`(β, x + ρ)`.  Both cases of the alcove are covered. -/
theorem IsSimple.not_dvd_form_of_mem_alcove (hC : C.IsSimple) {ℓ : ℕ} {x : I → ℤ}
    (hx : x ∈ C.alcove ℓ) {β : I → ℤ} (hβ : β ∈ C.positiveRoots) :
    ¬ (ℓ : ℤ) ∣ C.form β (x + C.rho) := by
  intro hdvd
  obtain ⟨i, hi, hd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
  have hlt := hC.form_lt_of_mem_alcove hx hβ.1 hi
  have hpos : 0 < C.form β (x + C.rho) :=
    C.form_pos hβ.2 (ne_zero_of_mem_roots hβ.1) fun j =>
      add_pos_of_nonneg_of_pos (C.isDominant_of_mem_alcove hx j) zero_lt_one
  have hlcm : ((ℓ / Nat.gcd ℓ (C.d i) * C.d i : ℕ) : ℤ) ∣ C.form β (x + C.rho) := by
    rw [Nat.div_mul_right_comm (Nat.gcd_dvd_left ℓ (C.d i)), ← Nat.lcm]
    exact Int.natCast_dvd.mpr
      (Nat.lcm_dvd (Int.natCast_dvd.mp hdvd) (Int.natCast_dvd.mp (hd _)))
  exact absurd (Int.le_of_dvd hpos hlcm) (not_le.mpr hlt)

/-- **Weyl's product does not vanish on the Weyl alcove.**  For a unit `ζ` of a field, the
Cartan datum of a simple Lie algebra and a weight `x` of the Weyl alcove at the order of
`ζ ^ 2`, Weyl's product at `x + ρ` is not zero.  With `x = 0`: the denominator of the quantum
dimensions is not zero as soon as the alcove contains `0`. -/
theorem qWeylProduct_add_rho_ne_zero_of_mem_alcove {k : Type*} [Field k] (ζ : kˣ)
    (hC : C.IsSimple) {x : I → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2))) :
    C.qWeylProduct ζ (x + C.rho) ≠ 0 :=
  (C.qWeylProduct_ne_zero_iff ζ hC.1 _).mpr fun _ hβ => hC.not_dvd_form_of_mem_alcove hx hβ

end CartanDatum

end QuantumGroup
