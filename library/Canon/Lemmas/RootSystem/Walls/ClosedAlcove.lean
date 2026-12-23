/-
The closed Weyl alcove is not separated from the Weyl alcove by a wall of the linkage relation.
-/
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.Lemmas.RootSystem.Voronoi

/-!
# The closed Weyl alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.  A weight `x` of
the Weyl alcove `C.alcove ℓ` has `0 < (β, x + ρ) < lcm (ℓ, d_β)` for every positive root `β`
with `(β, β) = 2 d_β` (`IsSimple.form_lt_of_mem_alcove`).  A point `v + ρ` of the closed
alcove, with nonnegative coordinates and not above the upper wall, satisfies the same bounds
with weak inequalities.  The walls of `β` at `ℓ` are the levels that are multiples of
`ℓ / gcd (ℓ, d_β)`, so none of them lies strictly between the two points.

* `QuantumGroup.CartanDatum.IsSimple.form_le_of_corootPairing_le`: the weak bound.
* `QuantumGroup.CartanDatum.IsSimple.notSeparatedAt_of_mem_alcove`: no wall separates a
  weight of the Weyl alcove strictly from a point of the closed alcove.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a point `v + ρ` with nonnegative coordinates that is not above the upper wall of the
Weyl alcove at `ℓ` of the Cartan datum of a simple Lie algebra, and a root `β` with
`(β, β) = 2 d`, the form `(β, v + ρ)` is at most the least common multiple
`(ℓ / gcd (ℓ, d)) * d` of `ℓ` and `d`. -/
theorem IsSimple.form_le_of_corootPairing_le (hC : C.IsSimple) {ℓ : ℕ} (hℓpos : 0 < ℓ)
    {v : I → ℤ} (hv : ∀ i, 0 ≤ v i + 1)
    (hvw : if C.lacingNumber ∣ ℓ then
        C.corootPairing C.highestRoot (v + C.rho) ≤ (ℓ / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (v + C.rho) ≤ ℓ)
    {β : I → ℤ} (hβ : β ∈ C.roots) {i : I} (hi : C.rootNorm β = 2 * C.d i) :
    C.form β (v + C.rho) ≤ ((ℓ / Nat.gcd ℓ (C.d i) * C.d i : ℕ) : ℤ) := by
  classical
  have hfin := hC.1
  have hind := hC.2.1
  obtain ⟨i₀, hi₀⟩ := hC.2.2
  have hDpos : 0 < C.lacingNumber := by
    rcases hC.lacingNumber_eq_one_or_prime with h | h
    · omega
    · exact h.pos
  have hX : 0 ≤ v + C.rho := fun j => hv j
  by_cases hD : C.lacingNumber ∣ ℓ
  · rw [if_pos hD] at hvw
    have hθ := hfin.isGreatest_highestRoot hind
    obtain ⟨k, hk, -⟩ := C.exists_rootNorm_eq_and_dvd_form hθ.1
    have hP := C.corootPairing_mul_rootNorm hθ.1 (v + C.rho)
    rw [hk] at hP
    have hP0 : 0 ≤ C.corootPairing C.highestRoot (v + C.rho) :=
      C.corootPairing_highestRoot_nonneg (x := v + C.rho) fun j => hX j
    have hdk : C.d k ≤ C.lacingNumber := Nat.le_of_dvd hDpos (hC.d_dvd_lacingNumber k)
    have hℓ : ((ℓ / C.lacingNumber : ℕ) : ℤ) * C.lacingNumber = ℓ := by
      exact_mod_cast Nat.div_mul_cancel hD
    have hθX : C.form C.highestRoot (v + C.rho) ≤ ℓ := by
      have h1 : C.form C.highestRoot (v + C.rho) =
          C.corootPairing C.highestRoot (v + C.rho) * C.d k := by linarith
      have h2 : C.corootPairing C.highestRoot (v + C.rho) * (C.d k : ℤ) ≤
          C.corootPairing C.highestRoot (v + C.rho) * C.lacingNumber :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hdk) hP0
      have h3 : C.corootPairing C.highestRoot (v + C.rho) * (C.lacingNumber : ℤ) ≤
          ((ℓ / C.lacingNumber : ℕ) : ℤ) * C.lacingNumber :=
        mul_le_mul_of_nonneg_right hvw (by positivity)
      rw [hℓ] at h3
      linarith
    have hle := C.form_le_form_of_le (hθ.2 hβ) hX
    have hm : ℓ ≤ ℓ / Nat.gcd ℓ (C.d i) * C.d i :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.div_pos (Nat.gcd_le_left _ hℓpos)
        (Nat.gcd_pos_of_pos_left _ hℓpos)) (C.d_pos i)) (dvd_div_gcd_mul ℓ (C.d i))
    have hm' : (ℓ : ℤ) ≤ ((ℓ / Nat.gcd ℓ (C.d i) * C.d i : ℕ) : ℤ) := by exact_mod_cast hm
    linarith
  · rw [if_neg hD] at hvw
    have hφ := hfin.isGreatest_highestShortRoot hind
    have hd1 : ∀ j, (1 : ℤ) ≤ C.d j := fun j => by exact_mod_cast C.d_pos j
    have hshort : ∀ γ ∈ C.roots, C.rootNorm γ = 2 → γ ∈ C.shortRoots := by
      intro γ hγ h2
      refine ⟨hγ, fun δ hδ => ?_⟩
      obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hδ
      have := hd1 j
      rw [h2, hj]
      omega
    have hφnorm : C.rootNorm C.highestShortRoot = 2 := by
      have h1 := hφ.1.2 _ (C.single_mem_roots i₀)
      rw [rootNorm_single, hi₀] at h1
      obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hφ.1.1
      have := hd1 j
      push_cast at h1
      omega
    have hP := C.corootPairing_mul_rootNorm hφ.1.1 (v + C.rho)
    rw [hφnorm] at hP
    have hφX : C.form C.highestShortRoot (v + C.rho) ≤ ℓ := by linarith
    have hshortle : ∀ γ ∈ C.roots, C.rootNorm γ = 2 → C.form γ (v + C.rho) ≤ ℓ :=
      fun γ hγ h2 => le_trans (C.form_le_form_of_le (hφ.2 (hshort γ hγ h2)) hX) hφX
    have hcop : Nat.gcd ℓ (C.d i) = 1 := by
      refine C.coprime_d_of_coprime_lacingNumber hC ?_ i
      rcases hC.lacingNumber_eq_one_or_prime with h | h
      · rw [h]
        exact Nat.coprime_one_right ℓ
      · exact ((Nat.Prime.coprime_iff_not_dvd h).mpr hD).symm
    rw [hcop, Nat.div_one]
    by_cases hdi : C.d i = 1
    · rw [hdi, mul_one]
      exact hshortle β hβ (by rw [hi, hdi]; norm_num)
    · have hdi2 : (2 : ℤ) ≤ C.d i := by
        have := C.d_pos i
        exact_mod_cast (show 2 ≤ C.d i by omega)
      obtain ⟨α, hα, γ, hγ, hα2, hγ2, rfl⟩ := hC.exists_add_eq_of_rootNorm hβ (by omega)
      rw [form_add_left]
      have h1 := hshortle α hα hα2
      have h2 := hshortle γ hγ hγ2
      have h3 : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
      push_cast
      nlinarith

/-- No wall separates a weight of the Weyl alcove strictly from a point of the closed
alcove: a point `v + ρ` with nonnegative coordinates that is not above the upper wall. -/
theorem IsSimple.notSeparatedAt_of_mem_alcove (hC : C.IsSimple) {ℓ : ℕ} {x v : I → ℤ}
    (hx : x ∈ C.alcove ℓ) (hv : ∀ i, 0 ≤ v i + 1)
    (hvw : if C.lacingNumber ∣ ℓ then
        C.corootPairing C.highestRoot (v + C.rho) ≤ (ℓ / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (v + C.rho) ≤ ℓ) :
    C.NotSeparatedAt ℓ x v := by
  intro β n hw
  have hβ : β ∈ C.roots := hw.1.1
  have hℓ := C.pos_of_mem_alcove hx
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  -- the least positive level of `β`
  have hm0 : (0 : ℤ) < ((ℓ / Nat.gcd ℓ (C.d i) : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.gcd_le_left _ hℓ) (Nat.gcd_pos_of_pos_left _ hℓ)
  have hmn : ((ℓ / Nat.gcd ℓ (C.d i) : ℕ) : ℤ) ∣ n := by
    refine natCast_div_gcd_dvd_of_dvd_mul (C.d_pos i) ?_
    have h2 := hw.2
    rw [hi, show n * (2 * (C.d i : ℤ)) = 2 * (n * C.d i) by ring] at h2
    exact Int.dvd_of_mul_dvd_mul_left two_ne_zero h2
  -- the pairings of the two points with the coroot of `β`
  have hX := C.corootPairing_mul_rootNorm hβ (x + C.rho)
  have hV := C.corootPairing_mul_rootNorm hβ (v + C.rho)
  rw [hi] at hX hV
  have hxlt := hC.form_lt_of_mem_alcove hx hβ hi
  have hvle := hC.form_le_of_corootPairing_le hℓ hv hvw hβ hi
  rw [Nat.cast_mul] at hxlt hvle
  have hdom := C.isDominant_of_mem_alcove hx
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have := C.rootNorm_pos_of_mem_roots hβ
    rw [rootNorm_zero] at this
    exact lt_irrefl _ this
  have hxpos : 0 < C.form β (x + C.rho) :=
    C.form_pos hw.1.2 hβ0 fun j => add_pos_of_nonneg_of_pos (hdom j) zero_lt_one
  have hvnn : 0 ≤ C.form β (v + C.rho) := C.form_nonneg hw.1.2 fun j => hv j
  have hcx0 : 0 < C.corootPairing β (x + C.rho) := by nlinarith
  have hcxm : C.corootPairing β (x + C.rho) < ((ℓ / Nat.gcd ℓ (C.d i) : ℕ) : ℤ) := by nlinarith
  have hcv0 : 0 ≤ C.corootPairing β (v + C.rho) := by nlinarith
  have hcvm : C.corootPairing β (v + C.rho) ≤ ((ℓ / Nat.gcd ℓ (C.d i) : ℕ) : ℤ) := by nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    have := Int.le_of_dvd (by omega) hmn
    omega
  · rintro ⟨h1, h2⟩
    have := Int.le_of_dvd (by omega) hmn
    omega

end QuantumGroup.CartanDatum
