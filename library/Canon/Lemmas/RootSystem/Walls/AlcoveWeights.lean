/-
Weights on exactly one wall of the Weyl alcove.
-/
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.Lemmas.RootSystem.Voronoi
import Canon.Lemmas.RootSystem.CorootMarks
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.LacingNumberOne

/-!
# Weights on exactly one wall of the Weyl alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number such that the
Weyl alcove `C.alcove ℓ` contains `0`.  The closure of the alcove is cut out by the walls
`⟨v, α_j^∨⟩ = 0` of the simple roots and by the upper wall, `⟨v, θ^∨⟩ = ℓ / D` for the highest
root when the lacing number `D` divides `ℓ` and `⟨v, φ^∨⟩ = ℓ` for the highest short root
otherwise.  Each of these walls carries a point of the closed alcove that lies on no other
wall at `ℓ`:

* `QuantumGroup.CartanDatum.IsSimple.eq_single_of_isWallAt_neg_single`: the point `ρ - ϖ_j`
  lies on the wall of `α_j` only;
* `QuantumGroup.CartanDatum.IsSimple.eq_upper_of_isWallAt`: a strictly dominant point on the
  upper wall lies on the upper wall only.

Here a point is written `v + ρ` for a weight `v`, as everywhere for the walls of the linkage
relation; the point `ρ - ϖ_j` belongs to the weight `-ϖ_j = -Pi.single j 1`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- A point on a wall at `ℓ` of the root `β` has its form with `β` divisible by `ℓ`. -/
theorem IsWallAt.dvd_form {ℓ : ℕ} {β : I → ℤ} {n : ℤ} (h : C.IsWallAt ℓ β n) {v : I → ℤ}
    (hv : C.corootPairing β v = n) : (ℓ : ℤ) ∣ C.form β v := by
  have h2 := h.2
  rw [← hv, C.corootPairing_mul_rootNorm h.1.1] at h2
  exact Int.dvd_of_mul_dvd_mul_left two_ne_zero h2

/-- For a point on a wall at `ℓ` of a root `β` of square length `2 d`, the form with `β` is
divisible by the least common multiple `(ℓ / gcd (ℓ, d)) * d` of `ℓ` and `d`. -/
theorem IsWallAt.lcm_dvd_form {ℓ : ℕ} {β : I → ℤ} {n : ℤ} (h : C.IsWallAt ℓ β n) {v : I → ℤ}
    (hv : C.corootPairing β v = n) {i : I} (hi : C.rootNorm β = 2 * C.d i) :
    ((ℓ / Nat.gcd ℓ (C.d i) * C.d i : ℕ) : ℤ) ∣ C.form β v := by
  have hd : (C.d i : ℤ) ∣ C.form β v := by
    have h1 := C.corootPairing_mul_rootNorm h.1.1 v
    rw [hi] at h1
    exact ⟨C.corootPairing β v, by linarith⟩
  rw [Nat.div_mul_right_comm (Nat.gcd_dvd_left ℓ (C.d i)), ← Nat.lcm]
  exact Int.natCast_dvd.mpr
    (Nat.lcm_dvd (Int.natCast_dvd.mp (h.dvd_form hv)) (Int.natCast_dvd.mp hd))

variable [DecidableEq I]

/-! ### The walls of the simple roots -/

/-- The hyperplane `⟨v, α_j^∨⟩ = 0` of a simple root is a wall at every `ℓ`. -/
theorem isWallAt_single_zero (C : CartanDatum I) (ℓ : ℕ) (j : I) :
    C.IsWallAt ℓ (Pi.single j 1) 0 :=
  ⟨⟨C.single_mem_roots j, Pi.single_nonneg.2 zero_le_one⟩, by rw [zero_mul]; exact dvd_zero _⟩

/-- The point `ρ - ϖ_j` lies on the wall `⟨v, α_j^∨⟩ = 0` of the simple root `α_j`. -/
theorem corootPairing_single_neg_single_add_rho (C : CartanDatum I) (j : I) :
    C.corootPairing (Pi.single j 1) (-Pi.single j 1 + C.rho) = 0 := by
  rw [corootPairing_single_left]
  simp [rho]

omit [Fintype I] in
/-- The point `ρ - ϖ_j` has nonnegative coordinates. -/
theorem neg_single_add_one_nonneg (j i : I) : 0 ≤ (-Pi.single j 1 : I → ℤ) i + 1 := by
  by_cases h : i = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The point `ρ - ϖ_j` is not above the upper wall of the Weyl alcove, when the alcove
contains `0`. -/
theorem IsSimple.corootPairing_neg_single_add_rho_le (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) (j : I) :
    if C.lacingNumber ∣ ℓ then
      C.corootPairing C.highestRoot (-Pi.single j 1 + C.rho) ≤ (ℓ / C.lacingNumber : ℕ)
    else C.corootPairing C.highestShortRoot (-Pi.single j 1 + C.rho) ≤ ℓ := by
  have hfin := hC.1
  have hind := hC.2.1
  have hsplit : ∀ {γ : I → ℤ}, γ ∈ C.roots →
      C.corootPairing γ (-Pi.single j 1 + C.rho) =
        C.corootPairing γ C.rho - C.corootPairing γ (Pi.single j 1) := by
    intro γ hγ
    have h1 := C.corootPairing_add_of_mem_roots hγ (-Pi.single j 1 + C.rho) (Pi.single j 1)
    have h2 : (-Pi.single j 1 + C.rho + Pi.single j 1 : I → ℤ) = C.rho := by abel
    rw [h2] at h1
    linarith
  by_cases hD : C.lacingNumber ∣ ℓ
  · rw [if_pos hD]
    rw [alcove, if_pos hD] at h0
    obtain ⟨-, -, -, hlt⟩ := h0
    rw [zero_add] at hlt
    have h2 : 0 ≤ C.corootPairing C.highestRoot (Pi.single j 1) :=
      C.corootPairing_highestRoot_nonneg fun i => by
        have h3 : (0 : I → ℤ) ≤ Pi.single j 1 := Pi.single_nonneg.2 zero_le_one
        exact h3 i
    rw [hsplit (hfin.isGreatest_highestRoot hind).1]
    omega
  · rw [if_neg hD]
    rw [alcove, if_neg hD] at h0
    obtain ⟨-, -, -, hlt⟩ := h0
    rw [zero_add] at hlt
    have h2 := hfin.one_le_corootPairing_highestShortRoot_single C hind j
    rw [hsplit (hfin.isGreatest_highestShortRoot hind).1.1]
    omega

/-- **The point `ρ - ϖ_j` lies on one wall only.**  If the Weyl alcove at `ℓ` contains `0`,
every wall at `ℓ` through the point `ρ - ϖ_j` is the wall `⟨v, α_j^∨⟩ = 0` of the simple root
`α_j`. -/
theorem IsSimple.eq_single_of_isWallAt_neg_single (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) (j : I) {β : I → ℤ} {n : ℤ} (h : C.IsWallAt ℓ β n)
    (hn : C.corootPairing β (-Pi.single j 1 + C.rho) = n) : β = Pi.single j 1 ∧ n = 0 := by
  have hfin := hC.1
  have hβ := h.1
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
  have hlcm := h.lcm_dvd_form hn hi
  have hlt := hC.form_lt_of_mem_alcove h0 hβ.1 hi
  rw [zero_add] at hlt
  have hV0 : (0 : I → ℤ) ≤ -Pi.single j 1 + C.rho := fun i => by
    simpa [rho] using neg_single_add_one_nonneg j i
  have h1 : 0 ≤ C.form β (-Pi.single j 1 + C.rho) := C.form_nonneg hβ.2 hV0
  have h2 : C.form β (-Pi.single j 1 + C.rho) ≤ C.form β C.rho := by
    have h3 : 0 ≤ C.form β (Pi.single j 1) :=
      C.form_nonneg hβ.2 (Pi.single_nonneg.2 zero_le_one)
    rw [form_add_right, form_neg_right]
    linarith
  have h3 : C.form β (-Pi.single j 1 + C.rho) = 0 := by
    by_contra hne
    have hpos : 0 < C.form β (-Pi.single j 1 + C.rho) := lt_of_le_of_ne h1 (Ne.symm hne)
    exact absurd (Int.le_of_dvd hpos hlcm) (by linarith)
  -- `β` is supported at `j`
  have h4 : ∀ i, i ≠ j → β i = 0 := by
    intro i hij
    have hterm : ∀ i ∈ Finset.univ,
        0 ≤ β i * ((C.d i : ℤ) * (-Pi.single j 1 + C.rho : I → ℤ) i) := fun i _ =>
      mul_nonneg (hβ.2 i) (mul_nonneg (Int.natCast_nonneg _) (hV0 i))
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h3 i (Finset.mem_univ i)
    have h6 : (-Pi.single j 1 + C.rho : I → ℤ) i = 1 := by
      simp [rho, Pi.single_eq_of_ne hij]
    rw [h6, mul_one] at h5
    have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    exact (mul_eq_zero.1 h5).resolve_right hd
  have hβj : β = β j • (Pi.single j 1 : I → ℤ) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [h4 i hij, Pi.single_eq_of_ne hij]
  have h5 : β j • (Pi.single j 1 : I → ℤ) ∈ C.roots := hβj ▸ hβ.1
  rcases hfin.eq_one_or_neg_one_of_smul_single_mem_roots h5 with h6 | h6
  · have hβeq : β = Pi.single j 1 := by rw [hβj, h6, one_smul]
    exact ⟨hβeq, by rw [← hn, hβeq, corootPairing_single_neg_single_add_rho]⟩
  · have h7 := hβ.2 j
    simp only [Pi.zero_apply] at h7
    omega

/-! ### The upper wall -/

/-- The highest short root of the Cartan datum of a simple Lie algebra has square length
`2`. -/
theorem IsSimple.rootNorm_highestShortRoot (hC : C.IsSimple) :
    C.rootNorm C.highestShortRoot = 2 := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := hC
  have hφ := hfin.isGreatest_highestShortRoot hind
  have h1 := hφ.1.2 _ (C.single_mem_roots i₀)
  rw [rootNorm_single, hi₀] at h1
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hφ.1.1
  have := C.d_pos j
  push_cast at h1
  omega

/-- The highest root of the Cartan datum of a simple Lie algebra has the square length `2 D`,
with `D` the lacing number. -/
theorem IsSimple.rootNorm_highestRoot (hC : C.IsSimple) :
    C.rootNorm C.highestRoot = 2 * C.lacingNumber := by
  have hfin := hC.1
  have hind := hC.2.1
  have hθ := hfin.isGreatest_highestRoot hind
  obtain ⟨k, hk⟩ := C.exists_rootNorm_eq_of_mem_roots hθ.1
  have hmax : ∀ i, C.d i ≤ C.d k := fun i => by
    have h := hfin.rootNorm_le_rootNorm_highestRoot C hind (C.single_mem_roots i)
    rw [rootNorm_single, hk] at h
    exact_mod_cast (by linarith : (C.d i : ℤ) ≤ C.d k)
  rw [hk, hC.lacingNumber_eq_d C hmax]

/-- **The upper wall of the Weyl alcove is a wall of the linkage relation**: the hyperplane
`⟨v, θ^∨⟩ = ℓ / D` of the highest root when the lacing number `D` divides `ℓ`, and the
hyperplane `⟨v, φ^∨⟩ = ℓ` of the highest short root otherwise. -/
theorem IsSimple.isWallAt_upper (hC : C.IsSimple) (ℓ : ℕ) :
    if C.lacingNumber ∣ ℓ then C.IsWallAt ℓ C.highestRoot (ℓ / C.lacingNumber : ℕ)
    else C.IsWallAt ℓ C.highestShortRoot ℓ := by
  have hfin := hC.1
  have hind := hC.2.1
  split_ifs with hD
  · have hθ := hfin.isGreatest_highestRoot hind
    refine ⟨⟨hθ.1, C.highestRoot_nonneg⟩, ?_⟩
    rw [hC.rootNorm_highestRoot]
    have hℓ : ((ℓ / C.lacingNumber : ℕ) : ℤ) * C.lacingNumber = ℓ := by
      exact_mod_cast Nat.div_mul_cancel hD
    exact ⟨1, by linear_combination 2 * hℓ⟩
  · have hφ := hfin.isGreatest_highestShortRoot hind
    refine ⟨⟨hφ.1.1, fun i => (hfin.highestShortRoot_pos C hind i).le⟩, ?_⟩
    rw [hC.rootNorm_highestShortRoot]
    exact ⟨1, by ring⟩

/-- **A strictly dominant point on the upper wall lies on one wall only.**  Let `y` be a
dominant weight with `y + ρ` on the upper wall of the Weyl alcove at `ℓ`.  Then every wall at
`ℓ` through `y + ρ` is the upper wall. -/
theorem IsSimple.eq_upper_of_isWallAt (hC : C.IsSimple) {ℓ : ℕ} {y : I → ℤ}
    (hy : C.IsDominant y)
    (hyw : if C.lacingNumber ∣ ℓ then
        C.corootPairing C.highestRoot (y + C.rho) = (ℓ / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (y + C.rho) = ℓ)
    {β : I → ℤ} {n : ℤ} (h : C.IsWallAt ℓ β n) (hn : C.corootPairing β (y + C.rho) = n) :
    if C.lacingNumber ∣ ℓ then β = C.highestRoot ∧ n = (ℓ / C.lacingNumber : ℕ)
    else β = C.highestShortRoot ∧ n = ℓ := by
  have hfin := hC.1
  have hind := hC.2.1
  have hV : ∀ i, 0 < (y + C.rho) i := fun i => add_pos_of_nonneg_of_pos (hy i) zero_lt_one
  have hV0 : 0 ≤ y + C.rho := fun i => (hV i).le
  have hβ := h.1
  have hdvd := h.dvd_form hn
  have hpos : 0 < C.form β (y + C.rho) := C.form_pos hβ.2 (ne_zero_of_mem_roots hβ.1) hV
  have hle : (ℓ : ℤ) ≤ C.form β (y + C.rho) := Int.le_of_dvd hpos hdvd
  -- an element of the root lattice below another one with the same form is equal to it
  have heq : ∀ {α γ : I → ℤ}, α ≤ γ → C.form γ (y + C.rho) ≤ C.form α (y + C.rho) →
      α = γ := by
    intro α γ hαγ hform
    by_contra hne
    have h1 : 0 < C.form (γ - α) (y + C.rho) :=
      C.form_pos (sub_nonneg.2 hαγ) (sub_ne_zero.2 (Ne.symm hne)) hV
    rw [form_sub_left] at h1
    linarith
  split_ifs with hD
  · rw [if_pos hD] at hyw
    have hθ := hfin.isGreatest_highestRoot hind
    have hP := C.corootPairing_mul_rootNorm hθ.1 (y + C.rho)
    rw [hyw, hC.rootNorm_highestRoot] at hP
    have hℓ' : ((ℓ / C.lacingNumber : ℕ) : ℤ) * C.lacingNumber = ℓ := by
      exact_mod_cast Nat.div_mul_cancel hD
    have hθV : C.form C.highestRoot (y + C.rho) = ℓ := by linarith
    have hβθ : β = C.highestRoot := heq (hθ.2 hβ.1) (by rw [hθV]; exact hle)
    exact ⟨hβθ, by rw [← hn, hβθ, hyw]⟩
  · rw [if_neg hD] at hyw
    have hφ := hfin.isGreatest_highestShortRoot hind
    have hφnorm := hC.rootNorm_highestShortRoot
    have hP := C.corootPairing_mul_rootNorm hφ.1.1 (y + C.rho)
    rw [hyw, hφnorm] at hP
    have hφV : C.form C.highestShortRoot (y + C.rho) = ℓ := by linarith
    have hd1 : ∀ j, (1 : ℤ) ≤ C.d j := fun j => by exact_mod_cast C.d_pos j
    have hshort : ∀ γ ∈ C.roots, C.rootNorm γ = 2 → γ ∈ C.shortRoots := by
      intro γ hγ h2
      refine ⟨hγ, fun δ hδ => ?_⟩
      obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hδ
      have := hd1 j
      rw [h2, hj]
      omega
    have hshortle : ∀ γ ∈ C.roots, C.rootNorm γ = 2 → C.form γ (y + C.rho) ≤ ℓ :=
      fun γ hγ h2 => by
        rw [← hφV]
        exact C.form_le_form_of_le (hφ.2 (hshort γ hγ h2)) hV0
    obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
    have hβφ : β = C.highestShortRoot := by
      by_cases hdi : C.d i = 1
      · exact heq (hφ.2 (hshort β hβ.1 (by rw [hi, hdi]; norm_num))) (by rw [hφV]; exact hle)
      · exfalso
        have hdi2 : (2 : ℤ) ≤ C.d i := by
          have := C.d_pos i
          exact_mod_cast (show 2 ≤ C.d i by omega)
        obtain ⟨α, hα, γ, hγ, hα2, hγ2, hsum⟩ :=
          hC.exists_add_eq_of_rootNorm hβ.1 (by rw [hi]; linarith)
        have h1 := hshortle α hα hα2
        have h2 := hshortle γ hγ hγ2
        have hlcm := h.lcm_dvd_form hn hi
        have hcop : Nat.gcd ℓ (C.d i) = 1 := by
          refine C.coprime_d_of_coprime_lacingNumber hC ?_ i
          rcases hC.lacingNumber_eq_one_or_prime with h | h
          · rw [h]
            exact Nat.coprime_one_right ℓ
          · exact ((Nat.Prime.coprime_iff_not_dvd h).mpr hD).symm
        rw [hcop, Nat.div_one] at hlcm
        have h3 := Int.le_of_dvd hpos hlcm
        rw [hsum, form_add_left] at h3 hle
        push_cast at h3
        have hℓ0 : (0 : ℤ) < ℓ := by
          rcases Nat.eq_zero_or_pos ℓ with h | h
          · rw [h, Nat.cast_zero, zero_dvd_iff] at hdvd
            omega
          · exact_mod_cast h
        have hdi' : (C.d i : ℤ) = 2 := by nlinarith
        rw [hdi'] at h3
        have hαV : C.form α (y + C.rho) = ℓ := by linarith
        have hγV : C.form γ (y + C.rho) = ℓ := by linarith
        have hαφ : α = C.highestShortRoot :=
          heq (hφ.2 (hshort α hα hα2)) (by rw [hφV, hαV])
        have hγφ : γ = C.highestShortRoot :=
          heq (hφ.2 (hshort γ hγ hγ2)) (by rw [hφV, hγV])
        have h8 : C.rootNorm β = 8 := by
          rw [hsum, hαφ, hγφ, ← two_smul ℤ, rootNorm_smul, hφnorm]
          norm_num
        rw [hi, hdi'] at h8
        norm_num at h8
    exact ⟨hβφ, by rw [← hn, hβφ, hyw]⟩

end QuantumGroup.CartanDatum
