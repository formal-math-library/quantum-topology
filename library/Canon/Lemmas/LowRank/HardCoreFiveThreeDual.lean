import Canon.Lemmas.LowRank.HardCoreFiveThreeNumbers
import Canon.Lemmas.LowRank.HardCoreFiveThreeRule
import Canon.Lemmas.LowRank.HardCoreFourThreeTwist
import Canon.Lemmas.LowRank.GaloisFixed
import Canon.Lemmas.LowRank.Invertible

/-!
# Modular data of rank five: a Galois cycle of length three and a pair of dual labels

Let a Galois permutation of modular data on five labels move the unit to `x`, `x` to `y` and `y`
to the unit, and fix the two other labels `u` and `v`, which are dual to each other.  If the unit
is the only invertible label, the fusion rule is that of the objects of `SU(3)` at level `4`
with weights in the root lattice.

The entries of the `S`-matrix on the cycle are dimensions up to two signs
(`ModularData.IsCongruenceData.exists_sign_of_three_cycle`).  After a Galois conjugation the
dimensions are the Frobenius–Perron dimensions; then the orthogonality of the rows of the unit
and of `x` leaves one choice of the signs, up to the exchange of `x` and `y`.  The relations of
the modular group, the Verlinde formula and the character of `u` give the hypotheses of
`ModularData.dualPair_numbers`, which finds the dimensions and the values of the characters of
the pair, and `ModularData.IsCongruenceData.fusionRuleEquiv_psu3FourRule_of_S` reads off the
fusion rule.

* `ModularData.IsCongruenceData.fusionRuleEquiv_psu3FourRule_of_shape`: the fusion rule from the
  shape of the `S`-matrix with the signs fixed, for dimensions at least one.
* `ModularData.IsCongruenceData.fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual_of_pos`: the
  fusion rule for dimensions at least one.
* `ModularData.IsCongruenceData.fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual`: the fusion
  rule when the unit is the only invertible label.
-/

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- A sum over five labels. -/
private theorem sum_five {x y u v : I}
    (hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v)
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (hu1 : u ≠ one) (hux : u ≠ x) (huy : u ≠ y)
    (hv1 : v ≠ one) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) (f : I → ℂ) :
    ∑ w, f w = f one + f x + f y + f u + f v := by
  have huniv : (univ : Finset I) = {one, x, y, u, v} := by
    ext w
    simpa using hmem w
  rw [huniv, sum_insert (by simp [hx.symm, hy.symm, hu1.symm, hv1.symm]),
    sum_insert (by simp [hxy, hux.symm, hvx.symm]),
    sum_insert (by simp [huy.symm, hvy.symm]), sum_insert (by simp [huv]), sum_singleton]
  ring

/-- Modular data on the five labels `one`, `x`, `y`, `u`, `v` with dimensions at least one, in
which `x` is self-dual, `v` is the dual of `u`, every Galois permutation maps `u` to `u` or to
`v`, and the `S`-matrix has the entries `S x x = d y`, `S x y = -1`, `S x u = -d u`,
`S y y = -d x` and `S y u = d u`, have the fusion rule of the root lattice objects of `SU(3)` at
level `4`. -/
theorem fusionRuleEquiv_psu3FourRule_of_shape
    (h : IsCongruenceData N dual one S d θ D γ) {x y u v : I}
    (hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v)
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (hu1 : u ≠ one) (hux : u ≠ x) (huy : u ≠ y)
    (hv1 : v ≠ one) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v)
    (hdx : dual x = x) (hdu : dual u = v)
    (hfix : ∀ τ : ℂ ≃+* ℂ, h.perm τ u = u ∨ h.perm τ u = v)
    (hpos : ∀ w, ∃ r : ℝ, 1 ≤ r ∧ d w = r)
    (hxx : S x x = d y) (hxy' : S x y = -1) (hxu : S x u = -d u) (hyy : S y y = -d x)
    (hyu : S y u = d u) : FusionRuleEquiv N psu3FourRule := by
  have hp := h.pre
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  obtain ⟨a, ha, hda⟩ := hpos x
  obtain ⟨b, hb, hdb⟩ := hpos y
  obtain ⟨c, hc, hdc⟩ := hpos u
  have hdv : d v = c := by rw [← hdu, hp.hddual, hdc]
  have hdvu : dual v = u := by rw [← hdu, hp.hdual u]
  have hc0 : (c : ℂ) ≠ 0 := hdc ▸ hp.hd u
  have ha0 : (a : ℂ) ≠ 0 := hda ▸ hp.hd x
  have hb0 : (b : ℂ) ≠ 0 := hdb ▸ hp.hd y
  have hθv : θ v = θ u := by rw [← hdu, hp.hθdual]
  -- the entries of the `S`-matrix
  have hS1 : ∀ w, S one w = d w := fun w => by rw [hp.hsymm, hp.hone]
  have exx : S x x = b := by rw [hxx, hdb]
  have exu : S x u = -c := by rw [hxu, hdc]
  have eyy : S y y = -a := by rw [hyy, hda]
  have eyu : S y u = c := by rw [hyu, hdc]
  have exv : S x v = -c := by
    rw [← hdu, ← h.conj_S, exu, map_neg, Complex.conj_ofReal]
  have eyv : S y v = c := by
    rw [← hdu, ← h.conj_S, eyu, Complex.conj_ofReal]
  have eyx : S y x = -1 := by rw [hp.hsymm, hxy']
  have eux : S u x = -c := by rw [hp.hsymm, exu]
  have evx : S v x = -c := by rw [hp.hsymm, exv]
  have euy : S u y = c := by rw [hp.hsymm, eyu]
  have evy : S v y = c := by rw [hp.hsymm, eyv]
  obtain ⟨X, huu⟩ : ∃ X : ℂ, S u u = X * c := ⟨S u u / c, by field_simp⟩
  obtain ⟨X', huv'⟩ : ∃ X' : ℂ, S u v = X' * c := ⟨S u v / c, by field_simp⟩
  have evu : S v u = X' * c := by rw [hp.hsymm, huv']
  have hvv : S v v = X * c := by rw [← huu, ← hdu, hp.hSdual]
  have hconj : X' = conj X := by
    have h1 := h.conj_S u u
    rw [hdu, huu, huv', map_mul, Complex.conj_ofReal] at h1
    exact (mul_right_cancel₀ hc0 h1).symm
  -- the trace of the pair is an integer
  obtain ⟨m, hm⟩ : ∃ m : ℤ, X + X' = m := by
    have eX : X = S u u / d u := by rw [huu, hdc]; field_simp
    have eX' : X' = S v u / d u := by rw [evu, hdc]; field_simp
    refine Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv ?_ fun τ => ?_
    · rw [eX, eX', hp.hsymm v u]
      exact (h.isIntegral_div_dim u u).add (h.isIntegral_div_dim u v)
    · have e1 := h.map_div_dim τ u u
      have e2 := h.map_div_dim τ v u
      rw [map_add, eX, eX', e1, e2]
      rcases hfix τ with e | e
      · rw [e]
      · rw [e, hdv, hdc, huv', hvv, huu, evu]
        ring
  have hsum := sum_five hmem hx hy hxy hu1 hux huy hv1 hvx hvy huv
  -- orthogonality, the Verlinde formula, the character of `u` and the relations of the
  -- modular group, entry by entry
  have o1x := h.sum_S_mul_S one x
  rw [hsum, hdx, if_neg hx.symm] at o1x
  have o1u := h.sum_S_mul_S one u
  rw [hsum, hdu, if_neg hv1.symm] at o1u
  have ouu := h.sum_S_mul_S u u
  rw [hsum, hdu, if_neg huv] at ouu
  have ouv := h.sum_S_mul_S u v
  rw [hsum, hdvu, if_pos rfl] at ouv
  have v1 := h.verlinde u v u
  rw [hsum, hdu] at v1
  have v2 := h.verlinde u v x
  rw [hsum, hdx] at v2
  have hch := h.div_dim_mul_div_dim u u v
  rw [hsum] at hch
  have tuu := h.sum_s_mul_t_mul_s u u
  rw [hsum, hdu] at tuu
  have tuv := h.sum_s_mul_t_mul_s u v
  rw [hsum, hdvu] at tuv
  have hN1 : N u v one = 1 := by rw [← hdu, hp.hN1]
  have hNv : N u v v = N u v u := by
    have e1 := h.N_dual u v v
    rw [hdu, hdvu] at e1
    rw [← e1, hp.hcomm v u u]
  simp only [hS1, hp.hone, hp.hd1, hda, hdb, hdc, hdv, exx, exu, exv, eyu, eyv, eyx,
    eux, evx, euy, huu, huv', evu, hvv, hθv, hN1, hNv] at o1x o1u ouu ouv v1 v2 hch tuu tuv
  have h0 : 1 - a + b + m * c = 0 := by
    have e : (c : ℂ) * (1 - a + b + m * c) = 0 := by
      linear_combination o1u - (c : ℂ) ^ 2 * hm
    have e' := (mul_eq_zero.mp e).resolve_left hc0
    exact_mod_cast e'
  have h1' : 2 * c ^ 2 = a * b + a - b := by
    have e : (2 * c ^ 2 : ℂ) = a * b + a - b := by linear_combination -o1x
    exact_mod_cast e
  have hsq : X ^ 2 + X' ^ 2 = -3 := by
    have e : (c : ℂ) ^ 2 * (X ^ 2 + X' ^ 2 + 3) = 0 := by linear_combination ouu
    have e' := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hc0)
    linear_combination e'
  have hD2 : D ^ 2 = (3 + 2 * (X * X')) * (c : ℂ) ^ 2 := by linear_combination -ouv
  have hchar : X * X' = 1 - (N u v x : ℂ) + N u v y + N u v u * (X + X') := by
    field_simp at hch
    push_cast at hch
    linear_combination hch
  have hg : D ^ 2 * (N u v u : ℂ) * (a * b)
      = (c : ℂ) ^ 3 * (a * b - b + a) + X * X' * (X + X') * c ^ 2 * (a * b) := by
    field_simp at v1
    linear_combination -v1
  have hα : D ^ 2 * (N u v x : ℂ) * (a * b)
      = (c : ℂ) ^ 2 * (a ^ 2 * b + b ^ 2 - a) - 2 * (X * X') * c ^ 2 * (a * b) := by
    field_simp at v2
    linear_combination -v2
  have hn : ∀ w, ‖θ w / γ‖ = 1 := fun w => by
    rw [norm_div, h.norm_theta, h.norm_gamma, div_one]
  have hT : ‖θ one / γ + θ x / γ + θ y / γ‖ ≤ 3 := by
    calc ‖θ one / γ + θ x / γ + θ y / γ‖ ≤ ‖θ one / γ‖ + ‖θ x / γ‖ + ‖θ y / γ‖ :=
          norm_add₃_le
      _ = 3 := by rw [hn, hn, hn]; norm_num
  have ht0 : θ u / γ ≠ 0 := div_ne_zero (hp.hθ0 u) hγ
  have hUU : c * (θ one / γ + θ x / γ + θ y / γ - 3 * (θ u / γ)) = D * X' * (θ u / γ)⁻¹ ^ 2 := by
    field_simp at tuu ⊢
    linear_combination tuu - c * θ u * hsq
  have hUV : c * (θ one / γ + θ x / γ + θ y / γ + 2 * (X * X') * (θ u / γ))
      = D * X * (θ u / γ)⁻¹ ^ 2 := by
    field_simp at tuv ⊢
    linear_combination tuv
  obtain ⟨e1, e2, e3, e4, e5⟩ := dualPair_numbers ha hb hc hconj hm hsq h0 h1' hD2 hchar hg hα
    (hn u) hT hUU hUV
  have hc3 : (c : ℂ) ^ 3 = 2 * (c : ℂ) ^ 2 + c - 1 := by exact_mod_cast e3
  refine h.fusionRuleEquiv_psu3FourRule_of_S hmem hx hy hxy hu1 hux huy hv1 hvx hvy huv hc3 e4 e5
    ?_ ?_ hdc hdv ?_ hxy' exu exv ?_ eyu eyv huu huv' hvv
  · rw [hda, e1]
    push_cast
    ring
  · rw [hdb, e2]
    push_cast
    ring
  · rw [exx, e2]
    push_cast
    ring
  · rw [eyy, e1]
    push_cast
    ring

/-- Modular data on the five labels `one`, `x`, `y`, `u`, `v` with dimensions at least one, with
a Galois permutation which moves the unit to `x`, `x` to `y` and `y` to the unit and fixes `u`,
and in which `v` is the dual of `u`, have the fusion rule of the root lattice objects of `SU(3)`
at level `4`. -/
theorem fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual_of_pos
    (h : IsCongruenceData N dual one S d θ D γ) {x y u v : I}
    (hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v)
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (hu1 : u ≠ one) (hux : u ≠ x) (huy : u ≠ y)
    (hv1 : v ≠ one) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v)
    {σ : ℂ ≃+* ℂ} (h1 : h.perm σ one = x) (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (hu : h.perm σ u = u) (hdu : dual u = v)
    (hpos : ∀ w, ∃ r : ℝ, 1 ≤ r ∧ d w = r) : FusionRuleEquiv N psu3FourRule := by
  have hp := h.pre
  -- the Galois permutations preserve the pair
  have hfix : ∀ τ : ℂ ≃+* ℂ, h.perm τ u = u ∨ h.perm τ u = v := by
    intro τ
    have e := congrArg (fun p : Equiv.Perm I => p u) (h.perm_comm σ τ)
    simp only [Equiv.Perm.mul_apply, hu] at e
    rcases hmem (h.perm τ u) with e' | e' | e' | e' | e'
    · rw [e', h1] at e
      exact absurd e hx
    · rw [e', h2] at e
      exact absurd e.symm hxy
    · rw [e', h3] at e
      exact absurd e.symm hy
    · exact Or.inl e'
    · exact Or.inr e'
  -- the labels of the cycle are self-dual
  have hdual : ∀ w, dual (h.perm σ w) = h.perm σ (dual w) := by
    intro w
    have e := congrArg (fun p : Equiv.Perm I => p w) (h.perm_comm starRingAut σ)
    simpa [h.perm_starRingAut] using e
  have hdx : dual x = x := by rw [← h1, hdual, h.dual_one]
  have hdy : dual y = y := by rw [← h2, hdual, hdx]
  obtain ⟨k, l, hk, hl, hxx, hxy', hyy, hxu, hyu⟩ := h.exists_sign_of_three_cycle h1 h2 h3 hu
  -- the signs, from the orthogonality of the rows of the unit and of `x`
  obtain ⟨a, ha, hda⟩ := hpos x
  obtain ⟨b, hb, hdb⟩ := hpos y
  obtain ⟨c, hc, hdc⟩ := hpos u
  have hdv : d v = c := by rw [← hdu, hp.hddual, hdc]
  have hkc : conj k = k := by rcases hk with rfl | rfl <;> simp
  have hlc : conj l = l := by rcases hl with rfl | rfl <;> simp
  have hS1 : ∀ w, S one w = d w := fun w => by rw [hp.hsymm, hp.hone]
  have eyx : S y x = l := by rw [hp.hsymm, hxy']
  have eux : S u x = k * l * c := by rw [hp.hsymm, hxu, hdc]
  have evx : S v x = k * l * c := by
    rw [hp.hsymm, ← hdu, ← h.conj_S, hxu, hdc, map_mul, map_mul, hkc, hlc, Complex.conj_ofReal]
  have o1x := h.sum_S_mul_S one x
  rw [sum_five hmem hx hy hxy hu1 hux huy hv1 hvx hvy huv, hdx, if_neg hx.symm] at o1x
  simp only [hS1, hp.hd1, hda, hdb, hdc, hdv, hxx, eyx, eux, evx] at o1x
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
  · exfalso
    have e : a + a * b + b + 2 * c ^ 2 = 0 := by
      have e' : (a + a * b + b + 2 * c ^ 2 : ℂ) = 0 := by linear_combination o1x
      exact_mod_cast e'
    nlinarith
  · exact h.fusionRuleEquiv_psu3FourRule_of_shape hmem hx hy hxy hu1 hux huy hv1 hvx hvy huv hdx
      hdu hfix hpos (by rw [hxx, one_mul]) hxy' (by rw [hxu]; ring) (by rw [hyy]; ring)
      (by rw [hyu, one_mul])
  · exfalso
    have e : a - a * b + b - 2 * c ^ 2 = 0 := by
      have e' : (a - a * b + b - 2 * c ^ 2 : ℂ) = 0 := by linear_combination o1x
      exact_mod_cast e'
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · have hmem' : ∀ w, w = one ∨ w = y ∨ w = x ∨ w = u ∨ w = v := fun w => by
      rcases hmem w with e | e | e | e | e <;> simp [e]
    exact h.fusionRuleEquiv_psu3FourRule_of_shape hmem' hy hx hxy.symm hu1 huy hux hv1 hvy hvx huv
      hdy hdu hfix hpos (by rw [hyy]; ring) (by rw [hp.hsymm, hxy']) (by rw [hyu]; ring)
      (by rw [hxx]; ring) (by rw [hxu]; ring)

/-- Modular data on the five labels `one`, `x`, `y`, `u`, `v` in which the unit is the only
invertible label, with a Galois permutation which moves the unit to `x`, `x` to `y` and `y` to
the unit and fixes `u` and `v`, and in which `v` is the dual of `u`, have the fusion rule of the
root lattice objects of `SU(3)` at level `4`. -/
theorem fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual
    (h : IsCongruenceData N dual one S d θ D γ)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) {x y u v : I}
    (hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v)
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (hu1 : u ≠ one) (hux : u ≠ x) (huy : u ≠ y)
    (hv1 : v ≠ one) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v)
    {σ : ℂ ≃+* ℂ} (h1 : h.perm σ one = x) (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (hu : h.perm σ u = u) (hv : h.perm σ v = v) (hdu : dual u = v) :
    FusionRuleEquiv N psu3FourRule := by
  have hp := h.pre
  obtain ⟨j, hj, -⟩ := h.exists_fp_label h.one_le_fpdim h.fpdim_mul
  have hgt : 1 < h.fpdim x := by
    refine lt_of_le_of_ne (h.one_le_fpdim x) fun e => ?_
    obtain ⟨w, hw, hN⟩ := hninv x hx
    exact hN ((h.isInvertibleLabel_iff_fpdim_eq_one x).mpr e.symm w hw)
  -- the label of the Frobenius–Perron dimension is not fixed by the permutation
  have hnfix : h.perm σ j ≠ j := by
    intro hw
    have e1 := h.div_dim_perm_one σ hw
    rw [h1, hp.hsymm x j, hj x] at e1
    rcases h.sign_eq_one_or σ one with e | e <;> rcases h.sign_eq_one_or σ j with e' | e' <;>
      rw [e, e'] at e1 <;> norm_num at e1
    · have : h.fpdim x = 1 := by exact_mod_cast e1
      linarith
    · have : h.fpdim x = -1 := by exact_mod_cast e1
      linarith
    · have : h.fpdim x = -1 := by exact_mod_cast e1
      linarith
    · have : h.fpdim x = 1 := by exact_mod_cast e1
      linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ ≃+* ℂ, h.perm τ one = j := by
    rcases hmem j with e | e | e | e | e
    · exact ⟨1, by rw [map_one, e]; rfl⟩
    · exact ⟨σ, by rw [h1, e]⟩
    · exact ⟨σ * σ, by rw [map_mul, Equiv.Perm.mul_apply, h1, h2, e]⟩
    · exact absurd (e ▸ hu) hnfix
    · exact absurd (e ▸ hv) hnfix
  have hpos : ∀ w, ∃ r : ℝ, 1 ≤ r ∧ τ (d w) = r := fun w =>
    ⟨h.fpdim w, h.one_le_fpdim w, by
      rw [h.galois_dim_eq_div (h.galois_perm τ) w, hτ, hp.hsymm w j, hj w]⟩
  exact (h.galoisConj τ).fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual_of_pos hmem hx hy hxy
    hu1 hux huy hv1 hvx hvy huv (σ := σ) (by rw [h.perm_galoisConj, h1])
    (by rw [h.perm_galoisConj, h2]) (by rw [h.perm_galoisConj, h3])
    (by rw [h.perm_galoisConj, hu]) hdu hpos

end ModularData.IsCongruenceData
