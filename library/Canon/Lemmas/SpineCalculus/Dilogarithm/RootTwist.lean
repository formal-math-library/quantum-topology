/-
The dependence of the symmetrised quantum dilogarithm on the determinations of the roots.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Orthogonality
import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots

/-!
# Change of the roots

Two triples of roots of numerators of one charged tetrahedron differ by a common factor and by
roots of unity.  The common factor is not seen.  A root of unity on the root of index `0`
multiplies the entries by a character of `γ - α`, and one on the root of index `1` shifts `α` and
multiplies them by a character of `α + δ` and a constant root of unity.  So the matrix changes by
monomial changes of the bases only.

## Main results

* `SpineCalculus.Dilogarithm.exists_dilogH_mul_chi`: the value of `h` at a rotated point.
* `SpineCalculus.Dilogarithm.exists_symDilog_roots`: two choices of roots for one tetrahedron.
-/

noncomputable section

open Finset QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N] {u v : ℂ}

/-- The representatives of a residue and of the one before it differ by `1`, or by `1 - N` at
`-1`. -/
theorem val_add_one_add (b : ZMod N) :
    (b + 1).val + (if b = -1 then N else 0) = b.val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  by_cases h : b = -1
  · subst h
    simp [ZMod.val_neg_one]
  · rw [if_neg h, add_zero]
    have hlt : b.val + 1 < m + 1 := by
      refine lt_of_le_of_ne (Nat.succ_le_of_lt b.val_lt) fun e => h ?_
      have := congrArg (Nat.cast : ℕ → ZMod (m + 1)) e
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, ZMod.natCast_self] at this
      exact eq_neg_of_add_eq_zero_left this
    have e : b + 1 = ((b.val + 1 : ℕ) : ZMod (m + 1)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Shifting the argument of the weighted product by `ζ⁻¹`. -/
theorem weightedProd_shift (x : ℂ) :
    weightedProd N (x * chi N (-1)) * (1 - x * chi N (-1)) ^ N =
      weightedProd N x * (1 - x ^ N) := by
  have h : weightedProd N (x * chi N (-1)) = ∏ b : ZMod N, (1 - x * chi N b) ^ (b + 1).val :=
    Fintype.prod_equiv (Equiv.subRight 1) _ _ fun a => by
      simp only [Equiv.subRight_apply, sub_add_cancel]
      rw [mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  have h1 : (1 - x * chi N (-1)) ^ N =
      ∏ b : ZMod N, (1 - x * chi N b) ^ (if b = -1 then N else 0) := by
    simp [Finset.prod_ite_eq']
  rw [h, h1, weightedProd, ← prod_one_sub, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun b _ => by rw [← pow_add, val_add_one_add, pow_succ]

/-- Rotating the first ratio shifts `ω`. -/
theorem omega_mul_chi (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (m n : ZMod N) :
    omega N (u * chi N m) v 1 n * omega N u v 1 m = omega N u v 1 (n + m) := by
  have hc' : (u * chi N m) ^ N + v ^ N = 1 := by rw [mul_pow, chi_pow_card, mul_one, hc]
  induction n using zmod_induction with
  | h0 => simp [omega_zero]
  | hs n ih =>
    have a := omega_rec hc' hv (n + 1)
    have b := omega_rec hc hv (n + 1 + m)
    rw [add_sub_cancel_right, mul_assoc, ← AddChar.map_add_eq_mul, add_comm m] at a
    rw [show n + 1 + m - 1 = n + m by ring, ← ih] at b
    refine mul_right_cancel₀ (one_sub_ne_zero (pow_ne_one hc hv) (n + 1 + m)) ?_
    linear_combination omega N u v 1 m * a - b

/-- A root of unity in the second ratio comes out of `ω` as a character. -/
theorem omega_snd_mul_chi (x y : ℂ) (m n : ZMod N) :
    omega N x (y * chi N m) 1 n = chi N (m * n) * omega N x y 1 n := by
  have e : (chi N m) ^ n.val = chi N (m * n) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  simp only [omega, div_one]
  rw [← e, prod_div_distrib, prod_div_distrib, prod_const, prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, mul_pow]
  ring

/-- On the curve the value of `h` at `u⁻¹ ζ⁻¹` is that at `u⁻¹` times `ω (u, v | 1)` and an `N`-th
root of unity. -/
theorem exists_dilogH_mul_chi_one (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    ∃ η : ℂ, η ^ N = 1 ∧
      dilogH N (u * chi N 1)⁻¹ = η * omega N u v 1 1 * dilogH N u⁻¹ := by
  set x := u⁻¹ with hx
  have hx' : (u * chi N 1)⁻¹ = x * chi N (-1) := by rw [AddChar.map_neg_eq_inv, mul_inv]
  have hne : x ^ N ≠ 1 := by
    rw [hx, inv_pow]
    exact fun h => pow_ne_one hc hv (inv_eq_one.1 h)
  have hden := one_sub_ne_zero (pow_ne_one hc hv) (1 : ZMod N)
  have hω : omega N u v 1 1 * (1 - u * chi N 1) = v := by
    rw [omega_rec hc hv, sub_self, omega_zero, one_mul]
  have hH := dilogH_ne_zero (inv_ne_zero hu) hne
  have hb : omega N u v 1 1 * dilogH N x ≠ 0 := mul_ne_zero (omega_ne_zero hc hv _) hH
  have hxden : 1 - x * chi N (-1) ≠ 0 := one_sub_ne_zero hne _
  have hW := weightedProd_shift (N := N) x
  have e1 : (omega N u v 1 1) ^ N * (1 - u * chi N 1) ^ N = v ^ N := by rw [← mul_pow, hω]
  have e2 : (1 - u * chi N 1) ^ N = -(u ^ N) * (1 - x * chi N (-1)) ^ N := by
    rw [show 1 - u * chi N 1 = -(u * chi N 1) * (1 - x * chi N (-1)) by
      rw [hx, AddChar.map_neg_eq_inv]; field_simp [chi_ne_zero]; ring,
      mul_pow, hN.neg_pow, mul_pow, chi_pow_card, mul_one]
  have key : dilogH N (x * chi N (-1)) ^ N = (omega N u v 1 1 * dilogH N x) ^ N := by
    rw [mul_pow, dilogH_pow, dilogH_pow, mul_inv, mul_pow, pow_mul' ((chi N (-1))⁻¹),
      inv_pow (chi N (-1)) N, chi_pow_card, inv_one, one_pow, mul_one,
      mul_div_assoc', mul_left_comm]
    congr 2
    refine mul_right_cancel₀ (pow_ne_zero N hxden) ?_
    rw [hW, mul_assoc]
    have huN : u ^ N ≠ 0 := pow_ne_zero _ hu
    rw [e2] at e1
    have e3 : x ^ N * u ^ N = 1 := by rw [hx, inv_pow, inv_mul_cancel₀ huN]
    refine mul_left_cancel₀ huN ?_
    linear_combination weightedProd N x * (e1 + hc - e3)
  refine ⟨dilogH N (u * chi N 1)⁻¹ / (omega N u v 1 1 * dilogH N x), ?_, ?_⟩
  · rw [hx', div_pow, key, div_self (pow_ne_zero _ hb)]
  · rw [mul_assoc, div_mul_cancel₀ _ hb]

/-- On the curve the value of `h` at a rotated point is a root of unity times `ω` times the value
at the point. -/
theorem exists_dilogH_mul_chi (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    (m : ZMod N) :
    ∃ η : ℂ, η ^ N = 1 ∧
      dilogH N (u * chi N m)⁻¹ = η * omega N u v 1 m * dilogH N u⁻¹ := by
  induction m using zmod_induction with
  | h0 => exact ⟨1, one_pow _, by simp [omega_zero]⟩
  | hs m ih =>
    obtain ⟨η, hη, he⟩ := ih
    obtain ⟨η', hη', he'⟩ := exists_dilogH_mul_chi_one hN (u := u * chi N m) (v := v)
      (by rw [mul_pow, chi_pow_card, mul_one, hc]) (mul_ne_zero hu (chi_ne_zero _)) hv
    refine ⟨η' * η, by rw [mul_pow, hη, hη', one_mul], ?_⟩
    rw [AddChar.map_add_eq_mul, ← mul_assoc, he', he, add_comm m 1, ← omega_mul_chi hc hv m 1]
    ring

omit [NeZero N] in
/-- `p` and `p + 1` add up to `0` modulo `N = 2p + 1`. -/
theorem natCast_half_add_half (hN : Odd N) : ((N / 2 : ℕ) : ZMod N) + half N = 0 := by
  obtain ⟨p, hp⟩ := hN
  rw [half, ← Nat.cast_add, show N / 2 + (N / 2 + 1) = N by omega, ZMod.natCast_self]

/-- An integer power of a value of the character is a value of it. -/
theorem chi_zpow (a : ZMod N) (c : ℤ) : chi N a ^ c = chi N ((c : ZMod N) * a) := by
  rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]

variable {q : Fin 3 → ℂ} {c₀ c₁ : ℤ}

/-- A root of unity on the root of index `0` multiplies the entries by a character of
`γ - α`. -/
theorem dilogEntry_twist_zero (hN : Odd N) (pos : Prop) [Decidable pos] (m α β γ δ : ZMod N) :
    dilogEntry N pos ![chi N m * q 0, q 1, q 2] c₀ c₁ α β γ δ =
      chi N (orient N pos * (m * (γ - α))) * dilogEntry N pos q c₀ c₁ α β γ δ := by
  have h2 := natCast_half_add_half hN
  have hs : chargeScalar N ![chi N m * q 0, q 1, q 2] c₀ c₁ =
      chi N (-((N / 2 : ℕ) : ZMod N) * c₀ * m) * chargeScalar N q c₀ c₁ := by
    have e : -(q 2) / (chi N m * q 0) = chi N (-m) * (-(q 2) / q 0) := by
      rw [AddChar.map_neg_eq_inv]; field_simp [chi_ne_zero]
    simp only [chargeScalar, Matrix.cons_val, e, mul_zpow, mul_pow, chi_zpow,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    ring_nf
  have hv : -(chi N m * q 0) / q 2 = -(q 0) / q 2 * chi N m := by ring
  by_cases hp : pos
  · rw [dilogEntry_pos_eq hp, dilogEntry_pos_eq hp, hs]
    simp only [Matrix.cons_val, hv, omega_snd_mul_chi, orient, hp, if_true, one_mul]
    split_ifs with h
    · have he := congrArg (chi N) (show m * (γ - α) =
          -((N / 2 : ℕ) : ZMod N) * c₀ * m + m * (γ - half N * c₀ - α) by
        linear_combination (c₀ : ZMod N) * m * h2)
      simp only [AddChar.map_add_eq_mul] at he ⊢
      rw [he]
      ring
    · rw [mul_zero]
  · rw [dilogEntry_neg_eq hp, dilogEntry_neg_eq hp, hs]
    simp only [Matrix.cons_val, hv, omega_snd_mul_chi, orient, hp, if_false, neg_one_mul]
    split_ifs with h
    · rw [show -(m * (γ - α)) = -((N / 2 : ℕ) : ZMod N) * c₀ * m +
          -(m * (γ + half N * c₀ - α)) by linear_combination (c₀ : ZMod N) * m * h2,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv _ (m * (γ + half N * c₀ - α))]
      field_simp [chi_ne_zero]
    · rw [mul_zero]

/-- A root of unity `ζ ^ m` on the root of index `1` shifts `α` by `m`, multiplies the entries by
a character of `α + δ`, and all of them by one `N`-th root of unity. -/
theorem exists_dilogEntry_twist_one (hN : Odd N) (pos : Prop) [Decidable pos]
    (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (hne : ∀ i, q i ≠ 0) (m : ZMod N) :
    ∃ η : ℂ, η ^ N = 1 ∧ ∀ α β γ δ, dilogEntry N pos ![q 0, chi N m * q 1, q 2] c₀ c₁ α β γ δ =
      η * chi N (orient N pos * (m * (α + δ))) *
        dilogEntry N pos q c₀ c₁ (α - m) β γ δ := by
  have h2 := natCast_half_add_half hN
  have h12 := half_mul_two hN
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hc : u ^ N + v ^ N = 1 := curve_of_roots hN hq (hne 2)
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)
  obtain ⟨η, hη, hh⟩ := exists_dilogH_mul_chi hN hc hu0 hv0 m
  have hu' : -(chi N m * q 1) / q 2 = u * chi N m := by rw [hu]; ring
  clear_value u v
  have hs : chargeScalar N ![q 0, chi N m * q 1, q 2] c₀ c₁ =
      chi N (-((N / 2 : ℕ) : ZMod N) * c₁ * m) * chargeScalar N q c₀ c₁ := by
    have e : -(chi N m * q 1) / q 2 = chi N m * (-(q 1) / q 2) := by ring
    simp only [chargeScalar, Matrix.cons_val, e, mul_zpow, mul_pow, chi_zpow,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    push_cast
    ring_nf
  by_cases hp : pos
  · refine ⟨η * chi N (-(half N * m ^ 2)), by rw [mul_pow, hη, chi_pow_card, one_mul],
      fun α β γ δ => ?_⟩
    rw [dilogEntry_pos_eq hp, dilogEntry_pos_eq hp, hs]
    simp only [Matrix.cons_val, hu', ← hu, ← hv, orient, hp, if_true, one_mul]
    split_ifs with h
    · have hω := omega_mul_chi hc hv0 m (γ - half N * c₀ - α)
      rw [show γ - half N * c₀ - α + m = γ - half N * c₀ - (α - m) by ring] at hω
      have he := congrArg (chi N) (show -((N / 2 : ℕ) : ZMod N) * c₁ * m +
          (half N * c₁ * (γ - α) + α * δ + half N * α ^ 2) =
          -(half N * m ^ 2) + m * (α + δ) +
            (half N * c₁ * (γ - (α - m)) + (α - m) * δ + half N * (α - m) ^ 2) by
        linear_combination (-(c₁ : ZMod N) * m) * h2 + m * α * h12)
      simp only [AddChar.map_add_eq_mul] at he ⊢
      rw [← hω, hh]
      linear_combination chargeScalar N q c₀ c₁ * η * omega N u v 1 m * dilogH N u⁻¹ *
        omega N (u * chi N m) v 1 (γ - half N * c₀ - α) * he
    · rw [mul_zero]
  · refine ⟨η⁻¹ * chi N (half N * m ^ 2),
      by rw [mul_pow, inv_pow, hη, chi_pow_card, inv_one, one_mul], fun α β γ δ => ?_⟩
    rw [dilogEntry_neg_eq hp, dilogEntry_neg_eq hp, hs]
    simp only [Matrix.cons_val, hu', ← hu, ← hv, orient, hp, if_false, neg_one_mul]
    split_ifs with h
    · have hc' : (u * chi N m) ^ N + v ^ N = 1 := by rw [mul_pow, chi_pow_card, mul_one, hc]
      have hω := omega_mul_chi (curve_shift hc) hv0 m (γ + half N * c₀ - α)
      rw [show u * chi N (-1) * chi N m = u * chi N m * chi N (-1) by ring,
        show γ + half N * c₀ - α + m = γ + half N * c₀ - (α - m) by ring] at hω
      have hsh := omega_shift_mul hc hv0 m
      have hg : geomMean N (u * chi N m) * (1 - u * chi N m) = geomMean N u * (1 - u) := by
        rw [geomMean, geomMean, div_mul_eq_mul_div, div_mul_eq_mul_div, geom_sum_mul_neg,
          geom_sum_mul_neg, mul_pow, chi_pow_card, mul_one]
      have hK : geomMean N (u * chi N m) / dilogH N (u * chi N m)⁻¹ /
          omega N (u * chi N m * chi N (-1)) v 1 (γ + half N * c₀ - α) =
          η⁻¹ * (geomMean N u / dilogH N u⁻¹ /
            omega N (u * chi N (-1)) v 1 (γ + half N * c₀ - (α - m))) := by
        have hu1 := pow_ne_one hc hv0
        have hH := dilogH_ne_zero (inv_ne_zero hu0)
          (by rw [inv_pow]; exact fun e => hu1 (inv_eq_one.1 e))
        have hA := omega_ne_zero hc hv0 m
        have hB := omega_ne_zero (curve_shift hc) hv0 m
        have hC := omega_ne_zero (curve_shift hc') hv0 (γ + half N * c₀ - α)
        have hD := one_sub_ne_zero hu1 m
        have hη0 : η ≠ 0 := fun e => by simp [e, NeZero.ne N] at hη
        have hG : geomMean N (u * chi N m) * omega N (u * chi N (-1)) v 1 m =
            omega N u v 1 m * geomMean N u := mul_right_cancel₀ hD <| by
          linear_combination omega N (u * chi N (-1)) v 1 m * hg + geomMean N u * hsh
        rw [← hω, hh]
        generalize dilogH N u⁻¹ = H at hH ⊢
        field_simp
        linear_combination hG
      have he := congrArg (chi N) (show -((N / 2 : ℕ) : ZMod N) * c₁ * m +
          (half N * c₁ * (γ - α) - α * δ - half N * α ^ 2) =
          half N * m ^ 2 + -(m * (α + δ)) +
            (half N * c₁ * (γ - (α - m)) - (α - m) * δ - half N * (α - m) ^ 2) by
        linear_combination (-(c₁ : ZMod N) * m) * h2 - m * α * h12)
      simp only [AddChar.map_add_eq_mul] at he
      simp only [← mul_div_assoc, mul_comm _ (geomMean N _)] at hK ⊢
      linear_combination chargeScalar N q c₀ c₁ *
        (geomMean N (u * chi N m) / dilogH N (u * chi N m)⁻¹ /
          omega N (u * chi N m * chi N (-1)) v 1 (γ + half N * c₀ - α)) * he +
        chargeScalar N q c₀ c₁ * chi N (half N * m ^ 2) * chi N (-(m * (α + δ))) *
          chi N (half N * c₁ * (γ - (α - m)) - (α - m) * δ - half N * (α - m) ^ 2) * hK
    · rw [mul_zero]

/-- Two choices of roots for one tetrahedron give matrices which differ by an `N`-th root of unity
and monomial changes of the bases: a character of `α + δ` and of `γ - α` and a shift of `α`. -/
theorem exists_symDilog_roots (hN : Odd N) (D : ChargedTetrahedron) (q q' : D.Roots N)
    (v v' : Fin 3 → rootsOfUnity N ℂ) :
    ∃ (η : ℂ) (m n : ZMod N), η ^ N = 1 ∧ ∀ α β γ δ, symDilog N D q' α β γ δ v' =
      η * chi N (orient N (D.index = 1) * (m * (α + δ) + n * (γ - α))) *
        symDilog N D q (α - m) β γ δ v := by
  have hne := q.turn_ne_zero v
  have hne' := q'.turn_ne_zero v'
  have hp : ∀ j, q.turn v j ^ N ≠ 0 := fun j => pow_ne_zero _ (hne j)
  set l := q'.turn v' 2 / q.turn v 2
  have hl : l ≠ 0 := div_ne_zero (hne' 2) (hne 2)
  have hr : ∀ j, (q'.turn v' j / (l * q.turn v j)) ^ N = 1 := by
    have hm := fun j => (q.modulus_eq j).symm.trans (q'.modulus_eq j)
    simp only [← q.turn_pow v, ← q'.turn_pow v'] at hm
    have h2 : (q'.turn v' 2) ^ N ≠ 0 := pow_ne_zero _ (hne' 2)
    have h0' : (q'.turn v' 0) ^ N ≠ 0 := pow_ne_zero _ (hne' 0)
    have a := hm 0
    have b := hm 1
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at a b
    rw [div_eq_div_iff (hp 2) h2] at a
    rw [div_eq_div_iff (hp 0) h0'] at b
    intro j
    rw [div_pow, mul_pow, div_pow]
    have hq2 := hp 2
    match j with
    | 0 =>
      have hq0 := hp 0
      field_simp
      linear_combination -b
    | 1 =>
      have hq1 := hp 1
      field_simp
      linear_combination a
    | 2 => field_simp
  have hexp : ∀ x : ℂ, x ^ N = 1 → ∃ k : ZMod N, chi N k = x := fun x hx => by
    obtain ⟨i, -, hi⟩ := chi_isPrimitiveRoot.eq_pow_of_pow_eq_one hx
    exact ⟨i, by rw [chi_natCast, hi]⟩
  obtain ⟨n, hn⟩ := hexp _ (hr 0)
  obtain ⟨m, hm⟩ := hexp _ (hr 1)
  obtain ⟨η, hη, he⟩ := exists_dilogEntry_twist_one (c₀ := D.edgeCharge 0) (c₁ := D.edgeCharge 1)
    hN (D.index = 1) (turn_pow_sum q v) hne m
  refine ⟨η, m, n, hη, fun α β γ δ => ?_⟩
  have hq' : q'.turn v' = fun i =>
      l * ![chi N n * q.turn v 0, chi N m * q.turn v 1, q.turn v 2] i := funext fun i => by
    fin_cases i
    · simp [hn]; field_simp [hne 0, hl]
    · simp [hm]; field_simp [hne 1, hl]
    · simp [l, hne 2]
  rw [symDilog_eq, symDilog_eq, hq', dilogEntry_smul _ hl]
  have h := dilogEntry_twist_zero (q := ![q.turn v 0, chi N m * q.turn v 1, q.turn v 2])
    (c₀ := D.edgeCharge 0) (c₁ := D.edgeCharge 1) hN (D.index = 1) n α β γ δ
  simp only [Matrix.cons_val] at h
  rw [h, he]
  simp only [mul_add, AddChar.map_add_eq_mul]
  ring

end SpineCalculus.Dilogarithm

end
