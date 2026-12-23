import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Pitchfork

/-!
# The second adjunction

The second cup and cap satisfy the zigzag identity on an upward strand. Away from height `-1` it
follows from the pitchforks; at height `-1` both are entries of inverse comparisons and the identity
follows from the quiver Hecke relations directly.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupL_mul_capL_pos`: the zigzag on an upward strand.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation CategorifiedQuantumGroup
open GradedTwoQuiver hiding degree source target

open TwoKacMoody (Generator)

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k}
  (C : BubbleParameters R P) {lam : X}

/-- The dotted curl on the right, the dots above the crossing. -/
lemma cupL_mul_tau_mul_xpow_mul_eps {i : I} {u v : SignedSequence I} {f : ℕ}
    (hf : (f : ℤ) ≤ height R lam i v) :
    cupLA C lam (u ++ [pos i]) i v * (tauA R P lam u i i (neg i :: v) *
        (xA R P lam (u ++ [pos i]) i (neg i :: v) ^ f * epsA R P lam (u ++ [pos i]) i v)) =
      if (f : ℤ) = height R lam i v then -((cc C lam i v : k) • e R P lam (u ++ pos i :: v))
      else 0 := by
  have hx : ∀ m : ℕ, cupLA C lam (u ++ [pos i]) i v * xA R P lam u i (pos i :: neg i :: v) ^ m =
      xA R P lam u i v ^ m * cupLA C lam (u ++ [pos i]) i v := fun m =>
    ((show SemiconjBy (cupLA C lam (u ++ [pos i]) i v)
      (xA R P lam u i (pos i :: neg i :: v)) (xA R P lam u i v) from
        (xA_mul_cupL C u i i v).symm).pow_right m).eq
  rw [← mul_assoc (tauA _ _ _ _ _ _ _), tau_mul_xpow_right, sub_mul, mul_sub, mul_assoc,
    ← mul_assoc (cupLA _ _ _ _ _), hx, mul_assoc, cupL_mul_tau_mul_eps C (by omega), Finset.sum_mul,
    Finset.mul_sum]
  have hsum : ∀ s ∈ Finset.range f, cupLA C lam (u ++ [pos i]) i v *
      (xA R P lam u i (pos i :: neg i :: v) ^ s *
        (e R P lam (u ++ pos i :: pos i :: neg i :: v) *
          xA R P lam (u ++ [pos i]) i (neg i :: v) ^ (f - 1 - s)) *
          epsA R P lam (u ++ [pos i]) i v) =
      if ((f - 1 - s : ℕ) : ℤ) = height R lam i v - 1 then
        xA R P lam u i v ^ s * ((cc C lam i v : k) • e R P lam (u ++ pos i :: v))
      else 0 := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [mul_assoc (xA R P lam u i _ ^ s), mul_assoc (e R P lam _),
      e_mul_xpow (by simp) _ (e_mul_el (by simp [Generator.source])), ← mul_assoc, hx, mul_assoc,
      ← cwA_eq, cwA_of_lt C (by omega) (by omega)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hsum]
  by_cases h : (f : ℤ) = height R lam i v
  · rw [if_pos h]
    cases f with
    | zero => simp [show height R lam i v = 0 by omega]
    | succ f =>
      rw [if_neg (show ¬height R lam i v = 0 by omega), mul_zero, zero_sub,
        Finset.sum_range_succ', Finset.sum_eq_zero (fun t ht => if_neg (by
          rw [Finset.mem_range] at ht; omega)), zero_add, if_pos (by omega), pow_zero, one_mul]
  · rw [if_neg h, if_neg (show ¬height R lam i v = 0 by omega), mul_zero,
      Finset.sum_eq_zero fun t ht => if_neg (by rw [Finset.mem_range] at ht; omega), sub_zero]

/-- The zigzag at height `-1`. -/
lemma cupInv_mul_capInv_of_eq_neg_one {i : I} {u v : SignedSequence I}
    (hn : height R lam i v = -1) :
    cupInvA R P lam u i 0 (pos i :: v) * capInvA R P lam (u ++ [pos i]) i 0 v =
      e R P lam (u ++ pos i :: v) := by
  have hh : height R lam i (pos i :: v) = 1 := by rw [height_cons_pos_self, hn]; rfl
  set q := cupInvA R P lam u i 0 (pos i :: v) with hq
  set r := capInvA R P lam (u ++ [pos i]) i 0 v with hr
  set S := etaA R P lam (u ++ [pos i]) i v with hS
  set Q := epsA R P lam u i (pos i :: v) with hQ
  set si := sigmaInvA R P lam (u ++ [pos i]) i i v with hsi
  set s2 := sigmaA R P lam (u ++ [pos i]) i i v with hs2
  have h1 : sigmaA R P lam u i i (pos i :: v) * sigmaInvA R P lam u i i (pos i :: v) + Q * q =
      e R P lam (u ++ pos i :: neg i :: pos i :: v) := by
    have h := rho_mul_inv (R := R) (P := P) (lam := lam) u i (pos i :: v)
    rw [hh, show (1 : ℤ).toNat = 1 from rfl, Finset.sum_range_one] at h
    simpa [← hq, ← hQ] using h
  have h2 : si * s2 + r * S = e R P lam (u ++ pos i :: neg i :: pos i :: v) := by
    have h := inv_mul_rho (R := R) (P := P) (lam := lam) (u ++ [pos i]) i v
    rw [hn, show (- -1 : ℤ).toNat = 1 from rfl, Finset.sum_range_one] at h
    simpa [← hr, ← hS, ← hsi, ← hs2] using h
  have hz : S * Q = e R P lam (u ++ pos i :: v) := zigzag_pos u i v
  have hqQ : q * Q = e R P lam (u ++ pos i :: v) := by
    have h := cupInv_mul_dottedCounit (R := R) (P := P) (lam := lam) u i (pos i :: v)
      (m := 0) (l := 0) (by omega) (by omega)
    simpa [← hq, ← hQ] using h
  have hQeq : Q = si * (tauA R P lam u i i (neg i :: v) * epsA R P lam (u ++ [pos i]) i v) + r := by
    have h := congrArg (· * Q) h2
    simp only [add_mul, mul_assoc, hz] at h
    rw [hQ, e_mul_el (by simp [Generator.source])] at h
    rw [hs2, sigma_mul_eps, hr, el_mul_e (by simp [Generator.target])] at h
    exact h.symm
  set K := q * (si * tauA R P lam u i i (neg i :: v)) with hK
  have hKσ : K * s2 = 0 := by
    have hσ : K * s2 * sigmaA R P lam u i i (pos i :: v) = 0 := by
      rw [hK, mul_assoc, mul_assoc, mul_assoc, hs2,
        cross_mul_sigma_mul_sigma u i i i (fun _ => rfl), ← hs2, ← mul_assoc si,
        eq_sub_of_add_eq h2, sub_mul, mul_sub, e_mul_sigma_mul (by simp), ← mul_assoc q,
        cupInv_mul_sigma u i (pos i :: v) (by omega), zero_mul, zero_sub, mul_assoc r, hS,
        ← mul_assoc (etaA _ _ _ _ _ _), eta_mul_sigma, mul_assoc (etaA _ _ _ _ _ _),
        tau_mul_tau_self, mul_zero, mul_zero, mul_zero, neg_zero]
    have hε : K * s2 * Q = 0 := by
      rw [hK, hs2, hQ, mul_assoc, mul_assoc, mul_assoc, sigma_mul_eps,
        ← mul_assoc (tauA _ _ _ _ _ _ _), tau_mul_tau_self, zero_mul, mul_zero, mul_zero]
    have h := congrArg (K * s2 * ·) h1
    simp only [mul_add, ← mul_assoc (K * s2), hσ, hε, zero_mul, add_zero] at h
    rw [mul_assoc K, hs2, sigmaA_mul_e (by simp)] at h
    exact h.symm
  have hK0 : K = 0 := by
    have h := congrArg (K * ·) (rho_mul_inv (R := R) (P := P) (lam := lam) (u ++ [pos i]) i v)
    rw [hn, show (-1 : ℤ).toNat = 0 from rfl, Finset.sum_range_zero, add_zero, ← hs2, ← hsi] at h
    simp only [← mul_assoc, hKσ, zero_mul] at h
    rw [hK, mul_assoc, mul_assoc, el_mul_e (by simp [Generator.target])] at h
    exact h.symm
  have h := congrArg (q * ·) hQeq
  simp only [mul_add, hqQ] at h
  rw [← mul_assoc si, ← mul_assoc q, ← hK, hK0, zero_mul, zero_add] at h
  exact h.symm

/-- The second cup and cap satisfy the zigzag identity on an upward strand. -/
theorem cupL_mul_capL_pos (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    cupLA C lam u i (pos i :: v) * capLA C lam (u ++ [pos i]) i v =
      e R P lam (u ++ pos i :: v) := by
  rcases le_or_gt 0 (height R lam i v) with hn | hn
  · have hG := cupL_mul_cross_mul_sigma C (u := u) hn
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at hG
    rw [hG, arrows_neg_mul, mul_assoc, mul_assoc, sigma_mul_capL,
      show (height R lam i v + 1).toNat = (height R lam i v).toNat + 1 by omega,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun f hf => ?_), zero_add]
    · rw [← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc,
        cupL_mul_tau_mul_xpow_mul_eps C (by omega), if_pos (by omega), Nat.sub_self, fccwA_zero,
        arrows_neg_mul, smul_mul_assoc, mul_smul_comm, neg_neg, smul_smul]
      simp
    · rw [Finset.mem_range] at hf
      rw [← mul_assoc (tauA _ _ _ _ _ _ _), ← mul_assoc,
        cupL_mul_tau_mul_xpow_mul_eps C (by omega), if_neg (by omega), zero_mul]
  rcases le_or_gt (height R lam i v) (-2) with hn' | hn'
  · have hG := sigma_mul_cross_mul_capL C (u := u) hn'
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at hG
    rw [hG, arrows_mul_neg, ← mul_assoc, cupL_mul_sigma, height_cons_pos_self,
      show (1 - (height R lam i v + 2)).toNat = (-height R lam i v - 2).toNat + 1 by omega,
      arrows_neg_mul, neg_neg, Finset.sum_mul, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun f hf => ?_), zero_add]
    · rw [mul_assoc, mul_assoc, eta_mul_xpow_mul_tau_mul_capL C (by omega), if_pos (by omega),
        show (-(height R lam i v + 2)).toNat = (-height R lam i v - 2).toNat by omega,
        Nat.sub_self, fcwA_zero, cc_cons_pos_self, mul_smul_comm, smul_mul_assoc, smul_smul]
      simp
    · rw [Finset.mem_range] at hf
      rw [mul_assoc, mul_assoc, eta_mul_xpow_mul_tau_mul_capL C (by omega), if_neg (by omega),
        mul_zero]
  have h1 : height R lam i v = -1 := by omega
  rw [cupL_of_pos C (by rw [height_cons_pos_self]; omega), capL_of_neg C hn, smul_mul_assoc,
    mul_smul_comm, smul_smul, cc_cons_pos_self, Units.mul_inv, one_smul, height_cons_pos_self, h1]
  exact cupInv_mul_capInv_of_eq_neg_one h1

end TwoKacMoody.Brundan

end Canon

end
