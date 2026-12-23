import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Adjunction

/-!
# Dots on the second cups and caps

A dot moves across the second cup, as it does across the unit and counit. The proof tests against
the comparison and the dotted units and counits, which together are invertible.

## Main statements

* `Canon.TwoKacMoody.Brundan.cupL_mul_xA`: a dot moves across the second cup.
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

/-- The two dots differ in the same way on both sides of the comparison. -/
lemma sub_mul_sigma (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    (xA R P lam u i (neg i :: v) - xD R P lam (u ++ [pos i]) i v) * sigmaA R P lam u i i v =
      sigmaA R P lam u i i v *
        (xA R P lam (u ++ [neg i]) i v - xD R P lam u i (pos i :: v)) := by
  rw [sub_mul, xA_mul_sigma, xD_mul_sigma, mul_sub, sub_sub_sub_cancel_right]

lemma commute_xA_xD_left (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    Commute (xA R P lam (u ++ [neg i]) i v) (xD R P lam u i (pos i :: v)) := by
  have := el_mul_xD_left (R := R) (P := P) (lam := lam) (h := .dot i) (u := u) (i := i)
    (v := v) (r := pos i :: v) (l := u ++ [neg i]) [] rfl (by simp [Generator.target])
  simpa [Commute, SemiconjBy, Generator.source] using this

lemma commute_xA_xD_right (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    Commute (xA R P lam u i (neg i :: v)) (xD R P lam (u ++ [pos i]) i v) := by
  have := el_mul_xD (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (i := i)
    (v := v) (r := neg i :: v) (l := u ++ [pos i]) [] rfl (by simp [Generator.target])
  simpa [Commute, SemiconjBy, Generator.source] using this

lemma eta_mul_xpow_mul_sub (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    etaA R P lam u i v * xA R P lam (u ++ [neg i]) i v ^ m *
      (xA R P lam (u ++ [neg i]) i v - xD R P lam u i (pos i :: v)) = 0 := by
  rw [mul_assoc, mul_sub, ← pow_succ, ((commute_xA_xD_left u i v).pow_left m).eq, pow_succ',
    mul_sub, ← mul_assoc, ← mul_assoc, eta_mul_xD, sub_self]

lemma sub_mul_xpow_mul_eps (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    (xA R P lam u i (neg i :: v) - xD R P lam (u ++ [pos i]) i v) *
      (xA R P lam u i (neg i :: v) ^ m * epsA R P lam u i v) = 0 := by
  rw [sub_mul, ← mul_assoc, ← mul_assoc, ← pow_succ', pow_succ,
    ← ((commute_xA_xD_right u i v).pow_left m).eq, mul_assoc, mul_assoc, xD_mul_eps, sub_self]

/-- A dot moves across the second cup. -/
theorem cupL_mul_xA (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    cupLA C lam u i v * xA R P lam u i (neg i :: v) =
      cupLA C lam u i v * xD R P lam (u ++ [pos i]) i v := by
  set d := xA R P lam u i (neg i :: v) - xD R P lam (u ++ [pos i]) i v with hd
  have h : cupLA C lam u i v * d * e R P lam (u ++ pos i :: neg i :: v) = 0 := by
    rw [← rho_mul_inv, mul_add, Finset.mul_sum, mul_assoc, ← mul_assoc d, hd, sub_mul_sigma]
    refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun m _ => ?_)).trans (add_zero 0)
    · rw [← mul_assoc, ← mul_assoc, cupL_mul_sigma, arrows_neg_mul, Finset.sum_mul,
        Finset.sum_eq_zero fun f _ => ?_, neg_zero, zero_mul]
      rw [mul_assoc, eta_mul_xpow_mul_sub, mul_zero]
    · rw [mul_assoc, ← mul_assoc (xA R P lam u i _ - _), sub_mul_xpow_mul_eps, zero_mul, mul_zero]
  rw [mul_assoc, hd, sub_mul, el_mul_e (by simp [Generator.target]), xD_mul_e (by simp),
    mul_sub] at h
  exact sub_eq_zero.1 h

end TwoKacMoody.Brundan

end Canon

end
