import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Classical
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Quantum

/-!
# The straightening rule among the classes of divided powers

Moving an `E_i^(a)` past an `F_j^(b)` is written with one rule for equal colours, summed over
`t ≤ min a b`, and one for different colours, where the two classes commute. Together they are
the straightening rule of the values for the divided letters, in the classical and in the graded
2-Kac–Moody algebra.

## Main statements

* `Canon.twoKacMoodyDividedFamily_straighten`, `Canon.gradedTwoKacMoodyFamily_straighten`.
-/

noncomputable section

open CategoryTheory

namespace Canon

open TwoPresentation SignedIndex

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k]

section generalSum

variable {A S : Type*} [AddCommMonoid A] [Semiring S] [Module S A]

/-- A sum over `t ≤ a` whose coefficients vanish for `t > b` is the sum over `t ≤ min a b`. -/
lemma sum_range_smul_eq_sum_min (a b : ℕ) (c : ℕ → S) (f : ℕ → A)
    (hc : ∀ t, b < t → c t = 0) :
    ∑ t ∈ Finset.range (a + 1), c t • f t = ∑ t : Fin (min a b + 1), c t • f t := by
  rw [Fin.sum_univ_eq_sum_range fun t => c t • f t]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun t ht h => ?_).symm
  rw [Finset.mem_range] at ht h
  rw [hc t (by omega), zero_smul]

end generalSum

section classical

variable {C : GeneralizedCartanMatrix I} (R : GeneralizedRootDatum C X)
  (P : TwoKacMoodyParameters C k)

/-- The value of two divided letters is the product of their classes. -/
lemma twoKacMoodyDividedFamily_value_pair {lam ν mu : X} (s s' : SignedIndex I) (a b : ℕ)
    (h' : lam + R.seqWeight (List.replicate b s') = ν)
    (h : ν + R.seqWeight (List.replicate a s) = mu) :
    (twoKacMoodyDividedFamily R P).value lam mu [(s, a), (s', b)] =
      TwoPresentation.K0.mul (twoKacMoody R P) lam ν mu
        (TwoPresentation.K0.of (twoKacMoodyDividedPower R P s a h))
        (TwoPresentation.K0.of (twoKacMoodyDividedPower R P s' b h')) := by
  refine ((twoKacMoodyDividedFamily R P).value_append lam ν [(s', b)]
    (by simpa [GeneralizedRootDatum.lettersWeight] using h') mu [(s, a)]).trans ?_
  rw [GeneralizedRootDatum.DividedFamily.value_single _ lam ν s' b h',
    GeneralizedRootDatum.DividedFamily.value_single _ ν mu s a h]
  rfl

/-- The straightening rule of the values from its two cases. -/
theorem twoKacMoodyDividedFamily_straighten
    (hsame : ∀ (lam mu : X) (i : I) (a b : ℕ),
      lam + R.lettersWeight [(pos i, a), (neg i, b)] = mu →
      (twoKacMoodyDividedFamily R P).value lam mu [(pos i, a), (neg i, b)] =
        ∑ t : Fin (min a b + 1), Ring.choose ((a : ℤ) - b + R.coroot i lam) (t : ℕ) •
          (twoKacMoodyDividedFamily R P).value lam mu [(neg i, b - t), (pos i, a - t)])
    (hne : ∀ (lam mu : X) (i j : I) (a b : ℕ), i ≠ j →
      lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu →
      (twoKacMoodyDividedFamily R P).value lam mu [(pos i, a), (neg j, b)] =
        (twoKacMoodyDividedFamily R P).value lam mu [(neg j, b), (pos i, a)])
    (lam mu : X) (i j : I) (a b : ℕ) :
    (twoKacMoodyDividedFamily R P).value lam mu [(pos i, a), (neg j, b)] =
      ∑ t ∈ Finset.range (a + 1), R.straighteningCoeff lam i j a b t •
        (twoKacMoodyDividedFamily R P).value lam mu [(neg j, b - t), (pos i, a - t)] := by
  by_cases h : lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu
  swap
  · rw [GeneralizedRootDatum.DividedFamily.value_of_ne _ h]
    refine (Finset.sum_eq_zero fun t ht => ?_).symm
    by_cases h0 : R.straighteningCoeff lam i j a b t = 0
    · rw [h0, zero_smul]
    have htb : t ≤ b ∧ (i = j ∨ t = 0) := by
      unfold GeneralizedRootDatum.straighteningCoeff at h0
      split_ifs at h0 <;> simp_all
    rw [GeneralizedRootDatum.DividedFamily.value_of_ne, smul_zero]
    intro hw
    apply h
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le htb.1
    rw [← hw]
    rcases htb.2 with rfl | rfl
    · simp [GeneralizedRootDatum.lettersWeight, GeneralizedRootDatum.seqWeight, add_smul]; abel
    · simp [GeneralizedRootDatum.lettersWeight, GeneralizedRootDatum.seqWeight]; abel
  rcases eq_or_ne i j with rfl | hij
  · rw [hsame lam mu i a b h,
      sum_range_smul_eq_sum_min a b (R.straighteningCoeff lam i i a b) _ fun t ht =>
        if_pos ht]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [GeneralizedRootDatum.straighteningCoeff, if_neg (by omega), if_pos rfl]
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => ?_]
    · simpa [GeneralizedRootDatum.straighteningCoeff, hij] using hne lam mu i j a b hij h
    · simp [GeneralizedRootDatum.straighteningCoeff, hij, ht]

end classical

section graded

variable [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I} (R : RootDatum D X)
  (P : KLRParameters D k)

/-- The straightening rule of the graded values from its two cases. -/
theorem gradedTwoKacMoodyFamily_straighten
    (hsame : ∀ (lam mu : X) (i : I) (a b : ℕ),
      lam + R.lettersWeight [(pos i, a), (neg i, b)] = mu →
      (gradedTwoKacMoodyFamily R P).value lam mu [(pos i, a), (neg i, b)] =
        ∑ t : Fin (min a b + 1), R.straighteningCoeff lam i i a b t •
          (gradedTwoKacMoodyFamily R P).value lam mu [(neg i, b - t), (pos i, a - t)])
    (hne : ∀ (lam mu : X) (i j : I) (a b : ℕ), i ≠ j →
      lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu →
      (gradedTwoKacMoodyFamily R P).value lam mu [(pos i, a), (neg j, b)] =
        (gradedTwoKacMoodyFamily R P).value lam mu [(neg j, b), (pos i, a)])
    (lam mu : X) (i j : I) (a b : ℕ)
    (h : lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu) :
    (gradedTwoKacMoodyFamily R P).value lam mu [(pos i, a), (neg j, b)] =
      ∑ t ∈ Finset.range (a + 1), R.straighteningCoeff lam i j a b t •
        (gradedTwoKacMoodyFamily R P).value lam mu [(neg j, b - t), (pos i, a - t)] := by
  rcases eq_or_ne i j with rfl | hij
  · rw [hsame lam mu i a b h, sum_range_smul_eq_sum_min a b (R.straighteningCoeff lam i i a b)
      (fun t => (gradedTwoKacMoodyFamily R P).value lam mu [(neg i, b - t), (pos i, a - t)])
      fun t ht => if_pos ht]
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => ?_]
    · simpa [RootDatum.straighteningCoeff, hij] using hne lam mu i j a b hij h
    · simp [RootDatum.straighteningCoeff, hij, ht]

end graded

end Canon

end
