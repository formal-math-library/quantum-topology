import Canon.Other.Proofs.Lemmas.FiniteType.Associator.TwistInvariance

/-!
# The hexagon relation for the inverse crossing

For a skew-symmetric series on three strands the hexagon relation with `R⁻¹ = exp (-u/2)` follows
from the one with `R = exp (u/2)`: exchange the last two strands and take inverses. So a series is
an associator as soon as it satisfies the other four axioms.

## Main results

* `Canon.FiniteType.IsAssociator.of_hexagon`
* `Canon.FiniteType.IsAssociator.twist`
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

namespace ChordSeries

variable [Algebra ℚ R]

/-- Exponentials of opposite multiples of a chord are inverse to each other. -/
theorem exp_smul_singleChord_mul {a b : R} (h : a + b = 0) (i j : Fin m) (ha hb) :
    GradedCompletion.exp (a • singleChord (R := R) i j) ha *
      GradedCompletion.exp (b • singleChord i j) hb = 1 := by
  have hc : Commute (a • singleChord (R := R) i j) (b • singleChord i j) :=
    ((Commute.refl _).smul_left a).smul_right b
  rw [← GradedCompletion.exp_add_of_commute ha hb hc]
  refine Eq.trans ?_ GradedCompletion.exp_zero
  exact GradedCompletion.evalSeries_congr (by rw [← add_smul, h, zero_smul]) _ _

/-- The exponential of half a chord times that of minus half the chord is one. -/
theorem expHalfChord_mul_expNegHalfChord (i j : Fin m) :
    expHalfChord (R := R) i j * expNegHalfChord i j = 1 :=
  exp_smul_singleChord_mul (by rw [map_neg, add_neg_cancel]) i j _ _

/-- The exponential of minus half a chord times that of half the chord is one. -/
theorem expNegHalfChord_mul_expHalfChord (i j : Fin m) :
    expNegHalfChord (R := R) i j * expHalfChord i j = 1 :=
  exp_smul_singleChord_mul (by rw [map_neg, neg_add_cancel]) i j _ _

/-- Skew symmetry and the hexagon relation give the hexagon relation for the inverse crossing. -/
theorem SatisfiesHexagon.inverse {Φ : ChordSeries R 3} (hΦ : SatisfiesHexagon Φ)
    (hs : IsSkewSymmetric Φ) : SatisfiesInverseHexagon Φ := by
  have hc : ∀ (σ τ ρ : Equiv.Perm (Fin 3)), σ * τ = ρ → ∀ x : ChordSeries R 3,
      permuteStrands σ (permuteStrands τ x) = permuteStrands ρ x := fun σ τ ρ e x =>
    extendStrands_extendStrands _ _ _ (fun s => by rw [← e]; rfl) x
  have hE : ∀ j : Fin 3, j ≠ 0 → permuteStrands (Equiv.swap 1 2) (expHalfChord (R := R) 0 j) =
      expHalfChord 0 (Equiv.swap 1 2 j) := fun j hj => by
    let ι : Fin 2 ↪ Fin 3 := ⟨![0, j], fun a b => by
      fin_cases a <;> fin_cases b <;> simp [hj, hj.symm]⟩
    let μ : Fin 2 ↪ Fin 3 := ι.trans (Equiv.swap (1 : Fin 3) 2).toEmbedding
    rw [show expHalfChord (R := R) 0 j = extendStrands ι (expHalfChord 0 1) from
        (extendStrands_expHalfChord ι).symm, permuteStrands,
      extendStrands_extendStrands ι _ μ (fun _ => rfl), extendStrands_expHalfChord]
    show expHalfChord (Equiv.swap (1 : Fin 3) 2 0) (Equiv.swap (1 : Fin 3) 2 j) = _
    rw [Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (by decide)]
  have hA : permuteStrands (Equiv.swap (1 : Fin 3) 2)
      (doubleStrand 1 (expHalfChord (R := R) (0 : Fin 2) 1)) =
      doubleStrand 1 (expHalfChord 0 1) := by
    rw [permuteStrands_eq_pullStrands, doubleStrand]
    exact pullStrands_pullStrands _ _ _ (by decide) _
  have hl : ∀ π ρ : Equiv.Perm (Fin 3), π * Equiv.swap 0 2 = ρ →
      permuteStrands π Φ * permuteStrands ρ Φ = 1 ∧
        permuteStrands ρ Φ * permuteStrands π Φ = 1 := fun π ρ e => by
    rw [← hc π (Equiv.swap 0 2) ρ e Φ, ← map_mul, ← map_mul, hs.1, hs.2, map_one]
    exact ⟨rfl, rfl⟩
  have h := congrArg (permuteStrands (Equiv.swap (1 : Fin 3) 2)) hΦ
  rw [hexagonLeft, hexagonRight] at h
  simp only [map_mul, hA,
    hc _ _ (Equiv.swap (0 : Fin 3) 2) (by decide : Equiv.swap 1 2 * finRotate 3 = _),
    hc _ _ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) rfl,
    hE 2 (by decide), hE 1 (by decide), Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  rw [SatisfiesInverseHexagon, inverseHexagonLeft, inverseHexagonRight]
  have hn : doubleStrand 1 (expNegHalfChord (R := R) (0 : Fin 2) 1) *
      doubleStrand 1 (expHalfChord 0 1) = 1 := by
    rw [← map_mul, expNegHalfChord_mul_expHalfChord, map_one]
  refine left_inv_eq_right_inv (a := permuteStrands (Equiv.swap 0 2) Φ *
    doubleStrand 1 (expHalfChord 0 1) * permuteStrands (Equiv.swap 1 2) Φ) ?_ ?_
  · simp only [mul_assoc]
    rw [← mul_assoc Φ, hs.1, one_mul, ← mul_assoc (doubleStrand 1 (expNegHalfChord 0 1)), hn,
      one_mul]
    exact (hl (Equiv.swap (1 : Fin 3) 2) (finRotate 3) (by decide)).2
  · rw [h]
    simp only [mul_assoc]
    rw [← mul_assoc (expHalfChord (R := R) (0 : Fin 3) 2), expHalfChord_mul_expNegHalfChord,
      one_mul, ← mul_assoc (permuteStrands (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) Φ),
      (hl _ (Equiv.swap (0 : Fin 3) 1) (by decide)).1, one_mul, expHalfChord_mul_expNegHalfChord]

end ChordSeries

/-- A series with strong invertibility, skew symmetry, the pentagon and the hexagon relation is an
associator: the hexagon relation for the inverse crossing follows. -/
theorem IsAssociator.of_hexagon [Algebra ℚ R] {Φ : ChordSeries R 3}
    (hi : ChordSeries.IsStronglyInvertible Φ) (hs : ChordSeries.IsSkewSymmetric Φ)
    (hp : ChordSeries.SatisfiesPentagon Φ) (hh : ChordSeries.SatisfiesHexagon Φ) :
    IsAssociator Φ :=
  ⟨hi, hs, hp, hh, hh.inverse hs⟩

/-- A twist of an associator by a symmetric invertible series with scalar deletions is an
associator. -/
theorem IsAssociator.twist [Algebra ℚ R] {Φ : ChordSeries R 3} (h : IsAssociator Φ)
    {F : (ChordSeries R 2)ˣ} (hs : ChordSeries.IsSymmetric (F : ChordSeries R 2))
    (hε : ∀ i : Fin 2, ∃ c : R,
      ChordSeries.deleteStrand i (F : ChordSeries R 2) = algebraMap R (ChordSeries R 1) c) :
    IsAssociator (ChordSeries.twist F Φ) :=
  .of_hexagon (h.1.twist hs hε) (h.2.1.twist hs) h.2.2.1.twist (h.2.2.2.1.twist hs)

end Canon.FiniteType
