/-
Rational links are the closures of the rational tangles with positive bands.
-/
import Canon.Lemmas.Checks.TwoBridgeClosure
import Canon.Lemmas.Links2.Proofs.TwoBridge.TypeLink
import Canon.Lemmas.Links3.Proofs.TwoBridge.RationalLink

/-!
# Rational links as closed rational tangles

Stošić and Wedrich build a rational tangle from two parallel strands by bands of `a₁, …, aᵣ > 0`
crossings of one sign, alternately on two sides, and close it up.  The library calls a link rational
if it has a position with at most two maxima (`Knot.IsRationalLink`).  These are the closures of the
tangles of the source; only the trivial link of two components, which closes the tangle without
crossings, has no positive bands.  Mirror images give nothing new.

## Main results

* `Knot.isRationalLink_iff_exists_isTwoBridgeLink`: the rational links are the links `b(p, q)`.
* `Knot.isRationalLink_iff_exists_pos`: they are the closures of the tangles with positive bands.
-/

open scoped Manifold
open Diagram Published2.Links.TwoBridge

/-- A fraction `p / q ≥ 1` has a continued fraction with positive entries. -/
theorem Diagram.exists_pos_fraction_eq (q : ℕ) : ∀ p : ℕ, 0 < q → q ≤ p → p.Coprime q →
    ∃ a : List ℤ, (∀ x ∈ a, 0 < x) ∧ fraction a = ((p : ℤ), (q : ℤ)) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p hq hqp hc
    have hmod : q * (p / q) + p % q = p := Nat.div_add_mod p q
    rcases Nat.eq_zero_or_pos (p % q) with h | h
    · obtain rfl : q = 1 := hc.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero h)
      exact ⟨[(p : ℤ)], by simpa using Nat.pos_of_ne_zero (by omega), by simp [fraction]⟩
    · obtain ⟨b, hb, hf⟩ := ih (p % q) (Nat.mod_lt _ hq) q h (Nat.mod_lt _ hq).le (by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hc)
      refine ⟨((p / q : ℕ) : ℤ) :: b, List.forall_mem_cons.2
        ⟨by exact_mod_cast Nat.div_pos hqp hq, hb⟩, ?_⟩
      rw [fraction, hf]
      refine Prod.ext ?_ rfl
      change ((p / q : ℕ) : ℤ) * q + ((p % q : ℕ) : ℤ) = p
      rw [mul_comm]
      exact_mod_cast hmod

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The rational links are the links `b(p, q)`**, the numerator closures of the rational tangles
of fraction `p / q`. -/
theorem isRationalLink_iff_exists_isTwoBridgeLink :
    IsRationalLink L ↔ ∃ (p : ℕ) (q : ℤ), IsTwoBridgeLink p q L.toSphere :=
  Published3.Links.TwoBridge.isRationalLink_iff_isTwoBridge.trans <|
    (exists_congr fun _ => exists_isDiagramOf_denominator_iff.symm.trans
      (exists_congr fun _ => PD.isDiagramOfSphere_toSphere_iff.symm)).trans
        Checks.TwoBridgeClosure.exists_isTwoBridgeLink_iff.symm

/-- **The rational links are the closures of the rational tangles with positive bands**, and the
link `b(0, 1)`. -/
theorem isRationalLink_iff_exists_pos :
    IsRationalLink L ↔ IsTwoBridgeLink 0 1 L.toSphere ∨
      ∃ a : List ℤ, (∀ x ∈ a, 0 < x) ∧ ∃ o, (numerator (rationalTangle a)).IsDiagramOf o L := by
  constructor
  · intro h
    obtain ⟨p, m, h⟩ := isRationalLink_iff_exists_isTwoBridgeLink.1 h
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · obtain ⟨hc, l, hl, ho⟩ := h
      refine Or.inl ⟨isCoprime_one_right, l, ?_, ho⟩
      have hm : IsUnit m := isCoprime_zero_left.1 (by simpa using hc)
      have : (fraction l).1 = 0 := by simpa [HasValue, hm.ne_zero] using hl
      simp [HasValue, this]
    · right
      rw [← neg_neg m, isTwoBridgeLink_neg_toSphere_iff] at h
      obtain ⟨hc, l, hl, hL⟩ := h
      obtain ⟨σ, hσ⟩ := exists_units_continuedFractionPair_eq hc hl
      -- the number `q` of the class of `m` modulo `p` with `0 < q ≤ p`
      obtain ⟨q, hq, hqp, c, hqm⟩ : ∃ q : ℕ, 0 < q ∧ q ≤ p ∧ (p : ℤ) ∣ m - q := by
        have h0 := Int.emod_nonneg (m - 1) (by omega : (p : ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos (m - 1) (by omega : (0 : ℤ) < p)
        refine ⟨((m - 1) % p + 1).toNat, by omega, by omega, (m - 1) / p, ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        linear_combination -(Int.emod_add_mul_ediv (m - 1) p)
      have hcop : p.Coprime q := Nat.isCoprime_iff_coprime.1 (by
        rw [show (q : ℤ) = m + p * -c by linear_combination -hqm]
        exact ((IsCoprime.neg_right_iff _ _).1 hc).add_mul_left_right _)
      obtain ⟨a, ha, hf⟩ := exists_pos_fraction_eq q p hq hqp hcop
      refine ⟨a, ha, exists_isDiagramOf_numerator_iff.2 ?_⟩
      obtain ⟨ε, hε, hfa⟩ := fraction_map_neg a
      obtain ⟨ε, rfl⟩ : ∃ ε' : ℤˣ, (ε' : ℤ) = ε := by
        rcases hε with rfl | rfl
        exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
      have hu : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have hl' : Canon.continuedFractionPair (0 :: a.map Neg.neg) =
          (-((ε : ℤ) * q), (ε : ℤ) * p) := by
        rw [← fraction_eq_continuedFractionPair, Diagram.fraction, hfa, hf]
        simp
      refine represents_of_congr (ε * σ) (by simp [hσ, hp.ne']) ?_ (Or.inl ⟨c, ?_⟩) hL <;>
        rw [hl', hσ] <;> push_cast
      · linear_combination -(ε * p) * hu σ
      · linear_combination -(σ * q) * hu ε + σ * hqm
  · rintro (h | ⟨a, -, h⟩)
    · exact isRationalLink_iff_exists_isTwoBridgeLink.2 ⟨0, 1, h⟩
    · exact Published3.Links.TwoBridge.isRationalLink_iff_isTwoBridge.2
        ⟨_, exists_isDiagramOf_numerator_iff.1 h⟩

end Knot
