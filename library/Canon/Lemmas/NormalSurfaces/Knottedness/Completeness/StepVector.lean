/-
The certificate vector of one step.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierEquations
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCodes
import Canon.Lemmas.NormalSurfaces.Knottedness.NormalCarrier
import Canon.Lemmas.NormalSurfaces.Knottedness.StepTable

/-!
# The vector of a step

A normal surface with an indecomposable weight and data of a purge of the cut along its double make
a certificate vector with entries of polynomially many bits, as long as the data list darts of that
cut.

## Main results

* `CarrierVector.exists_short_stepVector`.
-/

namespace NormalSurfaces.Knottedness

open PatternedComplex

variable {C : PatternedComplex}

/-- The numbers in a code of a dart of the cut stay below the darts and the points on a dart. -/
theorem PatternedComplex.Pattern.cutCode_le (Q : C.Pattern) {B : ℕ} (hsize : C.size ≤ B)
    (hcount : ∀ d, Q.count d ≤ B) (e : Fin (C.cut Q).size) :
    (Q.cutCode e).2.1 ≤ B ∧ (Q.cutCode e).2.2 ≤ B := by
  obtain ⟨u, rfl⟩ := (cutEquiv Q).surjective e
  rw [Pattern.cutCode_cutEquiv]
  rcases u with x | p | p
  · exact ⟨x.1.2.le.trans hsize, (Nat.lt_succ_iff.1 x.2.2).trans (hcount x.1)⟩
  · exact ⟨p.1.2.le.trans hsize, p.2.2.le.trans (hcount p.1)⟩
  · exact ⟨p.1.2.le.trans hsize, p.2.2.le.trans (hcount p.1)⟩

namespace CarrierVector

variable {P : C.Pattern}

/-- **A short vector for a step**: with `N` bounding the points of the carrier of a normal surface
with indecomposable weight, all data whose codes are darts of the cut along the double make a
vector with entries of at most `N * (N + 3) + N + C.size + 4` bits on which the step is that
purge. -/
theorem exists_short_stepVector (h : P.IsNormal)
    (hind : (Pattern.carrier h).IsIndecomposable (Pattern.carrierWeight h)) {N : ℕ}
    (hN : ∑ d, (Pattern.carrier h).count d ≤ N) :
    ∃ m, (Carrier.blow (Pattern.solvesMatching_carrierWeight h).two_mul).IsCompressedBy m ∧
      m.2.2.length ≤ N ∧ ∀ p : CompressedPattern.PurgeData,
        (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → ∃ e,
          (Carrier.blow (Pattern.solvesMatching_carrierWeight h).two_mul).cutCode e = a) →
        ∃ v : List ℕ, v.length ≤ C.size + 3 * N + (writePurgeData p).length ∧
          (∀ x ∈ v, x < 2 ^ (N * (N + 3) + N + C.size + 4)) ∧
          stepTable C.table v = m.purgeTable p := by
  set R := Pattern.carrier h
  set w := Pattern.carrierWeight h
  set k := N * (N + 3)
  obtain ⟨m, hc, hm, hvec⟩ :=
    exists_stepTable_eq h.isEdgeOnce_carrier (Pattern.solvesMatching_carrierWeight h)
  refine ⟨m, hc, hm.le.trans hN, fun p hp => ?_⟩
  obtain ⟨v, hlen, hbits, hstep⟩ := hvec p
  refine ⟨v, hlen.le.trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 hN) _) _), fun x hx => ?_, hstep⟩
  have hcard : Fintype.card (PatternedComplex.Point R.count) ≤ N := by
    rwa [Fintype.card_sigma, Finset.sum_congr rfl fun d _ => Fintype.card_fin (R.count d)]
  have hw : ∀ q, w q ≤ 2 ^ k := fun q => (hind.apply_le q).trans
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hcard (Nat.add_le_add_right hcard 3)))
  have hcount : ∀ d, R.count d ≤ N := fun d =>
    (Finset.single_le_sum (fun e _ => Nat.zero_le (R.count e)) (Finset.mem_univ d)).trans hN
  set b := k + N + C.size + 3
  have hpow : C.size ≤ 2 ^ b ∧ 3 ≤ 2 ^ b ∧ N ≤ 2 ^ b ∧ 2 ^ k ≤ 2 ^ b := by
    have := Nat.lt_two_pow_self (n := b)
    exact ⟨by omega, by omega, by omega, Nat.pow_le_pow_right two_pos (by omega)⟩
  refine (hbits (2 ^ b) hpow.1 hpow.2.1 (fun d => (hcount d).trans hpow.2.2.1)
    (fun q => (hw q).trans hpow.2.2.2) (fun a ha => ?_) x hx).trans_lt
    (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self b))
  obtain ⟨e, rfl⟩ := hp a ha
  refine Pattern.cutCode_le _ hpow.1 (fun d => ?_) e
  show ∑ i : Fin (R.count d), 2 * w ⟨d, i⟩ ≤ _
  refine (Finset.sum_le_card_nsmul _ _ (2 * 2 ^ k) fun i _ =>
    Nat.mul_le_mul_left 2 (hw ⟨d, i⟩)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_succ']
  refine (Nat.mul_le_mul_right _ ((hcount d).trans Nat.lt_two_pow_self.le)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

end CarrierVector

end NormalSurfaces.Knottedness
