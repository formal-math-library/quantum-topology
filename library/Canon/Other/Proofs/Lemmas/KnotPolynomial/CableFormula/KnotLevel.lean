import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Companion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Normalisation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.TorusTraces
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance

/-!
# The cabling formula for diagrams of a knot and of its satellite

Isotopic knots have equal coloured Jones polynomials, so the cabling formula of a closed braid
holds for every diagram of the companion and of the satellite. Here the satellite is the closure
of the satellite word of an ascending companion word by a positive torus pattern.

## Main results

* `Canon.CableFormula.coloredJones_eq_of_represents_satellite`
-/

noncomputable section

namespace Canon.CableFormula

open LaurentPolynomial Finset BraidWord

/-- The cabling formula for a knot and a satellite of it, in any diagrams. -/
theorem coloredJones_eq_of_represents_satellite {m q p : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hp : Nat.Coprime p q) {w : BraidWord (m + 1)} (hK : w.closureDiagram.IsKnotDiagram)
    (hasc : w.IsAscending) {P : ℤ} (hP : P = p + q * w.closureDiagram.writhe)
    {K K' : Link} {D D' : LinkDiagram} (hD : D.Represents K) (hD' : D'.Represents K')
    (hwK : w.closureDiagram.Represents K)
    (hsat : (toWord ((m + 1) * q)
      (satelliteLetters q (torusLetters q p) (natLetters w))).closureDiagram.Represents K')
    (N : ℕ) :
    D'.coloredJones N = T (-(P * q * ((N : ℤ) ^ 2 - 1))) *
      ∑ i ∈ range N, T (P * summandWeight N i * (q * summandWeight N i + 2)) *
        D.coloredJones (q * summandWeight N i + 1) := by
  subst hP
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hsK : (toWord ((m + 1) * (r + 1)) (satelliteLetters (r + 1) (torusLetters (r + 1) p)
      (natLetters w))).closureDiagram.IsKnotDiagram :=
    isKnotDiagram_of_natPerm (by positivity) fun j hj => by
      rw [natLetters_toWord]
      · exact exists_natPerm_pow_satelliteLetters (fun a ha => (mem_torusLetters ha).1)
          (fun i hi => exists_natPerm_pow_torusLetters hq hp hi)
          (fun i hi => exists_natPerm_pow_of_isKnotDiagram hK hi) hj
      · intro a ha
        rcases List.mem_append.1 ha with h | h
        · exact (mem_torusLetters h).1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
        · exact add_two_le_of_mem_cableLetters (fun b hb => add_two_le_of_mem_natLetters hb) h
  obtain ⟨M, hM, -⟩ := id hwK
  obtain ⟨M', hM', -⟩ := id hsat
  rw [← LinkDiagram.coloredJones_eq_of_isIsotopic hsat hD' (hM'.trans hM'.symm) hsK,
    coloredJones_satellite_of_weightTrace hm (by omega) hp hK hasc N
      (fun k => weightTrace_torusMatrix_pow_sub hp N k)]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [LinkDiagram.coloredJones_eq_of_isIsotopic hwK hD (hM.trans hM.symm) hK]

end Canon.CableFormula

end
