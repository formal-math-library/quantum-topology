import Canon.Bridge.Proofs.Knot.ConnectedSum
import Canon.Bridge.Proofs.Knot.PrimeLink

/-!
# Prime knots in period one

A knot of period `2π` is prime exactly when it is prime as a knot of period one. The connected sums
of the two notions are cut along the plane `x = 0` in different ways: in the one both summands
follow the unit circle near the plane, in the other each is closed by some arc of the plane `z = 0`.
-/

open scoped Manifold

namespace SharedLemmasB

open Knot

/-- The two notions of a prime knot agree. -/
theorem isPrime_toPeriodOneKnot_iff {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.IsPrime ↔ IsPrime K := by
  refine ⟨fun hK K₁ K₂ h => (hK _ _ h.toPeriodOneKnot).imp Link.isUnknot_toPeriodOne_iff.1
    Link.isUnknot_toPeriodOne_iff.1, fun hK A B h => ?_⟩
  obtain ⟨n₁, n₂, l₁, l₂, l, hA, hB, hl, hsum⟩ := Link.exists_isConnectedSum_of_toPeriodOne h
  have hn (C : Canon.Knot) {n : ℕ} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
      (hC : C.1.IsIsotopic k.toPeriodOne) : n = 1 := by
    obtain ⟨e, -⟩ := hC
    exact (Fin.equiv_iff_eq.1 ⟨e⟩).symm.trans C.2
  obtain rfl := hn A hA
  obtain rfl := hn B hB
  obtain ⟨k₁, k₂, k, i₁, i₂, i, h₁, h₂, h₀, hpos, -⟩ := hsum
  rw [Fin.fin_one_eq_zero i₁, Fin.fin_one_eq_zero i₂, Fin.fin_one_eq_zero i] at hpos
  have hunknot (C : Canon.Knot) {c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
      (hC : C.1.IsIsotopic c.toPeriodOne) (hc : c.IsotopicB unknot) : C.1.IsUnknot :=
    hC.isIsotopicUnoriented.trans (Link.isUnknot_toPeriodOne_iff.2 hc)
  exact (hK l₁ l₂ ⟨k₁, k₂, k, h₁, h₂, h₀.trans hl.symm, hpos⟩).imp (hunknot A hA) (hunknot B hB)

end SharedLemmasB
