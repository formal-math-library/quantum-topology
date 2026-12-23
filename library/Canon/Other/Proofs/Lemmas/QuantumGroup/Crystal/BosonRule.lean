import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.RankOneBoson

/-!
# The tensor rule on vectors of a degree

The rank one rule on the boson tensor product, for a vector of a degree of `V(λ)` killed by `E_i`.

## Main statements

* `Canon.BosonTensor.kashiwaraF_pureString_degree`,
  `Canon.BosonTensor.kashiwaraE_pureString_degree`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BosonTensor

open NegativeHalf QuantumGroup CrystalLattice StringDecomposition

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ} {i : I} {u : HighestWeightModule D n}
  {z : NegativeHalf D} {μ : I →₀ ℕ} {a : ℕ}

lemma pureString_eq_zero (h : u = 0 ∨ z = 0) (s l : ℕ) : pureString i u z s l = 0 := by
  rcases h with rfl | rfl <;> simp [pureString]

lemma Ki_smul_of_degreeWeight (hu : u ∈ degreeSpace D n μ) (hk : degreeWeight D n μ i = a) :
    (Ki i : QuantumGroup D.rootLattice qVar) • u =
      (((qVar ^ D.d i) ^ (a : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u := by
  rw [← mem_weightLine, ← hk]
  exact degreeSpace_le_weightLine D n i μ hu

/-- The rule for `f̃_i`, zero vectors allowed. -/
theorem kashiwaraF_pureString_degree (hu : u ∈ degreeSpace D n μ)
    (hE : (E i : QuantumGroup D.rootLattice qVar) • u = 0) (hk : degreeWeight D n μ i = a)
    (hz : skewDerivation i z = 0) {s l : ℕ} (hs : s ≤ a) :
    kashiwaraF D n i (pureString i u z s l) -
        (if s + l < a then pureString i u z (s + 1) l else pureString i u z s (l + 1)) ∈
      qMul (levelSpan (pureString i u z) (s + l + 1)) := by
  by_cases h : u = 0 ∨ z = 0
  · simp [pureString_eq_zero h]
  · rw [not_or] at h
    exact kashiwaraF_pureString hE (Ki_smul_of_degreeWeight hu hk) h.1 hz h.2 hs

/-- The rule for `ẽ_i`, zero vectors allowed. -/
theorem kashiwaraE_pureString_degree (hu : u ∈ degreeSpace D n μ)
    (hE : (E i : QuantumGroup D.rootLattice qVar) • u = 0) (hk : degreeWeight D n μ i = a)
    (hz : skewDerivation i z = 0) {s l N : ℕ} (hs : s ≤ a) (hN : s + l = N + 1) :
    kashiwaraE D n i (pureString i u z s l) -
        (if s = 0 ∧ l ≤ a then 0
          else if s + l ≤ a then pureString i u z (s - 1) l else pureString i u z s (l - 1)) ∈
      qMul (levelSpan (pureString i u z) N) := by
  by_cases h : u = 0 ∨ z = 0
  · simp [pureString_eq_zero h]
  · rw [not_or] at h
    exact kashiwaraE_pureString hE (Ki_smul_of_degreeWeight hu hk) h.1 hz h.2 hs hN

end Canon.BosonTensor

end
