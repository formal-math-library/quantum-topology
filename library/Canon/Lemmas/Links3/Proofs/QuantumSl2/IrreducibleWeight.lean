import Canon.Lemmas.Links3.Proofs.QuantumSl2.CrossingMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum

/-!
# The crossing weights of strands of one colour

The state sum of the coloured Jones polynomial in the proofs gives a crossing of two strands of one
colour the entries of the R-matrix on the irreducible module with the basis `v, F v, F² v, …`.  The
official crossing matrix has divided powers of `F`.  Written in labels counted from the lowest
weight, the two agree up to this change of basis.

## Main results

* `Published3.Links.SlTwoCrossing.irreducibleWeight_eq`
-/

open Canon.QHolonomicity (quantumUnit)

namespace Published3.Links.SlTwoCrossing

variable {K : Type*} [Field K] {A : Kˣ}

/-- **The crossing weights** of two strands coloured by the module of dimension `N + 1` are the
entries of the official crossing matrix on the module of highest weight `N`, up to the quotients of
factorials by which the change of basis acts. -/
theorem irreducibleWeight_eq (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) {N : ℕ} (pos : Bool)
    (u l u' l' : Fin (N + 1)) :
    Canon.MelvinMorton.irreducibleWeight A (N + 1) pos u l u' l' =
      SlTwoCrossing.matrix A (if pos then 1 else -1) N N (u.rev, l.rev) (u'.rev, l'.rev) *
        (QuantumGroup.qFactorial (A ^ 2) u'.rev * QuantumGroup.qFactorial (A ^ 2) l'.rev /
          (QuantumGroup.qFactorial (A ^ 2) u.rev * QuantumGroup.qFactorial (A ^ 2) l.rev)) := by
  have hF : ∀ k, QuantumGroup.qFactorial (A ^ 2) k ≠ 0 := fun k => by
    simpa only [QuantumGroup.otherQFactorial_eq, quantumUnit] using
      Canon.QHolonomicity.qFactorial_quantumUnit_ne_zero hA k
  have h := Canon.RankOneBridge.crossingEntry_mul_gauge hA pos u.rev u'.rev l.rev l'.rev
  simp only [Fin.rev_rev, crossingEntry_eq, QuantumGroup.otherQFactorial_eq, quantumUnit] at h
  rw [← mul_div_assoc, h, mul_div_cancel_left₀ _ (mul_ne_zero (hF _) (hF _)),
    Canon.MelvinMorton.irreducibleWeight, Canon.QHolonomicity.WeightModule.braiding_irreducible hA]
  simp

end Published3.Links.SlTwoCrossing
