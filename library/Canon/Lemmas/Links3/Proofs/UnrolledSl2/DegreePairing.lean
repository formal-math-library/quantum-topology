import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Canon.Published3.UnrolledSl2.DegreePairing

/-!
# The pairing of degrees and transparent objects

The scalar of the double braiding of a transparent module `σ ^ t` with a module of degree `g`.

## Main results

* `degreePairing_eq_sigmaPairing`: the two pairings agree.
-/

namespace Published3.Links.DegreePairing

open QuantumGroup.UnrolledSl2.WeightModuleB

/-- **The two pairings agree.** -/
theorem degreePairing_eq_sigmaPairing (r : ℕ) [NeZero r]
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (t : ℤ) :
    UnrolledSl2.degreePairing r g t = sigmaPairing r g t := by
  obtain ⟨μ, rfl⟩ := QuotientAddGroup.mk_surjective g
  refine Units.ext ((congrArg (CGP.qPow r) ?_).trans (sigmaPairing_mk μ t).symm)
  exact mul_comm _ _

end Published3.Links.DegreePairing
