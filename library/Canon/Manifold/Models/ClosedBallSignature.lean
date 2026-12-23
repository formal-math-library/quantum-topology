import Canon.Lemmas.SingularCohomology.Chains
import Canon.Manifold.Models.ClosedBallFundamentalCycle
import Canon.Manifold.Signature.Sanity

/-!
# The signature of the closed 4-ball

The closed unit ball of `ℝ⁴` with its standard orientation has a fundamental cycle and is
contractible, so that its intersection form is defined and vanishes: its signature is zero.

* `Manifold.ClosedBall.isSignature_four_iff`: the closed unit ball of `ℝ⁴` has the signature
  `0` and no other.
-/

namespace Manifold.ClosedBall

open AlgebraicTopology Manifold.SignatureTest

instance contractibleSpace (n : ℕ) : ContractibleSpace (ClosedBall n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The closed unit ball of `ℝ⁴` with its standard orientation has the signature `0` and no
other. -/
theorem isSignature_four_iff (s : ℤ) : IsSignature 1 (orientation 4) s ↔ s = 0 := by
  have : Subsingleton (singularCohomologyB ℝ (ClosedBall 4) ℝ (2 * 1)) :=
    subsingleton_singularCohomology_of_contractibleSpace ℝ (ClosedBall 4) ℝ (by norm_num)
  refine ⟨fun h => IsSignature.eq_zero_of_subsingleton_singularCohomology h, ?_⟩
  rintro rfl
  obtain ⟨s, hs⟩ := (exists_isSignature_iff (k := 1) (o := orientation 4)).2
    (exists_isFundamentalCycle 4)
  have h0 := IsSignature.eq_zero_of_subsingleton_singularCohomology hs
  rwa [h0] at hs

end Manifold.ClosedBall
