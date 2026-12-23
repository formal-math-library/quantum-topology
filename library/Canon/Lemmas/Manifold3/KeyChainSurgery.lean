/-
Surgeries on the key chain exist.
-/
import Canon.Lemmas.Manifold3.KeyChainFibration
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Existence of surgeries on the key chain

## Main result

* `Manifold3.KeyChainSurgery.exists_closed_surgery_keyChain`: for coprime coefficients there are a
  zero-framed tube of the key chain and a closed oriented manifold obtained by the surgery along it.
-/

open scoped Manifold ContDiff

namespace Manifold3.KeyChainSurgery

/-- Surgeries on the key chain exist for coprime coefficients. -/
theorem exists_closed_surgery_keyChain (n : ℕ) {P Q : Fin (n + 1) → ℤ}
    (hPQ : ∀ a, IsCoprime (P a) (Q a)) :
    ∃ (T : Knot.Tube (Knot.keyChain n).toSphere) (M : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T P Q M.orientation := by
  obtain ⟨δ, hδ⟩ := Knot.KeyChainRound.exists_isRadius n
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨M, hM⟩ := exists_closed_isOrientedDehnSurgery
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    (Knot.KeyChainRound.tube n hδ) (Knot.KeyChainRound.preservesOrientation_tube hδ) hPQ
  obtain ⟨T, hT, hM'⟩ := IsOrientedDehnSurgery.exists_of_isotopicB hM
    (Knot.KeyChainRound.isZeroFramed_tube hδ)
    (Knot.KeyChainRound.isotopicB_roundChain n).toSphere.symm
  exact ⟨T, M, hT, hM'⟩
end Manifold3.KeyChainSurgery
