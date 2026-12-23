import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Inverses of pieces of a bordism

An injective orientation-preserving local diffeomorphism of a manifold without boundary into a
bordism is inverted by one at the points of its range.

## Main results

* `Canon.isLocalDiffeomorphAt_and_preservesOrientationAt_invFun`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A] [Nonempty A] {oA : ManifoldOrientation (𝓡 3) A}
  {X Y : ClosedOrientedManifold 2} {W : Bordism X Y} {e : A → W.carrier}

/-- The inverse of an injective orientation-preserving local diffeomorphism into a bordism is
one at the points of the range. -/
theorem isLocalDiffeomorphAt_and_preservesOrientationAt_invFun (hi : Injective e)
    (hd : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ e)
    (ho : IsOrientationPreserving oA W.orientation e) {w : W.carrier} (hw : w ∈ range e) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (invFun e) w ∧
      PreservesOrientationAt W.orientation oA (invFun e) w := by
  obtain ⟨z, rfl⟩ := hw
  have he : invFun e ∘ e =ᶠ[𝓝 z] id :=
    Eventually.of_forall fun u => leftInverse_invFun hi u
  have h := (hd z).of_comp_right
    (((Diffeomorph.refl (𝓡 3) A ∞).isLocalDiffeomorph z).congr_of_eventuallyEq he)
  exact ⟨h, PreservesOrientationAt.of_comp_right (ho z) ((preservesOrientationAt_id z).congr he)
    (h.mdifferentiableAt (by simp)) ((hd z).mdifferentiableAt (by simp))⟩

end Canon

end
