/-
The infinite cyclic covering of a 4-manifold, with its orientation.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverOrientation
import Canon.Lemmas.MixedLemmas.HalfSolvable.IntegralCovering
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# The oriented infinite cyclic covering of a 4-manifold

An oriented 4-manifold with infinite cyclic first homology has an infinite cyclic covering, which is
oriented too.

## Main results

* `MixedLemmas.HalfSolvable.exists_oriented_covering`
-/

open AlgebraicTopology CategoryTheory TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- **The oriented infinite cyclic covering** of an oriented 4-manifold with infinite cyclic first
homology. -/
theorem exists_oriented_covering {W : Type} [TopologicalSpace W] [ConnectedSpace W]
    (hW : IsTopologicalManifold (2 + 2) W) (o : Orientation (2 + 2) W)
    (l : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of W) ≃+ ℤ) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E),
      IsInfiniteCyclicCovering p t ∧ Nonempty (Orientation (2 + 2) E) := by
  have := hW.2.1
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  obtain ⟨O, hO, -⟩ := o.exists_isOrientation (d := 3) hW
  obtain ⟨E, _, p, t, hpt, -⟩ := exists_isInfiniteCyclicCovering hW.semilocallySimplyConnected l
  have : T2Space E := IsCoveringMap.t2Space hpt.1
  obtain ⟨-, o', -⟩ := exists_orientation_pullback (d := 3) hW hpt.1.isLocalHomeomorph hO
  exact ⟨E, _, p, t, hpt, ⟨o'⟩⟩

end MixedLemmas.HalfSolvable
