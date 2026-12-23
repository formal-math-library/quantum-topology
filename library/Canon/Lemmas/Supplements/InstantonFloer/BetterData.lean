/-
Data of instanton homology which are good up to a given index give the same homology.
-/
import Canon.Lemmas.Supplements.InstantonFloer.BetterPerturbations
import Canon.Lemmas.FurtherNotions.InstantonFloer.Invariance

/-!
# Data which are as good as one likes

The data of instanton homology are regular for trajectories of index at most five.  For each `m`
there are data on the same charts which are regular up to the index `m`, and they give the same
homology with the same operators.

## Main result

* `Supplements.InstantonFloer.exists_equiv_homology`: `m`-good data with the same homology.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Admissible
open InstantonWeb (IsGoodUpTo)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace Supplements.InstantonFloer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {w : Set M} {a : FloerData o w}

/-- **Data which are good up to the index `m` give the same homology**, with the operators of
surfaces and of a point: the bound five for the index of regular trajectories makes no difference. -/
theorem exists_equiv_homology (e : InstantonFloer.Closed.OrientedFrame o) (d : OrientationData a)
    (m : ℤ) :
    ∃ (b : FloerData o w) (d' : OrientationData b) (L : d.homology ≃ₗ[ℂ] d'.homology),
      b.atlas = a.atlas ∧ IsGoodUpTo b.metric b.perturbation m ∧
        (∀ θ, IsCircleMap θ → ∀ x, L (d.muOfMap θ x) = d'.muOfMap θ (L x)) ∧
          ∀ x, L (d.muPoint x) = d'.muPoint (L x) := by
  obtain ⟨π, h, -⟩ := exists_isGoodUpTo_append e a (max 5 m)
  let b : FloerData o w := { a with
    perturbation := List.append a.perturbation π
    isGood := GaugeAnalysis.isGoodUpTo_mono (le_max_left _ _) h }
  have := a.connectedSpace
  obtain ⟨d'⟩ := FurtherProofs.InstantonKnot.nonempty_orientationData e b
  obtain ⟨L, h1, h2, -⟩ : ∃ L : d.homology ≃ₗ[ℂ] d'.homology, _ :=
    FurtherProofs.InstantonKnot.Marked.exists_equiv_homology (A := a.marked) ⟨e⟩ d d'
  exact ⟨b, d', L, rfl, GaugeAnalysis.isGoodUpTo_mono (le_max_right _ _) h, h1, h2⟩

end Supplements.InstantonFloer

end
