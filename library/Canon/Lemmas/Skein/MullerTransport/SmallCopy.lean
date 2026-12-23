/-
A marked surface as a surface on a type of the lowest universe, with the same charts.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.HomeomorphPullbackMFDeriv
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Skein.Muller.QuantumBracelet
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A copy of an oriented surface on a type of the lowest universe

A compact second countable oriented surface is diffeomorphic to one on a subspace of the bounded
sequences whose preferred charts are those of the surface after the diffeomorphism, so that every
notion read in the preferred charts, like the clockwise order of two germs, is the same on both.

## Main results

* `Skein.exists_smallCopy`: the copy.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open MullerSkein IsQuantumBracelet

/-- A compact oriented surface over the half-plane has a diffeomorphic oriented copy in the
lowest universe on which two germs are clockwise exactly when their images are. -/
theorem exists_smallCopy {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀) (_ : SecondCountableTopology S₀)
      (_ : CompactSpace S₀) (_ : ChartedSpace (EuclideanHalfSpace 2) S₀)
      (_ : IsManifold (𝓡∂ 2) ∞ S₀) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (Φ : S₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S), o₀.Preserves o Φ ∧
        ∀ (p : S₀) (c c' : ℝ → S₀),
          IsClockwiseAt o (Φ p) (Φ ∘ c) (Φ ∘ c') ↔ IsClockwiseAt o₀ p c c' := by
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty S
  let e : range f ≃ₜ S := hf.toHomeomorph.symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) (range f) := e.chartedSpacePullback
  have : IsManifold (𝓡∂ 2) ∞ (range f) := e.isManifold_pullback (𝓡∂ 2) ∞
  have : CompactSpace (range f) := e.symm.compactSpace
  have : SecondCountableTopology (range f) := e.secondCountableTopology
  let Φ : range f ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S := e.diffeomorphPullback (𝓡∂ 2) ∞
  let o₀ : Manifold.Orientation (𝓡∂ 2) (range f) := o.comap Φ (Φ.contMDiff.of_le (by simp))
    fun x => (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hpres : o₀.Preserves o Φ := Manifold.Orientation.preserves_comap o Φ _ _
  refine ⟨range f, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o₀, Φ, hpres, fun p c c' => ?_⟩
  obtain ⟨A, hA, hAo⟩ := hpres p
  have hA1 : ∀ v, A v = v := fun v => by
    rw [hA v]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      (e.mfderiv_pullback_self (𝓡∂ 2) p)
  have ho : o.toFun (Φ p) = o₀.toFun p := by
    have key : ∀ (B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
        (∀ v, B v = v) → ∀ {n : ℕ} (h : n = n)
          (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)),
          _root_.Orientation.reindex ℝ _ (finCongr h) (_root_.Orientation.map (Fin n) B w) = w :=
      fun B hB n h w => by
        obtain rfl : B = LinearEquiv.refl ℝ _ := LinearEquiv.ext hB
        simp [_root_.Orientation.map_refl, _root_.Orientation.reindex_refl]
    exact hAo.symm.trans (key A hA1 _ _)
  have hchart : ∀ y, extChartAt (𝓡∂ 2) p y = extChartAt (𝓡∂ 2) (Φ p) (Φ y) := fun y => rfl
  unfold IsClockwiseAt
  simp only [Function.comp_apply, hchart, ho]
  exact Iff.rfl

end Skein
