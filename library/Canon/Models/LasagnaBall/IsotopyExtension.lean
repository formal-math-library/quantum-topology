/-
Isotopies of the unit ball extended to the space.
-/
import Canon.Models.LasagnaBall.Inclusion
import Canon.Lemmas.Manifold.BallIsotopyExtension

/-!
# Isotopies of the unit ball

An ambient isotopy of a unit ball relative to its boundary is carried by the inclusion to a family
of diffeomorphisms of the closed ball, which extends to an orientation-preserving diffeomorphism
of `ℝ⁴`.  So isotopic diagrams in the ball are carried to each other by a diffeomorphism of the
space that is the identity on the sphere.

## Main results

* `Lasagna.IsUnitBall.exists_diffeomorph_extending`: isotopies extend.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna

namespace IsUnitBall

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → EuclideanSpace ℝ (Fin 4)}

/-- **An isotopy of the unit ball relative to the boundary extends to the space**, as a
diffeomorphism that is the identity on the unit sphere. -/
theorem exists_diffeomorph_extending (hj : IsUnitBall o j)
    (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (h0 : ∀ x, ψ 0 x = x) (hbd : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) :
    ∃ f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      (∀ x, f (j x) = j (ψ 1 x)) ∧ (∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = p) ∧
        f '' closedBall 0 1 = closedBall 0 1 ∧
        (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun u y => j (ψ u (hj.inv y))
  have hφj : ∀ u x, φ u (j x) = j (ψ u x) := fun u x => by simp [φ]
  have hφ : ContDiffOn ℝ ∞ (uncurry φ) (univ ×ˢ closedBall 0 1) := by
    refine contMDiffOn_iff_contDiffOn.1 ((hj.contMDiff.comp hψ).comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk ?_))
    exact hj.contMDiffOn_inv.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  have hrange : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∃ x, j x = y :=
    fun y hy => (Set.ext_iff.1 hj.range_eq y).2 hy
  obtain ⟨f, hfφ, hfb, hfo⟩ := Manifold.exists_diffeomorph_eqOn_closedBall_of_isotopy hφ
    (fun y hy => by
      obtain ⟨x, rfl⟩ := hrange y hy
      rw [hφj, h0])
    (fun u _ => by
      refine ⟨fun y _ => hj.mem_closedBall _, fun y hy y' hy' h => ?_, fun y hy => ?_⟩
      · rw [← hj.apply_inv hy, ← hj.apply_inv hy', (ψ u).injective (hj.injective h)]
      · obtain ⟨x, rfl⟩ := hrange y hy
        exact ⟨j ((ψ u).symm x), hj.mem_closedBall _, by simp [φ]⟩)
    fun u _ y hy => by
      have hu := IsUnitBall.uniqueMDiffOn_closedBall y hy
      have hinv := (hj.contMDiffOn_inv y hy).mdifferentiableWithinAt (by simp)
      have hψd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (ψ u) (hj.inv y) :=
        (ψ u).mdifferentiable (by simp) _
      have hjd : ∀ z, MDifferentiableAt (𝓡∂ 4) (𝓡 4) j z :=
        fun z => hj.contMDiff.mdifferentiableAt (by simp)
      have e1 : mfderivWithin (𝓡 4) (𝓡 4) (φ u) (closedBall 0 1) y =
          (mfderiv (𝓡∂ 4) (𝓡 4) (j ∘ ψ u) (hj.inv y)).comp
            (mfderivWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1) y) :=
        mfderiv_comp_mfderivWithin y ((hjd _).comp _ hψd) hinv hu
      rw [mfderivWithin_eq_fderivWithin, mfderiv_comp _ (hjd _) hψd] at e1
      have h2 : Injective ((mfderiv (𝓡∂ 4) (𝓡 4) j (ψ u (hj.inv y))) ∘
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (ψ u) (hj.inv y)) ∘
            (mfderivWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1) y)) :=
        (hj.bijective_mfderiv _).1.comp
          ((((ψ u).mfderivToContinuousLinearEquiv (by simp) _).injective).comp
            (hj.injective_mfderivWithin_inv hy))
      intro v w hvw
      rw [e1] at hvw
      exact h2 hvw
  refine ⟨f, fun x => (hfφ (hj.mem_closedBall x)).trans (hφj 1 x), fun p hp => ?_, hfb, hfo⟩
  obtain ⟨x, rfl⟩ := hrange p (sphere_subset_closedBall hp)
  rw [hfφ (hj.mem_closedBall x), hφj,
    hbd 1 x ((hj.isBoundaryPoint_iff x).2 (mem_sphere_zero_iff_norm.1 hp))]

end IsUnitBall

end Lasagna

end
