/-
The models at one point of decorated space.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.EndModelExists
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroupExists
import Canon.Lemmas.Skein.FrameSign.Thickened
import Canon.Lemmas.Surface.SpaceImmersion
import Canon.Lemmas.Surface.TypeCompact

/-!
# The models at one point

At a point of decorated space there are a uniformisation, an immersion of the closed surface
with a transverse field for which the uniformisation is positive, a spinor with its spin group,
and an end model at every puncture for the length of its horocycle.

## Main results

* `Skein.RogerYang.Classical.exists_pointModels`: the models.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

/-- **The models at a point.** -/
theorem exists_pointModels {Sbar : Type*} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι) :
    ∃ (p : ℍ → S) (hpA : IsFiniteAreaUniformization p) (j N : Sbar → EuclideanSpace ℝ (Fin 3))
      (D : ℍ × Manifold.PuncturedTangentBundle (𝓡 2) Sbar → ℂ)
      (Ψ : ℍ × Manifold.PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)),
      FiniteAreaSpace.mk p hpA = x.forget ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j ∧ Continuous N ∧
      (∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j y)) ∧
      (∀ y, N y ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j y)) ∧
      IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) ∧
      IsPositiveUniformization ι j N p ∧ IsDirectionTransfer ι p D ∧ IsSpinor ι j N p D Ψ ∧
      IsSpinGroup ι j N p (spinLifts ι p Ψ) ∧
      Nonempty (∀ v, EndModel ι j N p (spinLifts ι p Ψ) v (x.horocycleLength v : ℝ)) := by
  have : CompactSpace Sbar := hS.1.compactSpace
  obtain ⟨⟨p, hpA⟩, hp⟩ := Quot.exists_rep x.forget
  obtain ⟨j, N₀, hj, hN₀, hinj, htr₀⟩ := hS.1.exists_immersion_transverse o
  obtain ⟨N, hN, htr, hpos⟩ := exists_isPositiveUniformization hS hn hpA hj hN₀ hinj htr₀
  obtain ⟨D, Ψ, hD, hΨ, hΓ⟩ := exists_isSpinGroup hS hpA hj hN hinj htr
  exact ⟨p, hpA, j, N, D, Ψ, hp, hj, hN, hinj, htr,
    isParallelization_thickenedParallelization hj hN hinj htr, hpos, hD, hΨ, hΓ,
    ⟨fun v => (nonempty_endModel hS hΓ hpA hj hN hinj htr hpos v _).some⟩⟩

end Skein.RogerYang.Classical
