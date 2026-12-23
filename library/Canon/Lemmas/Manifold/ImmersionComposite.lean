/-
Smoothness of maps into immersed manifolds.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Composites with immersions

* `Manifold.contMDiff_of_comp_immersion`: a continuous map is smooth if its composite with an
  immersion is.
-/

open Filter Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {Q' : Type*} [TopologicalSpace Q'] [T2Space Q'] [ChartedSpace G' Q'] [IsManifold J' ∞ Q']

/-- A continuous map into an immersed manifold is smooth when its composite with the immersion
is; the target of the immersion may be any manifold. -/
theorem contMDiff_of_comp_immersion {i' : S' → Q'} (hi' : ContMDiff I' J' ∞ i')
    (hd : ∀ y, Injective (mfderiv I' J' i' y)) {g : S → S'} (hgc : Continuous g)
    (hg : ContMDiff I J' ∞ (i' ∘ g)) : ContMDiff I I' ∞ g := by
  intro m
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction J' (i' (g m))) := inferInstance
  set e : Q' → F' := fun x => b x • extChartAt J' (i' (g m)) x with he
  have hes : ContMDiff J' 𝓘(ℝ, F') ∞ e := b.contMDiff_smul contMDiffOn_extChartAt
  refine contMDiffAt_of_comp_eq_of_injective_mfderiv (j' := e ∘ i') (g := e ∘ (i' ∘ g))
    (hes.comp hi') (hes.comp hg) hgc (fun _ => rfl) ?_
  have hev : e =ᶠ[𝓝 (i' (g m))] extChartAt J' (i' (g m)) :=
    b.eventuallyEq_one.mono fun x hx => by simp [he, hx]
  rw [mfderiv_comp _ (hes.mdifferentiableAt (by simp)) (hi'.mdifferentiableAt (by simp)),
    hev.mfderiv_eq]
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (i' (g m)))).injective.comp (hd _)

end Manifold
