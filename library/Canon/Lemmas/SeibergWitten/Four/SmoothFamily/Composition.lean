/-
Smooth families of Seiberg-Witten configurations pulled back along smooth maps.
-/
import Canon.SeibergWitten.Four.Moduli
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Reparametrised smooth families

A smooth family of configurations composed with a smooth map of parameters is a smooth family, in
particular its restriction to a smaller set and a family on a manifold given through a chart.

## Main results

* `Manifold.SpincStructureFour.IsSmoothFamily.comp_contMDiffOn`: composition.
* `Manifold.SpincStructureFour.IsSmoothFamily.congr`: equal families.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {c : P → Configuration S} {W : Set P}

/-- **A smooth family composed with a smooth map of parameters is smooth.** -/
theorem IsSmoothFamily.comp_contMDiffOn (h : IsSmoothFamily J c W) {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {H' : Type*} [TopologicalSpace H']
    {K : ModelWithCorners ℝ F' H'} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]
    {f : Q → P} {V : Set Q} (hf : ContMDiffOn K J ∞ f V) (hmaps : MapsTo f V W) :
    IsSmoothFamily K (fun q => c (f q)) V :=
  ⟨fun i x₀ => (h.1 i x₀).comp ((hf.comp contMDiffOn_fst fun _ hz => hz.1).prodMk
      contMDiffOn_snd) fun _ hz => ⟨hmaps hz.1, hz.2⟩,
    fun i => (h.2 i).comp ((hf.comp contMDiffOn_fst fun _ hz => hz.1).prodMk contMDiffOn_snd)
      fun _ hz => ⟨hmaps hz.1, hz.2⟩⟩

/-- A family that agrees with a smooth one on the parameters is smooth. -/
theorem IsSmoothFamily.congr (h : IsSmoothFamily J c W) {c' : P → Configuration S}
    (he : ∀ p ∈ W, c' p = c p) : IsSmoothFamily J c' W :=
  ⟨fun i x₀ => (h.1 i x₀).congr fun z hz => by simp only [he z.1 hz.1],
    fun i => (h.2 i).congr fun z hz => by simp only [he z.1 hz.1]⟩

end Manifold.SpincStructureFour
