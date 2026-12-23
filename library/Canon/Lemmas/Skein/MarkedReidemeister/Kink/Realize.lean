/-
A blackboard band over the cores of a marked shadow realises the marked diagram.
-/
import Canon.Lemmas.Diagram.MarkedRealization.Exists
import Canon.Lemmas.Skein.SameBands.Components

/-!
# Blackboard bands over a marked shadow

Let the marked diagram `D` be a marked shadow of the cores of a family of bands `b`, annuli and
Möbius bands, in an oriented three-manifold which is an `I`-bundle with zero section over a
surface.  If the projection of each band to the surface is an immersion of the strip (the
blackboard framing), then `b` realises `D`: the coordinates at the vertices which the definition
of a realisation asks for exist, since the marks agree with the heights of the cores.

## Main results

* `Diagram.MarkedDiagram.IsMarkedShadow.isRealizationBand`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

/-- **A blackboard band over a marked shadow realises it.**  Let `M` be an oriented
three-manifold which is a smooth `I`-bundle with zero section over a Hausdorff surface `F`, with
projection `p`, and let `b` be a family of pairwise disjoint embedded annuli and Möbius bands in
the interior of `M` whose shadows under `p` are immersed strips.  If the marked diagram `D` is a
marked shadow of the cores of the bands, then `b` realises `D`. -/
theorem IsMarkedShadow.isRealizationBand {b : Fin n → ℝ × ℝ → M}
    (hsh : D.IsMarkedShadow o p fun i u => b i (u, 0)) (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (hps : Manifold.IsIBundleWithZeroSection I J p s)
    (hb : Skein.IsTwistedBandFamily I b)
    (himm : ∀ i u, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (u, t))) :
    IsRealizationBand D o p b := by
  have hfib : Skein.Fibred.IsFibred o p :=
    Skein.Fibred.isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hline : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u : ℝ => b i (u, 0) := fun i =>
    (hb.1 i).comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  have hint : ∀ i u, I.IsInteriorPoint (b i (u, 0)) := fun i u => hb.2.2.2.2 i u 0 (by simp)
  have hinj : ∀ i j u t, b i (u, 0) = b j (t, 0) → SameParam i j u t := fun i j u t h => by
    obtain ⟨hij, k, hk, -⟩ := hb.eq_and_exists_int_of_apply_eq (by simp) (by simp) h
    exact ⟨hij, -k, by rw [hk]; push_cast; ring⟩
  refine ⟨hb, hsh.1, himm, fun i j u t h hne => ?_⟩
  obtain ⟨e, ψ, hfc, hsrc⟩ := hfib (b i (u, 0)) (hint i u)
  rw [hsh.1] at hsrc
  obtain ⟨Ψ, hΨ, hΨp, hΨo, hΨc⟩ := D.exists_vertexChart hline hint hsh.1 hfc h hsrc
    (hsh.planeDet_mul_chartHeight_sub_pos hint hinj hfc h hne hsrc)
  exact ⟨Ψ, hΨ, hΨp, fun z _ => hΨo z, hΨc⟩

end MarkedDiagram

end Diagram

namespace Skein.FramedKink

open Diagram Diagram.MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}

end Skein.FramedKink
