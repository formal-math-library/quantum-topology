/-
Paths of frames.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.Manifold.FrameComparison.Volume

/-!
# Paths of frames

Directions in frames that are joined by a path are homologous.
-/

open Manifold Set SmoothEulerStructure
open scoped ContDiff

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Fields with the same components in a path of frames** are homologous. -/
theorem homologous_of_frame_path (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {E : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (hE : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (E s) univ)
    (hEs : ∀ i j, Continuous fun p : ℝ × Y => frameMatrix he (E p.1) p.2 i j)
    {n : Y → Fin 3 → ℝ} (hn : Continuous n) (hn0 : ∀ y, n y ≠ 0) :
    Homologous (𝓡 3) (fun y => ∑ j, n y j • E 0 j y) fun y => ∑ j, n y j • E 1 j y := by
  intro x
  refine ⟨fun s y => ∑ j, n y j • E s j y, ?_, fun s _ y _ => ⟨fun h => hn0 y (funext
    (Fintype.linearIndependent_iff.1 ((hE s).linearIndependent (mem_univ y)) _ h)), fun hy => ?_⟩,
    fun y _ => ⟨rfl, rfl⟩⟩
  · let c (i : Fin 3) (p : ℝ × Y) : ℝ := ∑ j, n p.2 j * frameMatrix he (E p.1) p.2 j i
    have hc (i : Fin 3) : Continuous (c i) := continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (hn.comp continuous_snd)).mul (hEs j i)
    refine (FloerAnalysis.SpinClass.continuousOn_frameVector he continuousOn_snd
      ((hc 0).prodMk (Complex.equivRealProdCLM.symm.continuous.comp
        ((hc 1).prodMk (hc 2)))).continuousOn).congr fun p _ =>
          congrArg (Bundle.TotalSpace.mk p.2) ?_
    have h1 : ∑ j, n p.2 j • E p.1 j p.2 = ∑ i, c i p • e i p.2 := by
      simp only [← sum_frameMatrix_smul he (E p.1), c, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    fin_cases i <;> simp
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact absurd hy (notMem_empty y)

end SeibergWitten.VortexSurface
