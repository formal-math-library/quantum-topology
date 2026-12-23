/-
The compact piece of a surface of finite type that engulfs every compact set.
-/
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Skein.FiniteGeneration.EndEngulf
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarExists
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.FiniteGeneration.SurfaceCut

/-!
# An open part with a cut system that engulfs every compact set

Let `F` be an oriented surface of type `(g, 0, p)`: a closed surface of genus `g` with `p` points
removed.  A proper smooth function on `F` has regular values at arbitrarily high levels, and at
the high levels the level set consists of one circle around each puncture, which cuts off a
compact piece of `F`.  The interior `U` of such a piece is the interior of a two-dimensional
bordism, so it has a cut system, and every compact subset of `F` is carried into `U` by the end
of a smooth family of injective orientation-preserving maps of `F` starting at the identity:
a larger piece containing the compact set is pushed into `U` along the annuli at the punctures.

## Main results

* `Surface.IsOfType.exists_opens_forall_family`: the open part `U`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Surface

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {g p : ℕ}

/-- **An open part with a cut system that engulfs every compact set.**  An oriented surface `F`
of type `(g, 0, p)`, charted over the half-plane, has an open subset `U` with a cut system such
that every compact subset `K` of `F` is carried into `U` by the end `Φ 1` of a smooth family
`Φ u : F → F`, `0 ≤ u ≤ 1`, of injective orientation-preserving maps starting at the identity.
Here `U` is the interior of the compact piece cut off by a regular level, in the ends, of a
proper function on `F`. -/
theorem IsOfType.exists_opens_forall_family (o : Manifold.Orientation (𝓡∂ 2) F)
    (hF : IsOfType F g 0 p) :
    ∃ U : Opens F, Nonempty (Skein.CutSystem (𝓡∂ 2) U) ∧ ∀ K : Set F, IsCompact K →
      ∃ Φ : ℝ → F → F,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × F => Φ q.1 q.2) ∧
        (∀ x, Φ 0 x = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, Injective (Φ u)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ u)) ∧ ∀ x ∈ K, Φ 1 x ∈ U := by
  have := hF.t2Space
  have := hF.secondCountableTopology
  have := hF.boundarylessManifold (𝓡∂ 2)
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  -- charts of the ends, and a proper function with regular values above every bound
  obtain ⟨e, he⟩ := hF.exists_isEndCharts
  obtain ⟨f, hf, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ 2) (F := F)
      fun x => hF.isInteriorPoint (𝓡∂ 2) x
  -- two regular levels `c₁ < c₀` in the ends
  obtain ⟨a, ha⟩ := he.exists_forall_isEndLevel hf.continuous hproper
  obtain ⟨c₁, hc₁, hr₁⟩ := hreg a
  obtain ⟨c₀, hc₀, hr₀⟩ := hreg c₁
  obtain ⟨D₁⟩ := nonempty_levelCollar o hf hproper hr₁
  obtain ⟨D₀⟩ := nonempty_levelCollar o hf hproper hr₀
  have h₁ : IsEndLevel e f c₁ := ha c₁ hc₁
  have h₀ : IsEndLevel e f c₀ := ha c₀ (hc₁.trans hc₀)
  refine ⟨⟨interior (endPiece e f c₀), isOpen_interior⟩, ?_, fun K hK => ?_⟩
  · -- the piece at the level `c₀` is a bordism
    obtain ⟨L, W, j, hj, hinj, -, hloc, himage⟩ := h₀.exists_bordism_endPiece D₀
    exact Skein.exists_cutSystem_opens W hj.continuous hinj (fun w hw => (hloc w hw).1) _ himage
  · -- a regular level `c₂` above `c₀` whose piece contains `K`
    obtain ⟨b, hb⟩ := he.exists_forall_subset_interior_endPiece hf.continuous hK
    obtain ⟨c₂, hc₂, hr₂⟩ := hreg (max b c₀)
    obtain ⟨D₂⟩ := nonempty_levelCollar o hf hproper hr₂
    have h02 : c₀ < c₂ := (le_max_right b c₀).trans_lt hc₂
    have h₂ : IsEndLevel e f c₂ := ha c₂ ((hc₁.trans hc₀).trans h02)
    exact h₁.exists_family h₀ h₂ D₁ D₀ D₂ hc₀ h02 hK
      (hb c₂ ((le_max_left b c₀).trans_lt hc₂) h₂)

end Surface
