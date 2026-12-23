/-
Regular levels of proper functions on surfaces without boundary are bicollared.
-/
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollar
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold

/-!
# Regular levels are bicollared

Let `f` be a smooth real function on an oriented surface `F` without boundary whose sublevel
sets `f ≤ a` are compact, and let `c` be a regular value of `f`.  Then the level `f = c` has a
bicollar in the sense of `Surface.LevelCollar`: the level set is a closed oriented one-manifold,
and a neighbourhood of it is swept out by the flow of a vector field along which `f` increases
at unit speed.

## Main results

* `Surface.nonempty_levelCollar`: a regular level of a proper function has a bicollar.
-/

open scoped Manifold ContDiff
open Set Module

namespace Surface

/-- **Regular levels are bicollared.**  A regular value `c` of a smooth real function on an
oriented surface without boundary, with compact sublevel sets, has a bicollared level. -/
theorem nonempty_levelCollar {F : Type} [TopologicalSpace F] [T2Space F] [SigmaCompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    [BoundarylessManifold (𝓡∂ 2) F] (o : Manifold.Orientation (𝓡∂ 2) F) {f : F → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hproper : ∀ a, IsCompact (f ⁻¹' Iic a)) {c : ℝ}
    (hc : ∀ x, f x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Nonempty (LevelCollar o f c) := by
  have hcl : ∀ s : Set ℝ, IsClosed s → s ⊆ Iic (c + 1) → IsCompact (f ⁻¹' s) :=
    fun s hs hsub => (hproper (c + 1)).of_isClosed_subset (hs.preimage hf.continuous)
      (preimage_mono hsub)
  obtain ⟨δ, ΘY, ΘT, hδ, -, hY, hT, hY0, hT0, hYadd, hTadd, hfY, hfT, hbox⟩ :=
    Manifold.exists_level_flows (I := 𝓡∂ 2) finrank_euclideanSpace_fin
      (fun x => BoundarylessManifold.isInteriorPoint) o hf one_pos
      (hcl _ isClosed_Icc fun t ht => ht.2) hc
  obtain ⟨L, β, -, hβd, hβi, hfβ, hcov, ho, ho'⟩ :=
    Manifold.exists_bicollar_of_level_flows o hδ
      (hcl _ isClosed_singleton (by simp)) hY hT hY0 hT0 hYadd hTadd hfY hfT
      (fun x hx => (hbox x hx).1) (fun x hx => (hbox x hx).2)
  exact ⟨{ L := L
           β := β
           δ := δ
           δ_pos := hδ
           isLocalDiffeomorphAt_β := fun p _ => hβd p
           injOn_β := hβi
           f_β := hfβ
           cover := hcov
           preservesAt_β := fun p _ => ho p
           preservesAt_β_neg := fun p _ => ho' p }⟩

end Surface
