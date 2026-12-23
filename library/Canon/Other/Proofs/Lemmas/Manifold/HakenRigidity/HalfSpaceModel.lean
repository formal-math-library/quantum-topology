import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# A smooth model over half-space

Over half-space the middle level of a smoothly collared closed surface in a boundaryless smooth
3-manifold is a smooth two-sided surface.

## Main results

* `Canon.isSmoothTwoSidedSurface_range_collar`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The middle level of a smooth collar of a closed surface is, over half-space, a smooth
two-sided surface. -/
theorem isSmoothTwoSidedSurface_range_collar [T2Space N] {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [Nonempty S] {c : S × ℝ → N} (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c)
    (hi : Injective c) :
    letI := spaceHalfCharts N
    haveI := isManifold_spaceHalfCharts N
    IsSmoothTwoSidedSurface (range fun p => c (p, 0)) := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  let Φ := hc.toPartialDiffeomorphOfInjective hi
  let f : N → ℝ := fun y => (Φ.invFun y).2
  have hfc : ∀ q, f (c q) = q.2 := fun q => congrArg Prod.snd (Φ.left_inv' (mem_univ q))
  have hco : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous hi hc.isOpenMap
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (range c) :=
    contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun
  have hlevel : IsEndLevel c f := by
    refine ⟨hf, ?_, 1, fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rintro _ ⟨q, rfl⟩ - h0
      have hd := mfderiv_comp q
        ((hf.contMDiffAt (hco.isOpen_range.mem_nhds (mem_range_self q))).mdifferentiableAt
          (by simp)) (hc.contMDiff.mdifferentiableAt (by simp) (x := q))
      rw [show f ∘ c = Prod.snd from funext hfc, h0, mfderiv_snd] at hd
      exact one_ne_zero (α := ℝ) (DFunLike.congr_fun hd (0, (1 : ℝ)))
    · rw [hfc]; dsimp only; linarith
    · rw [hfc]; dsimp only; linarith
  convert hlevel.isSmoothTwoSidedSurface_endZeros hco using 1
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨mem_range_self _, hfc _⟩
  · rintro ⟨⟨⟨p, t⟩, rfl⟩, h0⟩
    exact ⟨p, congrArg (fun s => c (p, s)) ((hfc (p, t)).symm.trans h0).symm⟩

end Canon
