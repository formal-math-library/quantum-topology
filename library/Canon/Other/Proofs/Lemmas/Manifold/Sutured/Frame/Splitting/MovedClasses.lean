import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses

/-!
# Classes on what moves into a core

A class of the piece that is zero on the part of a core in the piece is zero on each compact set
that moves into this part: the move is homotopic to the identity in the side.

## Main results

* `Canon.Sutured.Frame.MovesInto.hasLiftOn`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {i : Fin F.card} {V : Set N}

/-- A class of the piece with a lift on the part of a core has one on what moves into it. -/
theorem Frame.MovesInto.hasLiftOn (hV : F.MovesInto i V) {g : N → Circle}
    (hg : ContinuousOn g P.side) (hl : HasLiftOn g {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x})
    {K : Set N} (hKV : K ⊆ V) (hKP : K ⊆ P.side) (hK : IsCompact K) : HasLiftOn g K := by
  obtain ⟨G, H, hGK, hH, hHm, hH01⟩ := hV K hKV hK
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ Icc (0 : ℝ) 1 ×ˢ P.side := prod_mono Subset.rfl hKP
  have hd := hasLiftOn_div_of_homotopy hg (hH.mono hsub) (hHm.mono hsub Subset.rfl)
    fun x hx => (hH01 x (hKP hx)).1
  have hmoved : HasLiftOn (fun x => g (G x)) K :=
    hl.comp_mapsTo G.continuous.continuousOn fun x hx =>
      ⟨(hGK (mem_image_of_mem G hx)).1.le, (hGK (mem_image_of_mem G hx)).2.le⟩
  refine ((hd.zpow (-1)).mul hmoved).congr fun x hx => ?_
  simp only [(hH01 x (hKP hx)).2, zpow_neg, zpow_one, inv_div, div_mul_cancel]

end Canon.Sutured

end
