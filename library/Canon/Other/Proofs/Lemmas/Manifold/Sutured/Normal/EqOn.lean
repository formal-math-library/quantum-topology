import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Normal sheets and normal rims depend only on the edge

Two sheets that are equal on the edge have the same rim, and one is normal, or has a normal rim,
exactly when the other does.

## Main results

* `Canon.Sutured.Piece.HasNormalRim.of_eqOn_edge`
* `Canon.Sutured.Piece.IsNormal.of_eqOn_edge`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ φ' : N → ℂ} {x : N}

theorem rim_congr (h : EqOn φ' φ P.edge) : P.rim φ' = P.rim φ :=
  Set.ext fun y => and_congr_right fun hy => by rw [h hy]

theorem IsParallelToFilled.of_eqOn_edge (h : EqOn φ' φ P.edge)
    (hx : P.IsParallelToFilled φ' x) : P.IsParallelToFilled φ x := by
  rwa [IsParallelToFilled, rim_congr h] at hx

theorem HasCoherentRim.of_eqOn_edge (hφ : P.HasCoherentRim φ) (h : EqOn φ' φ P.edge) :
    P.HasCoherentRim φ' := by
  intro x hx
  obtain ⟨c, hc, hinj, hmap, hzero, hone, hsign, him⟩ := hφ x (hx.of_eqOn_edge h)
  refine ⟨c, hc, hinj, hmap, by rw [rim_congr h]; exact hzero, hone, hsign, fun θ => ?_⟩
  filter_upwards [him θ, Ioo_mem_nhdsGT zero_lt_one] with s hs hs'
  rwa [h (hmap ⟨mem_univ _, hs'.1.le, hs'.2.le⟩)]

theorem HasNormalRim.of_eqOn_edge (hφ : P.HasNormalRim φ) (h : EqOn φ' φ P.edge) :
    P.HasNormalRim φ' := by
  refine ⟨?_, ?_, hφ.2.2.of_eqOn_edge h⟩
  · rw [rim_congr h]
    exact hφ.1
  · rw [rim_congr h]
    exact hφ.2.1

theorem HasBandRimOfWidth.of_eqOn_edge {δ : ℝ} (hφ : P.HasBandRimOfWidth φ δ)
    (h : EqOn φ' φ P.edge) : P.HasBandRimOfWidth φ' δ := by
  refine ⟨fun x hx => ?_, fun x hx => hφ.2 x (hx.of_eqOn_edge h)⟩
  obtain ⟨θ, hmono, hcont, hl, hr, heq⟩ := hφ.1 x hx
  refine ⟨θ, hmono, hcont, hl, hr, fun y hy => ?_⟩
  rw [h (connectedComponentIn_subset _ _ hy).1]
  exact heq y hy

theorem HasBandRim.of_eqOn_edge (hφ : P.HasBandRim φ) (h : EqOn φ' φ P.edge) :
    P.HasBandRim φ' :=
  let ⟨δ, hδ, hδ1, hb⟩ := hφ
  ⟨δ, hδ, hδ1, hb.of_eqOn_edge h⟩

theorem IsNormal.of_eqOn_edge (hφ : P.IsNormal φ) (h : EqOn φ' φ P.edge) : P.IsNormal φ' := by
  obtain ⟨δ, hδ, hδ1, hband, hleaf⟩ := hφ
  refine ⟨δ, hδ, hδ1, hband.of_eqOn_edge h, ?_⟩
  · rw [rim_congr h]
    intro C L x hL hdisj hmeet c
    rcases hleaf L x hL hdisj hmeet with hc | ⟨hc, ⟨a, ha, hpos⟩, b, hb, hneg⟩
    · exact .inl hc
    have hsub : L ⊆ P.edge := by
      rcases hL with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        exact fun y hy => (connectedComponentIn_subset _ _ hy).1.1
    exact .inr ⟨hc, ⟨a, ha, (hpos.and_eventually eventually_mem_nhdsWithin).mono fun y hy => by
      rw [h (hsub hy.2)]; exact hy.1⟩, b, hb,
      (hneg.and_eventually eventually_mem_nhdsWithin).mono fun y hy => by
        rw [h (hsub hy.2)]; exact hy.1⟩

end Canon.Sutured.Piece

end
