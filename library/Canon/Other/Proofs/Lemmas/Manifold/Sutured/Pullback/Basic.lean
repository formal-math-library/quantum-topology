import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Swap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Transverse

/-!
# Tautness pulls back along a taut cut

A piece with a taut cut is taut. A competitor is made transverse to the sheet and swapped until no
circle of its meet with the sheet bounds a disc in the sheet; as the sheet is incompressible none
bounds a disc of the competitor off the sheet either. Then the double sum of the competitor and
the sheet gives competitors of the children, so by their tautness the Euler characteristic of
the competitor is at most that of `R₊`.

## Main results

* `Canon.Sutured.Piece.IsTautCut.isTaut`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ}

/-- A piece with a taut cut is taut. -/
theorem IsTautCut.isTaut (hN : IsOrientableManifold 3 N) (o : ManifoldOrientation (𝓡 3) N)
    (h : P.IsTautCut φ) : P.IsTaut := by
  obtain ⟨ε, -, hε⟩ := h.isSheet.exists_isAdmissibleWidth one_pos
  have hadm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P.IsAdmissibleWidth φ δ := by
    filter_upwards [Ioc_mem_nhdsGT hε.1] with δ hδ using hε.mono hδ
  refine ⟨h.spheresBoundBalls, ?_, fun g hg => ?_⟩
  · obtain ⟨δ, ht, hd⟩ := (h.eventually_taut.and hadm).exists
    obtain ⟨m, C, hC, hdisj, hU⟩ := h.isSheet.exists_children hd
    obtain ⟨hp, hm⟩ := sum_eulerCharacteristic_children h.isSheet hd o hC hdisj hU
    have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => (ht _ (hC i)).balanced
    linarith
  obtain ⟨g₁, hg₁, hχ₁, htr₁⟩ := hg.exists_transverse h.isSheet
  obtain ⟨g₂, hg₂, htr₂, hχ₂, hS⟩ := hg₁.exists_swap hN h.spheresBoundBalls h.isSheet htr₁
  have hT : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) {x | 0 < P.height x ∧ g₂ x = 0} →
      MapsTo f (ball 0 1) (P.sheet φ)ᶜ → ∃ z ∈ sphere (0 : ℂ) 1, f z ∉ P.sheet φ := by
    intro f hf hm hball
    by_contra! hb
    obtain ⟨D, hD, hDm, hDb⟩ := h.exists_disc_sheet hN hf (fun z hz => (hm hz).1) hball hb
    obtain ⟨z, hz, hne⟩ := hS D hD hDm
    obtain ⟨w, hw, hwz⟩ := hDb.le (mem_image_of_mem D hz)
    exact hne (hwz ▸ (hm (sphere_subset_closedBall hw)).2)
  obtain ⟨δ, ⟨ht, hd⟩, hres⟩ := ((h.eventually_taut.and hadm).and
    (hg₂.exists_resolution hN h.isSheet h.sphereFree htr₂ hS hT)).exists
  obtain ⟨m, C, hC, hdisj, hU⟩ := h.isSheet.exists_children hd
  obtain ⟨k, hk, hle⟩ := hres m C hC hdisj hU
  have hsum := (sum_eulerCharacteristic_children h.isSheet hd o hC hdisj hU).1
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => (ht _ (hC i)).chi_le _ (hk i)
  linarith

end Canon.Sutured.Piece

end
