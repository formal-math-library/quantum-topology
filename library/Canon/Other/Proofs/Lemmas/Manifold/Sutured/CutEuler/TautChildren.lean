import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Pushed

/-!
# Taut children

If competitors in all children of a cut of a taut piece have in total no more than the Euler
characteristic of `R₊` and the sheet together, then with `R₊` or `R₋` pushed in as competitors of
all children but one the remaining child is taut, provided that the parts of the children have no
spheres.

## Main results

* `Canon.Sutured.Piece.IsTaut.isTaut_child_of_sum_le`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- A child of a cut of a taut piece is taut if the competitors of all children have in total no
more than `χ R₊ + χ S` and the parts of all children of its width are free of spheres. -/
theorem IsTaut.isTaut_child_of_sum_le (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hc : P.IsChildOfWidth φ ε P')
    (hfree : ∀ Q, P.IsChildOfWidth φ ε Q → SphereFree Q.rPlus ∧ SphereFree Q.rMinus)
    (hle : ∀ (m : ℕ) (Q : Fin m → Piece N) (g : Fin m → N → ℝ),
      (∀ i, P.IsChildOfWidth φ ε (Q i)) → Pairwise (Disjoint on fun i => (Q i).side) →
      ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x} → (∀ i, (Q i).IsCompetitor (g i)) →
      ∑ i, eulerCharacteristic ↥((Q i).side ∩ g i ⁻¹' {0}) ≤
        eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ)) :
    P'.IsTaut := by
  classical
  obtain ⟨m, C, hQ, hd, hcover, i, rfl⟩ := hc.exists_children_mem hφ
  choose gp hgp hgpχ using fun j => (C j).exists_isCompetitor_rPlus (hfree _ (hQ j)).1
  choose gm hgm hgmχ using fun j => (C j).exists_isCompetitor_rMinus (hfree _ (hQ j)).2
  obtain ⟨hsp, hsm⟩ := sum_eulerCharacteristic_children hφ hc.1 O hQ hd hcover
  rw [← hP.balanced] at hsm
  -- one competitor against pushed copies elsewhere
  have hone : ∀ (p : Fin m → N → ℝ) (r : Fin m → ℤ),
      (∀ j, (C j).IsCompetitor (p j)) →
      (∀ j, eulerCharacteristic ↥((C j).side ∩ p j ⁻¹' {0}) = r j) →
      ∑ j, r j = eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ) →
      ∀ g, (C i).IsCompetitor g → eulerCharacteristic ↥((C i).side ∩ g ⁻¹' {0}) ≤ r i := by
    intro p r hp hr hsum g hg
    have hupd : ∀ j, eulerCharacteristic ↥((C j).side ∩ update p i g j ⁻¹' {0}) =
        update r i (eulerCharacteristic ↥((C i).side ∩ g ⁻¹' {0})) j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self]
      · rw [update_of_ne hj, update_of_ne hj, hr]
    have := hle m C (update p i g) hQ hd hcover fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [update_self]; exact hg
        · rw [update_of_ne hj]; exact hp j
    simp only [hupd] at this
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)] at this
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)] at hsum
    linarith
  have hp := hone gp _ hgp hgpχ hsp
  have hm' := hone gm _ hgm hgmχ hsm
  exact ⟨(hQ i).spheresBoundBalls hφ hm hP.spheresBoundBalls,
    le_antisymm (hgpχ i ▸ hm' _ (hgp i)) (hgmχ i ▸ hp _ (hgm i)), hp⟩

end Canon.Sutured.Piece

end
