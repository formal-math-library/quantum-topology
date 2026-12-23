import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.WindowDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PushedDrop

/-!
# A middle level without a return

A piece with levels in a window of a thin knotted knot, whose edge off the filled sutures is
planar, has a middle level of small index with no return.

## Main results

* `Canon.Sutured.HasLevels.exists_forall_not_isReturn`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P : Piece SphereThree}

/-- **Some middle level has no return.** -/
theorem HasLevels.exists_forall_not_isReturn (h : HasLevels W P) (hK : IsThin K)
    (hunk : ¬ IsUnknotInSphere K.1.sphereImage) (hne : P.filled.Nonempty)
    (hplanar : ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥(F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ)) :
    ∃ r ∈ Ioo W.bottom W.top, P.IsRegularLevel levelHeight r ∧
      (∀ x, P.height x = 0 → P.sign x = 0 → levelHeight x = r →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, levelHeight y)) x)) ∧
      P.levelIndex levelHeight r ≤
        2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {r}).ncard : ℤ) - 4 ∧
      ∀ g : ℂ → SphereThree, ¬ P.IsReturn levelHeight r g := by
  obtain ⟨n, t, hch⟩ := h.levels
  obtain ⟨points, m, ρ, e, Φ, hpush⟩ :=
    h.inWindow.exists_isWindowPush hne isOpen_univ (subset_univ _)
  have hpoints : (points : Set ℂ) ⊆ W.tips := fun p hp => by
    obtain ⟨θ, w, hw, e', -⟩ := h.mem_tube_range_of_filled (W.tube (1, p))
      (by rw [hpush.filled_eq]; exact ⟨(1, p), ⟨mem_univ _, hp⟩, rfl⟩)
    exact (show p = w from (Prod.ext_iff.1 (W.seifert.1.isOpenEmbedding.injective e')).2).symm ▸ hw
  obtain ⟨i, hi, hnone⟩ : ∃ i ≤ n, ∀ g : ℂ → SphereThree, ¬ P.IsReturn levelHeight (t i) g := by
    obtain ⟨𝒟', h𝒟'⟩ : ∃ 𝒟 : LevelDiscs K {x | IsWindowPush.pullHeight W P Φ x = 0},
        ∀ r ∈ Ioo W.bottom W.top, P.IsRegularLevel levelHeight r →
          ∀ g, P.IsReturn levelHeight r g → ∃ D, D ∈ 𝒟.discs r := by
      rw [IsWindowPush.setOf_pullHeight_eq_zero]
      exact hpush.exists_levelDiscs hplanar
    obtain ⟨i, hi, hnone⟩ := hpush.exists_forall_notMem_levelDiscs hch hK hunk hpoints 𝒟'
    exact ⟨i, hi, fun g hg =>
      (h𝒟' _ (hch.mem_Ioo hi) (hch.regular i hi) g hg).elim fun D hD => hnone D hD⟩
  exact ⟨t i, hch.mem_Ioo hi, hch.regular i hi, hch.sutures_transverse i hi, hch.index_le i hi,
    hnone⟩

end Canon.Sutured

end
