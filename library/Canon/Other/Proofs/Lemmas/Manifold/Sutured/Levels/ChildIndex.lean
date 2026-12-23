import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Nonneg
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.MorseTilt
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Position
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.PositionCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Step
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildWindow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MorseLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PositionedAt
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.RadialBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ThinSutures
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.NormalDisc

/-!
# The index of a child at a middle level

At a middle level of a window in position for a radial sheet with normal rim, a thin child whose
siblings are taut with sutures has no greater index than the piece: the indices of all thin
children add up to no more than that of the piece, and none is negative.

Original statement: the induction step of the invariant in the level argument for the genus bound
in zero surgery.

## Main results

* `Canon.Sutured.Piece.exists_levelIndex_child_le`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {Q : Piece SphereThree} {φ : SphereThree → ℂ}

/-- At a level in position for a radial sheet with normal rim, with children that are taut with
sutures, the level is regular in each thin child and has no greater index there than in the
piece. -/
theorem Piece.exists_levelIndex_child_le {r : ℝ} (hr : r ∈ Icc W.bottom W.top)
    (hφ : Q.IsSheet φ) (hm : Q.MeetsEdge φ) (hn : Q.HasNormalRim φ) (hrad : IsRadialIn W Q φ)
    (hf : Q.filled.Nonempty) (htQ : Q.IsTaut) (ht : ∀ P', Q.IsChild φ P' → P'.IsTaut)
    (hsut : ∀ P', Q.IsChild φ P' → P'.sutures.Nonempty)
    (hreg : Q.IsRegularLevel levelHeight r)
    (hst : ∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x = r → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Q.height y, Q.sign y, levelHeight y)) x))
    (hpos : IsPositionedAt Q φ r) (hmorse : Q.IsMorseLevel φ levelHeight r) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', Q.IsChildOfWidth φ ε P' →
      P'.IsRegularLevel levelHeight r ∧
        P'.levelIndex levelHeight r ≤ Q.levelIndex levelHeight r := by
  have hN : IsOrientableManifold 3 SphereThree := isOrientableManifold_sphere
  have hz := contMDiff_levelHeight
  have hsphere := nonempty_homeomorph_levelHeight (W.straight.subset hr)
  have hne : Q.sutures.Nonempty := hf.mono fun x hx => Q.filled_subset hx
  have hposition : Q.IsLevelPosition φ levelHeight r :=
    { level := hreg
      sutures_transverse := hst
      rim_transverse := hpos.rim
      off_triple := hpos.off_triple
      sheet_tilt := hmorse.exists_tilt hz hφ hreg
      crossing_eq := hpos.crossing_eq hreg hst
      trivial_clean := hpos.trivial_clean hr hφ hn hrad htQ hf hst
      no_bigon := fun ⟨g, hg, hgU⟩ => hpos.no_bigon
        ⟨g ∘ ⇑(starRingEnd ℂ), hg.symm, hgU.comp fun w hw => by simpa using hw⟩
      band := hrad.exists_band hr hφ }
  obtain ⟨ε₁, hε₁, hstep⟩ := Piece.exists_sum_levelIndex_children_le hN hz hsphere
    (W.not_level_subset hr (hrad.disjoint_side hf)) hφ hposition hn.1
    (fun x hx hd => hn.sheet_disc_meets_sutures hN htQ hne hφ hm hx hd) ht
  obtain ⟨ε₂, hε₂, htr⟩ :=
    hφ.eventually_sutures_transverse hz hpos.rim hst hpos.off_triple
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε P' hP' => ?_⟩
  obtain ⟨m, C, hC, hd, hcover, i, rfl⟩ := hP'.exists_children_mem hφ
  obtain ⟨hl, hsum⟩ := hstep ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ C hC hd hcover
  refine ⟨hl i, le_trans ?_ hsum⟩
  exact Finset.single_le_sum (f := fun j => (C j).levelIndex levelHeight r)
    (fun j _ => (ht _ ⟨ε, hC j⟩).levelIndex_nonneg hN (hsut _ ⟨ε, hC j⟩) hz hsphere (hl j)
      (htr ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ _ (hC j))) (Finset.mem_univ i)

end Canon.Sutured

end
