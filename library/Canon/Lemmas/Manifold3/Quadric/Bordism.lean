/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.CollarSet
import Canon.Lemmas.Manifold3.Quadric.CollarOrientation
import Canon.Lemmas.Manifold3.Quadric.CollarSmooth
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Bordism.Empty

/-!
# The disc bundle of the quadric as a bordism

The disc bundle `|b| ≤ 1/8` of the quadric `z₁² + z₂² + z₃² = 1` is a compact subset of the
region `|b| < 1/4`, whose frontier, the sphere bundle `|b| = 1/8`, is the level `s = 0` of the
collar `(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)`, `t = 1/8 - s`, of `ℝ × ℝP³`.  So the disc bundle
is a bordism from the empty manifold to real projective three-space
(`BordismB.exists_of_bicollars`), for the orientation `-projectiveOrientation` of projective
space, which makes the collar reverse orientation (`Manifold3.Quadric.preservesAt_collar`).

## Main results

* `Manifold3.Quadric.exists_bordism`: the bordism, with its inclusion into the quadric: smooth,
  injective, orientation preserving, with image the disc bundle, and carrying the interior
  points to the open disc bundle.
-/

open Metric
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

/-- **The disc bundle `|b| ≤ 1/8` of the quadric is a bordism from the empty manifold to real
projective three-space**, with the complex orientation on the disc bundle and
`-projectiveOrientation` on projective space. -/
theorem exists_bordism :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup, orientation := -projectiveOrientation
            })
      (j : W.carrier → Space),
      ConnectedSpace W.carrier ∧ ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j ∧ Function.Injective j ∧
        Set.range j =
          {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64} ∧
        (∀ w : W.carrier, W.orientation.PreservesAt Space.orientation j w) ∧
        ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
          (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64 := by
  let N : BordismB.ClosedOrientedManifold 3 :=
    { carrier := SphereQuotient Quaternion.signSubgroup, orientation := -projectiveOrientation }
  let β₁ : ℝ × (BordismB.ClosedOrientedManifold.empty 3).carrier → Space :=
    fun q => isEmptyElim q.2
  have hcol : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 16 →
      (BordismB.halfLine.prod N.orientation).PreservesAt (-Space.orientation)
        (fun q : EuclideanHalfSpace 1 × N.carrier => collar (q.1.1 0, q.2)) p := by
    intro p hp
    have habs : |Manifold.halfLineCoord p.1| < 1 / 16 := by
      rw [abs_lt]
      exact ⟨lt_of_lt_of_le (by norm_num) p.1.2, hp⟩
    exact Manifold.Orientation.PreservesAt.halfCollar
      (preservesAt_collar (p := (Manifold.halfLineCoord p.1, p.2)) habs)
      ((isLocalDiffeomorphAt_collar (Manifold.halfLineCoord p.1, p.2)
          habs).contMDiffAt.mdifferentiableAt
        (by simp))
  have key := @BordismB.exists_of_bicollars 3 Space _
    (inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) Space))
    (inferInstanceAs (IsManifold (𝓡∂ 4) ∞ Space)) _ Space.orientation
    (BordismB.ClosedOrientedManifold.empty 3) N β₁ collar discBundle (1 / 16)
  obtain ⟨W, j, hj, hinj, hrange, hintW, himg, ε, hε, -, hout⟩ :=
    key (by norm_num) isCompact_discBundle (fun x _ => isInteriorPoint x)
      (fun p => isEmptyElim p.2) (fun p hp => isLocalDiffeomorphAt_collar p hp)
      (fun p => isEmptyElim p.2) injOn_collar
      (Set.disjoint_left.2 fun x hx => isEmptyElim (Classical.choose hx).2)
      (fun p => isEmptyElim p.2) hcol (fun p => isEmptyElim p.2)
      (fun p hp => collar_mem_discBundle_iff p hp)
      (fun x hx => Or.inr (frontier_discBundle_subset hx))
  have hj' : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j := hj
  refine ⟨W, j, ?_, hj', hinj, hrange, ?_, ?_⟩
  · -- connectedness
    have hemb : Topology.IsEmbedding j := (hj'.continuous.isClosedEmbedding hinj).isEmbedding
    have h1 : IsConnected (j '' Set.univ) := by
      rw [Set.image_univ, hrange]
      exact isConnected_discBundle
    exact connectedSpace_iff_univ.2
      ⟨h1.nonempty.of_image, hemb.isInducing.isPreconnected_image.1 h1.isPreconnected⟩
  · -- orientation
    intro w
    by_cases hw : (𝓡∂ 4).IsInteriorPoint w
    · exact (hintW w hw).2
    · have hwb : w ∈ (𝓡∂ (3 + 1)).boundary W.carrier :=
        ((𝓡∂ (3 + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_left hw
      rw [W.boundary_eq] at hwb
      rcases hwb with ⟨p, -, -⟩ | ⟨p, hp0, rfl⟩
      · exact isEmptyElim p.2
      · have hp0' : p.1.1 0 = 0 := hp0
        have hp1 : p.1.1 0 < 1 / 16 := by rw [hp0']; norm_num
        have hp2 : p.1.1 0 < ε := by rw [hp0']; exact hε
        have hopen : IsOpen {q : EuclideanHalfSpace 1 × N.carrier | q.1.1 0 < ε} :=
          isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
        have h1 : (BordismB.halfLine.prod N.orientation).PreservesAt (-Space.orientation)
            (j ∘ W.outCollar) p := by
          refine (hcol p hp1).congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds hp2] with q hq
          exact (hout q hq).symm
        have h2 : (BordismB.halfLine.prod N.orientation).PreservesAt (-W.orientation)
            W.outCollar p := W.reverses_outCollar p
        have h3 := Manifold.Orientation.PreservesAt.of_comp_right h2 h1
          ((hj' _).mdifferentiableAt (by simp))
          ((W.isLocalDiffeomorph_outCollar p).contMDiffAt.mdifferentiableAt (by simp))
        exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h3
  · -- interior
    intro w
    have hint_eq : j '' (𝓡∂ (3 + 1)).interior W.carrier =
        {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 < 1 / 64} :=
      himg.trans interior_discBundle
    constructor
    · intro hw
      have h : j w ∈ j '' (𝓡∂ (3 + 1)).interior W.carrier := ⟨w, hw, rfl⟩
      rw [hint_eq] at h
      exact h
    · intro hw
      have h : j w ∈ j '' (𝓡∂ (3 + 1)).interior W.carrier := by
        rw [hint_eq]
        exact hw
      obtain ⟨w', hw', h'⟩ := h
      rw [← hinj h']
      exact hw'

end Quadric

end Manifold3
