/-
A chord system on the standard surface cut by a half-space.
-/
import Canon.Lemmas.Surface.StandardCutArcs
import Canon.Lemmas.Surface.StandardCutGeneration
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# A chord system on the cut standard surface

The standard surface of genus `g` cut by a half-space, `Surface.StandardCut.carrier g`, carries
`g` charts and arcs outside their unit discs such that the loop of the horizontal chord of the
`k`-th chart is the boundary circle of the `k`-th hole, up to orientation, and the loop of its
vertical chord is a loop through the `k`-th hole that changes the sheet
(`Surface.StandardCut.exists_isArcSystem`).  The classes of the hole circles and of such loops
generate the abelianised fundamental group of the cut surface
(`Surface.StandardCut.closure_abelianization_holeCircle_sheetLoop`).  This file puts the two
statements together: the arcs form a chord system.  Changing the base point along a path
conjugates by the path, and a set of generators with some of them inverted generates the same
subgroup.

## Main results

* `Surface.StandardCut.exists_isChordSystem`: a chord system on the cut standard surface whose
  chords are the diameters of the unit discs of the charts along the two axes.
-/

open Metric Set

namespace Surface

namespace StandardCut

open StandardModel

/-- **A chord system on the cut standard surface.**  The standard surface of genus `g` cut by a
half-space carries `g` charts with pairwise disjoint closed unit discs and a chord system whose
chords are the two diameters of each disc along the axes: the loops of the horizontal chords are
the boundary circles of the holes, those of the vertical chords pass once from the upper to the
lower sheet through the holes, and together they generate the abelianised fundamental group. -/
theorem exists_isChordSystem (g : ℕ) :
    ∃ (W : Fin g → EuclideanSpace ℝ (Fin 2) → ↥(carrier g))
      (hW : ∀ k, Topology.IsOpenEmbedding (W k)),
      Pairwise (fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1)) ∧
      ∃ (ca : ∀ k, Path (W k (axisPoints 2)) (W k (axisPoints 0)))
        (cb : ∀ k, Path (W k (axisPoints 3)) (W k (axisPoints 1))),
        IsChordSystem W (fun k => (hW k).continuous) (fun _ => axisPoints) ca cb := by
  obtain ⟨W, hW, hdisj, ca, cb, harc, hA, hB⟩ := exists_isArcSystem g
  refine ⟨W, hW, hdisj, ca, cb, harc, fun x₀ qa qb => ?_⟩
  choose γ₀ hγ₀ hγ₀' using hA
  choose u v hu hv δ e he using hB
  -- the classes of the hole circles, carried to the base point
  have hγ : ∀ k, FundamentalGroup.RepresentsLoop
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (qa k).symm (γ₀ k)) (holeCircle g k) :=
    fun k => (FundamentalGroup.representsLoop_mulEquivOfPath_iff _).2 (hγ₀ k)
  have hgen := closure_abelianization_holeCircle_sheetLoop g x₀ _ hγ u v hu hv δ
    (fun k => (qb k).trans (e k))
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · -- the loop of the horizontal chord is the hole circle or its inverse
    have hk : FundamentalGroup.fundamentalGroupMulEquivOfPath (qa k).symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (chordLoopA W (fun k => (hW k).continuous) (fun _ => axisPoints) ca k))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((qa k).trans
          ((chordLoopA W (fun k => (hW k).continuous) (fun _ => axisPoints) ca k).trans
            (qa k).symm))) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      rfl
    rcases hγ₀' k with h | h
    · refine Subgroup.subset_closure (Or.inl ⟨k, ?_⟩)
      show Abelianization.of _ = Abelianization.of _
      rw [← hk, h]
    · have h1 : Abelianization.of
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (qa k).symm (γ₀ k)) =
          (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((qa k).trans ((chordLoopA W (fun k => (hW k).continuous) (fun _ => axisPoints)
              ca k).trans (qa k).symm)))))⁻¹ := by
        rw [← hk, h, map_inv, map_inv, inv_inv]
      show Abelianization.of _ ∈ _
      rw [h1]
      exact inv_mem (Subgroup.subset_closure (Or.inl ⟨k, rfl⟩))
  · -- the loop of the vertical chord is a sheet loop, carried along a longer path
    refine Subgroup.subset_closure (Or.inr ⟨k, ?_⟩)
    show Abelianization.of (FundamentalGroup.fromPath _) =
      Abelianization.of (FundamentalGroup.fromPath _)
    refine congrArg (fun c => Abelianization.of (FundamentalGroup.fromPath c)) ?_
    rw [Path.trans_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 (he k),
      Path.Homotopic.Quotient.trans_assoc]

end StandardCut

end Surface
