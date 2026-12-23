/-
A chord system through prescribed discs on a surface of genus `g` with one boundary circle.
-/
import Canon.Lemmas.Surface.ChordTransport
import Canon.Lemmas.Surface.DiscTheoremBoundary
import Canon.Lemmas.Surface.StandardCutChordSystem

/-!
# Chords and arcs through prescribed discs

Let `S` be a Hausdorff space of type `(g, 1, 0)`, a compact orientable surface of genus `g`
with one boundary circle, and let `W k`, `k < g`, be charts of `S` with pairwise disjoint
closed unit discs.  Then each chart carries four points of its unit circle whose two chords
cross, and `S` carries arcs outside the discs joining these points in pairs, such that the `2 g`
loops made of a chord and an arc generate the abelianised fundamental group of `S`:
`Surface.IsOfType.exists_chords_arcs`.

The chord system is built on the standard surface cut by a half-space
(`Surface.StandardCut.exists_isChordSystem`) and carried to `S` by a homeomorphism that matches
the discs (`Surface.IsOfType.exists_homeomorph_image_ball`,
`Surface.IsChordSystem.exists_of_homeomorph`).
-/

open Metric Set

namespace Surface

/-- **Chords and arcs through prescribed discs.** Let `S` be a Hausdorff space of type
`(g, 1, 0)` and `W k`, `k < g`, open embeddings of the plane into `S` with pairwise disjoint
closed unit discs.  Then there are points `P k 0, …, P k 3` on the unit circle, distinct for each
`k`, such that the chords from `P k 0` to `P k 2` and from `P k 1` to `P k 3` cross, and arcs
`ca k` from `W k (P k 2)` to `W k (P k 0)` and `cb k` from `W k (P k 3)` to `W k (P k 1)` through
planar points, which meet the closed discs only at their ends and are pairwise disjoint, such
that the loops made of a chord and its arc, carried to any base point along any paths, generate
the abelianised fundamental group of `S`. -/
theorem IsOfType.exists_chords_arcs {S : Type*} [TopologicalSpace S] [T2Space S] {g : ℕ}
    (h : IsOfType S g 1 0) (W : Fin g → EuclideanSpace ℝ (Fin 2) → S)
    (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (hdisj : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1)) :
    ∃ P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ k i, ‖P k i‖ = 1) ∧ (∀ k, Function.Injective (P k)) ∧
      (∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t) ∧
      ∃ (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))),
        (∀ k t, IsPlanarAt (ca k t)) ∧ (∀ k t, IsPlanarAt (cb k t)) ∧
        (∀ k l t, ca k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
        (∀ k l t, cb k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
        (∀ k l t t', ca k t ≠ cb l t') ∧
        (∀ k l, k ≠ l → ∀ t t', ca k t ≠ ca l t' ∧ cb k t ≠ cb l t') ∧
        ∀ (x₀ : S) (qa : ∀ k, Path x₀ (W k (P k 0))) (qb : ∀ k, Path x₀ (W k (P k 1))),
          Subgroup.closure
            (Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk ((qa k).trans
                  (((chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
                    (qa k).symm))))) ∪
              Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk ((qb k).trans
                  (((chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
                    (qb k).symm)))))) = ⊤ := by
  -- a chord system on the model surface, and a homeomorphism matching the discs
  obtain ⟨W₀, hW₀, hdisj₀, ca₀, cb₀, hsys⟩ := StandardCut.exists_isChordSystem g
  obtain ⟨Θ, hΘ⟩ := IsOfType.exists_homeomorph_image_ball (StandardCut.isOfType_carrier g) h
    hW₀ hW hdisj₀ hdisj
  obtain ⟨P, h1, h2, h3, ca, cb, ⟨h4, h5, h6, h7, h8, h9⟩, h10⟩ :=
    IsChordSystem.exists_of_homeomorph hW₀ hW Θ hΘ hsys
  exact ⟨P, h1, h2, h3, ca, cb, h4, h5, h6, h7, h8, h9, h10⟩

end Surface
