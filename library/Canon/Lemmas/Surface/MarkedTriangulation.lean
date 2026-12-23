/-
A compact surface without its marked points has a smooth ideal triangulation.
-/
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.IdealRealization.BaseModel
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Canon.Lemmas.Surface.IdealTriangulation.Union
import Canon.Lemmas.Surface.InteriorOpens
import Canon.Lemmas.Surface.MarkedClassification

/-!
# Ideal triangulations of compact surfaces with marked points

Let `K` be a compact connected oriented smooth surface with non-empty boundary and `P` a finite
set of points of `K` with exactly one point on every boundary circle.  If the pair is not the
monogon, the complement of `P` has a smooth ideal triangulation: it is diffeomorphic, by
the classification of the compact surfaces with marked points, to a glued space of ideal
triangles of the same type, whose own triangles triangulate it.

## Main results

* `Surface.exists_idealTriangulation_isSmooth_of_marked`: the statement.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

universe u

namespace Surface

/-- **A smooth ideal triangulation of a compact surface without its marked points.**  Let `K`
be a compact connected oriented smooth surface with non-empty boundary and `P` a finite set of
points of `K` with exactly one point on every boundary circle, such that the interior without `P`
is not a disc, that is, `(K, P)` is not the monogon.  Then the complement of `P` in `K` has a
smooth ideal triangulation, for the orientation restricted from `K`. -/
theorem exists_idealTriangulation_isSmooth_of_marked {K : Type u} [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [ConnectedSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] (oK : Manifold.Orientation (𝓡∂ 2) K) {P : Set K} (hfin : P.Finite)
    (hbd : ((𝓡∂ 2).boundary K).Nonempty)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary K,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ P)
    (hne : ¬ IsOfType ↥((𝓡∂ 2).interior K \ P) 0 0 1) (U : Opens K) (hU : (U : Set K) = Pᶜ) :
    ∃ (F E : Type) (lam : IdealTriangulation U F E),
      lam.IsSmooth (𝓡∂ 2) (oK.restrictOpens U) := by
  -- the numbers of marked points on the boundary and in the interior
  have hm : 0 < (P ∩ (𝓡∂ 2).boundary K).ncard := by
    obtain ⟨y, hy⟩ := hbd
    obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := hP y hy
    exact (Set.ncard_pos (hfin.subset inter_subset_left)).2
      ⟨x, hx2, connectedComponentIn_subset _ _ hx1⟩
  have hcard : P.ncard = (P ∩ (𝓡∂ 2).boundary K).ncard + (P ∩ (𝓡∂ 2).interior K).ncard := by
    have hdisj : Disjoint (P ∩ (𝓡∂ 2).boundary K) (P ∩ (𝓡∂ 2).interior K) :=
      (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := K)).symm.mono
        inter_subset_right inter_subset_right
    rw [← Set.ncard_union_eq hdisj (hfin.subset inter_subset_left)
      (hfin.subset inter_subset_left), ← Set.inter_union_distrib_left, union_comm,
      ModelWithCorners.interior_union_boundary_eq_univ, inter_univ]
  -- the genus, and the glued space of ideal triangles of the same type
  obtain ⟨g, hg⟩ := exists_isOfType_interior_diff_of_marked oK hfin hP
  rw [hcard] at hg
  have hne' : 0 < g ∨ 2 ≤ (P ∩ (𝓡∂ 2).boundary K).ncard + (P ∩ (𝓡∂ 2).interior K).ncard := by
    by_contra h
    obtain ⟨h0, h1⟩ := not_or.1 h
    obtain rfl : g = 0 := by omega
    exact hne (by
      rwa [show (P ∩ (𝓡∂ 2).boundary K).ncard + (P ∩ (𝓡∂ 2).interior K).ncard = 1 by omega] at hg)
  obtain ⟨F, E, _, _, side, _, K', _, _, _, oK', P', U', e', hsurj, _, _, _, hfin', hU', he',
    hP', hn', -, htype'⟩ := IdealRealization.exists_baseModel g _ _ hm hne'
  -- a diffeomorphism from its compactification onto `K` which matches the marked points
  obtain ⟨ψ⟩ := nonempty_homeomorph_interior_of_diffeomorph_opens e' hU'
  obtain ⟨Φ, hΦ, hΦP⟩ := exists_diffeomorph_image_eq_of_marked oK' oK hfin' hfin hP' hP hn'
    (nonempty_homeomorph_of_isOfType (htype'.of_homeomorph ψ) hg)
  have himg : Φ '' (U' : Set K') = (U : Set K) := by
    have hbij : Function.Bijective (Φ : K' → K) := Φ.bijective
    rw [hU', hU, Set.image_compl_eq hbij, hΦP]
  -- its own triangulation, carried to the complement of the marked points of `K`
  have hlam' : ∃ lam : IdealTriangulation U' F E,
      lam.IsSmooth (𝓡∂ 2) (oK'.restrictOpens U') :=
    ⟨_, (IdealTriangulation.isSmooth_ofSideEquiv (ε := Equiv.refl F) inferInstance
      hsurj).congr_diffeomorph e' (Manifold.Orientation.Preserves.of_subtype_val_comp
        (e'.contMDiff.mdifferentiable (by simp)) he')⟩
  obtain ⟨lam, hlam⟩ := (IdealTriangulation.exists_isSmooth_iff_of_image_eq
    (fun x _ => Φ.isLocalDiffeomorph x) Φ.injective.injOn himg fun x _ => hΦ x).1 hlam'
  exact ⟨F, E, lam, hlam⟩

end Surface
