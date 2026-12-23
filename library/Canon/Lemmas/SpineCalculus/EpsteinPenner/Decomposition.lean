/-
The decomposition of hyperbolic space into the canonical cells.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The canonical cells form a decomposition

For an oriented hyperbolic structure with cusp neighbourhoods of equal volume, the convex hulls of
the canonical cells in the Klein model cover hyperbolic space. Two of them meet in the hull of their
common vertices, and the group of the structure has finitely many orbits of cells. So the cells
divide the manifold into finitely many ideal polyhedra.

## Main results

* `SpineCalculus.EpsteinPenner.exists_mem_convexHull_canonicalCell`: the cells cover.
* `SpineCalculus.EpsteinPenner.convexHull_canonicalCell_inter`,
  `SpineCalculus.EpsteinPenner.disjoint_interior_canonicalCell`: two cells meet in a common face.
* `SpineCalculus.EpsteinPenner.exists_finite_canonicalCell_orbits`: finitely many orbits.
* `SpineCalculus.EpsteinPenner.isCanonicalCell_decomposition`: the three together.
-/

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open scoped MatrixGroups Pointwise OnePoint

namespace SpineCalculus.EpsteinPenner

/-- The vector over a point of the open ball lies in the open future cone. -/
theorem ofKlein_mem_future {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 < 1) :
    ofKlein u ∈ future := by
  refine ⟨?_, ?_⟩
  · show 0 < (1 + u 2) / 2
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (1 + u 2)]
  · simp only [quad, ofKlein, Complex.normSq_apply]
    simp
    nlinarith

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} (hS : S.Γ ≤ orientationPreserving)
include hS

/-- **The canonical cells cover hyperbolic space.** -/
theorem exists_mem_convexHull_canonicalCell (hg : S.IsEqualVolumeSystem g) (hk : 0 < k)
    {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 < 1) :
    ∃ P, S.IsCanonicalCell g P ∧ u ∈ convexHull ℝ (kleinPoint '' P) := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hg
  obtain ⟨x, hx, s, c, hs, hc, he⟩ := exists_isVertex_combination (S := cuspSites (hΓ := hS) hk h)
    (ofKlein_mem_future hu)
  refine ⟨_, (isCanonicalCell_iff_exists_isVertex (hΓ := hS) h hk hg _).2 ⟨x, hx, rfl⟩, ?_⟩
  have he' : ∑ v ∈ s, c v • v.vec = ofKlein u := he
  rw [← klein_ofKlein u, ← he']
  refine convexHull_mono (image_mono (image_mono hs))
    (klein_combination_mem_convexHull s c hc fun h0 => ?_)
  have := height_ofKlein u
  rw [← he', h0, map_zero] at this
  exact zero_ne_one this

/-- **Two canonical cells meet in the convex hull of their common vertices.** -/
theorem convexHull_canonicalCell_inter {P Q : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P)
    (hQ : S.IsCanonicalCell g Q) :
    convexHull ℝ (kleinPoint '' P) ∩ convexHull ℝ (kleinPoint '' Q) =
      convexHull ℝ (kleinPoint '' (P ∩ Q)) := by
  classical
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  have hk := pos_of_isCanonicalCell hP
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
  obtain ⟨y, hy, rfl⟩ := exists_eq_cellPoints hS hQ h hk
  refine subset_antisymm ?_ (subset_inter (convexHull_mono (image_mono inter_subset_left))
    (convexHull_mono (image_mono inter_subset_right)))
  rintro u ⟨hux, huy⟩
  rw [cellPoints, ← hx.1.finite_contact.coe_toFinset] at hux
  rw [cellPoints, ← hy.1.finite_contact.coe_toFinset] at huy
  obtain ⟨c, hc, he⟩ := exists_combination_of_mem_convexHull _ hux
  obtain ⟨c', hc', he'⟩ := exists_combination_of_mem_convexHull _ huy
  have hzero := hx.eq_zero_of_combination_eq hy.1
    (fun _ ha => hx.1.finite_contact.mem_toFinset.1 ha)
    (fun _ ha => hy.1.finite_contact.mem_toFinset.1 ha) hc hc' (he.trans he'.symm)
  set t := hy.1.finite_contact.toFinset.filter fun v => v ∈ contact (cuspSites (hΓ := hS) hk h) x
  have ht : ∑ v ∈ t, c' v • v.vec = ofKlein u := by
    rw [← he']
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvt => ?_
    rw [hzero v hv fun hvx => hvt (Finset.mem_filter.2 ⟨hv, hvx⟩), zero_smul]
  rw [← klein_ofKlein u, ← ht]
  refine convexHull_mono (image_mono ?_) (klein_combination_mem_convexHull t c'
    (fun v hv => hc' v (Finset.mem_filter.1 hv).1) fun h0 => ?_)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hvy, hvx⟩ := Finset.mem_filter.1 hv
    exact ⟨mem_image_of_mem _ hvx, mem_image_of_mem _ (hy.1.finite_contact.mem_toFinset.1 hvy)⟩
  · have := height_ofKlein u
    rw [← ht, h0, map_zero] at this
    exact zero_ne_one this

/-- Different canonical cells have disjoint interiors. -/
theorem disjoint_interior_canonicalCell {P Q : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P)
    (hQ : S.IsCanonicalCell g Q) (hne : P ≠ Q) :
    Disjoint (interior (convexHull ℝ (kleinPoint '' P)))
      (interior (convexHull ℝ (kleinPoint '' Q))) := by
  obtain ⟨f, -, -, hf, p, -, hp⟩ := exists_separating_canonicalCell hS hP hQ hne
  rw [disjoint_iff_inter_eq_empty, ← interior_inter, convexHull_canonicalCell_inter hS hP hQ,
    ← not_nonempty_iff_eq_empty, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  intro htop
  have hle : affineSpan ℝ (kleinPoint '' (P ∩ Q)) ≤
      (affineSpan ℝ {(0 : ℝ)}).comap f := affineSpan_le.2 fun _ ⟨q, hq, he⟩ => by
    rw [← hf] at hq
    rw [← he]
    exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).2 hq.2
  exact hp.ne' ((AffineSubspace.mem_affineSpan_singleton ℝ ℝ).1
    (hle (htop.symm ▸ AffineSubspace.mem_top ℝ _ (kleinPoint p))))

/-- **Up to the group of the structure there are finitely many canonical cells.** -/
theorem exists_finite_canonicalCell_orbits (hg : S.IsEqualVolumeSystem g) :
    ∃ C : Set (Set (OnePoint ℂ)), C.Finite ∧ ∀ P, S.IsCanonicalCell g P →
      ∃ Q ∈ C, ∃ A, moebius A ∈ S.Γ ∧ moebiusAtInfinity A '' P = Q := by
  classical
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hg
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨∅, finite_empty, fun P hP => absurd (pos_of_isCanonicalCell hP) (lt_irrefl 0)⟩
  obtain ⟨F, hF⟩ := exists_finset_forall_vertex (cuspSiteAction (hΓ := hS) hk h)
  refine ⟨_, (F.finite_toSet.image (cuspPoint hS g)).finite_subsets, fun P hP => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
  obtain ⟨γ, hγ⟩ := hF x hx
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hS γ.2)
  refine ⟨_, ?_, A, hA.symm ▸ γ.2, rfl⟩
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨γ • v, hγ (smul_mem_smul_set hv), cuspPoint_smul hA v⟩

/-- **The canonical cells divide the manifold into finitely many ideal polyhedra.** They cover
hyperbolic space, two of them meet in the hull of their common vertices and have disjoint interiors,
and the group of the structure has finitely many orbits of cells. -/
theorem isCanonicalCell_decomposition (hg : S.IsEqualVolumeSystem g) (hk : 0 < k) :
    (∀ u : Fin 3 → ℝ, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 < 1 →
      ∃ P, S.IsCanonicalCell g P ∧ u ∈ convexHull ℝ (kleinPoint '' P)) ∧
    (∀ P Q, S.IsCanonicalCell g P → S.IsCanonicalCell g Q → P ≠ Q →
      convexHull ℝ (kleinPoint '' P) ∩ convexHull ℝ (kleinPoint '' Q) =
          convexHull ℝ (kleinPoint '' (P ∩ Q)) ∧
        Disjoint (interior (convexHull ℝ (kleinPoint '' P)))
          (interior (convexHull ℝ (kleinPoint '' Q)))) ∧
    ∃ C : Set (Set (OnePoint ℂ)), C.Finite ∧ ∀ P, S.IsCanonicalCell g P →
      ∃ Q ∈ C, ∃ A, moebius A ∈ S.Γ ∧ moebiusAtInfinity A '' P = Q :=
  ⟨fun _ hu => exists_mem_convexHull_canonicalCell hS hg hk hu, fun _ _ hP hQ hne =>
    ⟨convexHull_canonicalCell_inter hS hP hQ, disjoint_interior_canonicalCell hS hP hQ hne⟩,
    exists_finite_canonicalCell_orbits hS hg⟩

end SpineCalculus.EpsteinPenner
