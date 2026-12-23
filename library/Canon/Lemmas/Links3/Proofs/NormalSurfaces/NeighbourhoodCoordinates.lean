/-
The coordinates of the boundary of a neighbourhood of a set of edges.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Failure
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Published3.NormalSurface.SubcomplexLink

/-!
# Neighbourhoods of a set of edges

The proof that a connected gluing can be closed up looks at a set of edges of a triangulation that
contains the third edge of a triangle together with the other two. In every tetrahedron the edges
join the corners in clusters, and there is a normal disc around each of them. These are the normal
coordinates of the link of the subcomplex of the vertices and of the simplices whose edges are in
the set.

## Main results

* `Published3.Links.NeighbourhoodCoordinates.neighbourhoodCoordinates_eq`
-/

open NormalSurfaces

namespace Published3.Links.NeighbourhoodCoordinates

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {K : Set g.EndPair}

/-- The union of the simplices all of whose edges are in the set `K`, with all the vertices. -/
def edgeSpan (g : TetrahedralGluing (Fin n)) (K : Set g.EndPair) : Set g.space :=
  ⋃ (t : Fin n) (F : Finset (Fin 4))
    (_ : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → g.endPair (t, i, j) ∈ K), g.simplexSet t F

/-- The corners at which a point has a positive coordinate are joined, in every tetrahedron that
contains the point. -/
private theorem cornerRelation_of_mk_eq {s t : Fin n} {z y : stdSimplex ℝ (Fin 4)}
    (e : (Quot.mk g.Glued ⟨s, z⟩ : g.space) = Quot.mk g.Glued ⟨t, y⟩)
    (h : ∀ i j, (z : Fin 4 → ℝ) i ≠ 0 → (z : Fin 4 → ℝ) j ≠ 0 → cornerRelation g K s i j = true) :
    ∀ i j, (y : Fin 4 → ℝ) i ≠ 0 → (y : Fin 4 → ℝ) j ≠ 0 → cornerRelation g K t i j = true := by
  refine TetrahedralGluing.mem_of_mk_eq (S := {p : Σ _ : Fin n, stdSimplex ℝ (Fin 4) |
    ∀ i j, (p.2 : Fin 4 → ℝ) i ≠ 0 → (p.2 : Fin 4 → ℝ) j ≠ 0 →
      cornerRelation g K p.1 i j = true}) ?_ (p := ⟨s, z⟩) h e
  rintro p hp ⟨q, w⟩ ⟨a, ha, rfl, hw⟩ i j hi hj
  obtain ⟨i, rfl⟩ := (g.vertexMap (p.1, a)).surjective i
  obtain ⟨j, rfl⟩ := (g.vertexMap (p.1, a)).surjective j
  rw [hw] at hi hj
  have hai : a ≠ i := fun h => hi (h ▸ ha)
  have haj : a ≠ j := fun h => hj (h ▸ ha)
  refine cornerRelation_iff.2 ((cornerRelation_iff.1 (hp i j hi hj)).imp (congrArg _) fun h => ?_)
  rwa [g.endPair_map hai haj]

/-- An edge of a tetrahedron lies in the subcomplex if and only if it is in the set. -/
theorem simplexSet_subset_edgeSpan (hE : ∀ t, IsClusterRelation (cornerRelation g K t)) {t : Fin n}
    {i j : Fin 4} : g.simplexSet t {i, j} ⊆ edgeSpan g K ↔ cornerRelation g K t i j = true := by
  constructor
  · intro h
    rcases eq_or_ne i j with rfl | hij
    · exact (hE t).refl i
    let y : stdSimplex ℝ (Fin 4) := ⟨midpoint ℝ (Pi.single i 1) (Pi.single j 1),
      (convex_stdSimplex ℝ _).midpoint_mem (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j)⟩
    have hy : ∀ k, (y : Fin 4 → ℝ) k = (2 : ℝ)⁻¹ * ((Pi.single i 1 : Fin 4 → ℝ) k +
        (Pi.single j 1 : Fin 4 → ℝ) k) := fun k => by
      change midpoint ℝ (Pi.single i 1 : Fin 4 → ℝ) (Pi.single j 1) k = _
      rw [midpoint_eq_smul_add]
      simp
    have hmem : (Quot.mk g.Glued ⟨t, y⟩ : g.space) ∈ edgeSpan g K := h ⟨y, fun k hk => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hy, hk.1, hk.2], rfl⟩
    simp only [edgeSpan, Set.mem_iUnion] at hmem
    obtain ⟨s, F, hF, z, hz, e⟩ := hmem
    refine cornerRelation_of_mk_eq e (fun k l hk hl => ?_) i j (by simp [hy, hij])
      (by simp [hy, hij.symm])
    refine cornerRelation_iff.2 (or_iff_not_imp_left.2 (hF k ?_ l ?_))
    · exact not_not.1 fun h => hk (hz k h)
    · exact not_not.1 fun h => hl (hz l h)
  · intro h
    refine Set.subset_iUnion₂_of_subset t {i, j} (Set.subset_iUnion_of_subset ?_ subset_rfl)
    have h' := (hE t).symm i j ▸ h
    rw [cornerRelation_iff] at h h'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro k (rfl | rfl) l (rfl | rfl) hkl
    · exact absurd rfl hkl
    · exact h.resolve_left hkl
    · exact h'.resolve_left hkl
    · exact absurd rfl hkl

/-- **The coordinates are those of the link of the subcomplex** if the edges join the corners of
every tetrahedron in clusters. -/
theorem neighbourhoodCoordinates_eq (hE : ∀ t, IsClusterRelation (cornerRelation g K t)) :
    neighbourhoodCoordinates g K =
      NormalSurface.subcomplexLinkCoordinates g (edgeSpan g K) := by
  classical
  have hj : ∀ t a, NormalSurface.joinedCorners g (edgeSpan g K) t a =
      Finset.univ.filter fun b => cornerRelation g K t a b = true := fun t a => by
    have : IsTrans (Fin 4) fun i j => cornerRelation g K t i j = true := ⟨(hE t).trans⟩
    ext b
    simp only [NormalSurface.joinedCorners, simplexSet_subset_edgeSpan hE,
      Relation.transGen_eq_self, Finset.mem_filter, Finset.mem_univ, true_and]
  funext ⟨t, k⟩
  have hcl : ∀ P : Finset (Fin 4), P ≠ Finset.univ →
      (IsProperCluster (cornerRelation g K t) P = true ↔
        P ∈ Finset.univ.image (NormalSurface.joinedCorners g (edgeSpan g K) t)) := fun P hP => by
    rw [IsProperCluster, decide_eq_true_iff, and_iff_right hP]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hj]
    exact exists_congr fun a => eq_comm
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left l =>
    refine Eq.trans ?_ (Fin.append_left _ _ l).symm
    have h1 : discSide l ≠ Finset.univ := by revert l; decide
    have h2 : (discSide l)ᶜ ≠ Finset.univ := by revert l; decide
    have h3 : discSide l ≠ (discSide l)ᶜ := by revert l; decide
    change clusterVector (cornerRelation g K t) (l.castAdd 3) = _
    rw [clusterVector, dif_pos (by simp), Finset.filter_or, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun P _ h h' => h3 (h.symm.trans h')), Finset.filter_eq',
      Finset.filter_eq', apply_ite Finset.card, apply_ite Finset.card, Finset.card_singleton,
      Finset.card_singleton, Finset.card_empty]
    exact congrArg₂ _ (if_congr (hcl _ h1) rfl rfl) (if_congr (hcl _ h2) rfl rfl)
  | right l =>
    refine Eq.trans ?_ (Fin.append_right _ _ l).symm
    exact dif_neg (by simp)

end Published3.Links.NeighbourhoodCoordinates
