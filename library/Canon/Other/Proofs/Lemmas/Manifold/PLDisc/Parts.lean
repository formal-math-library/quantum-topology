import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Cut

/-!
# Refinements that refine each part of a surface

An embedded surface can be cut by given hulls so that in each of its subsurfaces the new
triangles make a refinement of it.

## Main definitions

* `Canon.PLDisc.surfacePart`: the triangles that lie in triangles of a given set.

## Main results

* `Canon.PLDisc.exists_isSurfaceRefinement_parts`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {T S A : Finset (Finset E)}

open Classical in
/-- The triangles of `S` in triangles of `A`. -/
def surfacePart (S A : Finset (Finset E)) : Finset (Finset E) :=
  S.filter fun s => ∃ t ∈ A, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)

omit [DecidableEq E] in
/-- The membership in a part. -/
theorem mem_surfacePart {s : Finset E} : s ∈ surfacePart S A ↔
    s ∈ S ∧ ∃ t ∈ A, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  simp [surfacePart]

omit [DecidableEq E] in
/-- A part is among the triangles. -/
theorem surfacePart_subset : surfacePart S A ⊆ S := fun _ hs => (mem_surfacePart.1 hs).1

/-- A triangle lies in one of embedded triangles only. -/
theorem IsEmbedded.eq_of_hull_subset (hT : IsEmbedded T id) {s t u : Finset E} (ht : t ∈ T)
    (hu : u ∈ T) (hs : AffineIndependent ℝ ((↑) : s → E)) (hs3 : s.card = 3)
    (hst : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E))
    (hsu : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E)) : t = u := by
  classical
  have hsub : (s : Set E) ⊆ affineSpan ℝ ((t ∩ u : Finset E) : Set E) := fun v hv =>
    convexHull_subset_affineSpan _ (by
      simpa using hT.convexHull_inter t ht u hu
        ⟨by simpa using hst (subset_convexHull ℝ _ hv), by simpa using hsu (subset_convexHull ℝ _ hv)⟩)
  have h3 := hs.card_le_card_of_subset_affineSpan hsub
  have htu : t ∩ u = t := eq_of_subset_of_card_le inter_subset_left (by
    rw [hT.card_eq t ht]; omega)
  exact eq_of_subset_of_card_le (htu ▸ inter_subset_right) (by rw [hT.card_eq t ht, hT.card_eq u hu])

/-- The part of a surface in a subsurface is the subsurface. -/
theorem surfacePart_self (hT : IsEmbedded T id) (hA : A ⊆ T) : surfacePart T A = A := by
  ext s
  refine mem_surfacePart.trans ⟨fun ⟨hs, t, ht, hst⟩ => ?_, fun hs => ⟨hA hs, s, hs, subset_rfl⟩⟩
  exact hT.eq_of_hull_subset hs (hA ht) (by simpa using hT.affineIndependent s hs)
    (hT.card_eq s hs) subset_rfl hst ▸ ht

/-- Splitting keeps a part refining. -/
theorem IsSurfaceRefinement.part_splitEdge (hT : IsEmbedded T id) (hS : IsSurfaceRefinement S T)
    (hA : A ⊆ T) {a b : E} (he : ({a, b} : Finset E) ∈ edges S) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (h : IsSurfaceRefinement (surfacePart S A) A) :
    IsSurfaceRefinement
      (surfacePart (TriangleSurface.splitEdge S a b ((1 - θ) • a + θ • b)) A) A := by
  classical
  obtain ⟨hs, hS'⟩ := hS.splitEdge he hθ
  set w := (1 - θ) • a + θ • b
  -- a triangle of a part comes from one of the part
  have hpart : ∀ t ∈ S, ∀ s ∈ TriangleSurface.splitEdge S a b w,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) →
      ((∃ u ∈ A, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E)) ↔
        t ∈ surfacePart S A) := by
    intro t ht s hs' hst
    refine ⟨fun ⟨u, hu, hsu⟩ => ?_, fun htp => ?_⟩
    · obtain ⟨v, hv, htv⟩ := hS.exists_superset t ht
      obtain rfl := hT.eq_of_hull_subset hv (hA hu)
        (by simpa using hS'.isEmbedded.affineIndependent s hs') (hS'.isEmbedded.card_eq s hs')
        (hst.trans htv) hsu
      exact mem_surfacePart.2 ⟨ht, v, hu, htv⟩
    · obtain ⟨-, u, hu, htu⟩ := mem_surfacePart.1 htp
      exact ⟨u, hu, hst.trans htu⟩
  have hwab : w ∈ segment ℝ a b :=
    ⟨1 - θ, θ, (sub_pos.2 hθ.2).le, hθ.1.le, sub_add_cancel 1 θ, rfl⟩
  have hchild : ∀ {t s : Finset E}, a ∈ t → b ∈ t →
      (s = insert w (t.erase a) ∨ s = insert w (t.erase b)) →
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := fun {t s} ha hb h => by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rcases h with rfl | rfl <;>
    · rw [coe_insert, Set.insert_subset_iff]
      exact ⟨segment_subset_convexHull (mem_coe.2 ha) (mem_coe.2 hb) hwab,
        (coe_subset.2 (erase_subset _ _)).trans (subset_convexHull ℝ _)⟩
  have hmem : ∀ s, s ∈ surfacePart (TriangleSurface.splitEdge S a b w) A ↔
      s ∈ TriangleSurface.splitEdge (surfacePart S A) a b w := by
    intro s
    rw [mem_surfacePart, mem_splitEdge, mem_splitEdge]
    constructor
    · rintro ⟨⟨t, ht, h'⟩, hu⟩
      refine ⟨t, (hpart t ht s (mem_splitEdge.2 ⟨t, ht, h'⟩) ?_).1 hu, h'⟩
      rcases h' with ⟨-, rfl⟩ | ⟨ha, hb, h''⟩
      exacts [subset_rfl, hchild ha hb h'']
    · rintro ⟨t, ht, h'⟩
      refine ⟨⟨t, surfacePart_subset ht, h'⟩,
        (hpart t (surfacePart_subset ht) s (mem_splitEdge.2 ⟨t, surfacePart_subset ht, h'⟩) ?_).2
          ht⟩
      rcases h' with ⟨-, rfl⟩ | ⟨ha, hb, h''⟩
      exacts [subset_rfl, hchild ha hb h'']
  rw [show surfacePart (TriangleSurface.splitEdge S a b w) A =
    TriangleSurface.splitEdge (surfacePart S A) a b w from Finset.ext hmem]
  by_cases hab : ({a, b} : Finset E) ∈ edges (surfacePart S A)
  · exact (h.splitEdge hab hθ).2
  -- no triangle of the part has the edge
  suffices TriangleSurface.splitEdge (surfacePart S A) a b w = surfacePart S A by rwa [this]
  have hne : ∀ t ∈ surfacePart S A, ¬(a ∈ t ∧ b ∈ t) := fun t ht hab' =>
    hab (mem_edges.2 ⟨(mem_edges.1 he).1, t, ht, by simp [insert_subset_iff, hab']⟩)
  ext s
  refine mem_splitEdge.trans ⟨?_, fun hs => ⟨s, hs, .inl ⟨hne s hs, rfl⟩⟩⟩
  rintro ⟨t, ht, ⟨-, rfl⟩ | ⟨ha, hb, -⟩⟩
  exacts [ht, absurd ⟨ha, hb⟩ (hne t ht)]

/-- **Refining with parts.** An embedded surface can be refined so that each triangle meets
finitely many given hulls in the hull of some of its vertices and each subsurface is refined by
the triangles in it. -/
theorem exists_isSurfaceRefinement_parts (h : IsEmbedded T id) (hT : IsSurface T)
    {U : Set (Finset E)} (hU : U.Finite) :
    ∃ S, IsSurfaceRefinement S T ∧
      (∀ A ⊆ T, IsSurface A → IsSurfaceRefinement (surfacePart S A) A) ∧
      ∀ s ∈ S, ∀ u ∈ U, ∀ W, IsWeight s W → ∑ v ∈ s, W v • v ∈ convexHull ℝ (u : Set E) →
        ∀ v, 0 < W v → v ∈ convexHull ℝ (u : Set E) := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hU
  obtain ⟨S, hS, hparts, huncut⟩ := exists_isSurfaceRefinement_uncut_of_split h hT L
    (P := fun S => ∀ A ⊆ T, IsSurface A → IsSurfaceRefinement (surfacePart S A) A)
    (fun A hA hAs => by
      rw [surfacePart_self h hA]
      exact .refl ⟨fun t ht => h.card_eq t (hA ht), fun t ht => h.affineIndependent t (hA ht),
        fun s hs t ht => h.convexHull_inter s (hA hs) t (hA ht)⟩ hAs)
    fun S a b θ hS he hθ hP A hA hAs => hS.part_splitEdge h hA he hθ (hP A hA hAs)
  exact ⟨S, hS, hparts, fun s hs u hu W hW hz v hv =>
    mem_of_weight_of_uncut huncut (hL u hu) hs hW hz hv⟩

end Canon.PLDisc
