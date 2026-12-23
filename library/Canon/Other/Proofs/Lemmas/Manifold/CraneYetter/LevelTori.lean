import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.TriangleLink
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TorusFraming

/-!
# The solid tori in the level set of a combinatorial 4-manifold

One solid torus lies over each triangle, charted by a circle times a disc so that the first
coordinate is the meridional angle of a given ordering of the triangle. Only rim points lie in
the parts inside the 4-simplices, each of them in one at its triangle; with these parts the tori
cover the level set.

## Main results

* `Canon.CraneYetter.isCompact_preimage_simplexPiece`
* `Canon.CraneYetter.exists_levelTori`
-/

noncomputable section

namespace Canon.CraneYetter

open Set OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {c d : ℝ}

/-- The part of the level set inside a simplex is compact. -/
theorem isCompact_preimage_simplexPiece (f : Finset V) :
    IsCompact (Subtype.val ⁻¹' simplexPiece W.toAbstractSimplicialComplex c d f :
      Set (levelSet W.toAbstractSimplicialComplex c)) := by
  have hsub : simplexPiece W.toAbstractSimplicialComplex c d f ⊆
      levelSet W.toAbstractSimplicialComplex c := fun _ h => h.1
  rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  exact isCompact_simplexPiece c d f

/-- The tori over the triangles, charted by their meridional angles. -/
theorem exists_levelTori (hc : 0 < c) (hd : 0 < d) (hcd : c + 3 * d < 1)
    (p : W.Simplex 2 → Fin 3 → V) (hp : ∀ s, Finset.univ.image (p s) = s.vertices) :
    ∃ torus : W.Simplex 2 → Circle × ℂ → levelSet W.toAbstractSimplicialComplex c,
      (∀ s, Continuous (torus s)) ∧
      (∀ s s', ∀ x ∈ {x : Circle × ℂ | ‖x.2‖ ≤ 1}, ∀ y ∈ {x : Circle × ℂ | ‖x.2‖ ≤ 1},
        torus s x = torus s' y → s = s' ∧ x = y) ∧
      (∀ s x, ‖(x : Circle × ℂ).2‖ = 1 → ∃ t : W.Simplex 4,
        (torus s x).1 ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices) ∧
      (∀ s (t : W.Simplex 4) x, ‖(x : Circle × ℂ).2‖ ≤ 1 →
        (torus s x).1 ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices →
          ‖x.2‖ = 1 ∧ s.vertices ⊆ t.vertices) ∧
      (∀ s x, (torus s x).1 ∈ triangleTorus W.toAbstractSimplicialComplex c d s.vertices) ∧
      (∀ s x, meridian (p s) (torus s x).1 = x.1) ∧
      ∀ y : levelSet W.toAbstractSimplicialComplex c,
        (∃ t : W.Simplex 4, y.1 ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices) ∨
          ∃ s x, ‖(x : Circle × ℂ).2‖ ≤ 1 ∧ torus s x = y := by
  have hinj : ∀ s, Function.Injective (p s) := fun s a b hab => by
    have h : InjOn (p s) (Finset.univ : Finset (Fin 3)) := Finset.card_image_iff.1 (by
      rw [hp s, s.card_vertices, Finset.card_univ, Fintype.card_fin])
    exact h (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hV : ∀ s : W.Simplex 2, 4 ≤ Fintype.card V := fun s =>
    (Nat.le_succ 4).trans (W.five_le_card_of_mem_faces s.2.2)
  have hchart := fun s => exists_triangleTorusChart (K := W.toAbstractSimplicialComplex)
    (c := c) (d := d) (hinj s) (fun f hf _ => W.card_le_five hf)
    ((hp s).symm ▸ W.connected_linkGraph_triangle s)
    ((hp s).symm ▸ W.ncard_neighborSet_linkGraph_triangle s) (hV s) hc hd hcd
  choose σ hσc hσi hσr hσmem hrim hmer using hchart
  simp only [hp] at hσr hσmem
  refine ⟨fun s x => ⟨σ s x, (hσmem s x).1⟩, fun s => (hσc s).subtype_mk _,
    fun s s' x hx y hy h => ?_, fun s x hx => ?_, fun s t x hx ht => ?_, hσmem, hmer, fun y => ?_⟩
  · have hxy : σ s x = σ s' y := congrArg Subtype.val h
    have hss : s = s' := Simplex.eq_of_vertices_eq (by
      by_contra hne
      exact (disjoint_triangleTorus hd s.card_vertices s'.card_vertices hne).le_bot
        ⟨hσmem s x, hxy ▸ hσmem s' y⟩)
    subst hss
    exact ⟨rfl, hσi s hx hy hxy⟩
  · obtain ⟨t, -, ht⟩ := exists_simplexPiece_of_drop_eq W hd (hσmem s x)
      ((hrim s x hx.le).2 hx)
    exact ⟨t, ht⟩
  · exact ⟨(hrim s x hx).1 ((mem_simplexPiece_iff_drop_eq W t (hσmem s x)).1 ht).1,
      subset_of_mem_triangleTorus W hd (hσmem s x) ht⟩
  · have hy := (levelSet_eq_iUnion W (c := c) hd).le y.2
    simp only [mem_union, mem_iUnion] at hy
    refine hy.imp id fun ⟨s, hs⟩ => ?_
    obtain ⟨x, hx, he⟩ := (hσr s).ge hs
    exact ⟨s, x, hx, Subtype.ext he⟩

end Canon.CraneYetter

end
