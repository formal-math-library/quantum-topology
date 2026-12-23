/-
Two ideal triangulations of a surface have the same combinatorial type exactly when their dual
marked fat graphs are isomorphic.
-/
import Canon.Lemmas.QuantumTeichmuller.TriangulationTypes

/-!
# The dual fat graph of an ideal triangulation

The fat graph dual to an ideal triangulation of a surface has a vertex in every triangle and an edge
across every edge of the triangulation.  So the ends of its edges are the sides of the triangles, in
the cyclic order around each triangle, and the numbers of the edges of the triangulation are those
of the edges of the graph.  The objects of the modular groupoid are the isomorphism classes of these
marked fat graphs.

## Main results

* `FareySet.IdealTriangulation.exists_isCornerMap`: every triangulation has a dual marked fat graph.
* `FareySet.IdealTriangulation.modularClass_eq_iff_exists_equiv_ends`: two triangulations have the
  same combinatorial type exactly when their dual marked fat graphs are isomorphic.
-/

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Every ideal triangulation has a dual marked fat graph: the sides of its triangles, numbered, are
the ends of the edges of the graph, and `side v k` is the number of the edge with the end `(v, k)`
at the vertex `v`. -/
theorem exists_isCornerMap (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι) (π : C × C × C → Fin n × Fin 3),
      IsCornerMap G T.label side π := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4⟩ := T.hasCornerMap
  exact ⟨n, T₀.side, π, h1, h2, h3, h4⟩

variable {T T' : IdealTriangulation G p cusp ι} {n n' : ℕ} {side : Fin n → Fin 3 → ι}
  {side' : Fin n' → Fin 3 → ι} {π : C × C × C → Fin n × Fin 3} {π' : C × C × C → Fin n' × Fin 3}

/-- **The combinatorial types are the marked fat graphs.**  Two ideal triangulations have the same
type exactly when their dual marked fat graphs are isomorphic: a bijection of the ends of the edges
preserves the cyclic order at the vertices and the numbers of the edges. -/
theorem modularClass_eq_iff_exists_equiv_ends (h : IsCornerMap G T.label side π)
    (h' : IsCornerMap G T'.label side' π') :
    T.modularClass = T'.modularClass ↔ ∃ e : Fin n × Fin 3 ≃ Fin n' × Fin 3,
      (∀ c, e (c.1, c.2 + 1) = ((e c).1, (e c).2 + 1)) ∧
        ∀ c, side' (e c).1 (e c).2 = side c.1 c.2 := by
  rw [modularClass_eq_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    have hc : ∀ v x y : C, IsCorner T.label v x y ↔ IsCorner (φ • T).label
        ((φ : Equiv.Perm C) v) ((φ : Equiv.Perm C) x) ((φ : Equiv.Perm C) y) := fun v x y => by
      simp only [IsCorner, orderNormalizer.sbtw_apply_iff φ, ← Sym2.map_mk, smul_label_map]
    choose v x y hv hπ using h.surj
    let f : Fin n × Fin 3 → Fin n' × Fin 3 := fun c =>
      π' ((φ : Equiv.Perm C) (v c), (φ : Equiv.Perm C) (x c), (φ : Equiv.Perm C) (y c))
    have hf : ∀ a b c : C, IsCorner T.label a b c → f (π (a, b, c)) =
        π' ((φ : Equiv.Perm C) a, (φ : Equiv.Perm C) b, (φ : Equiv.Perm C) c) := by
      intro a b c habc
      obtain ⟨g, hg⟩ := (h.eq_iff _ _ _ _ _ _ (hv _) habc).1 (hπ (π (a, b, c)))
      obtain ⟨g', hg'⟩ := φ.2.2.1 g
      refine (h'.eq_iff _ _ _ _ _ _ ((hc _ _ _).1 (hv _)) ((hc _ _ _).1 habc)).2 ⟨g', ?_⟩
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg ⊢
      rw [← hg', ← hg', ← hg', hg.1, hg.2.1, hg.2.2]
      exact ⟨rfl, rfl, rfl⟩
    have hinj : Function.Injective f := fun c d hcd => by
      obtain ⟨g', hg'⟩ := (h'.eq_iff _ _ _ _ _ _ ((hc _ _ _).1 (hv _)) ((hc _ _ _).1 (hv _))).1 hcd
      obtain ⟨g, hg⟩ := φ.2.2.2 g'
      rw [← hπ c, ← hπ d]
      refine (h.eq_iff _ _ _ _ _ _ (hv _) (hv _)).2 ⟨g, ?_⟩
      simp only [Prod.smul_mk, Prod.mk.injEq, ← hg, EmbeddingLike.apply_eq_iff_eq] at hg' ⊢
      exact hg'
    have hsurj : Function.Surjective f := fun d => by
      obtain ⟨a, b, c, habc, rfl⟩ := h'.surj d
      obtain ⟨a, rfl⟩ := (φ : Equiv.Perm C).surjective a
      obtain ⟨b, rfl⟩ := (φ : Equiv.Perm C).surjective b
      obtain ⟨c, rfl⟩ := (φ : Equiv.Perm C).surjective c
      exact ⟨π (a, b, c), hf a b c ((hc a b c).2 habc)⟩
    refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun c => ?_, fun c => Option.some.inj ?_⟩
    · have hr := h.rotate _ _ _ (hv c)
      rw [hπ] at hr
      exact (congrArg f hr.symm).trans ((hf _ _ _ ((hv c).rotate)).trans
        (h'.rotate _ _ _ ((hc _ _ _).1 (hv c))))
    · have h1 := h.label_eq _ _ _ (hv c)
      rw [hπ] at h1
      refine (h'.label_eq _ _ _ ((hc _ _ _).1 (hv c))).symm.trans (Eq.trans ?_ h1)
      rw [← Sym2.map_mk, smul_label_map]
  · rintro ⟨e, he, hs⟩
    refine T.exists_smul_eq_of_isCornerMap T' (side := side') (π := e ∘ π) ⟨fun v x y hv => ?_,
      fun v x y hv => ?_, fun c => ?_, fun v x y v' x' y' hv hv' => ?_⟩ h'
    · rw [h.label_eq v x y hv, Function.comp_apply, hs]
    · rw [Function.comp_apply, h.rotate v x y hv, he]
      rfl
    · obtain ⟨v, x, y, hv, hc⟩ := h.surj (e.symm c)
      exact ⟨v, x, y, hv, by rw [Function.comp_apply, hc, e.apply_symm_apply]⟩
    · exact e.apply_eq_iff_eq.trans (h.eq_iff v x y v' x' y' hv hv')

end FareySet.IdealTriangulation
