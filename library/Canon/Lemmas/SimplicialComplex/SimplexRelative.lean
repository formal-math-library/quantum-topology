/-
The boundary of a simplex, and the orientations of a simplex relative to its boundary.
-/
import Canon.Lemmas.SimplicialComplex.BoundaryMap
import Canon.Lemmas.SimplicialComplex.RelativeOrientation
import Canon.Lemmas.SimplicialComplex.SphereOrientation

/-!
# The boundary of a simplex and of a sphere

The full simplex on `m + 1` vertices has the boundary of the simplex as its boundary in
dimension `m`, and the boundary of a simplex has no boundary.  For the standard realisations
and every total order of their vertices:

* `Geometry.SimplicialComplex.natCard_relBoundary_simplex`,
  `Geometry.SimplicialComplex.existsUnique_zsmul_fundamentalClass_simplex`: the `m`-simplex has
  exactly two orientations relative to its boundary, and the fundamental class of each
  generates the homology modulo the boundary in degree `m` freely;
* `Geometry.SimplicialComplex.boundary_abstractComplex_sphere`,
  `Geometry.SimplicialComplex.natCard_relBoundary_sphere`: the boundary of the `(q + 2)`-simplex
  has no boundary, and exactly two orientations relative to it.
-/

open Finset AlgebraicTopology CategoryTheory AbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- The boundary of the `(n + 1)`-simplex has no boundary in dimension `n`: each of its
`(n - 1)`-simplices is a face of two `n`-simplices. -/
theorem boundary_simplexSphere (n : ℕ) : (simplexSphere n).boundary n = ⊥ := by
  refine le_bot_iff.1 fun s hs => ?_
  obtain ⟨-, t, -, -, htc, u, -, huniq⟩ := hs
  have hcompl : tᶜ.card = 2 := by
    rw [card_compl, Fintype.card_fin, htc]
    omega
  obtain ⟨a, b, hab, hc⟩ := card_eq_two.1 hcompl
  have ha : a ∉ t := mem_compl.1 (hc ▸ mem_insert_self a _)
  have hb : b ∉ t := mem_compl.1 (hc ▸ mem_insert_of_mem (mem_singleton_self b))
  have key : ∀ x, x ∉ t → insert x t = u := fun x hx => huniq _
    ⟨And.intro (insert_nonempty x t) fun h => by
        have h' := congrArg card h
        rw [card_insert_of_notMem hx, htc, card_univ, Fintype.card_fin] at h'
        omega,
      subset_insert x t, by rw [card_insert_of_notMem hx, htc]⟩
  have hmem : a ∈ insert b t := by
    rw [key b hb, ← key a ha]
    exact mem_insert_self a t
  rcases mem_insert.1 hmem with h | h
  · exact hab h
  · exact ha h

/-- A set of vertices lies in the boundary of the full `m`-simplex in dimension `m` exactly
when it is a proper face: nonempty and not the set of all vertices. -/
theorem mem_boundary_top_iff (m : ℕ) (s : Finset (Fin (m + 1))) :
    s ∈ (⊤ : AbstractSimplicialComplex (Fin (m + 1))).boundary m ↔
      s.Nonempty ∧ s ≠ univ := by
  constructor
  · rintro ⟨hs, t, -, hst, htc, -⟩
    refine ⟨hs, fun h => ?_⟩
    have h1 := card_le_card hst
    rw [h, card_univ, Fintype.card_fin, htc] at h1
    omega
  · rintro ⟨hne, hnu⟩
    obtain ⟨a, ha⟩ : ∃ a, a ∉ s := by
      by_contra hcon
      exact hnu (eq_univ_iff_forall.2 fun a => by_contra fun ha => hcon ⟨a, ha⟩)
    have hst : s ⊆ univ.erase a := fun x hx =>
      mem_erase.2 ⟨fun hxa => ha (hxa ▸ hx), mem_univ x⟩
    refine ⟨hne, univ.erase a, hne.mono hst, hst,
      by rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, Nat.add_sub_cancel],
      univ, ⟨univ_nonempty, subset_univ _, by rw [card_univ, Fintype.card_fin]⟩,
      fun u hu => (card_eq_iff_eq_univ u).1 (by rw [hu.2.2, Fintype.card_fin])⟩

/-- The full `m`-simplex has exactly one `m`-simplex. -/
@[instance_reducible]
noncomputable def uniqueSimplexTop (m : ℕ) :
    Unique ((⊤ : AbstractSimplicialComplex (Fin (m + 1))).Simplex m) where
  default := ⟨univ, univ_nonempty, by rw [card_univ, Fintype.card_fin]⟩
  uniq s := Simplex.ext ((card_eq_iff_eq_univ _).1 (by rw [s.card_eq, Fintype.card_fin]))

/-- The full `m`-simplex has no `(m + 1)`-simplex. -/
theorem isEmpty_simplex_top_succ (m : ℕ) :
    IsEmpty ((⊤ : AbstractSimplicialComplex (Fin (m + 1))).Simplex (m + 1)) :=
  ⟨fun s => by
    have h := card_le_univ s.vertices
    rw [s.card_eq, Fintype.card_fin] at h
    omega⟩

end AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

open CycleOrientation

section Simplex

variable (m : ℕ)

/-- A set of vertices of the standard `m`-simplex lies in its boundary in dimension `m`
exactly when it is a face of the standard realisation of the complex of the proper faces. -/
theorem mem_boundary_abstractComplex_simplex_iff (Q : PreAbstractSimplicialComplex (Fin (m + 1)))
    (hQ : ∀ s : Finset (Fin (m + 1)), s ∈ Q ↔ s.Nonempty ∧ s ≠ univ)
    (s : Finset (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex).vertices) :
    s ∈ (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
        (Fin (m + 1))).toPreAbstractSimplicialComplex).abstractComplex.boundary m ↔
      s.map (Function.Embedding.subtype _) ∈ (onFinsupp (𝕜 := ℝ) Q).faces := by
  set e := onFinsuppVertexEquiv (⊤ : AbstractSimplicialComplex (Fin (m + 1)))
  have hid : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ :=
    Function.Embedding.ext fun x => e.apply_symm_apply x
  have hs : (s.map e.symm.toEmbedding).map e.toEmbedding = s := by
    rw [map_map, hid, map_refl]
  have key : s.map (Function.Embedding.subtype _) =
      (s.map e.symm.toEmbedding).image fun i => Finsupp.single i (1 : ℝ) := by
    conv_lhs => rw [← hs]
    rw [map_map, map_eq_image]
    exact image_congr fun i _ => rfl
  rw [key, image_single_mem_faces_onFinsupp]
  refine Iff.trans ?_ (hQ _).symm
  rw [← mem_boundary_top_iff, mem_boundary_iff_map_mem e (mem_iff_map_onFinsuppVertexEquiv_mem _) m,
    hs]

/-- The standard `m`-simplex has exactly one `m`-simplex. -/
@[instance_reducible]
noncomputable def uniqueSimplexAbstractComplexSimplex :
    Unique ((onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex).abstractComplex.Simplex m) :=
  @Equiv.unique _ _ (uniqueSimplexTop m)
    (Simplex.mapEquiv (onFinsuppVertexEquiv _) (mem_iff_map_onFinsuppVertexEquiv_mem _) m).symm

/-- The standard `m`-simplex has no `(m + 1)`-simplex. -/
theorem isEmpty_simplex_abstractComplex_simplex_succ :
    IsEmpty ((onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex).abstractComplex.Simplex (m + 1)) :=
  @Equiv.isEmpty _ _
    (Simplex.mapEquiv (onFinsuppVertexEquiv _) (mem_iff_map_onFinsuppVertexEquiv_mem _)
      (m + 1)).symm (isEmpty_simplex_top_succ m)

/-- Every `(m - 1)`-simplex of the standard `m`-simplex lies in its boundary. -/
theorem vertices_mem_boundary_abstractComplex_simplex (hm : m ≠ 0)
    (t : (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex).abstractComplex.Simplex (m - 1)) :
    t.vertices ∈ (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex).abstractComplex.boundary m := by
  set e := Simplex.mapEquiv (onFinsuppVertexEquiv (⊤ : AbstractSimplicialComplex (Fin (m + 1))))
    (mem_iff_map_onFinsuppVertexEquiv_mem _) (m - 1)
  have ht : t.vertices = ((e.symm t).vertices).map (onFinsuppVertexEquiv _).toEmbedding :=
    congrArg Simplex.vertices (e.apply_symm_apply t).symm
  rw [ht, ← mem_boundary_iff_map_mem _ (mem_iff_map_onFinsuppVertexEquiv_mem _),
    mem_boundary_top_iff]
  refine ⟨(e.symm t).mem, fun h => ?_⟩
  have hc := (e.symm t).card_eq
  rw [h, card_univ, Fintype.card_fin] at hc
  omega

variable [LinearOrder (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
  (Fin (m + 1))).toPreAbstractSimplicialComplex).vertices]

/-- The standard `m`-simplex has exactly two orientations relative to its boundary, for every
order of its vertices. -/
theorem natCard_relBoundary_simplex :
    Nat.card (RelBoundary (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex) m) = 2 :=
  @RelBoundary.natCard_eq_two _ _ _ _ _ m (finite_faces_onFinsupp _)
    (vertices_mem_boundary_abstractComplex_simplex m) (uniqueSimplexAbstractComplexSimplex m)

/-- The fundamental class of an orientation of the standard `m`-simplex relative to its
boundary generates the homology modulo the boundary in degree `m` freely: every class is a
unique integer multiple of it. -/
theorem existsUnique_zsmul_fundamentalClass_simplex
    (o : RelBoundary (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex) m)
    (z : ((onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (m + 1))).toPreAbstractSimplicialComplex).abstractComplex.relativeChainComplex
        m).homology m) :
    ∃! k : ℤ, z = k • o.fundamentalClass :=
  @RelBoundary.existsUnique_zsmul_fundamentalClass _ _ _ _ _ m
    (uniqueSimplexAbstractComplexSimplex m) (isEmpty_simplex_abstractComplex_simplex_succ m) o z

end Simplex

section Sphere

/-- The boundary of the standard `(n + 1)`-simplex has no boundary in dimension `n`. -/
theorem boundary_abstractComplex_sphere (n : ℕ) :
    (onFinsupp (𝕜 := ℝ)
      (simplexSphere n).toPreAbstractSimplicialComplex).abstractComplex.boundary n = ⊥ :=
  boundary_eq_bot_of_equiv (onFinsuppVertexEquiv _) (mem_iff_map_onFinsuppVertexEquiv_mem _)
    (boundary_simplexSphere n)

/-- The boundary of the standard `(q + 2)`-simplex has exactly two orientations relative to its
boundary, which is empty, for every order of its vertices. -/
theorem natCard_relBoundary_sphere (q : ℕ)
    [LinearOrder (onFinsupp (𝕜 := ℝ)
      (simplexSphere (q + 1)).toPreAbstractSimplicialComplex).vertices] :
    Nat.card (RelBoundary (onFinsupp (𝕜 := ℝ)
      (simplexSphere (q + 1)).toPreAbstractSimplicialComplex) (q + 1)) = 2 := by
  rw [← Nat.card_congr (relBoundaryEquiv (boundary_abstractComplex_sphere (q + 1))),
    natCard_cycleOrientation_sphere]

end Sphere

end Geometry.SimplicialComplex
