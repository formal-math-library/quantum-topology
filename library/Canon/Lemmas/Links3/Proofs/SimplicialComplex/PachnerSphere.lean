/-
Links and spheres of complexes given by their faces and the empty set.
-/
import Canon.Topology.PiecewiseLinear.Triangulated.Proofs

/-!
# Complexes with the empty face: links and spheres

The proof of Pachner's theorem handles a finite complex as the set of its faces together with the
empty set (`Pachner.augment K`, a `Pachner.IsFiniteComplex`).

## Main results

* `Published3.Links.isFiniteComplex_iff`: the sets that occur are those of the finite abstract
  complexes.
* `Published3.Links.mem_pachnerLink_iff`, `Published3.Links.augment_link_eq_iff`: the links
  `Pachner.link` and `PreAbstractSimplicialComplex.link` have the same nonempty sets, and the first
  has the empty set as well exactly at a face or at the empty set.
* `Published3.Links.isSphere_succ_iff`: over infinitely many possible vertices, the complexes with
  `Pachner.IsSphere (m + 1)` are the combinatorial `m`-spheres.
* `Published3.Links.isSphere_zero_iff`: `Pachner.IsSphere 0` holds of the complex without faces
  alone, the boundary of a point.
-/

open PreAbstractSimplicialComplex Geometry.SimplicialComplex

namespace Published3.Links

variable {V : Type*} [DecidableEq V]

/-- A set of finite sets is a finite complex in the sense of the proof of Pachner's theorem
exactly when it consists of the faces of a finite abstract complex and of the empty set. -/
theorem isFiniteComplex_iff {L : Set (Finset V)} :
    Pachner.IsFiniteComplex L ↔
      ∃ K : PreAbstractSimplicialComplex V, K.faces.Finite ∧ Pachner.augment K = L := by
  refine ⟨fun h => ⟨⟨{t | t ∈ L ∧ t.Nonempty}, fun t ht => ⟨ht.2, fun u hut hu =>
    ⟨h.mem_of_subset ht.1 hut, hu⟩⟩⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨U, hU⟩ := h.bounded
    exact U.powerset.finite_toSet.subset fun t ht => Finset.mem_powerset.2 (hU t ht.1)
  · ext t
    rw [Pachner.mem_augment]
    obtain rfl | ht := t.eq_empty_or_nonempty
    · exact iff_of_true (Or.inl rfl) h.empty_mem
    · exact (or_iff_right ht.ne_empty).trans (and_iff_left ht)
  · rintro ⟨K, hK, rfl⟩
    exact Pachner.isFiniteComplex_augment hK

/-! ### Links -/

/-- The nonempty sets in the link of `s`, taken with the empty face, are the faces of the link of
`s` in the abstract complex. This holds for every finite set `s`. -/
theorem mem_pachnerLink_iff (K : PreAbstractSimplicialComplex V) (s : Finset V) {t : Finset V}
    (ht : t.Nonempty) : t ∈ Pachner.link (Pachner.augment K) s ↔ t ∈ (K.link s).faces := by
  rw [Pachner.mem_link, Pachner.mem_augment_iff_of_nonempty (ht.mono Finset.subset_union_right),
    disjoint_comm, Finset.union_comm]
  exact (and_iff_right ht).symm

/-- The link of `s`, taken with the empty face, is the link in the abstract complex together with
the empty set exactly when `s` is a face or empty; otherwise it is empty. -/
theorem augment_link_eq_iff (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    Pachner.augment (K.link s) = Pachner.link (Pachner.augment K) s ↔ s ∈ Pachner.augment K := by
  have h0 : ∅ ∈ Pachner.link (Pachner.augment K) s ↔ s ∈ Pachner.augment K := by
    rw [Pachner.mem_link, and_iff_right (Finset.disjoint_empty_right s), Finset.union_empty]
  rw [← h0]
  refine ⟨fun h => h ▸ Or.inl rfl, fun h => Set.ext fun t => ?_⟩
  obtain rfl | ht := t.eq_empty_or_nonempty
  · exact iff_of_true (Or.inl rfl) h
  · rw [Pachner.mem_augment_iff_of_nonempty ht, mem_pachnerLink_iff K s ht]

/-! ### Spheres -/

/-- The image of the boundary of the standard simplex under an injective numbering of vertices is
the boundary of the simplex on these vertices. -/
theorem augment_map_properFaces {m : ℕ} (g : Fin (m + 2) ↪ V) :
    Pachner.augment ((properFaces (m + 1)).map g) = Pachner.boundary (Finset.univ.map g) := by
  ext t
  rw [Pachner.augment_map, Pachner.mem_boundary, Finset.map_eq_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Finset.image_subset_image (Finset.subset_univ u), fun hs => ?_⟩
    rw [Finset.image_subset_image_iff g.injective, Finset.univ_subset_iff] at hs
    rcases hu with hu | hu
    · exact Finset.univ_nonempty.ne_empty (hs.symm.trans hu)
    · exact hu.2 hs
  · rintro ⟨hsub, hn⟩
    obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hsub
    refine ⟨u, ?_, rfl⟩
    obtain rfl | hne := u.eq_empty_or_nonempty
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, fun hu => hn (hu ▸ subset_rfl)⟩

/-- A complex reached from the boundary of a simplex on `m + 2` vertices by bistellar moves and
renamings is a combinatorial `m`-sphere. This holds over every set of possible vertices. -/
theorem isCombinatorialSphere_of_isSphere {m : ℕ} {K : PreAbstractSimplicialComplex V}
    (h : Pachner.IsSphere (m + 1) (Pachner.augment K)) : K.realization.IsCombinatorialSphere m := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  let g : Fin (m + 2) ↪ V := (Δ.equivFinOfCardEq hΔ).symm.toEmbedding.trans (.subtype _)
  have hg : Finset.univ.map g = Δ := by
    rw [← Finset.map_map, Finset.map_univ_equiv]
    exact Finset.attach_map_val
  rw [← hg, ← augment_map_properFaces g] at hch
  obtain ⟨L, π, hmoves, hL⟩ := hch.exists_moves_rename
  obtain ⟨X, hX, rfl⟩ := Pachner.exists_reflTransGen_isBistellarMoveOfDim hmoves
  have hfin : ((properFaces (m + 1)).map g).faces.Finite := (Set.toFinite _).image _
  obtain ⟨e₁⟩ := nonempty_plEquiv_of_injOn (f := g) (Q := (properFaces (m + 1)).map g)
    (Set.toFinite (properFaces (m + 1)).faces) g.injective.injOn rfl
  obtain ⟨hXfin, ⟨e₂⟩⟩ := Pachner.finite_and_nonempty_plEquiv_of_chain (n := m) hfin
    (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hX)
  obtain rfl : K = X.map π := Pachner.augment_injective (by rw [hL, Pachner.augment_map])
  obtain ⟨e₃⟩ := nonempty_plEquiv_of_injOn (f := π) (Q := X.map π) hXfin
    π.injective.injOn rfl
  exact ⟨((e₁.trans e₂).trans e₃).symm⟩

/-- Over infinitely many possible vertices, the complexes reached from the boundary of a simplex on
`m + 2` vertices by bistellar moves and renamings are the combinatorial `m`-spheres. -/
theorem isSphere_augment_succ_iff [Infinite V] {m : ℕ} {K : PreAbstractSimplicialComplex V} :
    Pachner.IsSphere (m + 1) (Pachner.augment K) ↔ K.realization.IsCombinatorialSphere m := by
  refine ⟨isCombinatorialSphere_of_isSphere, fun ⟨e⟩ => ?_⟩
  have hK : K.faces.Finite :=
    e.isPLMap_toFun.1.of_finite_image (Finset.image_injective single_one_injective).injOn
  obtain ⟨g⟩ : Nonempty (Fin (m + 2) ↪ V) :=
    ⟨Fin.valEmbedding.trans (Infinite.natEmbedding V)⟩
  have hP : ((properFaces (m + 1)).map g).faces.Finite := (Set.toFinite _).image _
  obtain ⟨e₁⟩ := nonempty_plEquiv_of_injOn (f := g) (Q := (properFaces (m + 1)).map g)
    (Set.toFinite (properFaces (m + 1)).faces) g.injective.injOn rfl
  obtain ⟨f, hf, hch⟩ := Pachner.exists_chain_of_plEquiv hP hK (e₁.symm.trans e.symm)
  have hcard : ((Finset.univ : Finset (Fin (m + 2))).map g).card = m + 1 + 1 := by simp
  have hfin := Pachner.isFiniteComplex_augment hK
  rw [augment_map_properFaces] at hch
  obtain ⟨π, hπ⟩ := Pachner.exists_perm_eqOn
    (S := (Pachner.vertexSet_augment K ▸ hfin.finite_vertexSet).toFinset) (f := f) (g := id)
    (by rwa [Set.Finite.coe_toFinset]) (Set.injOn_id _)
  refine ⟨_, hcard, (hch.chain_of_hasSphereLinks m.succ_pos
    (Pachner.isSphere_boundary hcard).hasSphereLinks).trans ?_⟩
  have hback : Pachner.rename π (Pachner.rename f (Pachner.augment K)) = Pachner.augment K := by
    rw [Pachner.rename_rename]
    refine (Pachner.rename_congr hfin (g := id) fun x hx => hπ x ?_).trans (Pachner.rename_id _)
    rw [Set.Finite.mem_toFinset, ← Pachner.vertexSet_augment]
    exact hx
  have key := Pachner.Chain.of_rename (D := some (m + 1)) (hfin.rename f) π
  rwa [hback] at key

/-- Over infinitely many possible vertices, the sets of finite sets with `Pachner.IsSphere (m + 1)`
are those of the combinatorial `m`-spheres, each with its faces and the empty set. -/
theorem isSphere_succ_iff [Infinite V] {m : ℕ} {L : Set (Finset V)} :
    Pachner.IsSphere (m + 1) L ↔ ∃ K : PreAbstractSimplicialComplex V,
      Pachner.augment K = L ∧ K.realization.IsCombinatorialSphere m := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨K, -, rfl⟩ := isFiniteComplex_iff.1 h.isFiniteComplex
    exact ⟨K, rfl, isSphere_augment_succ_iff.1 h⟩
  · rintro ⟨K, rfl, hK⟩
    exact isSphere_augment_succ_iff.2 hK

/-- `Pachner.IsSphere 0` holds of the complex without nonempty faces alone, the boundary of a
point. -/
theorem isSphere_zero_iff [Nonempty V] {L : Set (Finset V)} :
    Pachner.IsSphere 0 L ↔ L = {∅} := by
  constructor
  · intro h
    refine Set.Subset.antisymm (fun t ht => ?_) (Set.singleton_subset_iff.2
      h.isFiniteComplex.empty_mem)
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 (h.card_le ht))
  · rintro rfl
    obtain ⟨v⟩ := ‹Nonempty V›
    have e : Pachner.boundary {v} = {∅} := Set.ext fun t => Finset.ssubset_singleton_iff
    exact e ▸ Pachner.isSphere_boundary rfl

end Published3.Links
