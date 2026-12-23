import Canon.Lemmas.SimplicialComplex.FlipOrientation
import Canon.Lemmas.SimplicialComplex.StellarEdge
import Canon.Lemmas.SimplicialComplex.Relabel

/-!
# Oriented stellar subdivision through oriented elementary moves

An oriented elementary move replaces an oriented singular 3-manifold `(K, P)` by a flip of `K`
exchanging simplices with five vertices in total, with the induced orientation.  This file
shows that the stellar subdivision of an oriented singular 3-manifold on a face with at least
two vertices, with a new vertex and the induced orientation `stellarOrientation`, is reached by
a chain of oriented elementary moves
(`IsOrientation.reflTransGen_isOrientedFlip_stellarSubdivision`).  In particular the induced
orientation is an orientation of the subdivision.

The orientation is followed along the chain of flips of `IsSingularManifold.stellarChain`:
orderings of tetrahedra not containing the subdivided simplex `e`, and orderings in which a
vertex of `e` was replaced by the new vertex, stay positive under every flip of the chain, and
these are all orderings of `stellarOrientation`.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- An oriented elementary move: `X` is an oriented singular 3-manifold and `Y` is a flip of `X`
exchanging simplices with five vertices in total, with the induced orientation. -/
def IsOrientedFlip (X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)) : Prop :=
  X.1.IsSingularManifold ∧ X.1.IsOrientation X.2 ∧
    ∃ s t : Finset V, X.1.Flippable s t ∧ s.card + t.card = 5 ∧
      Y = (X.1.flip s t, flipOrientation X.2 s t)

/-- The result of an oriented elementary move is an oriented singular 3-manifold. -/
theorem IsOrientedFlip.right {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)}
    (h : IsOrientedFlip X Y) : Y.1.IsSingularManifold ∧ Y.1.IsOrientation Y.2 := by
  obtain ⟨hK, hP, s, t, hf, hcard, rfl⟩ := h
  exact ⟨hK.flip hf hcard, hP.flip hf hcard⟩

/-- A chain of oriented elementary moves that starts at an oriented singular 3-manifold ends at
an oriented singular 3-manifold. -/
theorem reflTransGen_isOrientedFlip_right
    {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)}
    (h : Relation.ReflTransGen IsOrientedFlip X Y)
    (hX : X.1.IsSingularManifold ∧ X.1.IsOrientation X.2) :
    Y.1.IsSingularManifold ∧ Y.1.IsOrientation Y.2 := by
  induction h with
  | refl => exact hX
  | tail _ h2 _ => exact h2.right

/-- The induced orientation of a flip grows with the set of inserted vertices. -/
theorem flipOrientation_mono_right {P : Set (Fin 4 → V)} {s t t' : Finset V} (h : t ⊆ t') :
    flipOrientation P s t ⊆ flipOrientation P s t' := by
  rintro w (hw | ⟨v, hv, x, hx, y, hy, h1, h2, rfl⟩)
  · exact Or.inl hw
  · exact Or.inr ⟨v, hv, x, hx, y, h hy, h1, h2, rfl⟩

/-- The orderings not containing `e`, and those in which a vertex of `e` was replaced by `a`,
are kept by the induced orientation of a flip that removes a simplex containing `e` and
inserts a simplex containing `a`. -/
theorem flipOrientation_singleton_subset {P : Set (Fin 4 → V)} {e s t : Finset V} {a : V}
    (he : e ⊆ s) (ha : a ∈ t) :
    flipOrientation P e {a} ⊆ flipOrientation (flipOrientation P s t) e {a} := by
  rintro w (⟨hw, hew⟩ | ⟨v, hv, x, hx, y, hy, h1, h2, rfl⟩)
  · exact Or.inl ⟨Or.inl ⟨hw, fun hs => hew (he.trans hs)⟩, hew⟩
  · rw [Finset.mem_singleton] at hy
    subst hy
    by_cases hs : s ⊆ Finset.univ.image v
    · refine Or.inl ⟨Or.inr ⟨v, hv, x, he hx, y, ha, hs, h2, rfl⟩, fun hew => ?_⟩
      have hx' := hew hx
      rw [image_swap_comp (h1 hx) h2, Finset.mem_insert, Finset.mem_erase] at hx'
      rcases hx' with h3 | ⟨h3, -⟩
      · exact h2 (h3 ▸ h1 hx)
      · exact h3 rfl
    · exact Or.inr ⟨v, Or.inl ⟨hv, hs⟩, x, hx, y, Finset.mem_singleton_self y, h1, h2, rfl⟩

/-- Replacing an entry of an injective tuple by a point that is not an entry is the same as
exchanging the two points. -/
theorem update_eq_swap_comp {n : ℕ} {v : Fin n → V} (hv : Function.Injective v) (i : Fin n)
    {a : V} (ha : a ∉ Finset.univ.image v) :
    Function.update v i a = Equiv.swap (v i) a ∘ v := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj]
    have h1 : v j ≠ v i := fun h => hj (hv h)
    have h2 : v j ≠ a := fun h => ha (mem_image_univ_iff.2 ⟨j, h⟩)
    exact (Equiv.swap_apply_of_ne_of_ne h1 h2).symm

/-- For a set of injective orderings avoiding the point `a`, the orientation induced on the
stellar subdivision on `e` with vertex `a` consists of the orderings not containing `e` and
those in which a vertex of `e` was exchanged for `a`. -/
theorem stellarOrientation_eq_flipOrientation {P : Set (Fin 4 → V)} {e : Finset V} {a : V}
    (hinj : ∀ v ∈ P, Function.Injective v) (ha : ∀ v ∈ P, a ∉ Finset.univ.image v) :
    stellarOrientation P e a = flipOrientation P e {a} := by
  ext w
  constructor
  · rintro (hw | ⟨v, hv, i, h1, h2, rfl⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨v, hv, v i, h2, a, Finset.mem_singleton_self a, h1, ha v hv,
        update_eq_swap_comp (hinj v hv) i (ha v hv)⟩
  · rintro (hw | ⟨v, hv, x, hx, y, hy, h1, h2, rfl⟩)
    · exact Or.inl hw
    · rw [Finset.mem_singleton] at hy
      subst hy
      obtain ⟨i, rfl⟩ := mem_image_univ_iff.1 (h1 hx)
      exact Or.inr ⟨v, hv, i, h1, hx, (update_eq_swap_comp (hinj v hv) i h2).symm⟩

/-- Along a chain of flips adapted to `e` and `a` that starts at an oriented singular
3-manifold, the induced orientations form a chain of oriented elementary moves.  The final
orientation contains the positive orderings not containing `e` and those obtained from a
positive ordering containing `e` by exchanging a vertex of `e` for `a`. -/
theorem StellarChain.exists_orientation {e : Finset V} {a : V}
    {L L' : PreAbstractSimplicialComplex V} (hc : StellarChain e a L L') :
    ∀ {P : Set (Fin 4 → V)}, L.IsSingularManifold → L.IsOrientation P →
      ∃ P', Relation.ReflTransGen IsOrientedFlip (L, P) (L', P') ∧ L'.IsOrientation P' ∧
        flipOrientation P e {a} ⊆ P' := by
  induction hc with
  | last h ha hcard =>
    intro P hL hP
    exact ⟨_, Relation.ReflTransGen.single ⟨hL, hP, _, _, h, hcard, rfl⟩, hP.flip h hcard,
      flipOrientation_mono_right (Finset.singleton_subset_iff.2 ha)⟩
  | step h he ha hcard hc ih =>
    intro P hL hP
    obtain ⟨P', h1, h2, h3⟩ := ih (hL.flip h hcard) (hP.flip h hcard)
    exact ⟨P', Relation.ReflTransGen.head ⟨hL, hP, _, _, h, hcard, rfl⟩ h1, h2,
      (flipOrientation_singleton_subset he ha).trans h3⟩

omit [DecidableEq V] in
/-- A set of `n` points is the set of entries of an injective `n`-tuple. -/
theorem exists_injective_image_eq [DecidableEq V] {f : Finset V} {n : ℕ} (h : f.card = n) :
    ∃ v : Fin n → V, Function.Injective v ∧ Finset.univ.image v = f := by
  refine ⟨fun i => ((Finset.equivFinOfCardEq h).symm i : V),
    Subtype.val_injective.comp (Finset.equivFinOfCardEq h).symm.injective, ?_⟩
  ext x
  rw [mem_image_univ_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Finset.equivFinOfCardEq h).symm i).2
  · intro hx
    exact ⟨Finset.equivFinOfCardEq h ⟨x, hx⟩, by simp⟩

/-- Two injective tuples with the same set of entries differ by a permutation of positions. -/
theorem exists_perm_comp_eq {n : ℕ} {v w : Fin n → V} (hw : Function.Injective w)
    (h : Finset.univ.image v = Finset.univ.image w) : ∃ π : Equiv.Perm (Fin n), w = v ∘ π := by
  have h1 : ∀ i, ∃ j, v j = w i := fun i =>
    mem_image_univ_iff.1 (h ▸ mem_image_univ_iff.2 ⟨i, rfl⟩)
  choose p hp using h1
  have hpinj : Function.Injective p := fun i j hij => hw (by rw [← hp i, ← hp j, hij])
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpinj),
    funext fun i => (hp i).symm⟩

section

variable {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- Every tetrahedron of an oriented complex has a positive ordering. -/
theorem IsOrientation.exists_mem_image_eq (hP : K.IsOrientation P) {f : Finset V} (hf : f ∈ K)
    (h4 : f.card = 4) : ∃ v ∈ P, Finset.univ.image v = f := by
  obtain ⟨v, hv, him⟩ := exists_injective_image_eq h4
  by_cases hvP : v ∈ P
  · exact ⟨v, hvP, him⟩
  · refine ⟨v ∘ Equiv.swap 0 1,
      (hP.comp_swap_mem_iff hv (him ▸ hf) (i := 0) (j := 1) (by decide)).2 hvP, ?_⟩
    rw [image_comp_perm, him]

/-- A set of orderings that is contained in an orientation, is closed under even permutations
of positions and contains an ordering of every tetrahedron is that orientation. -/
theorem IsOrientation.eq_of_subset_of_forall {Q : Set (Fin 4 → V)} (hQ : K.IsOrientation Q)
    (hPQ : P ⊆ Q)
    (hperm : ∀ v ∈ P, ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 → v ∘ π ∈ P)
    (hex : ∀ f ∈ K, f.card = 4 → ∃ v ∈ P, Finset.univ.image v = f) : P = Q := by
  refine Set.Subset.antisymm hPQ fun w hw => ?_
  obtain ⟨hinj, hK⟩ := hQ.1 w hw
  obtain ⟨v, hv, him⟩ := hex _ hK (card_image_of_injective_ordering hinj)
  have hvQ := hPQ hv
  obtain ⟨π, rfl⟩ := exists_perm_comp_eq hinj him
  exact hperm v hv π (((hQ.comp_perm_mem_iff (hQ.1 v hvQ).1 (hQ.1 v hvQ).2 π).1 hw).1 hvQ)

/-- Stellar subdivision of an oriented singular 3-manifold on a face with at least two vertices,
with a new vertex and the induced orientation, is a chain of oriented elementary moves. -/
theorem IsOrientation.reflTransGen_isOrientedFlip_stellarSubdivision {s : Finset V} {a : V}
    (hP : K.IsOrientation P) (hK : K.IsSingularManifold) (hs : s ∈ K) (h2 : 2 ≤ s.card)
    (ha : a ∉ K.vertices) :
    Relation.ReflTransGen IsOrientedFlip (K, P)
      (K.stellarSubdivisionB s a, stellarOrientation P s a) := by
  obtain ⟨P', h1, hP', h3⟩ := (hK.stellarChain hs h2 ha).exists_orientation hK hP
  have hinj : ∀ v ∈ P, Function.Injective v := fun v hv => (hP.1 v hv).1
  have haP : ∀ v ∈ P, a ∉ Finset.univ.image v := fun v hv =>
    notMem_of_notMem_vertices ha (hP.1 v hv).2
  suffices h : stellarOrientation P s a = P' by
    rw [h]
    exact h1
  rw [stellarOrientation_eq_flipOrientation hinj haP]
  refine hP'.eq_of_subset_of_forall h3 ?_ ?_
  · rintro w (⟨hw, hsw⟩ | ⟨v, hv, x, hx, y, hy, h4, h5, rfl⟩) π hπ
    · refine Or.inl ⟨?_, by rw [image_comp_perm]; exact hsw⟩
      exact (hP.comp_perm_mem_iff (hinj w hw) (hP.1 w hw).2 π).2 (iff_of_true hw hπ)
    · refine Or.inr ⟨v ∘ π, ?_, x, hx, y, hy, by rw [image_comp_perm]; exact h4,
        by rw [image_comp_perm]; exact h5, rfl⟩
      exact (hP.comp_perm_mem_iff (hinj v hv) (hP.1 v hv).2 π).2 (iff_of_true hv hπ)
  · intro f hf h4
    rcases mem_stellarSubdivision.1 hf with ⟨hfK, hsf⟩ | ⟨haf, hsf, hfK⟩
    · obtain ⟨v, hv, him⟩ := hP.exists_mem_image_eq hfK h4
      exact ⟨v, Or.inl ⟨hv, by rw [him]; exact hsf⟩, him⟩
    · obtain ⟨x, hxs, hxf⟩ := Finset.not_subset.1 hsf
      have hcard : (insert x (f.erase a)).card = 4 := by
        rw [Finset.card_insert_of_notMem hxf, Finset.card_erase_of_mem haf, h4]
      have hT : insert x (f.erase a) = f.erase a ∪ s := by
        refine Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (Finset.mem_union_right _ hxs) Finset.subset_union_left) ?_
        rw [hcard]
        exact hK.2.1 _ hfK
      obtain ⟨v, hv, him⟩ := hP.exists_mem_image_eq hfK (hT ▸ hcard)
      have hxv : x ∈ Finset.univ.image v := by
        rw [him]
        exact Finset.mem_union_right _ hxs
      refine ⟨Equiv.swap x a ∘ v, Or.inr ⟨v, hv, x, hxs, a, Finset.mem_singleton_self a,
        by rw [him]; exact Finset.subset_union_right, haP v hv, rfl⟩, ?_⟩
      rw [image_swap_comp hxv (haP v hv), him, ← hT, Finset.erase_insert hxf,
        Finset.insert_erase haf]

/-- The orientation induced on the stellar subdivision of an oriented singular 3-manifold on a
face with at least two vertices, with a new vertex, is an orientation of the subdivision. -/
theorem IsOrientation.stellarOrientation_of_two_le {s : Finset V} {a : V}
    (hP : K.IsOrientation P) (hK : K.IsSingularManifold) (hs : s ∈ K) (h2 : 2 ≤ s.card)
    (ha : a ∉ K.vertices) :
    (K.stellarSubdivisionB s a).IsOrientation (stellarOrientation P s a) :=
  (reflTransGen_isOrientedFlip_right
    (hP.reflTransGen_isOrientedFlip_stellarSubdivision hK hs h2 ha) ⟨hK, hP⟩).2

end

end PreAbstractSimplicialComplex

/-!
# Stellar subdivision on a vertex

Stellar subdivision of a complex on a vertex `v`, with a new vertex `a`, only renames `v` as
`a`: the subdivided complex is the image of the complex under the transposition of `v` and `a`
(`stellarSubdivision_singleton`), and the induced orientation is the image of the orientation
(`stellarOrientation_singleton`).
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- A transposition of two points outside a finite set does not move the set. -/
theorem image_swap_of_notMem {f : Finset V} {x y : V} (hx : x ∉ f) (hy : y ∉ f) :
    f.image (Equiv.swap x y) = f := by
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hux : u ≠ x := fun h => hx (h ▸ hu)
    have huy : u ≠ y := fun h => hy (h ▸ hu)
    rwa [Equiv.swap_apply_of_ne_of_ne hux huy]
  · intro hz
    have hzx : z ≠ x := fun h => hx (h ▸ hz)
    have hzy : z ≠ y := fun h => hy (h ▸ hz)
    exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩

/-- A transposition of a point `x` of a finite set and a point `y` outside it replaces `x` by
`y` in the set. -/
theorem image_swap_of_mem {f : Finset V} {x y : V} (hx : x ∈ f) (hy : y ∉ f) :
    f.image (Equiv.swap x y) = insert y (f.erase x) := by
  ext z
  rw [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases hux : u = x
    · subst hux
      exact Or.inl (Equiv.swap_apply_left _ _)
    · have huy : u ≠ y := fun h => hy (h ▸ hu)
      rw [Equiv.swap_apply_of_ne_of_ne hux huy]
      exact Or.inr ⟨hux, hu⟩
  · rintro (rfl | ⟨hzx, hz⟩)
    · exact ⟨x, hx, Equiv.swap_apply_left _ _⟩
    · have hzy : z ≠ y := fun h => hy (h ▸ hz)
      exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩

/-- Stellar subdivision on a vertex `v` with a new vertex `a` renames `v` as `a`. -/
theorem stellarSubdivision_singleton {K : PreAbstractSimplicialComplex V} {v a : V}
    (ha : a ∉ K.vertices) : K.stellarSubdivisionB {v} a = K.map (Equiv.swap v a) := by
  ext f
  change f ∈ K.stellarSubdivisionB {v} a ↔ ∃ f' ∈ K.faces, f'.image (Equiv.swap v a) = f
  rw [mem_stellarSubdivision]
  constructor
  · rintro (⟨hf, hvf⟩ | ⟨haf, hvf, hf⟩)
    · rw [Finset.singleton_subset_iff] at hvf
      exact ⟨f, hf, image_swap_of_notMem hvf (notMem_of_notMem_vertices ha hf)⟩
    · rw [Finset.singleton_subset_iff] at hvf
      refine ⟨_, hf, ?_⟩
      rw [Finset.union_comm, ← Finset.insert_eq,
        image_swap_of_mem (Finset.mem_insert_self _ _)
          (by rw [Finset.insert_eq, Finset.union_comm]; exact notMem_of_notMem_vertices ha hf),
        Finset.erase_insert hvf, Finset.insert_erase haf]
  · rintro ⟨f', hf', rfl⟩
    have haf' : a ∉ f' := notMem_of_notMem_vertices ha hf'
    by_cases hv : v ∈ f'
    · have h1 : (insert a (f'.erase v)).erase a = f'.erase v :=
        Finset.erase_insert fun h => haf' (Finset.mem_of_mem_erase h)
      refine Or.inr ?_
      rw [image_swap_of_mem hv haf', h1]
      refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
      · rw [Finset.singleton_subset_iff]
        exact fun h => (Finset.mem_erase.1 h).1 rfl
      · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]
        exact hf'
    · rw [image_swap_of_notMem hv haf']
      exact Or.inl ⟨hf', by rwa [Finset.singleton_subset_iff]⟩

/-- The orientation induced on the stellar subdivision on a vertex `v` with a new vertex `a` is
obtained by renaming `v` as `a`. -/
theorem stellarOrientation_singleton {P : Set (Fin 4 → V)} {v a : V}
    (hinj : ∀ w ∈ P, Function.Injective w) (ha : ∀ w ∈ P, a ∉ Finset.univ.image w) :
    stellarOrientation P {v} a = (fun w => Equiv.swap v a ∘ w) '' P := by
  have hfix : ∀ u ∈ P, v ∉ Finset.univ.image u → Equiv.swap v a ∘ u = u := by
    intro u hu hvu
    funext j
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hvu (mem_image_univ_iff.2 ⟨j, h⟩))
      (fun h => ha u hu (mem_image_univ_iff.2 ⟨j, h⟩))
  ext w
  constructor
  · rintro (⟨hw, hvw⟩ | ⟨u, hu, i, -, hui, rfl⟩)
    · rw [Finset.singleton_subset_iff] at hvw
      exact ⟨w, hw, hfix w hw hvw⟩
    · rw [Finset.mem_singleton] at hui
      refine ⟨u, hu, ?_⟩
      rw [update_eq_swap_comp (hinj u hu) i (ha u hu), hui]
  · rintro ⟨u, hu, rfl⟩
    by_cases hvu : v ∈ Finset.univ.image u
    · obtain ⟨i, rfl⟩ := mem_image_univ_iff.1 hvu
      exact Or.inr ⟨u, hu, i, Finset.singleton_subset_iff.2 hvu, Finset.mem_singleton_self _,
        (update_eq_swap_comp (hinj u hu) i (ha u hu)).symm⟩
    · change Equiv.swap v a ∘ u ∈ stellarOrientation P {v} a
      rw [hfix u hu hvu]
      exact Or.inl ⟨hu, by rwa [Finset.singleton_subset_iff]⟩

end PreAbstractSimplicialComplex

/-!
# A complex is a singular manifold if a stellar subdivision of it is one

Let `K` be a complex, `s` a face and `a` a point that is not a vertex.  If the stellar
subdivision of `K` on `s` with vertex `a` is a singular 3-manifold, then so is `K`
(`IsSingularManifold.of_stellarSubdivision`).  The link of `s` in `K` is the link in the
subdivision of the face obtained from `s` by replacing one vertex by `a`, so it is a circle or
a pair of points as required, the subdivision is reached from `K` by a chain of elementary
moves, and elementary moves can be undone.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- A chain of flips adapted to a simplex and a vertex that ends at a singular 3-manifold
starts at a singular 3-manifold. -/
theorem StellarChain.isSingularManifold_left {e : Finset V} {a : V}
    {L L' : PreAbstractSimplicialComplex V} (h : StellarChain e a L L')
    (hL' : L'.IsSingularManifold) : L.IsSingularManifold := by
  induction h with
  | last h ha hcard =>
    have h1 := hL'.flip h.symm (by omega)
    rwa [h.flip_flip] at h1
  | step h he ha hcard hc ih =>
    have h1 := (ih hL').flip h.symm (by omega)
    rwa [h.flip_flip] at h1

/-- In a face containing the subdivided simplex `s`, replacing a vertex of `s` by the new vertex
gives a face of the stellar subdivision. -/
theorem insert_erase_mem_stellarSubdivision {s f : Finset V} {a x : V} (hf : f ∈ K)
    (hsf : s ⊆ f) (ha : a ∉ K.vertices) (hx : x ∈ s) :
    insert a (f.erase x) ∈ K.stellarSubdivisionB s a := by
  have haf : a ∉ f := notMem_of_notMem_vertices ha hf
  have h1 : (insert a (f.erase x)).erase a = f.erase x :=
    Finset.erase_insert fun h => haf (Finset.mem_of_mem_erase h)
  refine Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
  · rw [h1]
    exact fun h => (Finset.mem_erase.1 (h hx)).1 rfl
  · rw [h1]
    have h2 : f.erase x ∪ s = f := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨-, hz⟩ | hz)
        · exact hz
        · exact hsf hz
      · intro hz
        by_cases hzx : z = x
        · exact Or.inr (hzx ▸ hx)
        · exact Or.inl ⟨hzx, hz⟩
    rw [h2]
    exact hf

/-- The link of the subdivided simplex `s` is the link, in the stellar subdivision, of the face
obtained from `s` by replacing one vertex by the new vertex. -/
theorem link_insert_erase_stellarSubdivision {s : Finset V} {a x : V} (hs : s ∈ K)
    (ha : a ∉ K.vertices) (hx : x ∈ s) :
    (K.stellarSubdivisionB s a).link (insert a (s.erase x)) = K.link s := by
  have has : a ∉ s := notMem_of_notMem_vertices ha hs
  have h1 : ∀ t : Finset V, a ∉ t →
      (t ∪ insert a (s.erase x)).erase a = t ∪ s.erase x := by
    intro t hat
    ext z
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨hza, hz | hz | hz⟩
      · exact Or.inl hz
      · exact absurd hz hza
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact ⟨fun h => hat (h ▸ hz), Or.inl hz⟩
      · exact ⟨fun h => has (h ▸ hz.2), Or.inr (Or.inr hz)⟩
  have h2 : ∀ t : Finset V, t ∪ s.erase x ∪ s = t ∪ s := fun t => by
    rw [Finset.union_assoc, Finset.union_eq_right.2 (Finset.erase_subset _ _)]
  ext t
  rw [mem_faces_link, mem_faces_link]
  constructor
  · rintro ⟨hne, hd, hm⟩
    have hat : a ∉ t := fun h => Finset.disjoint_left.1 hd h (Finset.mem_insert_self _ _)
    rcases mem_stellarSubdivision.1 hm with ⟨hK, -⟩ | ⟨-, hns, hK⟩
    · exact absurd (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        (notMem_of_notMem_vertices ha hK)
    · rw [h1 t hat] at hns hK
      have hxt : x ∉ t := fun hxt => hns fun z hz => by
        by_cases hzx : z = x
        · exact Finset.mem_union_left _ (hzx ▸ hxt)
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hzx, hz⟩)
      refine ⟨hne, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro z hz hzs
        by_cases hzx : z = x
        · exact hxt (hzx ▸ hz)
        · exact Finset.disjoint_left.1 hd hz
            (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzx, hzs⟩))
      · rwa [h2 t] at hK
  · rintro ⟨hne, hd, hm⟩
    have hat : a ∉ t := fun h => notMem_of_notMem_vertices ha hm (Finset.mem_union_left _ h)
    have hxt : x ∉ t := fun h => Finset.disjoint_left.1 hd h hx
    refine ⟨hne, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz hz'
      rcases Finset.mem_insert.1 hz' with rfl | h
      · exact hat hz
      · exact Finset.disjoint_left.1 hd hz (Finset.mem_of_mem_erase h)
    · refine Or.inr ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_, ?_⟩
      · rw [h1 t hat]
        intro h
        rcases Finset.mem_union.1 (h hx) with h' | h'
        · exact hxt h'
        · exact (Finset.mem_erase.1 h').1 rfl
      · rw [h1 t hat, h2 t]
        exact hm

/-- A complex is a singular 3-manifold as soon as its stellar subdivision on a face, with a new
vertex, is one. -/
theorem IsSingularManifold.of_stellarSubdivision {s : Finset V} {a : V} (hs : s ∈ K)
    (ha : a ∉ K.vertices) (h : (K.stellarSubdivisionB s a).IsSingularManifold) :
    K.IsSingularManifold := by
  obtain ⟨x, hx⟩ := nonempty_of_mem hs
  have hcardeq : ∀ f ∈ K, s ⊆ f → (insert a (f.erase x)).card = f.card := by
    intro f hf hsf
    have haf : a ∉ f.erase x := fun h' =>
      notMem_of_notMem_vertices ha hf (Finset.mem_of_mem_erase h')
    rw [Finset.card_insert_of_notMem haf, Finset.card_erase_add_one (hsf hx)]
  have hdim : ∀ f ∈ K, f.card ≤ 4 := by
    intro f hf
    by_cases hsf : s ⊆ f
    · rw [← hcardeq f hf hsf]
      exact h.2.1 _ (insert_erase_mem_stellarSubdivision hf hsf ha hx)
    · exact h.2.1 f (Or.inl ⟨hf, hsf⟩)
  have hs' := insert_erase_mem_stellarSubdivision hs (Finset.Subset.refl s) ha hx
  have hlink := link_insert_erase_stellarSubdivision hs ha hx
  have hcard' := hcardeq s hs (Finset.Subset.refl s)
  have h4 := hdim s hs
  have h1 : 1 ≤ s.card := Finset.card_pos.2 ⟨x, hx⟩
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcases with hc | hc | hc | hc
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
    rw [stellarSubdivision_singleton ha] at h
    exact IsSingularManifold.of_map (Equiv.injective _).injOn h
  · have hcirc := h.2.2.1 _ hs' (hcard'.trans hc)
    rw [hlink] at hcirc
    exact (stellarChain_of_isCircle hc hcirc ha).isSingularManifold_left h
  · have htwo := h.2.2.2 _ hs' (hcard'.trans hc)
    rw [hlink] at htwo
    exact (stellarChain_of_isTwoPoints hs hc htwo ha).isSingularManifold_left h
  · exact (stellarChain_of_card_eq_four hdim hs hc ha).isSingularManifold_left h

end PreAbstractSimplicialComplex

/-!
# Stellar moves between oriented singular 3-manifolds

A stellar move that starts at an oriented singular 3-manifold is a chain of oriented elementary
moves or a renaming of the vertices (`IsStellarMoveB.reflTransGen_isOrientedFlip_or`), and its
two ends are singular 3-manifolds together (`IsStellarMoveB.isSingularManifold_iff`).

Hence a quantity attached to oriented complexes that does not change under oriented elementary
moves and under renamings of the vertices of oriented singular 3-manifolds takes the same value
on two oriented singular 3-manifolds joined by stellar moves and their inverses
(`eqvGen_isStellarMove_eq`).
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]
  {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)}

/-- A stellar move starting at an oriented singular 3-manifold is a chain of oriented elementary
moves, or it renames the vertices by a map that is injective on them. -/
theorem IsStellarMoveB.reflTransGen_isOrientedFlip_or (h : IsStellarMoveB X Y)
    (hX : X.1.IsSingularManifold) :
    Relation.ReflTransGen IsOrientedFlip X Y ∨
      ∃ f : V → V, Set.InjOn f X.1.vertices ∧ Y = (X.1.map f, (fun v => f ∘ v) '' X.2) := by
  obtain ⟨hXo, ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩⟩ := h
  · by_cases h2 : 2 ≤ s.card
    · exact Or.inl (hXo.reflTransGen_isOrientedFlip_stellarSubdivision hX hs h2 ha)
    · have h1 : s.card = 1 := by
        have := Finset.card_pos.2 (nonempty_of_mem (K := X.1) hs)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      refine Or.inr ⟨Equiv.swap v a, (Equiv.injective _).injOn, ?_⟩
      rw [stellarSubdivision_singleton ha, stellarOrientation_singleton
        (fun w hw => (hXo.1 w hw).1) fun w hw => notMem_of_notMem_vertices ha (hXo.1 w hw).2]
  · exact Or.inr ⟨f, hf, rfl⟩

/-- The two ends of a stellar move are singular 3-manifolds together. -/
theorem IsStellarMoveB.isSingularManifold_iff (h : IsStellarMoveB X Y) :
    X.1.IsSingularManifold ↔ Y.1.IsSingularManifold := by
  constructor
  · intro hX
    rcases h.reflTransGen_isOrientedFlip_or hX with hc | ⟨f, hf, rfl⟩
    · exact (reflTransGen_isOrientedFlip_right hc ⟨hX, h.1⟩).1
    · exact hX.map_of_injOn hf
  · intro hY
    obtain ⟨-, ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩⟩ := h
    · exact IsSingularManifold.of_stellarSubdivision hs ha hY
    · exact IsSingularManifold.of_map hf hY

/-- A stellar move starting at an oriented singular 3-manifold ends at an oriented complex. -/
theorem IsStellarMoveB.isOrientation_right (h : IsStellarMoveB X Y)
    (hX : X.1.IsSingularManifold) : Y.1.IsOrientation Y.2 := by
  rcases h.reflTransGen_isOrientedFlip_or hX with hc | ⟨f, hf, rfl⟩
  · exact (reflTransGen_isOrientedFlip_right hc ⟨hX, h.1⟩).2
  · exact h.1.map_of_injOn hf

/-- A quantity that does not change under oriented elementary moves takes the same value at the
two ends of a chain of such moves. -/
theorem reflTransGen_isOrientedFlip_eq {α : Type*}
    {C : PreAbstractSimplicialComplex V × Set (Fin 4 → V) → α}
    (hflip : ∀ X Y, IsOrientedFlip X Y → C X = C Y)
    (h : Relation.ReflTransGen IsOrientedFlip X Y) : C X = C Y := by
  induction h with
  | refl => rfl
  | tail _ h2 ih => exact ih.trans (hflip _ _ h2)

/-- Invariance under stellar equivalence, reduced to elementary moves and renamings.  A quantity
attached to oriented complexes that does not change under oriented elementary moves, nor under
renamings of the vertices of an oriented singular 3-manifold by maps injective on them, takes
the same value on two oriented complexes joined by stellar moves and their inverses, as soon as
the first is an oriented singular 3-manifold; the second is then one as well. -/
theorem eqvGen_isStellarMove_eq {α : Type*}
    {C : PreAbstractSimplicialComplex V × Set (Fin 4 → V) → α}
    (hflip : ∀ X Y, IsOrientedFlip X Y → C X = C Y)
    (hmap : ∀ (X : PreAbstractSimplicialComplex V × Set (Fin 4 → V)) (f : V → V),
      X.1.IsSingularManifold → X.1.IsOrientation X.2 → Set.InjOn f X.1.vertices →
        C (X.1.map f, (fun v => f ∘ v) '' X.2) = C X)
    (h : Relation.EqvGen IsStellarMoveB X Y) (hX : X.1.IsSingularManifold)
    (hXo : X.1.IsOrientation X.2) :
    C X = C Y ∧ Y.1.IsSingularManifold ∧ Y.1.IsOrientation Y.2 := by
  have key : ((X.1.IsSingularManifold ∧ X.1.IsOrientation X.2) ↔
        (Y.1.IsSingularManifold ∧ Y.1.IsOrientation Y.2)) ∧
      (X.1.IsSingularManifold ∧ X.1.IsOrientation X.2 → C X = C Y) := by
    clear hX hXo
    induction h with
    | rel X Y hXY =>
      refine ⟨⟨fun hX => ⟨hXY.isSingularManifold_iff.1 hX.1, hXY.isOrientation_right hX.1⟩,
        fun hY => ⟨hXY.isSingularManifold_iff.2 hY.1, hXY.1⟩⟩, fun hX => ?_⟩
      rcases hXY.reflTransGen_isOrientedFlip_or hX.1 with hc | ⟨f, hf, rfl⟩
      · exact reflTransGen_isOrientedFlip_eq hflip hc
      · exact (hmap X f hX.1 hX.2 hf).symm
    | refl X => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun hY => (ih.2 (ih.1.2 hY)).symm⟩
    | trans X Y Z _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hX => (ih1.2 hX).trans (ih2.2 (ih1.1.1 hX))⟩
  exact ⟨key.2 ⟨hX, hXo⟩, key.1.1 ⟨hX, hXo⟩⟩

end PreAbstractSimplicialComplex
