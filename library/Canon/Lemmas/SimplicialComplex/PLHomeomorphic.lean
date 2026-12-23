/-
First properties of stellar subdivisions, of oriented piecewise-linear homeomorphism and of
piecewise-linear invariants of oriented singular 3-manifolds.
-/
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.StellarMove
import Mathlib.Data.Set.Countable

/-!
# Stellar subdivisions and oriented piecewise-linear homeomorphism

## Stellar subdivision

For a complex `K`, a simplex `s` and a point `a` that is not a vertex of `K`:

* no face of `K.stellarSubdivisionB s a` contains `s`, and `a` is a vertex of it exactly when
  `s` is a face of `K`;
* the link of the new vertex `a` is the boundary of the star of `s`;
* stellar subdivision, and the orientation it induces, commute with injective renamings of the
  vertices;
* the faces of `K` and of its subdivision have the same cardinalities.

## Oriented piecewise-linear homeomorphism

First properties of `PreAbstractSimplicialComplex.IsPLInvariant.OrientedPLHomeomorphic`.

* Related pairs are oriented complexes, by definition.
* It is reflexive on oriented complexes with countably many vertices, symmetric and transitive.
* An oriented complex is related to each of its relabellings, and an oriented singular
  3-manifold to each of its stellar subdivisions with the induced orientation.
* The boundary of the 4-simplex is related to itself with the opposite orientation.
* Related complexes have faces of the same cardinalities, so they have the same dimension, and
  the set of positive orderings of one is empty exactly when that of the other is.
* A complex related to an oriented singular 3-manifold is a singular 3-manifold.
* Of two related complexes one is disconnected exactly when the other is
  (`PreAbstractSimplicialComplex.IsDisconnected`), so the boundary of the 4-simplex is not
  related to two disjoint copies of it.

## Forgetting the orientations

Related complexes are joined by a chain of stellar subdivisions, inverses of stellar
subdivisions and renamings, with no orientation in sight: the moves of Alexander's theorem.
Conversely, orientations can be carried along such a chain from an oriented singular
3-manifold: an orientation of a stellar subdivision is induced by exactly one orientation of
the complex (`IsOrientation.exists_stellarOrientation_eq`,
`IsOrientation.subset_of_stellarOrientation_eq`), and an orientation of a renamed complex is
the image of one (`IsOrientation.exists_image_eq`).  Hence an oriented singular 3-manifold
`(K, P)` is related to `L` with some orientation exactly when `K` and `L` are joined by such a
chain (`exists_orientedPLHomeomorphic_iff`).

## Piecewise-linear invariants

A piecewise-linear invariant of oriented singular 3-manifolds
(`PreAbstractSimplicialComplex.IsPLInvariant`) does not change under renamings of the vertices
(`IsPLInvariant.map`) nor under stellar subdivisions (`IsPLInvariant.stellarSubdivisionB`), and a
quantity with these two properties is a piecewise-linear invariant (`isPLInvariant_iff`); so
is a quantity unaffected by renamings and by the elementary moves
(`isPLInvariant_of_map_of_flip`).  Two oriented singular 3-manifolds are related exactly when
no invariant tells them apart (`orientedPLHomeomorphic_iff_forall_isPLInvariant`).
-/

open Equiv

namespace PreAbstractSimplicialComplex

section stellarSubdivisionB

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {s t : Finset V} {a : V}

/-- No face of the stellar subdivision on `s` contains `s`, when the new vertex is not in `s`. -/
theorem not_subset_of_mem_stellarSubdivision (ha : a ∉ s) (ht : t ∈ K.stellarSubdivisionB s a) :
    ¬ s ⊆ t := by
  rcases mem_stellarSubdivision.mp ht with h | h
  · exact h.2
  · intro hst
    exact h.2.1 fun x hx => Finset.mem_erase.mpr ⟨fun hxa => ha (hxa ▸ hx), hst hx⟩

/-- The new point is a vertex of the stellar subdivision on `s` exactly when `s` is a face. -/
theorem mem_vertices_stellarSubdivision_self (ha : a ∉ K.vertices) :
    a ∈ (K.stellarSubdivisionB s a).vertices ↔ s ∈ K := by
  change {a} ∈ K.stellarSubdivisionB s a ↔ _
  rw [mem_stellarSubdivision]
  constructor
  · rintro (h | h)
    · exact absurd h.1 ha
    · have := h.2.2
      rwa [Finset.erase_singleton, Finset.empty_union] at this
  · intro hs
    refine Or.inr ⟨Finset.mem_singleton_self a, ?_, ?_⟩
    · rw [Finset.erase_singleton, Finset.subset_empty]
      exact (nonempty_of_mem hs).ne_empty
    · rwa [Finset.erase_singleton, Finset.empty_union]

/-- The link of the new vertex in a stellar subdivision on `s` is the boundary of the star of
`s`: its faces are the faces of the star that do not contain `s`. -/
theorem mem_link_stellarSubdivision_self (ha : a ∉ K.vertices) :
    t ∈ (K.stellarSubdivisionB s a).link {a} ↔ t.Nonempty ∧ ¬ s ⊆ t ∧ t ∪ s ∈ K := by
  change t.Nonempty ∧ Disjoint t {a} ∧ t ∪ {a} ∈ K.stellarSubdivisionB s a ↔ _
  rw [mem_stellarSubdivision, Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨hne, hat, h | h⟩
    · exact absurd (Finset.mem_union_right t (Finset.mem_singleton_self a))
        (notMem_of_notMem_vertices ha h.1)
    · have he : (t ∪ {a}).erase a = t := by
        rw [Finset.union_comm, ← Finset.insert_eq, Finset.erase_insert hat]
      rw [he] at h
      exact ⟨hne, h.2.1, h.2.2⟩
  · rintro ⟨hne, hst, hts⟩
    have hat : a ∉ t := fun hat =>
      notMem_of_notMem_vertices ha hts (Finset.mem_union_left s hat)
    have he : (t ∪ {a}).erase a = t := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.erase_insert hat]
    refine ⟨hne, hat, Or.inr ⟨Finset.mem_union_right t (Finset.mem_singleton_self a), ?_, ?_⟩⟩
    · rwa [he]
    · rwa [he]

/-- Stellar subdivision commutes with injective renamings of the vertices. -/
theorem stellarSubdivision_map (K : PreAbstractSimplicialComplex V) {f : V → W}
    (hf : Function.Injective f) (s : Finset V) (a : V) :
    (K.map f).stellarSubdivisionB (s.image f) (f a) = (K.stellarSubdivisionB s a).map f := by
  have hmem : ∀ u : Finset V, u.image f ∈ (K.map f).faces ↔ u ∈ K.faces := fun u =>
    image_mem_faces_map hf
  ext t
  change t ∈ (K.map f).stellarSubdivisionB (s.image f) (f a) ↔
    t ∈ ((K.stellarSubdivisionB s a).map f).faces
  rw [mem_stellarSubdivision, mem_faces_map]
  constructor
  · rintro (⟨⟨u, hu, rfl⟩, hst⟩ | ⟨hat, hst, ht⟩)
    · exact ⟨u, Or.inl ⟨hu, fun h => hst (Finset.image_subset_image h)⟩, rfl⟩
    · obtain ⟨u, hu, hut⟩ := ht
      have hsub : t ⊆ (insert a u).image f := by
        intro x hx
        by_cases hxa : x = f a
        · rw [hxa]
          exact Finset.mem_image_of_mem f (Finset.mem_insert_self a u)
        · have : x ∈ t.erase (f a) ∪ s.image f :=
            Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxa, hx⟩)
          rw [← hut] at this
          exact Finset.image_subset_image (Finset.subset_insert a u) this
      obtain ⟨t', -, rfl⟩ := Finset.subset_image_iff.mp hsub
      rw [hf.mem_finset_image] at hat
      refine ⟨t', Or.inr ⟨hat, ?_, ?_⟩, rfl⟩
      · intro h
        apply hst
        rw [← Finset.image_erase hf]
        exact Finset.image_subset_image h
      · rw [← Finset.image_erase hf, ← Finset.image_union] at hut
        rw [← Finset.image_injective hf hut]
        exact hu
  · rintro ⟨t', h | h, rfl⟩
    · exact Or.inl ⟨(hmem t').mpr h.1, fun hst => h.2 ((Finset.image_subset_image_iff hf).mp hst)⟩
    · refine Or.inr ⟨Finset.mem_image_of_mem f h.1, ?_, ?_⟩
      · rw [← Finset.image_erase hf, Finset.image_subset_image_iff hf]
        exact h.2.1
      · rw [← Finset.image_erase hf, ← Finset.image_union]
        exact (hmem _).mpr h.2.2

/-- The orientation induced on a stellar subdivision commutes with injective renamings of the
vertices. -/
theorem stellarOrientation_map (P : Set (Fin 4 → V)) {f : V → W} (hf : Function.Injective f)
    (s : Finset V) (a : V) :
    stellarOrientation ((fun v => f ∘ v) '' P) (s.image f) (f a) =
      (fun w => f ∘ w) '' stellarOrientation P s a := by
  have himg : ∀ v : Fin 4 → V, Finset.univ.image (f ∘ v) = (Finset.univ.image v).image f :=
    fun v => Finset.image_image.symm
  ext w
  constructor
  · rintro (⟨⟨v, hv, rfl⟩, hs⟩ | ⟨_, ⟨v, hv, rfl⟩, i, hs, hi, rfl⟩)
    · refine ⟨v, Or.inl ⟨hv, fun h => hs ?_⟩, rfl⟩
      rw [himg]
      exact Finset.image_subset_image h
    · refine ⟨Function.update v i a, Or.inr ⟨v, hv, i, ?_, ?_, rfl⟩, ?_⟩
      · rwa [himg, Finset.image_subset_image_iff hf] at hs
      · exact hf.mem_finset_image.mp hi
      · exact Function.comp_update f v i a
  · rintro ⟨w', ⟨hw', hs⟩ | ⟨v, hv, i, hs, hi, rfl⟩, rfl⟩
    · refine Or.inl ⟨⟨w', hw', rfl⟩, fun h => hs ?_⟩
      rwa [himg, Finset.image_subset_image_iff hf] at h
    · refine Or.inr ⟨f ∘ v, ⟨v, hv, rfl⟩, i, ?_, ?_, ?_⟩
      · rw [himg]
        exact Finset.image_subset_image hs
      · exact Finset.mem_image_of_mem f hi
      · exact Function.comp_update f v i a

/-- The orderings that an orientation induces on a stellar subdivision with a new vertex are
orderings of tetrahedra of the subdivision. -/
theorem injective_and_image_mem_of_mem_stellarOrientation {P : Set (Fin 4 → V)}
    (hP : ∀ v ∈ P, Function.Injective v ∧ Finset.univ.image v ∈ K.faces) (ha : a ∉ K.vertices)
    {w : Fin 4 → V} (hw : w ∈ stellarOrientation P s a) :
    Function.Injective w ∧ Finset.univ.image w ∈ K.stellarSubdivisionB s a := by
  rcases hw with ⟨hw, hs⟩ | ⟨v, hv, i, hs, hi, rfl⟩
  · exact ⟨(hP w hw).1, mem_stellarSubdivision.mpr (Or.inl ⟨(hP w hw).2, hs⟩)⟩
  · obtain ⟨hinj, hface⟩ := hP v hv
    have hav : ∀ j, v j ≠ a := fun j h =>
      notMem_of_notMem_vertices ha hface (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ j))
    have himg : Finset.univ.image (Function.update v i a) =
        insert a ((Finset.univ.image v).erase (v i)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji
          exact Or.inl (Function.update_self j a v)
        · rw [Function.update_of_ne hji]
          exact Or.inr ⟨fun h => hji (hinj h), j, rfl⟩
      · rintro (rfl | ⟨hx, j, rfl⟩)
        · exact ⟨i, Function.update_self i x v⟩
        · exact ⟨j, Function.update_of_ne (fun h => hx (by rw [h])) a v⟩
    have hae : a ∉ (Finset.univ.image v).erase (v i) := fun h =>
      notMem_of_notMem_vertices ha hface (Finset.mem_of_mem_erase h)
    refine ⟨?_, ?_⟩
    · intro j k hjk
      by_cases hji : j = i <;> by_cases hki : k = i
      · rw [hji, hki]
      · rw [hji, Function.update_self, Function.update_of_ne hki] at hjk
        exact absurd hjk.symm (hav k)
      · rw [hki, Function.update_self, Function.update_of_ne hji] at hjk
        exact absurd hjk (hav j)
      · rw [Function.update_of_ne hji, Function.update_of_ne hki] at hjk
        exact hinj hjk
    · rw [himg]
      refine mem_stellarSubdivision.mpr (Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩)
      · rw [Finset.erase_insert hae]
        exact fun h => Finset.notMem_erase (v i) _ (h hi)
      · rw [Finset.erase_insert hae]
        have : (Finset.univ.image v).erase (v i) ∪ s = Finset.univ.image v := by
          ext y
          simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact h.2
            · exact hs h
          · intro hy
            by_cases hyx : y = v i
            · exact Or.inr (hyx ▸ hi)
            · exact Or.inl ⟨hyx, hy⟩
        rw [this]
        exact hface

/-- A stellar subdivision on a face, with a new vertex, has faces of the same cardinalities as
the complex: in particular the dimension does not change. -/
theorem exists_card_eq_stellarSubdivision_iff (hs : s ∈ K) (ha : a ∉ K.vertices) (n : ℕ) :
    (∃ t ∈ K.stellarSubdivisionB s a, t.card = n) ↔ ∃ t ∈ K, t.card = n := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases mem_stellarSubdivision.mp ht with h | ⟨hat, hst, h⟩
    · exact ⟨t, h.1, rfl⟩
    · have hlt : t.card ≤ (t.erase a ∪ s).card := by
        obtain ⟨x, hxs, hxt⟩ := Finset.not_subset.mp hst
        have hsub : insert x (t.erase a) ⊆ t.erase a ∪ s := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_union_right _ hxs
          · exact Finset.mem_union_left _ hy
        calc t.card = (t.erase a).card + 1 := (Finset.card_erase_add_one hat).symm
          _ = (insert x (t.erase a)).card := (Finset.card_insert_of_notMem hxt).symm
          _ ≤ (t.erase a ∪ s).card := Finset.card_le_card hsub
      obtain ⟨t', ht', hcard⟩ := Finset.exists_subset_card_eq hlt
      refine ⟨t', mem_of_subset h ht' (Finset.card_pos.mp ?_), hcard⟩
      rw [hcard]
      exact Finset.card_pos.mpr ⟨a, hat⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases hst : s ⊆ t
    · obtain ⟨x, hx⟩ := nonempty_of_mem hs
      have hat : a ∉ t := notMem_of_notMem_vertices ha ht
      have hae : a ∉ t.erase x := fun h => hat (Finset.mem_of_mem_erase h)
      refine ⟨insert a (t.erase x), mem_stellarSubdivision.mpr (Or.inr
        ⟨Finset.mem_insert_self _ _, ?_, ?_⟩), ?_⟩
      · rw [Finset.erase_insert hae]
        exact fun h => Finset.notMem_erase x t (h hx)
      · rw [Finset.erase_insert hae]
        have : t.erase x ∪ s = t := by
          ext y
          simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact h.2
            · exact hst h
          · intro hy
            by_cases hyx : y = x
            · exact Or.inr (hyx ▸ hx)
            · exact Or.inl ⟨hyx, hy⟩
        rw [this]
        exact ht
      · rw [Finset.card_insert_of_notMem hae, Finset.card_erase_add_one (hst hx)]
    · exact ⟨t, mem_stellarSubdivision.mpr (Or.inl ⟨ht, hst⟩), rfl⟩

/-- Stellar subdivision on a nonempty set that is not a face changes nothing. -/
theorem stellarSubdivision_of_notMem (hs : s.Nonempty) (hsK : s ∉ K) :
    K.stellarSubdivisionB s a = K := by
  ext t
  change t ∈ K.stellarSubdivisionB s a ↔ t ∈ K
  rw [mem_stellarSubdivision]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact absurd (mem_of_subset h.2.2 Finset.subset_union_right hs) hsK
  · exact fun h => Or.inl ⟨h, fun hst => hsK (mem_of_subset h hst hs)⟩

/-- Stellar subdivision on the empty set gives the empty complex. -/
theorem stellarSubdivision_empty (K : PreAbstractSimplicialComplex V) (a : V) :
    K.stellarSubdivisionB ∅ a = ⊥ := by
  ext t
  change t ∈ K.stellarSubdivisionB ∅ a ↔ False
  rw [mem_stellarSubdivision]
  refine iff_false_intro ?_
  rintro (h | h)
  · exact h.2 (Finset.empty_subset t)
  · exact h.2.1 (Finset.empty_subset _)

/-- The new faces of a stellar subdivision form the cone, with apex the new vertex, over the
boundary of the star of `s`: a face of the subdivision is a face of `K` that does not contain
`s`, or it consists of the new vertex, a proper subset of `s` and, possibly, a face of the link
of `s`. -/
theorem mem_stellarSubdivision_iff_exists (ha : a ∉ K.vertices) :
    t ∈ K.stellarSubdivisionB s a ↔ (t ∈ K ∧ ¬ s ⊆ t) ∨
      s ∈ K ∧ ∃ u l : Finset V, u ⊂ s ∧ (l = ∅ ∨ l ∈ K.link s) ∧ t = insert a (u ∪ l) := by
  rw [mem_stellarSubdivision]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨hat, hst, ht⟩
    have hsne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with rfl | h
      · exact absurd (Finset.empty_subset _) hst
      · exact h
    refine ⟨mem_of_subset ht Finset.subset_union_right hsne, t.erase a ∩ s, t.erase a \ s,
      ⟨Finset.inter_subset_right, fun h => hst (h.trans Finset.inter_subset_left)⟩, ?_, ?_⟩
    · rcases (t.erase a \ s).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, Finset.sdiff_disjoint, ?_⟩
        rwa [Finset.sdiff_union_self_eq_union]
    · rw [Finset.union_comm, Finset.sdiff_union_inter, Finset.insert_erase hat]
  · rintro ⟨hs, u, l, hu, hl, rfl⟩
    have hau : a ∉ u := fun h => ha (subset_vertices_of_mem hs (Finset.mem_coe.2 (hu.1 h)))
    have hal : a ∉ l := by
      rcases hl with rfl | hl
      · exact Finset.notMem_empty a
      · exact fun h => notMem_of_notMem_vertices ha hl.2.2 (Finset.mem_union_left s h)
    have he : (insert a (u ∪ l)).erase a = u ∪ l :=
      Finset.erase_insert fun h => (Finset.mem_union.mp h).elim hau hal
    have hls : Disjoint l s := by
      rcases hl with rfl | hl
      · exact Finset.disjoint_empty_left s
      · exact hl.2.1
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [he]
      intro h
      refine hu.2 fun x hx => ?_
      rcases Finset.mem_union.mp (h hx) with hxu | hxl
      · exact hxu
      · exact absurd hx (Finset.disjoint_left.mp hls hxl)
    · rw [he]
      have : u ∪ l ∪ s = l ∪ s := by
        rw [Finset.union_right_comm, Finset.union_eq_right.mpr hu.1, Finset.union_comm]
      rw [this]
      rcases hl with rfl | hl
      · rwa [Finset.empty_union]
      · exact hl.2.2

end stellarSubdivisionB

section orientedPLHomeomorphic

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]
  {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
  {L : PreAbstractSimplicialComplex W} {Q : Set (Fin 4 → W)}
  {M : PreAbstractSimplicialComplex U} {R : Set (Fin 4 → U)}

/-- Every oriented complex with countably many vertices is related to itself. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.refl (hP : K.IsOrientation P)
    (hK : K.vertices.Countable) : IsPLInvariant.OrientedPLHomeomorphic K P K P := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.mp hK
  exact ⟨hP, hP, f, f, hf, hf, Relation.EqvGen.refl _⟩

/-- The relation is symmetric. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.symm
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) :
    IsPLInvariant.OrientedPLHomeomorphic L Q K P := by
  obtain ⟨hP, hQ, f, g, hf, hg, e⟩ := h
  exact ⟨hQ, hP, g, f, hg, hf, Relation.EqvGen.symm _ _ e⟩

/-- Two labellings of an oriented complex by natural numbers differ by a renaming move. -/
theorem isStellarMove_map_map (hP : K.IsOrientation P) {f g : V → ℕ}
    (hf : Set.InjOn f K.vertices) (hg : Set.InjOn g K.vertices) :
    IsStellarMoveB (K.map f, (fun v => f ∘ v) '' P) (K.map g, (fun v => g ∘ v) '' P) := by
  classical
  let φ : ℕ → ℕ := fun n => if h : ∃ x ∈ K.vertices, f x = n then g h.choose else 0
  have hφ : ∀ x ∈ K.vertices, φ (f x) = g x := by
    intro x hx
    have h : ∃ y ∈ K.vertices, f y = f x := ⟨x, hx, rfl⟩
    have hy : h.choose = x := hf h.choose_spec.1 hx h.choose_spec.2
    simp only [φ, dif_pos h, hy]
  refine ⟨hP.map_of_injOn hf, Or.inr ⟨φ, ?_, ?_⟩⟩
  · rw [vertices_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hφ x hx, hφ y hy] at hxy
    rw [hg hx hy hxy]
  · refine Prod.ext ?_ ?_
    · change K.map g = (K.map f).map φ
      rw [map_map]
      exact map_congr fun x hx => (hφ x hx).symm
    · change (fun v => g ∘ v) '' P = (fun v => φ ∘ v) '' ((fun v => f ∘ v) '' P)
      rw [Set.image_image]
      refine Set.image_congr fun v hv => ?_
      funext i
      exact (hφ (v i) (subset_vertices_of_mem (hP.1 v hv).2
        (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))))).symm

/-- The relation is transitive. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.trans
    (h1 : IsPLInvariant.OrientedPLHomeomorphic K P L Q)
    (h2 : IsPLInvariant.OrientedPLHomeomorphic L Q M R) :
    IsPLInvariant.OrientedPLHomeomorphic K P M R := by
  obtain ⟨hP, hQ, f, g, hf, hg, e1⟩ := h1
  obtain ⟨-, hR, g', k, hg', hk, e2⟩ := h2
  exact ⟨hP, hR, f, k, hf, hk, Relation.EqvGen.trans _ _ _ e1
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (isStellarMove_map_map hQ hg hg')) e2)⟩

/-- An oriented complex with countably many vertices is related to each of its relabellings by
a map that is injective on the vertices. -/
theorem orientedPLHomeomorphic_map (hP : K.IsOrientation P) (hK : K.vertices.Countable)
    {f : V → W} (hf : Set.InjOn f K.vertices) :
    IsPLInvariant.OrientedPLHomeomorphic K P (K.map f) ((fun v => f ∘ v) '' P) := by
  have hcount : (K.map f).vertices.Countable := by
    rw [vertices_map]
    exact hK.image f
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.mp hcount
  have hgf : Set.InjOn (g ∘ f) K.vertices := by
    rw [vertices_map] at hg
    exact hg.comp hf (Set.mapsTo_image f K.vertices)
  refine ⟨hP, hP.map_of_injOn hf, g ∘ f, g, hgf, hg, ?_⟩
  rw [map_map, Set.image_image]
  exact Relation.EqvGen.refl _

/-- The stellar subdivision of a singular 3-manifold on a face, with a new vertex, is a singular
3-manifold. -/
theorem IsSingularManifold.stellarSubdivisionB {s : Finset V} {a : V} (hK : K.IsSingularManifold)
    (hs : s ∈ K.faces) (ha : a ∉ K.vertices) : (K.stellarSubdivisionB s a).IsSingularManifold := by
  by_cases h2 : 2 ≤ s.card
  · exact hK.stellarSubdivision_of_two_le hs h2 ha
  · have h1 : s.card = 1 := by
      have := Finset.card_pos.2 (nonempty_of_mem (K := K) hs)
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    rw [stellarSubdivision_singleton ha]
    exact hK.map (Equiv.injective _)

/-- The orientation induced on the stellar subdivision of an oriented singular 3-manifold on a
face, with a new vertex, is an orientation of the subdivision. -/
theorem IsOrientation.stellarOrientation {s : Finset V} {a : V} (hP : K.IsOrientation P)
    (hK : K.IsSingularManifold) (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    (K.stellarSubdivisionB s a).IsOrientation (stellarOrientation P s a) :=
  IsStellarMoveB.isOrientation_right (X := (K, P))
    (Y := (K.stellarSubdivisionB s a, PreAbstractSimplicialComplex.stellarOrientation P s a))
    ⟨hP, Or.inl ⟨s, hs, a, ha, rfl⟩⟩ hK

/-- A singular 3-manifold has finitely many vertices. -/
theorem IsSingularManifold.finite_vertices (hK : K.IsSingularManifold) : K.vertices.Finite :=
  hK.1.preimage Finset.singleton_injective.injOn

/-- An oriented singular 3-manifold on a countable vertex type is related to each of its stellar
subdivisions on a face, with a new vertex and the induced orientation. -/
theorem orientedPLHomeomorphic_stellarSubdivision_of_countable [Countable V]
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∉ K.vertices) :
    IsPLInvariant.OrientedPLHomeomorphic K P (K.stellarSubdivisionB s a)
      (stellarOrientation P s a) := by
  obtain ⟨f, hf⟩ := exists_injective_nat V
  refine ⟨hP, hP.stellarOrientation hK hs ha, f, f, hf.injOn, hf.injOn,
    Relation.EqvGen.rel _ _ ⟨hP.map hf, Or.inl
      ⟨s.image f, (image_mem_faces_map hf).mpr hs, f a, ?_, ?_⟩⟩⟩
  · rw [vertices_map]
    rintro ⟨x, hx, hxa⟩
    exact ha (hf hxa ▸ hx)
  · rw [stellarSubdivision_map K hf, stellarOrientation_map P hf]

/-- An oriented singular 3-manifold is related to each of its stellar subdivisions on a face,
with a new vertex and the induced orientation.  The vertex type is arbitrary: the complex is
first moved to the countable type of its vertices and the new vertex. -/
theorem orientedPLHomeomorphic_stellarSubdivision (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∉ K.vertices) :
    IsPLInvariant.OrientedPLHomeomorphic K P (K.stellarSubdivisionB s a)
      (stellarOrientation P s a) := by
  classical
  let A : Set V := insert a K.vertices
  have hA : A.Countable := (hK.finite_vertices.insert a).countable
  have : Countable A := hA.to_subtype
  let r : V → A := fun v => if h : v ∈ A then ⟨v, h⟩ else ⟨a, Set.mem_insert a _⟩
  have hr : ∀ v ∈ A, (r v : V) = v := fun v hv => by simp only [r, dif_pos hv]
  have hvert : ∀ v ∈ K.vertices, (r v : V) = v := fun v hv => hr v (Set.mem_insert_of_mem a hv)
  have hrinj : Set.InjOn r K.vertices := fun x hx y hy hxy => by
    have := congrArg Subtype.val hxy
    rwa [hvert x hx, hvert y hy] at this
  have hK' := hK.map_of_injOn hrinj
  have hP' := hP.map_of_injOn hrinj
  have hs' : s.image r ∈ (K.map r).faces := ⟨s, hs, rfl⟩
  have ha' : r a ∉ (K.map r).vertices := by
    rw [vertices_map]
    rintro ⟨x, hx, hxa⟩
    have := congrArg Subtype.val hxa
    rw [hvert x hx, hr a (Set.mem_insert a _)] at this
    exact ha (this ▸ hx)
  have h1 := orientedPLHomeomorphic_map hP hK.finite_vertices.countable hrinj
  have h2 := orientedPLHomeomorphic_stellarSubdivision_of_countable hK' hP' hs' ha'
  have h3 := orientedPLHomeomorphic_map (hP'.stellarOrientation hK' hs' ha') (Set.to_countable _)
    (f := (Subtype.val : A → V)) Subtype.val_injective.injOn
  have e1 : (K.map r).map (Subtype.val : A → V) = K := by
    rw [map_map]
    conv_rhs => rw [← map_id K]
    exact map_congr fun x hx => hvert x hx
  have e2 : (s.image r).image (Subtype.val : A → V) = s := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := s)]
    exact Finset.image_congr fun x hx => hvert x (subset_vertices_of_mem hs hx)
  have e3 : (fun w : Fin 4 → A => (Subtype.val : A → V) ∘ w) '' ((fun v => r ∘ v) '' P) = P := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id P]
    refine Set.image_congr fun v hv => ?_
    funext i
    exact hvert (v i) (subset_vertices_of_mem (hP.1 v hv).2
      (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))))
  rw [← stellarSubdivision_map _ Subtype.val_injective, ← stellarOrientation_map _
    Subtype.val_injective, e1, e2, e3, hr a (Set.mem_insert a _)] at h3
  exact h1.trans (h2.trans h3)

/-- The two ends of a stellar move that starts at a singular 3-manifold are related. -/
theorem IsStellarMoveB.orientedPLHomeomorphic
    {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)} (h : IsStellarMoveB X Y)
    (hX : X.1.IsSingularManifold) : IsPLInvariant.OrientedPLHomeomorphic X.1 X.2 Y.1 Y.2 := by
  obtain ⟨hP, ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩⟩ := h
  · exact orientedPLHomeomorphic_stellarSubdivision hX hP hs ha
  · exact orientedPLHomeomorphic_map hP hX.finite_vertices.countable hf

/-- The boundary of the 4-simplex with its standard orientation is related to itself with the
opposite orientation: exchanging two vertices reverses the orientation. -/
theorem orientedPLHomeomorphic_skeleton_opposite :
    IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (skeleton (Fin 5) 3) {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
  have h := orientedPLHomeomorphic_map isOrientation_skeleton
    (Set.to_countable _) (f := Equiv.swap (0 : Fin 5) 1) (Equiv.injective _).injOn
  rwa [skeleton_map_equiv,
    image_simplexBoundaryOrientation_of_sign_eq_neg_one (Equiv.Perm.sign_swap (by decide))] at h

omit [DecidableEq V] in
/-- A relabelling that is injective on the vertices does not change the cardinalities of the
faces. -/
theorem exists_card_eq_map_iff {f : V → W} (hf : Set.InjOn f K.vertices)
    (n : ℕ) : (∃ t ∈ (K.map f).faces, t.card = n) ↔ ∃ t ∈ K.faces, t.card = n := by
  have hcard : ∀ u ∈ K.faces, (u.image f).card = u.card := fun u hu =>
    Finset.card_image_of_injOn fun x hx y hy hxy =>
      hf (subset_vertices_of_mem hu (Finset.mem_coe.2 hx))
        (subset_vertices_of_mem hu (Finset.mem_coe.2 hy)) hxy
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (hcard u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.image f, ⟨u, hu, rfl⟩, hcard u hu⟩

/-- A stellar move does not change the cardinalities of the faces. -/
theorem IsStellarMoveB.exists_card_eq_iff
    {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)} (h : IsStellarMoveB X Y) (n : ℕ) :
    (∃ t ∈ X.1.faces, t.card = n) ↔ ∃ t ∈ Y.1.faces, t.card = n := by
  obtain ⟨-, ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩⟩ := h
  · exact (exists_card_eq_stellarSubdivision_iff hs ha n).symm
  · exact (exists_card_eq_map_iff hf n).symm

/-- Related complexes have faces of the same cardinalities: they have the same dimension. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.exists_card_eq_iff
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) (n : ℕ) :
    (∃ t ∈ K.faces, t.card = n) ↔ ∃ t ∈ L.faces, t.card = n := by
  obtain ⟨-, -, f, g, hf, hg, e⟩ := h
  have hequiv : Equivalence fun X Y : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) =>
      ((∃ t ∈ X.1.faces, t.card = n) ↔ ∃ t ∈ Y.1.faces, t.card = n) :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have key := hequiv.eqvGen_iff.mp
    (Relation.EqvGen.mono (fun X Y hXY => IsStellarMoveB.exists_card_eq_iff hXY n) _ _ e)
  exact (exists_card_eq_map_iff hf n).symm.trans (key.trans (exists_card_eq_map_iff hg n))

/-- A stellar move between pairs does not change whether the set of positive orderings is
empty. -/
theorem IsStellarMoveB.eq_empty_iff
    {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)} (h : IsStellarMoveB X Y) :
    X.2 = ∅ ↔ Y.2 = ∅ := by
  obtain ⟨-, ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩⟩ := h
  · constructor
    · intro hX
      rw [Set.eq_empty_iff_forall_notMem]
      rintro w (⟨hw, -⟩ | ⟨v, hv, -⟩)
      · rw [hX] at hw
        exact hw
      · rw [hX] at hv
        exact hv
    · intro hY
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      by_cases hsv : s ⊆ Finset.univ.image v
      · obtain ⟨x, hx⟩ := (X.1.isRelLowerSet_faces hs).1
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hsv hx)
        have : Function.update v i a ∈ stellarOrientation X.2 s a :=
          Or.inr ⟨v, hv, i, hsv, hi ▸ hx, rfl⟩
        rw [show stellarOrientation X.2 s a = ∅ from hY] at this
        exact this
      · have : v ∈ stellarOrientation X.2 s a := Or.inl ⟨hv, hsv⟩
        rw [show stellarOrientation X.2 s a = ∅ from hY] at this
        exact this
  · exact (Set.image_eq_empty).symm

/-- For related pairs, the set of positive orderings of one is empty exactly when that of the
other is. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.eq_empty_iff
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) : P = ∅ ↔ Q = ∅ := by
  obtain ⟨-, -, f, g, hf, hg, e⟩ := h
  have hequiv : Equivalence fun X Y : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) =>
      (X.2 = ∅ ↔ Y.2 = ∅) :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have key := hequiv.eqvGen_iff.mp
    (Relation.EqvGen.mono (fun X Y hXY => IsStellarMoveB.eq_empty_iff hXY) _ _ e)
  exact (Set.image_eq_empty).symm.trans (key.trans Set.image_eq_empty)

section invariants

/-- A set of orderings of vertices is an orientation as soon as its image under a renaming that
is injective on the vertices is an orientation of the renamed complex. -/
theorem IsOrientation.of_map {f : V → W} (hf : Set.InjOn f K.vertices)
    (hP : ∀ v ∈ P, ∀ i, v i ∈ K.vertices)
    (h : (K.map f).IsOrientation ((fun v => f ∘ v) '' P)) : K.IsOrientation P := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hP0 : P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v _ => hV.elim (v 0)
    rw [hP0]
    exact ⟨fun v hv => absurd hv (Set.notMem_empty v), fun v _ _ => hV.elim (v 0),
      fun v _ _ _ _ _ _ _ => hV.elim (v 0), Set.toFinite _,
      fun t ht => (nonempty_of_mem ht).elim fun x _ => hV.elim x⟩
  · classical
    let g : W → V := Function.invFunOn f K.vertices
    have hg : ∀ x ∈ K.vertices, g (f x) = x := fun x hx => hf.leftInvOn_invFunOn hx
    have hginj : Set.InjOn g (K.map f).vertices := by
      rw [vertices_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [hg x hx, hg y hy] at hxy
      rw [hxy]
    have hmap : (K.map f).map g = K := by
      rw [map_map]
      conv_rhs => rw [← map_id K]
      exact map_congr fun x hx => hg x hx
    have himg : (fun w => g ∘ w) '' ((fun v => f ∘ v) '' P) = P := by
      rw [Set.image_image]
      conv_rhs => rw [← Set.image_id P]
      refine Set.image_congr fun v hv => ?_
      funext i
      exact hg (v i) (hP v hv i)
    have key := h.map_of_injOn hginj
    rwa [hmap, himg] at key

/-- A complex related to a singular 3-manifold is a singular 3-manifold. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.isSingularManifold
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) (hK : K.IsSingularManifold) :
    L.IsSingularManifold := by
  obtain ⟨hP, -, f, g, hf, hg, e⟩ := h
  exact IsSingularManifold.of_map hg
    (eqvGen_isStellarMove_eq (C := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) e
      (hK.map_of_injOn hf) (hP.map_of_injOn hf)).2.1

end invariants

end orientedPLHomeomorphic

section disconnected

variable {V W : Type*} {K : PreAbstractSimplicialComplex V}

/-- A complex is disconnected if some set `S` of points contains a vertex, misses a vertex, and
contains each face as soon as it contains one of its points. -/
def IsDisconnected (K : PreAbstractSimplicialComplex V) : Prop :=
  ∃ S : Set V, (∃ x ∈ K.vertices, x ∈ S) ∧ (∃ x ∈ K.vertices, x ∉ S) ∧
    ∀ t ∈ K.faces, ∀ x ∈ t, ∀ y ∈ t, x ∈ S → y ∈ S

/-- A relabelling that is injective on the vertices does not change whether a complex is
disconnected. -/
theorem isDisconnected_map_iff [DecidableEq W] {f : V → W} (hf : Set.InjOn f K.vertices) :
    (K.map f).IsDisconnected ↔ K.IsDisconnected := by
  constructor
  · rintro ⟨S, ⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩, hS⟩
    rw [vertices_map] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    refine ⟨f ⁻¹' S, ⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩, fun t ht u hu v hv huS => ?_⟩
    exact hS (t.image f) ⟨t, ht, rfl⟩ (f u) (Finset.mem_image_of_mem f hu) (f v)
      (Finset.mem_image_of_mem f hv) huS
  · rintro ⟨S, ⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩, hS⟩
    refine ⟨f '' (S ∩ K.vertices), ⟨f x, ?_, x, ⟨hxS, hx⟩, rfl⟩, ⟨f y, ?_, ?_⟩, ?_⟩
    · rw [vertices_map]
      exact ⟨x, hx, rfl⟩
    · rw [vertices_map]
      exact ⟨y, hy, rfl⟩
    · rintro ⟨z, ⟨hzS, hz⟩, hzy⟩
      exact hyS (hf hz hy hzy ▸ hzS)
    · rintro _ ⟨t, ht, rfl⟩ _ hu' _ hv' ⟨z, ⟨hzS, hz⟩, hzu⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
      have huK := subset_vertices_of_mem ht (Finset.mem_coe.2 hu)
      have hvK := subset_vertices_of_mem ht (Finset.mem_coe.2 hv)
      have hzu' : z = u := hf hz huK hzu
      exact ⟨v, ⟨hS t ht u hu v hv (hzu' ▸ hzS), hvK⟩, rfl⟩

variable [DecidableEq V] {s : Finset V} {a : V}

/-- A stellar subdivision on a face, with a new vertex, does not change whether a complex is
disconnected. -/
theorem isDisconnected_stellarSubdivision_iff (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    (K.stellarSubdivisionB s a).IsDisconnected ↔ K.IsDisconnected := by
  have hne : s.Nonempty := nonempty_of_mem hs
  obtain ⟨x₀, hx₀⟩ := hne
  have has : a ∉ s := notMem_of_notMem_vertices ha hs
  -- the new vertex is joined by an edge to each point that spans a face of `K` with `s`
  have hedge : ∀ y, y ≠ a → ¬ s ⊆ {y} → insert y s ∈ K.faces →
      ({a, y} : Finset V) ∈ (K.stellarSubdivisionB s a).faces := by
    intro y hya hsy hy
    refine Or.inr ⟨Finset.mem_insert_self a _, ?_, ?_⟩
    · rwa [Finset.erase_insert (by simpa using hya.symm)]
    · rwa [Finset.erase_insert (by simpa using hya.symm), Finset.singleton_union]
  have hanew : ({a} : Finset V) ∈ (K.stellarSubdivisionB s a).faces := by
    refine Or.inr ⟨Finset.mem_singleton_self a, ?_, ?_⟩
    · rw [Finset.erase_singleton]
      exact fun h => Finset.notMem_empty x₀ (h hx₀)
    · rwa [Finset.erase_singleton, Finset.empty_union]
  constructor
  · rintro ⟨S, ⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩, hS⟩
    -- faces of the subdivision are constant, hence points of `s` agree with the new vertex
    have hsa : ∀ z ∈ s, ¬ s ⊆ {z} → (z ∈ S ↔ a ∈ S) := by
      intro z hz hsz
      have hza : z ≠ a := fun h => has (h ▸ hz)
      have he := hedge z hza hsz (by rwa [Finset.insert_eq_of_mem hz])
      exact ⟨hS _ he z (by simp) a (by simp), hS _ he a (by simp) z (by simp)⟩
    refine ⟨{z | (z ∈ s ∧ a ∈ S) ∨ (z ∉ s ∧ z ∈ S)}, ?_, ?_, ?_⟩
    · by_cases hxa : x = a
      · exact ⟨x₀, subset_vertices_of_mem hs (Finset.mem_coe.2 hx₀), Or.inl ⟨hx₀, hxa ▸ hxS⟩⟩
      · have hxK : ({x} : Finset V) ∈ K.faces := by
          rcases hx with ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · exact absurd (Finset.mem_singleton.mp h).symm hxa
        refine ⟨x, hxK, ?_⟩
        by_cases hxs : x ∈ s
        · refine Or.inl ⟨hxs, ?_⟩
          rcases hx with ⟨-, h⟩ | ⟨h, -⟩
          · exact (hsa x hxs h).mp hxS
          · exact absurd (Finset.mem_singleton.mp h).symm hxa
        · exact Or.inr ⟨hxs, hxS⟩
    · by_cases hya : y = a
      · refine ⟨x₀, subset_vertices_of_mem hs (Finset.mem_coe.2 hx₀), ?_⟩
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hyS (hya ▸ h)
        · exact h hx₀
      · have hyK : ({y} : Finset V) ∈ K.faces := by
          rcases hy with ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · exact absurd (Finset.mem_singleton.mp h).symm hya
        refine ⟨y, hyK, ?_⟩
        rintro (⟨hys, h⟩ | ⟨-, h⟩)
        · rcases hy with ⟨-, h'⟩ | ⟨h', -⟩
          · exact hyS ((hsa y hys h').mpr h)
          · exact hya (Finset.mem_singleton.mp h').symm
        · exact hyS h
    · intro t ht
      -- every point of `t` has the same status as in `S`, after `s` is identified with `a`
      have key : ∀ z ∈ t, (((z ∈ s ∧ a ∈ S) ∨ (z ∉ s ∧ z ∈ S)) ↔
          ((∃ w ∈ t, w ∈ s) ∧ a ∈ S) ∨ ((∀ w ∈ t, w ∉ s) ∧ z ∈ S)) := by
        intro z hz
        by_cases hts : ∃ w ∈ t, w ∈ s
        · obtain ⟨w, hwt, hws⟩ := hts
          have hzS : z ∉ s → (z ∈ S ↔ a ∈ S) := by
            intro hzs
            have hza : z ≠ a := fun h => notMem_of_notMem_vertices ha ht (h ▸ hz)
            by_cases hst : s ⊆ t
            · have hsz : ¬ s ⊆ {z} := fun h => hzs (Finset.mem_singleton.mp (h hws) ▸ hws)
              have he := hedge z hza hsz
                (mem_of_subset ht (Finset.insert_subset hz hst) (Finset.insert_nonempty _ _))
              exact ⟨hS _ he z (by simp) a (by simp), hS _ he a (by simp) z (by simp)⟩
            · have htS : t ∈ (K.stellarSubdivisionB s a).faces := Or.inl ⟨ht, hst⟩
              have hsw : ¬ s ⊆ {w} := fun h => hst fun u hu =>
                (Finset.mem_singleton.mp (h hu)) ▸ hwt
              have h1 := hsa w hws hsw
              exact ⟨fun h => h1.mp (hS t htS z hz w hwt h),
                fun h => hS t htS w hwt z hz (h1.mpr h)⟩
          constructor
          · rintro (⟨-, h⟩ | ⟨hzs, h⟩)
            · exact Or.inl ⟨⟨w, hwt, hws⟩, h⟩
            · exact Or.inl ⟨⟨w, hwt, hws⟩, (hzS hzs).mp h⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · by_cases hzs : z ∈ s
              · exact Or.inl ⟨hzs, h⟩
              · exact Or.inr ⟨hzs, (hzS hzs).mpr h⟩
            · exact absurd hws (h w hwt)
        · have hall : ∀ w ∈ t, w ∉ s := fun w hw hws => hts ⟨w, hw, hws⟩
          constructor
          · rintro (⟨hzs, -⟩ | ⟨-, h⟩)
            · exact absurd hzs (hall z hz)
            · exact Or.inr ⟨hall, h⟩
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h hts
            · exact Or.inr ⟨hall z hz, h⟩
      intro u hu v hv huS
      have huS' := (key u hu).mp huS
      refine (key v hv).mpr ?_
      rcases huS' with h | ⟨hall, huS'⟩
      · exact Or.inl h
      · refine Or.inr ⟨hall, ?_⟩
        have hst : ¬ s ⊆ t := fun h => hall x₀ (h hx₀) hx₀
        exact hS t (Or.inl ⟨ht, hst⟩) u hu v hv huS'
  · rintro ⟨S, ⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩, hS⟩
    -- each vertex of `K` has a vertex of the subdivision with the same status
    have hvert : ∀ z ∈ K.vertices, ∃ z' ∈ (K.stellarSubdivisionB s a).vertices,
        ((z' ∈ S ∧ z' ≠ a) ∨ (z' = a ∧ x₀ ∈ S)) ↔ z ∈ S := by
      intro z hz
      by_cases hsz : s ⊆ {z}
      · have hzx : x₀ = z := Finset.mem_singleton.mp (hsz hx₀)
        exact ⟨a, hanew, by simp [hzx]⟩
      · have hza : z ≠ a := fun h => ha (h ▸ hz)
        exact ⟨z, Or.inl ⟨hz, hsz⟩, by simp [hza]⟩
    refine ⟨{z | (z ∈ S ∧ z ≠ a) ∨ (z = a ∧ x₀ ∈ S)}, ?_, ?_, ?_⟩
    · obtain ⟨x', hx', h⟩ := hvert x hx
      exact ⟨x', hx', h.mpr hxS⟩
    · obtain ⟨y', hy', h⟩ := hvert y hy
      exact ⟨y', hy', fun h' => hyS (h.mp h')⟩
    · rintro t (⟨ht, -⟩ | ⟨hat, -, ht⟩) u hu v hv huS
      · have hua : u ≠ a := fun h => notMem_of_notMem_vertices ha ht (h ▸ hu)
        have hva : v ≠ a := fun h => notMem_of_notMem_vertices ha ht (h ▸ hv)
        rcases huS with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl ⟨hS t ht u hu v hv h, hva⟩
        · exact absurd h hua
      · -- all points of `t` other than `a` lie in a face of `K` with `x₀`
        have hmem : ∀ z ∈ t, z ≠ a → z ∈ t.erase a ∪ s := fun z hz hza =>
          Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hza, hz⟩)
        have hx₀' : x₀ ∈ t.erase a ∪ s := Finset.mem_union_right _ hx₀
        have hu' : (u ∈ S ∧ u ≠ a) ∨ (u = a ∧ x₀ ∈ S) := huS
        have hx₀S : x₀ ∈ S := by
          rcases hu' with ⟨h, hua⟩ | ⟨-, h⟩
          · exact hS _ ht u (hmem u hu hua) x₀ hx₀' h
          · exact h
        by_cases hva : v = a
        · exact Or.inr ⟨hva, hx₀S⟩
        · exact Or.inl ⟨hS _ ht x₀ hx₀' v (hmem v hv hva) hx₀S, hva⟩

/-- A stellar move does not change whether a complex is disconnected. -/
theorem IsStellarMoveB.isDisconnected_iff
    {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)} (h : IsStellarMoveB X Y) :
    X.1.IsDisconnected ↔ Y.1.IsDisconnected := by
  obtain ⟨-, ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩⟩ := h
  · exact (isDisconnected_stellarSubdivision_iff hs ha).symm
  · exact (isDisconnected_map_iff hf).symm

/-- Of two related complexes, one is disconnected exactly when the other is. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.isDisconnected_iff [DecidableEq W]
    {L : PreAbstractSimplicialComplex W} {P : Set (Fin 4 → V)} {Q : Set (Fin 4 → W)}
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) : K.IsDisconnected ↔ L.IsDisconnected := by
  obtain ⟨-, -, f, g, hf, hg, e⟩ := h
  have hequiv : Equivalence fun X Y : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) =>
      (X.1.IsDisconnected ↔ Y.1.IsDisconnected) :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  have key := hequiv.eqvGen_iff.mp
    (Relation.EqvGen.mono (fun X Y hXY => IsStellarMoveB.isDisconnected_iff hXY) _ _ e)
  exact (isDisconnected_map_iff hf).symm.trans (key.trans (isDisconnected_map_iff hg))

omit [DecidableEq V] in
/-- A skeleton of positive dimension of a simplex is not disconnected: any two of its vertices
span an edge. -/
theorem not_isDisconnected_skeleton {d : ℕ} (hd : 1 ≤ d) : ¬ (skeleton V d).IsDisconnected := by
  classical
  rintro ⟨S, ⟨x, -, hxS⟩, ⟨y, -, hyS⟩, hS⟩
  have hxy : x ≠ y := fun h => hyS (h ▸ hxS)
  have hface : ({x, y} : Finset V) ∈ (skeleton V d).faces := by
    rw [mem_faces_skeleton, Finset.card_pair hxy]
    exact ⟨Finset.insert_nonempty _ _, by omega⟩
  exact hyS (hS _ hface x (by simp) y (by simp) hxS)

/-- The disjoint union of two complexes that both have a vertex is disconnected. -/
theorem isDisconnected_map_inl_sup_map_inr [DecidableEq W] {L : PreAbstractSimplicialComplex W}
    (hK : K.vertices.Nonempty) (hL : L.vertices.Nonempty) :
    (K.map (Sum.inl : V → V ⊕ W) ⊔ L.map Sum.inr).IsDisconnected := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨y, hy⟩ := hL
  refine ⟨Set.range Sum.inl, ⟨Sum.inl x, Or.inl ⟨{x}, hx, by simp⟩, x, rfl⟩,
    ⟨Sum.inr y, Or.inr ⟨{y}, hy, by simp⟩, by simp⟩, ?_⟩
  rintro _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) u hu v hv huS
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨v, rfl⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hu
    simp at huS

/-- The union of orientations of two complexes without a common vertex is an orientation of
their union. -/
theorem IsOrientation.sup {L : PreAbstractSimplicialComplex V} {P Q : Set (Fin 4 → V)}
    (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    (h : ∀ x ∈ K.vertices, x ∉ L.vertices) : (K ⊔ L).IsOrientation (P ∪ Q) := by
  -- an ordering has its vertices in one of the two complexes only
  have hKL : ∀ v : Fin 4 → V, Finset.univ.image v ∈ K.faces → Finset.univ.image v ∉ L.faces :=
    fun v hv hv' => h (v 0) (subset_vertices_of_mem hv (by simp))
      (subset_vertices_of_mem hv' (by simp))
  have hQK : ∀ v : Fin 4 → V, Finset.univ.image v ∈ K.faces → v ∉ Q :=
    fun v hv hvQ => hKL v hv (hQ.1 v hvQ).2
  have hPL : ∀ v : Fin 4 → V, Finset.univ.image v ∈ L.faces → v ∉ P :=
    fun v hv hvP => hKL v (hP.1 v hvP).2 hv
  refine ⟨?_, ?_, ?_, hP.2.2.2.1.union hQ.2.2.2.1,
    fun t ht => ht.elim (hP.2.2.2.2 t) (hQ.2.2.2.2 t)⟩
  · rintro v (hv | hv)
    · exact ⟨(hP.1 v hv).1, Or.inl (hP.1 v hv).2⟩
    · exact ⟨(hQ.1 v hv).1, Or.inr (hQ.1 v hv).2⟩
  · rintro v hv (hvK | hvL) π
    · have hπ : Finset.univ.image (v ∘ π) ∈ K.faces := by rwa [image_comp_perm]
      have h1 : v ∘ π ∈ P ∪ Q ↔ v ∘ π ∈ P := ⟨fun h => h.resolve_right (hQK _ hπ), Or.inl⟩
      have h2 : v ∈ P ∪ Q ↔ v ∈ P := ⟨fun h => h.resolve_right (hQK _ hvK), Or.inl⟩
      rw [h1, h2]
      exact hP.2.1 v hv hvK π
    · have hπ : Finset.univ.image (v ∘ π) ∈ L.faces := by rwa [image_comp_perm]
      have h1 : v ∘ π ∈ P ∪ Q ↔ v ∘ π ∈ Q := ⟨fun h => h.resolve_left (hPL _ hπ), Or.inr⟩
      have h2 : v ∈ P ∪ Q ↔ v ∈ Q := ⟨fun h => h.resolve_left (hPL _ hvL), Or.inr⟩
      rw [h1, h2]
      exact hQ.2.1 v hv hvL π
  · rintro v w hv hvKL hw hwKL h0 hvw
    -- the two orderings share the vertex `v 1 = w 1`, so they lie in the same complex
    have h1 : v 1 = w 1 := hvw 1 (by decide)
    have hv1 : ∀ {M : PreAbstractSimplicialComplex V}, Finset.univ.image v ∈ M.faces →
        v 1 ∈ M.vertices := fun hM => subset_vertices_of_mem hM (by simp)
    have hw1 : ∀ {M : PreAbstractSimplicialComplex V}, Finset.univ.image w ∈ M.faces →
        w 1 ∈ M.vertices := fun hM => subset_vertices_of_mem hM (by simp)
    rcases hvKL with hvK | hvL
    · have hwK : Finset.univ.image w ∈ K.faces := by
        rcases hwKL with hwK | hwL
        · exact hwK
        · exact absurd (hw1 hwL) (h1 ▸ h _ (hv1 hvK))
      have h2 : v ∈ P ∪ Q ↔ v ∈ P := ⟨fun h => h.resolve_right (hQK _ hvK), Or.inl⟩
      have h3 : w ∈ P ∪ Q ↔ w ∈ P := ⟨fun h => h.resolve_right (hQK _ hwK), Or.inl⟩
      rw [h2, h3]
      exact hP.2.2.1 v w hv hvK hw hwK h0 hvw
    · have hwL : Finset.univ.image w ∈ L.faces := by
        rcases hwKL with hwK | hwL
        · exact absurd (hv1 hvL) (h1 ▸ h _ (hw1 hwK))
        · exact hwL
      have h2 : v ∈ P ∪ Q ↔ v ∈ Q := ⟨fun h => h.resolve_left (hPL _ hvL), Or.inr⟩
      have h3 : w ∈ P ∪ Q ↔ w ∈ Q := ⟨fun h => h.resolve_left (hPL _ hwL), Or.inr⟩
      rw [h2, h3]
      exact hQ.2.2.1 v w hv hvL hw hwL h0 hvw

end disconnected

section lift

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {s : Finset V} {a : V}

/-- Replacing an entry of an injective ordering by a point outside its image. -/
theorem injective_update_of_notMem {v : Fin 4 → V} (hv : Function.Injective v) (i : Fin 4)
    {x : V} (hx : x ∉ Finset.univ.image v) : Function.Injective (Function.update v i x) := by
  intro j k hjk
  by_cases hj : j = i <;> by_cases hk : k = i
  · rw [hj, hk]
  · rw [hj, Function.update_self, Function.update_of_ne hk] at hjk
    exact absurd (hjk ▸ Finset.mem_image_of_mem v (Finset.mem_univ k)) hx
  · rw [hk, Function.update_self, Function.update_of_ne hj] at hjk
    exact absurd (hjk ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)) hx
  · rw [Function.update_of_ne hj, Function.update_of_ne hk] at hjk
    exact hv hjk

/-- The image of an injective ordering in which one entry was replaced. -/
theorem image_update_of_injective {v : Fin 4 → V} (hv : Function.Injective v) (i : Fin 4)
    (x : V) : Finset.univ.image (Function.update v i x) =
      insert x ((Finset.univ.image v).erase (v i)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · exact Or.inl (by rw [hj, Function.update_self])
    · rw [Function.update_of_ne hj]
      exact Or.inr ⟨fun h => hj (hv h), j, rfl⟩
  · rintro (rfl | ⟨hy, j, rfl⟩)
    · exact ⟨i, Function.update_self ..⟩
    · have hj : j ≠ i := fun h => hy (h ▸ rfl)
      exact ⟨j, Function.update_of_ne hj ..⟩

/-- In an ordering of a tetrahedron of `K` containing `s`, replacing an entry in `s` by the new
vertex gives an ordering of a tetrahedron of the stellar subdivision. -/
theorem image_update_mem_stellarSubdivision (ha : a ∉ K.vertices) {v : Fin 4 → V}
    (hv : Function.Injective v) (hvK : Finset.univ.image v ∈ K.faces)
    (hsv : s ⊆ Finset.univ.image v) {i : Fin 4} (hi : v i ∈ s) :
    Function.Injective (Function.update v i a) ∧
      Finset.univ.image (Function.update v i a) ∈ (K.stellarSubdivisionB s a).faces := by
  have hav : a ∉ Finset.univ.image v := notMem_of_notMem_vertices ha hvK
  refine ⟨injective_update_of_notMem hv i hav, ?_⟩
  rw [image_update_of_injective hv]
  have herase : (insert a ((Finset.univ.image v).erase (v i))).erase a =
      (Finset.univ.image v).erase (v i) :=
    Finset.erase_insert fun h => hav (Finset.mem_of_mem_erase h)
  refine Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
  · rw [herase]
    exact fun h => Finset.notMem_erase _ _ (h hi)
  · rw [herase]
    have : (Finset.univ.image v).erase (v i) ∪ s = Finset.univ.image v := by
      ext y
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨-, h⟩ | h)
        · exact h
        · exact hsv h
      · intro h
        by_cases hy : y = v i
        · exact Or.inr (hy ▸ hi)
        · exact Or.inl ⟨hy, h⟩
    rwa [this]

/-- In an ordering of a tetrahedron of `K` containing `s`, the sign in an orientation of the
stellar subdivision of the ordering in which an entry in `s` is replaced by the new vertex does
not depend on the entry. -/
theorem IsOrientation.update_mem_iff_update_mem {P' : Set (Fin 4 → V)}
    (hP' : (K.stellarSubdivisionB s a).IsOrientation P') (ha : a ∉ K.vertices)
    {v : Fin 4 → V} (hv : Function.Injective v) (hvK : Finset.univ.image v ∈ K.faces)
    (hsv : s ⊆ Finset.univ.image v) {i j : Fin 4} (hi : v i ∈ s) (hj : v j ∈ s) :
    Function.update v i a ∈ P' ↔ Function.update v j a ∈ P' := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨h1, h1'⟩ := image_update_mem_stellarSubdivision ha hv hvK hsv hi
  obtain ⟨h2, h2'⟩ := image_update_mem_stellarSubdivision ha hv hvK hsv hj
  have hav : ∀ k, v k ≠ a := fun k h =>
    notMem_of_notMem_vertices ha hvK (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ k))
  have key := hP'.mem_iff_notMem_of_eq_off (v := Function.update v i a ∘ swap i j)
    (w := Function.update v j a) (h1.comp (swap i j).injective)
    (by rw [image_comp_perm]; exact h1') h2 h2' i
    (by
      simp only [Function.comp_apply, swap_apply_left, Function.update_of_ne (Ne.symm hij),
        Function.update_of_ne hij]
      exact fun h => hij (hv h).symm)
    (fun k hk => by
      by_cases hkj : k = j
      · subst hkj
        simp
      · simp [swap_apply_of_ne_of_ne hk hkj, Function.update_of_ne hk,
          Function.update_of_ne hkj])
  rw [hP'.comp_swap_mem_iff h1 h1' hij] at key
  tauto

/-- An orientation of the stellar subdivision of a complex of dimension at most three on a face,
with a new vertex, is induced by an orientation of the complex. -/
theorem IsOrientation.exists_stellarOrientation_eq {P' : Set (Fin 4 → V)}
    (hP' : (K.stellarSubdivisionB s a).IsOrientation P') (hK : ∀ t ∈ K.faces, t.card ≤ 4)
    (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    ∃ P : Set (Fin 4 → V), K.IsOrientation P ∧
      PreAbstractSimplicialComplex.stellarOrientation P s a = P' := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem hs
  have has : a ∉ s := notMem_of_notMem_vertices ha hs
  -- orderings of tetrahedra of `K` not containing `s` are orderings in the subdivision
  have hold : ∀ v : Fin 4 → V, Finset.univ.image v ∈ K.faces → ¬ s ⊆ Finset.univ.image v →
      Finset.univ.image v ∈ (K.stellarSubdivisionB s a).faces := fun v hv hsv => Or.inl ⟨hv, hsv⟩
  let P : Set (Fin 4 → V) := {v | Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧
    ((¬ s ⊆ Finset.univ.image v ∧ v ∈ P') ∨
      (s ⊆ Finset.univ.image v ∧ ∃ i, v i ∈ s ∧ Function.update v i a ∈ P'))}
  have hPold : ∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
      ¬ s ⊆ Finset.univ.image v → (v ∈ P ↔ v ∈ P') := by
    intro v hv hvK hsv
    constructor
    · rintro ⟨-, -, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd h hsv
    · exact fun h => ⟨hv, hvK, Or.inl ⟨hsv, h⟩⟩
  have hPnew : ∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
      s ⊆ Finset.univ.image v → ∀ i, v i ∈ s → (v ∈ P ↔ Function.update v i a ∈ P') := by
    intro v hv hvK hsv i hi
    constructor
    · rintro ⟨-, -, ⟨h, -⟩ | ⟨-, j, hj, h⟩⟩
      · exact absurd hsv h
      · exact (hP'.update_mem_iff_update_mem ha hv hvK hsv hj hi).mp h
    · exact fun h => ⟨hv, hvK, Or.inr ⟨hsv, i, hi, h⟩⟩
  have hindex : ∀ v : Fin 4 → V, s ⊆ Finset.univ.image v → ∃ i, v i ∈ s := by
    intro v hsv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hsv hx₀)
    exact ⟨i, hi ▸ hx₀⟩
  refine ⟨P, ⟨fun v hv => ⟨hv.1, hv.2.1⟩, ?_, ?_, ?_, hK⟩, ?_⟩
  · intro v hv hvK π
    have hπ : Function.Injective (v ∘ π) := hv.comp π.injective
    have hπK : Finset.univ.image (v ∘ π) ∈ K.faces := by rwa [image_comp_perm]
    by_cases hsv : s ⊆ Finset.univ.image v
    · obtain ⟨i, hi⟩ := hindex v hsv
      have hsπ : s ⊆ Finset.univ.image (v ∘ π) := by rwa [image_comp_perm]
      have hi' : (v ∘ π) (π.symm i) ∈ s := by simpa using hi
      rw [hPnew v hv hvK hsv i hi, hPnew (v ∘ π) hπ hπK hsπ (π.symm i) hi',
        ← Function.update_comp_equiv]
      obtain ⟨h1, h1'⟩ := image_update_mem_stellarSubdivision ha hv hvK hsv hi
      exact hP'.comp_perm_mem_iff h1 h1' π
    · have hsπ : ¬ s ⊆ Finset.univ.image (v ∘ π) := by rwa [image_comp_perm]
      rw [hPold v hv hvK hsv, hPold (v ∘ π) hπ hπK hsπ]
      exact hP'.comp_perm_mem_iff hv (hold v hvK hsv) π
  · intro v w hv hvK hw hwK h0 hoff
    -- a point of `s` in the image of both orderings sits at a common position other than `0`
    have hcommon : ∀ i, v i ∈ s → s ⊆ Finset.univ.image w → i ≠ 0 := by
      rintro i hi hsw rfl
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hsw hi)
      by_cases hj0 : j = 0
      · exact h0 (hj0 ▸ hj).symm
      · rw [← hoff j hj0] at hj
        exact hj0 (hv hj)
    have hcommon' : ∀ i, w i ∈ s → s ⊆ Finset.univ.image v → i ≠ 0 := by
      rintro i hi hsv rfl
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hsv hi)
      by_cases hj0 : j = 0
      · exact h0 (hj0 ▸ hj)
      · rw [hoff j hj0] at hj
        exact hj0 (hw hj)
    by_cases hsv : s ⊆ Finset.univ.image v <;> by_cases hsw : s ⊆ Finset.univ.image w
    · obtain ⟨i, hi⟩ := hindex v hsv
      have hi0 : i ≠ 0 := hcommon i hi hsw
      have hi' : w i ∈ s := hoff i hi0 ▸ hi
      obtain ⟨h1, h1'⟩ := image_update_mem_stellarSubdivision ha hv hvK hsv hi
      obtain ⟨h2, h2'⟩ := image_update_mem_stellarSubdivision ha hw hwK hsw hi'
      rw [hPnew v hv hvK hsv i hi, hPnew w hw hwK hsw i hi']
      refine hP'.2.2.1 _ _ h1 h1' h2 h2' ?_ fun j hj => ?_
      · rwa [Function.update_of_ne (Ne.symm hi0), Function.update_of_ne (Ne.symm hi0)]
      · by_cases hji : j = i
        · rw [hji, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji, hoff j hj]
    · -- `v 0` is the only point of `s` missing in the image of `w`
      have hv0 : v 0 ∈ s := by
        by_contra hv0
        refine hsw fun y hy => ?_
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hsv hy)
        have hj0 : j ≠ 0 := fun h => hv0 (h ▸ hj ▸ hy)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (hoff j hj0) ▸ hj⟩
      obtain ⟨h1, h1'⟩ := image_update_mem_stellarSubdivision ha hv hvK hsv hv0
      rw [hPnew v hv hvK hsv 0 hv0, hPold w hw hwK hsw]
      refine hP'.2.2.1 _ _ h1 h1' hw (hold w hwK hsw) ?_ fun j hj => ?_
      · rw [Function.update_self]
        exact fun h => notMem_of_notMem_vertices ha hwK
          (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ 0))
      · rw [Function.update_of_ne hj, hoff j hj]
    · have hw0 : w 0 ∈ s := by
        by_contra hw0
        refine hsv fun y hy => ?_
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hsw hy)
        have hj0 : j ≠ 0 := fun h => hw0 (h ▸ hj ▸ hy)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (hoff j hj0).symm ▸ hj⟩
      obtain ⟨h2, h2'⟩ := image_update_mem_stellarSubdivision ha hw hwK hsw hw0
      rw [hPold v hv hvK hsv, hPnew w hw hwK hsw 0 hw0]
      refine hP'.2.2.1 _ _ hv (hold v hvK hsv) h2 h2' ?_ fun j hj => ?_
      · rw [Function.update_self]
        exact fun h => notMem_of_notMem_vertices ha hvK
          (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ 0))
      · rw [Function.update_of_ne hj, hoff j hj]
    · rw [hPold v hv hvK hsv, hPold w hw hwK hsw]
      exact hP'.2.2.1 v w hv (hold v hvK hsv) hw (hold w hwK hsw) h0 hoff
  · -- a face of `K` is a face of the subdivision, or contains `s` and comes from one by putting
    -- `x₀` in the place of `a`
    refine (hP'.2.2.2.1.union (hP'.2.2.2.1.image fun u => insert x₀ (u.erase a))).subset
      fun t ht => ?_
    by_cases hst : s ⊆ t
    · have hat : a ∉ t := notMem_of_notMem_vertices ha ht
      have hat' : a ∉ t.erase x₀ := fun h => hat (Finset.mem_of_mem_erase h)
      refine Or.inr ⟨insert a (t.erase x₀), Or.inr ⟨Finset.mem_insert_self a _, ?_, ?_⟩, ?_⟩
      · rw [Finset.erase_insert hat']
        exact fun h => Finset.notMem_erase x₀ t (h hx₀)
      · rw [Finset.erase_insert hat']
        convert ht using 1
        ext z
        simp only [Finset.mem_union, Finset.mem_erase]
        exact ⟨fun h => h.elim And.right (fun h => hst h), fun h =>
          if hz : z = x₀ then Or.inr (hz ▸ hx₀) else Or.inl ⟨hz, h⟩⟩
      · show insert x₀ ((insert a (t.erase x₀)).erase a) = t
        rw [Finset.erase_insert hat', Finset.insert_erase (hst hx₀)]
    · exact Or.inl (Or.inl ⟨ht, hst⟩)
  · ext w
    constructor
    · rintro (⟨hw, hsw⟩ | ⟨v, hv, i, hsv, hi, rfl⟩)
      · exact (hPold w hw.1 hw.2.1 hsw).mp hw
      · exact (hPnew v hv.1 hv.2.1 hsv i hi).mp hv
    · intro hw
      obtain ⟨hwinj, hwK'⟩ := hP'.1 w hw
      rcases hwK' with ⟨hwK, hsw⟩ | ⟨haw, hsw, hwK⟩
      · exact Or.inl ⟨(hPold w hwinj hwK hsw).mpr hw, hsw⟩
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp haw
        -- the tetrahedron of `K` above `w` has one vertex `x` of `s` in place of `a`
        obtain ⟨x, hxs, hx⟩ : ∃ x ∈ s, x ∉ (Finset.univ.image w).erase a := by
          by_contra h
          push Not at h
          exact hsw h
        have hxa : x ≠ a := fun h => has (h ▸ hxs)
        have hxw : x ∉ Finset.univ.image w := fun h => hx (Finset.mem_erase.mpr ⟨hxa, h⟩)
        have hcard : (Finset.univ.image w).card = 4 := by
          rw [Finset.card_image_of_injective _ hwinj]
          rfl
        have himg : insert x ((Finset.univ.image w).erase a) =
            (Finset.univ.image w).erase a ∪ s := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Finset.mem_union_right _ hxs
            · exact Finset.mem_union_left _ hy
          · rw [Finset.card_insert_of_notMem hx, Finset.card_erase_of_mem haw, hcard]
            exact hK _ hwK
        let v : Fin 4 → V := Function.update w i x
        have hv : Function.Injective v := injective_update_of_notMem hwinj i hxw
        have hvimg : Finset.univ.image v = (Finset.univ.image w).erase a ∪ s := by
          rw [image_update_of_injective hwinj, hi, himg]
        have hvK : Finset.univ.image v ∈ K.faces := by rwa [hvimg]
        have hsv : s ⊆ Finset.univ.image v := by
          rw [hvimg]
          exact Finset.subset_union_right
        have hvi : v i ∈ s := by
          change Function.update w i x i ∈ s
          rwa [Function.update_self]
        have hupd : Function.update v i a = w := by
          change Function.update (Function.update w i x) i a = w
          rw [Function.update_idem, ← hi, Function.update_eq_self]
        refine Or.inr ⟨v, (hPnew v hv hvK hsv i hvi).mpr (hupd ▸ hw), i, hsv, hvi, hupd.symm⟩

/-- If two orientations of a complex induce the same orientation on a stellar subdivision on a
face with a new vertex, the first is contained in the second. -/
theorem IsOrientation.subset_of_stellarOrientation_eq {P P₂ : Set (Fin 4 → V)}
    (hP : K.IsOrientation P) (hP₂ : K.IsOrientation P₂) (hs : s ∈ K.faces)
    (ha : a ∉ K.vertices)
    (h : PreAbstractSimplicialComplex.stellarOrientation P s a =
      PreAbstractSimplicialComplex.stellarOrientation P₂ s a) : P ⊆ P₂ := by
  intro v hv
  obtain ⟨hvinj, hvK⟩ := hP.1 v hv
  have hav : ∀ {u : Fin 4 → V}, Finset.univ.image u ∈ K.faces → ∀ k, u k ≠ a := fun hu k hk =>
    notMem_of_notMem_vertices ha hu (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
  by_cases hsv : s ⊆ Finset.univ.image v
  · obtain ⟨x, hx⟩ := nonempty_of_mem hs
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hsv hx)
    have hmem : Function.update v i a ∈
        PreAbstractSimplicialComplex.stellarOrientation P₂ s a := by
      rw [← h]
      exact Or.inr ⟨v, hv, i, hsv, hi ▸ hx, rfl⟩
    rcases hmem with ⟨hv₂, -⟩ | ⟨u, hu, j, hsu, huj, huv⟩
    · exact absurd (Function.update_self i a v) (hav (hP₂.1 _ hv₂).2 i)
    · obtain ⟨huinj, huK⟩ := hP₂.1 u hu
      have hij : i = j := by
        by_contra hij
        have := congrFun huv i
        rw [Function.update_self, Function.update_of_ne hij] at this
        exact hav huK i this.symm
      subst hij
      have hoff : ∀ k, k ≠ i → v k = u k := fun k hk => by
        have := congrFun huv k
        rwa [Function.update_of_ne hk, Function.update_of_ne hk] at this
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (hsv huj)
      have hki : k = i := by
        by_contra hki
        rw [hoff k hki] at hk
        exact hki (huinj hk)
      have huv' : u = v := by
        funext l
        by_cases hl : l = i
        · rw [hl, ← hk, hki]
        · exact (hoff l hl).symm
      exact huv' ▸ hu
  · have hmem : v ∈ PreAbstractSimplicialComplex.stellarOrientation P₂ s a := by
      rw [← h]
      exact Or.inl ⟨hv, hsv⟩
    rcases hmem with ⟨hv₂, -⟩ | ⟨u, hu, i, -, -, rfl⟩
    · exact hv₂
    · exact absurd (Function.update_self i a u) (hav hvK i)

/-- An orientation of a complex renamed by a map that is injective on the vertices is the image
of an orientation of the complex. -/
theorem IsOrientation.exists_image_eq {f : V → W} (hf : Set.InjOn f K.vertices)
    {Q : Set (Fin 4 → W)} (hQ : (K.map f).IsOrientation Q) :
    ∃ P : Set (Fin 4 → V), K.IsOrientation P ∧ (fun v => f ∘ v) '' P = Q := by
  have himg : (fun v => f ∘ v) '' {v : Fin 4 → V | (∀ i, v i ∈ K.vertices) ∧ f ∘ v ∈ Q} = Q := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv.2
    · intro hw
      obtain ⟨t, ht, htw⟩ := (hQ.1 w hw).2
      have hex : ∀ i, ∃ x ∈ t, f x = w i := fun i => by
        have : w i ∈ t.image f := by
          rw [show t.image f = Finset.univ.image w from htw]
          exact Finset.mem_image_of_mem w (Finset.mem_univ i)
        exact Finset.mem_image.mp this
      choose v hvt hvw using hex
      have hfv : f ∘ v = w := funext hvw
      exact ⟨v, ⟨fun i => subset_vertices_of_mem ht (Finset.mem_coe.2 (hvt i)), hfv ▸ hw⟩, hfv⟩
  exact ⟨_, IsOrientation.of_map hf (fun v hv i => hv.1 i) (himg.symm ▸ hQ), himg⟩

/-- Orientations follow unoriented stellar moves: if two complexes on one vertex type are joined
by a chain of stellar subdivisions on faces with new vertices, inverses of such subdivisions
and renamings that are injective on the vertices, and the first is a singular 3-manifold with
an orientation, then the second has an orientation for which the chain is a chain of oriented
stellar moves. -/
theorem IsOrientation.exists_eqvGen_isStellarMove {X Y : PreAbstractSimplicialComplex V}
    (h : Relation.EqvGen (fun X Y : PreAbstractSimplicialComplex V =>
      (∃ s ∈ X.faces, ∃ a : V, a ∉ X.vertices ∧ Y = X.stellarSubdivisionB s a) ∨
        ∃ f : V → V, Set.InjOn f X.vertices ∧ Y = X.map f) X Y)
    (hX : X.IsSingularManifold) {P : Set (Fin 4 → V)} (hP : X.IsOrientation P) :
    ∃ Q : Set (Fin 4 → V), Y.IsOrientation Q ∧ Relation.EqvGen IsStellarMoveB (X, P) (Y, Q) := by
  -- the symmetric statement, proved along the chain
  have key : (X.IsSingularManifold ↔ Y.IsSingularManifold) ∧
      (X.IsSingularManifold → ∀ P : Set (Fin 4 → V), X.IsOrientation P →
        ∃ Q : Set (Fin 4 → V), Y.IsOrientation Q ∧ Relation.EqvGen IsStellarMoveB (X, P) (Y, Q)) ∧
      (Y.IsSingularManifold → ∀ Q : Set (Fin 4 → V), Y.IsOrientation Q →
        ∃ P : Set (Fin 4 → V), X.IsOrientation P ∧
          Relation.EqvGen IsStellarMoveB (Y, Q) (X, P)) := by
    clear hX hP
    induction h with
    | rel X Y hXY =>
      rcases hXY with ⟨s, hs, a, ha, rfl⟩ | ⟨f, hf, rfl⟩
      · refine ⟨⟨fun hX => hX.stellarSubdivisionB hs ha,
          fun hY => IsSingularManifold.of_stellarSubdivision hs ha hY⟩, fun hX P hP => ?_,
          fun hY Q hQ => ?_⟩
        · exact ⟨_, hP.stellarOrientation hX hs ha,
            Relation.EqvGen.rel _ _ ⟨hP, Or.inl ⟨s, hs, a, ha, rfl⟩⟩⟩
        · have hX := IsSingularManifold.of_stellarSubdivision hs ha hY
          obtain ⟨P, hP, rfl⟩ := hQ.exists_stellarOrientation_eq hX.2.1 hs ha
          exact ⟨P, hP, Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ ⟨hP, Or.inl ⟨s, hs, a, ha, rfl⟩⟩)⟩
      · refine ⟨⟨fun hX => hX.map_of_injOn hf, fun hY => IsSingularManifold.of_map hf hY⟩,
          fun hX P hP => ?_, fun hY Q hQ => ?_⟩
        · exact ⟨_, hP.map_of_injOn hf, Relation.EqvGen.rel _ _ ⟨hP, Or.inr ⟨f, hf, rfl⟩⟩⟩
        · obtain ⟨P, hP, rfl⟩ := hQ.exists_image_eq hf
          exact ⟨P, hP, Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ ⟨hP, Or.inr ⟨f, hf, rfl⟩⟩)⟩
    | refl X =>
      exact ⟨Iff.rfl, fun _ P hP => ⟨P, hP, Relation.EqvGen.refl _⟩,
        fun _ Q hQ => ⟨Q, hQ, Relation.EqvGen.refl _⟩⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, ih.2.2, ih.2.1⟩
    | trans X Y Z _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun hX P hP => ?_, fun hZ R hR => ?_⟩
      · obtain ⟨Q, hQ, e1⟩ := ih1.2.1 hX P hP
        obtain ⟨R, hR, e2⟩ := ih2.2.1 (ih1.1.mp hX) Q hQ
        exact ⟨R, hR, Relation.EqvGen.trans _ _ _ e1 e2⟩
      · obtain ⟨Q, hQ, e2⟩ := ih2.2.2 hZ R hR
        obtain ⟨P, hP, e1⟩ := ih1.2.2 (ih2.1.mpr hZ) Q hQ
        exact ⟨P, hP, Relation.EqvGen.trans _ _ _ e2 e1⟩
  exact key.2.1 hX P hP

/-- Forgetting the orientations: related complexes are joined, after their vertices are renamed
by natural numbers, by a chain of stellar subdivisions on faces with new vertices, inverses of
such subdivisions and renamings that are injective on the vertices. -/
theorem IsPLInvariant.OrientedPLHomeomorphic.exists_eqvGen {L : PreAbstractSimplicialComplex W}
    {P : Set (Fin 4 → V)} {Q : Set (Fin 4 → W)} (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) :
    ∃ (f : V → ℕ) (g : W → ℕ), Set.InjOn f K.vertices ∧ Set.InjOn g L.vertices ∧
      Relation.EqvGen (fun X Y : PreAbstractSimplicialComplex ℕ =>
        (∃ s ∈ X.faces, ∃ a : ℕ, a ∉ X.vertices ∧ Y = X.stellarSubdivisionB s a) ∨
          ∃ φ : ℕ → ℕ, Set.InjOn φ X.vertices ∧ Y = X.map φ) (K.map f) (L.map g) := by
  obtain ⟨-, -, f, g, hf, hg, e⟩ := h
  refine ⟨f, g, hf, hg, ?_⟩
  have hequiv : Equivalence fun X Y : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) =>
      Relation.EqvGen (fun X Y : PreAbstractSimplicialComplex ℕ =>
        (∃ s ∈ X.faces, ∃ a : ℕ, a ∉ X.vertices ∧ Y = X.stellarSubdivisionB s a) ∨
          ∃ φ : ℕ → ℕ, Set.InjOn φ X.vertices ∧ Y = X.map φ) X.1 Y.1 :=
    ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
      fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩
  refine hequiv.eqvGen_iff.mp (Relation.EqvGen.mono (fun X Y hXY => Relation.EqvGen.rel _ _ ?_)
    _ _ e)
  obtain ⟨-, ⟨s, hs, a, ha, rfl⟩ | ⟨φ, hφ, rfl⟩⟩ := hXY
  · exact Or.inl ⟨s, hs, a, ha, rfl⟩
  · exact Or.inr ⟨φ, hφ, rfl⟩

/-- An oriented singular 3-manifold `(K, P)` is related to a complex `L` with some orientation
exactly when, after the vertices are renamed by natural numbers, `K` and `L` are joined by a
chain of stellar subdivisions on faces with new vertices, inverses of such subdivisions and
renamings that are injective on the vertices. -/
theorem exists_orientedPLHomeomorphic_iff {L : PreAbstractSimplicialComplex W}
    {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    (∃ Q : Set (Fin 4 → W), IsPLInvariant.OrientedPLHomeomorphic K P L Q) ↔
      ∃ (f : V → ℕ) (g : W → ℕ), Set.InjOn f K.vertices ∧ Set.InjOn g L.vertices ∧
        Relation.EqvGen (fun X Y : PreAbstractSimplicialComplex ℕ =>
          (∃ s ∈ X.faces, ∃ a : ℕ, a ∉ X.vertices ∧ Y = X.stellarSubdivisionB s a) ∨
            ∃ φ : ℕ → ℕ, Set.InjOn φ X.vertices ∧ Y = X.map φ) (K.map f) (L.map g) := by
  constructor
  · rintro ⟨Q, h⟩
    exact h.exists_eqvGen
  · rintro ⟨f, g, hf, hg, e⟩
    obtain ⟨Q', hQ', e'⟩ :=
      (hP.map_of_injOn hf).exists_eqvGen_isStellarMove e (hK.map_of_injOn hf)
    obtain ⟨Q, hQ, rfl⟩ := hQ'.exists_image_eq hg
    exact ⟨Q, hP, hQ, f, g, hf, hg, e'⟩

end lift

section plInvariant

universe u

variable {α : Type*}
  {F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α}

/-- A piecewise-linear invariant does not change when the vertices of an oriented singular
3-manifold are renamed by a map that is injective on them, whatever the orders of the old and of
the new vertices. -/
theorem IsPLInvariant.map (hF : IsPLInvariant F) {V W : Type u} [LinearOrder V] [LinearOrder W]
    {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) {f : V → W} (hf : Set.InjOn f K.vertices) :
    F W (K.map f) ((fun v => f ∘ v) '' P) = F V K P :=
  (hF V W K P _ _ hK (hK.map_of_injOn hf)
    (orientedPLHomeomorphic_map hP hK.finite_vertices.countable hf)).symm

/-- A piecewise-linear invariant does not change when an oriented singular 3-manifold is
subdivided on a face, with a new vertex and the induced orientation. -/
theorem IsPLInvariant.stellarSubdivisionB (hF : IsPLInvariant F) {V : Type u} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∉ K.vertices) :
    F V (K.stellarSubdivisionB s a) (stellarOrientation P s a) = F V K P :=
  (hF V V K P _ _ hK (hK.stellarSubdivisionB hs ha)
    (orientedPLHomeomorphic_stellarSubdivision hK hP hs ha)).symm

/-- A quantity that does not change along stellar moves starting at singular 3-manifolds takes
the same value at the two ends of a chain of stellar moves and their inverses, as soon as one
end is an oriented singular 3-manifold. -/
theorem eqvGen_isStellarMove_eq_of_isStellarMove {V : Type*} [DecidableEq V]
    {C : PreAbstractSimplicialComplex V × Set (Fin 4 → V) → α}
    (hmove : ∀ X Y, IsStellarMoveB X Y → X.1.IsSingularManifold → C X = C Y)
    {X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)}
    (h : Relation.EqvGen IsStellarMoveB X Y) (hX : X.1.IsSingularManifold)
    (hXo : X.1.IsOrientation X.2) : C X = C Y := by
  have key : ((X.1.IsSingularManifold ∧ X.1.IsOrientation X.2) ↔
        (Y.1.IsSingularManifold ∧ Y.1.IsOrientation Y.2)) ∧
      (X.1.IsSingularManifold ∧ X.1.IsOrientation X.2 → C X = C Y) := by
    clear hX hXo
    induction h with
    | rel X Y hXY =>
      exact ⟨⟨fun hX => ⟨hXY.isSingularManifold_iff.1 hX.1, hXY.isOrientation_right hX.1⟩,
        fun hY => ⟨hXY.isSingularManifold_iff.2 hY.1, hXY.1⟩⟩, fun hX => hmove X Y hXY hX.1⟩
    | refl X => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun hY => (ih.2 (ih.1.2 hY)).symm⟩
    | trans X Y Z _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hX => (ih1.2 hX).trans (ih2.2 (ih1.1.1 hX))⟩
  exact key.2 ⟨hX, hXo⟩

/-- To produce a piecewise-linear invariant it suffices to show that the quantity is unaffected
by renamings of the vertices and by stellar subdivisions: a quantity of oriented complexes on
linearly ordered vertices is a piecewise-linear invariant of oriented singular 3-manifolds
exactly when it does not change under renamings of the vertices by maps that are injective on
them, with any orders, and under stellar subdivisions on faces with new vertices and the induced
orientations. -/
theorem isPLInvariant_iff :
    IsPLInvariant F ↔
      (∀ (V W : Type u) [LinearOrder V] [LinearOrder W] (K : PreAbstractSimplicialComplex V)
          (P : Set (Fin 4 → V)) (f : V → W), K.IsSingularManifold → K.IsOrientation P →
          Set.InjOn f K.vertices → F W (K.map f) ((fun v => f ∘ v) '' P) = F V K P) ∧
        ∀ (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
          (P : Set (Fin 4 → V)) (s : Finset V) (a : V), K.IsSingularManifold →
          K.IsOrientation P → s ∈ K.faces → a ∉ K.vertices →
          F V (K.stellarSubdivisionB s a) (stellarOrientation P s a) = F V K P := by
  refine ⟨fun hF => ⟨fun V W _ _ K P f hK hP hf => hF.map hK hP hf,
    fun V _ K P s a hK hP hs ha => hF.stellarSubdivisionB hK hP hs ha⟩, ?_⟩
  rintro ⟨hmap, hsub⟩ V W _ _ K P L Q hK hL ⟨hP, hQ, f, g, hf, hg, e⟩
  have aux : ∀ (T : Type u) [LinearOrder T] (ι : ℕ → T), Function.Injective ι →
      F V K P = F W L Q := by
    intro T _ ι hι
    have h1 : F T ((K.map f).map ι) ((fun v => ι ∘ v) '' ((fun v => f ∘ v) '' P)) = F V K P := by
      rw [map_map, Set.image_image]
      exact hmap V T K P (ι ∘ f) hK hP (hι.comp_injOn hf)
    have h2 : F T ((L.map g).map ι) ((fun v => ι ∘ v) '' ((fun v => g ∘ v) '' Q)) = F W L Q := by
      rw [map_map, Set.image_image]
      exact hmap W T L Q (ι ∘ g) hL hQ (hι.comp_injOn hg)
    have key := eqvGen_isStellarMove_eq_of_isStellarMove
      (C := fun X : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) =>
        F T (X.1.map ι) ((fun v => ι ∘ v) '' X.2)) ?_ e
      (hK.map_of_injOn hf) (hP.map_of_injOn hf)
    · exact h1.symm.trans (key.trans h2)
    · rintro X Y ⟨hXo, ⟨s, hs, a, ha, rfl⟩ | ⟨φ, hφ, rfl⟩⟩ hX
      · have h := hsub T (X.1.map ι) ((fun v => ι ∘ v) '' X.2) (s.image ι) (ι a) (hX.map hι)
          (hXo.map hι) ((image_mem_faces_map hι).mpr hs) (by
            rw [vertices_map]
            rintro ⟨x, hx, hxa⟩
            exact ha (hι hxa ▸ hx))
        rw [stellarSubdivision_map X.1 hι, stellarOrientation_map X.2 hι] at h
        exact h.symm
      · have hext : ∀ n, Function.extend ι (ι ∘ φ) id (ι n) = ι (φ n) := fun n =>
          hι.extend_apply (ι ∘ φ) id n
        have h := hmap T T (X.1.map ι) ((fun v => ι ∘ v) '' X.2)
          (Function.extend ι (ι ∘ φ) id) (hX.map hι) (hXo.map hι) (by
            rw [vertices_map]
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
            rw [hext, hext] at hxy
            rw [hφ hx hy (hι hxy)])
        rw [map_map, Set.image_image] at h
        change _ = F T ((X.1.map φ).map ι) ((fun v => ι ∘ v) '' ((fun v => φ ∘ v) '' X.2))
        rw [map_map, Set.image_image, ← h]
        have e1 : Function.extend ι (ι ∘ φ) id ∘ ι = ι ∘ φ := funext hext
        have e2 : (fun v : Fin 4 → ℕ => Function.extend ι (ι ∘ φ) id ∘ ι ∘ v) =
            fun v => ι ∘ φ ∘ v := funext fun v => funext fun i => hext (v i)
        rw [e1, e2]
  exact aux (ULift.{u} ℕ) ULift.up ULift.up_injective

/-- To produce a piecewise-linear invariant of oriented singular 3-manifolds it suffices to show
that the quantity is unaffected by renamings of the vertices and by the elementary moves: the
flips that exchange two simplices with five vertices in total, with the induced orientation. -/
theorem isPLInvariant_of_map_of_flip
    (hmap : ∀ (V W : Type u) [LinearOrder V] [LinearOrder W]
      (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (f : V → W),
      K.IsSingularManifold → K.IsOrientation P → Set.InjOn f K.vertices →
      F W (K.map f) ((fun v => f ∘ v) '' P) = F V K P)
    (hflip : ∀ (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
      (P : Set (Fin 4 → V)) (s t : Finset V), K.IsSingularManifold → K.IsOrientation P →
      K.Flippable s t → s.card + t.card = 5 →
      F V (K.flip s t) (flipOrientation P s t) = F V K P) :
    IsPLInvariant F := by
  refine isPLInvariant_iff.mpr ⟨hmap, fun V _ K P s a hK hP hs ha => ?_⟩
  have hmove : IsStellarMoveB (K, P) (K.stellarSubdivisionB s a, stellarOrientation P s a) :=
    ⟨hP, Or.inl ⟨s, hs, a, ha, rfl⟩⟩
  rcases hmove.reflTransGen_isOrientedFlip_or hK with hc | ⟨f, hf, h⟩
  · refine (reflTransGen_isOrientedFlip_eq
      (C := fun X : PreAbstractSimplicialComplex V × Set (Fin 4 → V) => F V X.1 X.2) ?_ hc).symm
    rintro X Y ⟨hX, hXo, s', t', hst, hcard, rfl⟩
    exact (hflip V X.1 X.2 s' t' hX hXo hst hcard).symm
  · have h1 : K.stellarSubdivisionB s a = K.map f := congrArg Prod.fst h
    have h2 : stellarOrientation P s a = (fun v => f ∘ v) '' P := congrArg Prod.snd h
    rw [h1, h2]
    exact hmap V V K P f hK hP hf

/-- Piecewise-linear invariants with values in propositions tell apart exactly the classes of
oriented piecewise-linear homeomorphism: two oriented singular 3-manifolds are related exactly
when every such invariant takes the same value on them. -/
theorem orientedPLHomeomorphic_iff_forall_isPLInvariant {V W : Type u} [LinearOrder V]
    [LinearOrder W] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    {L : PreAbstractSimplicialComplex W} {Q : Set (Fin 4 → W)} (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (hL : L.IsSingularManifold) :
    IsPLInvariant.OrientedPLHomeomorphic K P L Q ↔
      ∀ F : ∀ (U : Type u) [LinearOrder U], PreAbstractSimplicialComplex U →
        Set (Fin 4 → U) → Prop, IsPLInvariant F → (F V K P ↔ F W L Q) := by
  refine ⟨fun h F hF => iff_of_eq (hF V W K P L Q hK hL h), fun h => ?_⟩
  refine (h (fun U _ M R => IsPLInvariant.OrientedPLHomeomorphic K P M R) ?_).mp
    (IsPLInvariant.OrientedPLHomeomorphic.refl hP hK.finite_vertices.countable)
  exact fun _ _ _ _ _ _ _ _ _ _ hr => propext ⟨fun h' => h'.trans hr, fun h' => h'.trans hr.symm⟩

end plInvariant

end PreAbstractSimplicialComplex
