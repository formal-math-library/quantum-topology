import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.Flip

/-!
# Orientations and transpositions of vertices

An orientation of a complex is a set `P` of orderings of its tetrahedra.  This file shows that
`P` changes by complement under a transposition of two vertices: exchanging two vertices of an
ordering, or replacing a vertex by a vertex outside the tetrahedron when the result again spans
a face, turns a member of `P` into a non-member and conversely.  Conversely this rule for
replacing a vertex gives the condition on neighbouring tetrahedra in the definition of an
orientation.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- A point lies in the set of entries of a tuple exactly when it is one of the entries. -/
theorem mem_image_univ_iff [DecidableEq V] {n : ℕ} {v : Fin n → V} {x : V} :
    x ∈ Finset.univ.image v ↔ ∃ i, v i = x := by
  simp

/-- Replacing the entry `x` of a tuple by a point `y` that is not an entry replaces `x` by `y`
in its set of entries. -/
theorem image_swap_comp {n : ℕ} {v : Fin n → V} {x y : V} (hx : x ∈ Finset.univ.image v)
    (hy : y ∉ Finset.univ.image v) :
    Finset.univ.image (Equiv.swap x y ∘ v) = insert y ((Finset.univ.image v).erase x) := by
  rw [← Finset.image_image]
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

/-- Exchanging two entries of an injective tuple amounts to exchanging their positions. -/
theorem swap_comp_eq_comp_swap {n : ℕ} {v : Fin n → V} (hv : Function.Injective v)
    (i j : Fin n) : Equiv.swap (v i) (v j) ∘ v = v ∘ Equiv.swap i j := by
  funext k
  simp only [Function.comp, Equiv.swap_apply_def, hv.eq_iff]
  split_ifs <;> rfl

/-- Exchanging two entries of an injective tuple does not change its set of entries. -/
theorem image_swap_comp_of_mem {n : ℕ} {v : Fin n → V} (hv : Function.Injective v) {x y : V}
    (hx : x ∈ Finset.univ.image v) (hy : y ∈ Finset.univ.image v) :
    Finset.univ.image (Equiv.swap x y ∘ v) = Finset.univ.image v := by
  obtain ⟨i, rfl⟩ := mem_image_univ_iff.1 hx
  obtain ⟨j, rfl⟩ := mem_image_univ_iff.1 hy
  rw [swap_comp_eq_comp_swap hv, ← Finset.image_image, Finset.image_univ_equiv]

/-- Exchanging two vertices of an ordering of a tetrahedron turns members of an orientation into
non-members and conversely. -/
theorem IsOrientation.swap_comp_mem_iff_of_mem {K : PreAbstractSimplicialComplex V}
    {P : Set (Fin 4 → V)} (hP : K.IsOrientation P) {v : Fin 4 → V}
    (hv : Function.Injective v) (hK : Finset.univ.image v ∈ K) {x y : V}
    (hx : x ∈ Finset.univ.image v) (hy : y ∈ Finset.univ.image v) (hxy : x ≠ y) :
    Equiv.swap x y ∘ v ∈ P ↔ v ∉ P := by
  obtain ⟨i, rfl⟩ := mem_image_univ_iff.1 hx
  obtain ⟨j, rfl⟩ := mem_image_univ_iff.1 hy
  have hij : i ≠ j := fun h => hxy (h ▸ rfl)
  rw [swap_comp_eq_comp_swap hv, hP.2.1 v hv hK, Equiv.Perm.sign_swap hij]
  simp

/-- Replacing a vertex of an ordering of a tetrahedron by a point outside it, such that the new
ordering again spans a face, turns members of an orientation into non-members and conversely:
neighbouring tetrahedra induce opposite orientations on their common triangle. -/
theorem IsOrientation.swap_comp_mem_iff_of_notMem {K : PreAbstractSimplicialComplex V}
    {P : Set (Fin 4 → V)} (hP : K.IsOrientation P) {v : Fin 4 → V}
    (hv : Function.Injective v) (hK : Finset.univ.image v ∈ K) {x y : V}
    (hx : x ∈ Finset.univ.image v) (hy : y ∉ Finset.univ.image v)
    (hK' : Finset.univ.image (Equiv.swap x y ∘ v) ∈ K) :
    Equiv.swap x y ∘ v ∈ P ↔ v ∉ P := by
  obtain ⟨j, rfl⟩ := mem_image_univ_iff.1 hx
  have hw : Function.Injective (Equiv.swap (v j) y ∘ v) := (Equiv.injective _).comp hv
  have hne : ∀ i, v i ≠ y := fun i h => hy (mem_image_univ_iff.2 ⟨i, h⟩)
  have hwj : (Equiv.swap (v j) y ∘ v) j = y := Equiv.swap_apply_left _ _
  have hwi : ∀ i, i ≠ j → (Equiv.swap (v j) y ∘ v) i = v i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (hv h)) (hne i)
  by_cases hj : j = 0
  · subst hj
    have h1 := hP.2.2.1 v _ hv hK hw hK' (by rw [hwj]; exact hne 0)
      (fun i hi => (hwi i hi).symm)
    tauto
  · have hπ : ∀ i, i ≠ 0 → Equiv.swap 0 j i ≠ j := by
      intro i hi h
      have : Equiv.swap 0 j (Equiv.swap 0 j i) = Equiv.swap 0 j j := by rw [h]
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact hi this
    have h1 := hP.2.2.1 (v ∘ Equiv.swap 0 j) ((Equiv.swap (v j) y ∘ v) ∘ Equiv.swap 0 j)
      (hv.comp (Equiv.injective _)) (by rw [image_comp_perm]; exact hK)
      (hw.comp (Equiv.injective _)) (by rw [image_comp_perm]; exact hK')
      (by
        simp only [Function.comp, Equiv.swap_apply_left]
        exact hne j)
      (fun i hi => (hwi _ (hπ i hi)).symm)
    have h2 := hP.2.1 v hv hK (Equiv.swap 0 j)
    have h3 := hP.2.1 _ hw hK' (Equiv.swap 0 j)
    rw [Equiv.Perm.sign_swap (Ne.symm hj)] at h2 h3
    have h4 : ¬ ((-1 : ℤˣ) = 1) := by decide
    tauto

/-- A set of orderings of tetrahedra of a complex is an orientation as soon as it contains
exactly one class of orderings of every tetrahedron under even permutations and changes by
complement whenever a vertex of an ordering is replaced by a point outside the tetrahedron and
the result again spans a face, the complex being finite of dimension at most three. -/
theorem isOrientation_of_swap {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    (h1 : ∀ v ∈ P, Function.Injective v ∧ Finset.univ.image v ∈ K)
    (h2 : ∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K →
      ∀ π : Equiv.Perm (Fin 4), v ∘ π ∈ P ↔ (v ∈ P ↔ Equiv.Perm.sign π = 1))
    (h3 : ∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K →
      ∀ x ∈ Finset.univ.image v, ∀ y, y ∉ Finset.univ.image v →
        Finset.univ.image (Equiv.swap x y ∘ v) ∈ K → (Equiv.swap x y ∘ v ∈ P ↔ v ∉ P))
    (h4 : K.faces.Finite ∧ ∀ f ∈ K.faces, f.card ≤ 4) :
    K.IsOrientation P := by
  refine ⟨h1, h2, ?_, h4⟩
  intro v w hv hKv hw hKw h0 hi
  have hy : w 0 ∉ Finset.univ.image v := by
    rw [mem_image_univ_iff]
    rintro ⟨i, hi'⟩
    by_cases hi0 : i = 0
    · subst hi0
      exact h0 hi'
    · rw [hi i hi0] at hi'
      exact hi0 (hw hi')
  have e : Equiv.swap (v 0) (w 0) ∘ v = w := by
    funext i
    by_cases hi0 : i = 0
    · subst hi0
      exact Equiv.swap_apply_left _ _
    · have h4 : v i ≠ w 0 := fun h => hy (mem_image_univ_iff.2 ⟨i, h⟩)
      rw [← hi i hi0]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hi0 (hv h)) h4
  have h5 := h3 v hv hKv (v 0) (mem_image_univ_iff.2 ⟨0, rfl⟩) (w 0) hy (by rw [e]; exact hKw)
  rw [e] at h5
  tauto

/-- Two orientations of a complex of which one contains the other are equal. -/
theorem IsOrientation.eq_of_subset {K : PreAbstractSimplicialComplex V} {P Q : Set (Fin 4 → V)}
    (hP : K.IsOrientation P) (hQ : K.IsOrientation Q) (hPQ : P ⊆ Q) : P = Q := by
  refine Set.Subset.antisymm hPQ fun w hw => ?_
  by_contra hwP
  obtain ⟨hinj, hK⟩ := hQ.1 w hw
  have h1 : w ∘ Equiv.swap 0 1 ∈ P :=
    (hP.comp_swap_mem_iff hinj hK (i := 0) (j := 1) (by decide)).2 hwP
  exact (hQ.comp_swap_mem_iff hinj hK (i := 0) (j := 1) (by decide)).1 (hPQ h1) hw

end PreAbstractSimplicialComplex

/-!
# The orientation induced on an elementary move

Let `P` be an orientation of a complex `K` and let `K.flip s t` be a flip exchanging simplices
with five vertices in total.  The orderings in `P` of the tetrahedra that survive are kept, and
an ordering of a new tetrahedron is obtained from an ordering in `P` of a removed tetrahedron by
replacing a vertex of `s` by the vertex of `t` that the removed tetrahedron misses.  The result
`flipOrientation P s t` is an orientation of the flipped complex.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The orientation induced on the flip along `s` and `t` by a set `P` of positively ordered
tetrahedra: orderings of tetrahedra not containing `s` are kept, and in an ordering of a
tetrahedron containing `s` one entry lying in `s` is replaced by the point of `t` that is not
an entry. -/
def flipOrientation (P : Set (Fin 4 → V)) (s t : Finset V) : Set (Fin 4 → V) :=
  {w | (w ∈ P ∧ ¬ s ⊆ Finset.univ.image w) ∨
    ∃ v ∈ P, ∃ x ∈ s, ∃ y ∈ t, s ⊆ Finset.univ.image v ∧ y ∉ Finset.univ.image v ∧
      w = Equiv.swap x y ∘ v}

/-- Removing `b` after `a` and putting `a` back removes `b` alone. -/
theorem insert_erase_erase {A : Finset V} {a b : V} (ha : a ∈ A) (hab : a ≠ b) :
    insert a ((A.erase a).erase b) = A.erase b := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨hab, ha⟩
    · exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    by_cases hza : z = a
    · exact Or.inl hza
    · exact Or.inr ⟨h1, hza, h3⟩

namespace Flippable

variable {K : PreAbstractSimplicialComplex V} {s t : Finset V}

/-- A point of `s` is different from a point of `t`. -/
theorem ne_of_mem (h : K.Flippable s t) {x y : V} (hx : x ∈ s) (hy : y ∈ t) : x ≠ y := by
  rintro rfl
  exact Finset.disjoint_left.1 h.disjoint hx hy

/-- The simplex on all points of `s ∪ t` but one point of `t` is a face of `K`. -/
theorem erase_mem (h : K.Flippable s t) {y : V} (hy : y ∈ t) : (s ∪ t).erase y ∈ K := by
  have hs : s ⊆ (s ∪ t).erase y := fun x hx =>
    Finset.mem_erase.2 ⟨h.ne_of_mem hx hy, Finset.mem_union_left _ hx⟩
  exact h.mem_of_subset_union (h.nonempty_left.mono hs) (Finset.erase_subset _ _)
    fun ht => (Finset.mem_erase.1 (ht hy)).1 rfl

/-- The simplex on all points of `s ∪ t` but one point of `s` is a face of the flip. -/
theorem erase_mem_flip (h : K.Flippable s t) {x : V} (hx : x ∈ s) :
    (s ∪ t).erase x ∈ K.flip s t := by
  have ht : t ⊆ (s ∪ t).erase x := fun y hy =>
    Finset.mem_erase.2 ⟨(h.ne_of_mem hx hy).symm, Finset.mem_union_right _ hy⟩
  exact mem_flip.2 ⟨fun hs => (Finset.mem_erase.1 (hs hx)).1 rfl,
    Or.inr ⟨h.nonempty.mono ht, Finset.erase_subset _ _⟩⟩

/-- The simplex on all points of `s ∪ t` but one point of `s` is not a face of `K`. -/
theorem erase_notMem (h : K.Flippable s t) {x : V} (hx : x ∈ s) : (s ∪ t).erase x ∉ K := by
  intro hK
  refine h.not_subset_of_mem hK fun y hy => ?_
  exact Finset.mem_erase.2 ⟨(h.ne_of_mem hx hy).symm, Finset.mem_union_right _ hy⟩

/-- A face of `K` with four vertices that contains `s`, in a flip exchanging simplices with five
vertices in total, consists of all points of `s ∪ t` but one point of `t`. -/
theorem eq_erase_of_subset (h : K.Flippable s t) (hcard : s.card + t.card = 5) {f : Finset V}
    (hf : f ∈ K) (hf4 : f.card = 4) (hsf : s ⊆ f) {y : V} (hy : y ∈ t) (hyf : y ∉ f) :
    f = (s ∪ t).erase y := by
  have h1 : f ⊆ (s ∪ t).erase y := fun x hx =>
    Finset.mem_erase.2 ⟨fun hxy => hyf (hxy ▸ hx), h.subset_union_of_mem hf hsf hx⟩
  refine Finset.eq_of_subset_of_card_le h1 ?_
  rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hy),
    Finset.card_union_of_disjoint h.disjoint, hcard, hf4]

/-- A face of the flip with four vertices that is not a face of `K`, in a flip exchanging
simplices with five vertices in total, consists of all points of `s ∪ t` but one point of
`s`. -/
theorem exists_eq_erase_of_mem_flip (h : K.Flippable s t) (hcard : s.card + t.card = 5)
    {f : Finset V} (hf : f ∈ K.flip s t) (hfK : f ∉ K) (hf4 : f.card = 4) :
    ∃ x ∈ s, f = (s ∪ t).erase x := by
  have hsub : f ⊆ s ∪ t := by
    rcases hf.2 with h1 | h1
    · exact absurd h1 hfK
    · exact h1.2
  obtain ⟨x, hxs, hxf⟩ := Finset.not_subset.1 hf.1
  refine ⟨x, hxs, Finset.eq_of_subset_of_card_le (fun z hz =>
    Finset.mem_erase.2 ⟨fun hzx => hxf (hzx ▸ hz), hsub hz⟩) ?_⟩
  rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hxs),
    Finset.card_union_of_disjoint h.disjoint, hcard, hf4]

/-- In an ordering of all points of `s ∪ t` but `x ∈ s`, replacing `y ∈ t` by `x` gives an
ordering of all points of `s ∪ t` but `y`. -/
theorem image_swap_comp_of_erase_left (h : K.Flippable s t) {w : Fin 4 → V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ t) (him : Finset.univ.image w = (s ∪ t).erase x) :
    Finset.univ.image (Equiv.swap x y ∘ w) = (s ∪ t).erase y := by
  have hyw : y ∈ Finset.univ.image w := by
    rw [him]
    exact Finset.mem_erase.2 ⟨(h.ne_of_mem hx hy).symm, Finset.mem_union_right _ hy⟩
  have hxw : x ∉ Finset.univ.image w := by
    rw [him]
    exact fun h' => (Finset.mem_erase.1 h').1 rfl
  rw [Equiv.swap_comm, image_swap_comp hyw hxw, him]
  exact insert_erase_erase (Finset.mem_union_left _ hx) (h.ne_of_mem hx hy)

/-- In an ordering of all points of `s ∪ t` but `y ∈ t`, replacing `x ∈ s` by `y` gives an
ordering of all points of `s ∪ t` but `x`. -/
theorem image_swap_comp_of_erase_right (h : K.Flippable s t) {v : Fin 4 → V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ t) (him : Finset.univ.image v = (s ∪ t).erase y) :
    Finset.univ.image (Equiv.swap x y ∘ v) = (s ∪ t).erase x := by
  have hxv : x ∈ Finset.univ.image v := by
    rw [him]
    exact Finset.mem_erase.2 ⟨h.ne_of_mem hx hy, Finset.mem_union_left _ hx⟩
  have hyv : y ∉ Finset.univ.image v := by
    rw [him]
    exact fun h' => (Finset.mem_erase.1 h').1 rfl
  rw [image_swap_comp hxv hyv, him]
  exact insert_erase_erase (Finset.mem_union_right _ hy) (h.ne_of_mem hx hy).symm

end Flippable

section

variable {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {s t : Finset V}

/-- For an ordering `w` of a new tetrahedron of a flip, which misses the point `x` of `s`,
whether the ordering obtained by replacing a point `y` of `t` by `x` is positive does not depend
on `y`. -/
theorem IsOrientation.swap_comp_mem_iff_swap_comp_mem (hP : K.IsOrientation P)
    (h : K.Flippable s t) {w : Fin 4 → V} (hw : Function.Injective w) {x y y' : V}
    (hx : x ∈ s) (hy : y ∈ t) (hy' : y' ∈ t)
    (him : Finset.univ.image w = (s ∪ t).erase x) :
    Equiv.swap x y ∘ w ∈ P ↔ Equiv.swap x y' ∘ w ∈ P := by
  by_cases hyy : y = y'
  · rw [hyy]
  have hxy := h.ne_of_mem hx hy
  have hxy' := h.ne_of_mem hx hy'
  have hrinj : Function.Injective (Equiv.swap x y ∘ w) := (Equiv.injective _).comp hw
  have hrim := h.image_swap_comp_of_erase_left hx hy him
  have hrK : Finset.univ.image (Equiv.swap x y ∘ w) ∈ K := hrim ▸ h.erase_mem hy
  have hxr : x ∈ Finset.univ.image (Equiv.swap x y ∘ w) := by
    rw [hrim]
    exact Finset.mem_erase.2 ⟨hxy, Finset.mem_union_left _ hx⟩
  have hy'r : y' ∈ Finset.univ.image (Equiv.swap x y ∘ w) := by
    rw [hrim]
    exact Finset.mem_erase.2 ⟨Ne.symm hyy, Finset.mem_union_right _ hy'⟩
  have hyr : y ∉ Finset.univ.image (Equiv.swap x y ∘ w) := by
    rw [hrim]
    exact fun h' => (Finset.mem_erase.1 h').1 rfl
  have h1 := hP.swap_comp_mem_iff_of_mem hrinj hrK hxr hy'r hxy'
  have hr1inj : Function.Injective (Equiv.swap x y' ∘ (Equiv.swap x y ∘ w)) :=
    (Equiv.injective _).comp hrinj
  have hr1im : Finset.univ.image (Equiv.swap x y' ∘ (Equiv.swap x y ∘ w)) =
      Finset.univ.image (Equiv.swap x y ∘ w) := image_swap_comp_of_mem hrinj hxr hy'r
  have e : Equiv.swap y' y ∘ (Equiv.swap x y' ∘ (Equiv.swap x y ∘ w)) = Equiv.swap x y' ∘ w := by
    funext i
    have hwx : w i ≠ x := by
      intro h'
      have : x ∈ Finset.univ.image w := mem_image_univ_iff.2 ⟨i, h'⟩
      rw [him] at this
      exact (Finset.mem_erase.1 this).1 rfl
    simp only [Function.comp]
    rcases eq_or_ne (w i) y with hu | hu
    · rw [hu, Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hxy.symm hyy]
    · rcases eq_or_ne (w i) y' with hu' | hu'
      · rw [hu', Equiv.swap_apply_of_ne_of_ne hxy'.symm (Ne.symm hyy), Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hxy' hxy]
      · rw [Equiv.swap_apply_of_ne_of_ne hwx hu, Equiv.swap_apply_of_ne_of_ne hwx hu',
          Equiv.swap_apply_of_ne_of_ne hu' hu]
  have h2 := hP.swap_comp_mem_iff_of_notMem hr1inj (hr1im ▸ hrK) (x := y') (y := y)
    (by rw [hr1im]; exact hy'r) (by rw [hr1im]; exact hyr)
    (by rw [e, h.image_swap_comp_of_erase_left hx hy' him]; exact h.erase_mem hy')
  rw [e] at h2
  tauto

/-- An ordering of a new tetrahedron of a flip, which misses the point `x` of `s`, is positive
for the induced orientation exactly when replacing any point of `t` by `x` gives a positive
ordering of a removed tetrahedron. -/
theorem IsOrientation.mem_flipOrientation_iff_of_image_eq (hP : K.IsOrientation P)
    (h : K.Flippable s t) (hcard : s.card + t.card = 5) {w : Fin 4 → V}
    (hw : Function.Injective w) {x : V} (hx : x ∈ s)
    (him : Finset.univ.image w = (s ∪ t).erase x) :
    w ∈ flipOrientation P s t ↔ ∀ y ∈ t, Equiv.swap x y ∘ w ∈ P := by
  constructor
  · rintro (⟨hwP, -⟩ | ⟨v, hv, x', hx', y', hy', hsv, hy'v, rfl⟩)
    · exact absurd (him ▸ (hP.1 w hwP).2) (h.erase_notMem hx)
    · have hvim := h.eq_erase_of_subset hcard (hP.1 v hv).2
        (card_image_of_injective_ordering (hP.1 v hv).1) hsv hy' hy'v
      have him' := him
      rw [h.image_swap_comp_of_erase_right hx' hy' hvim] at him'
      have hxx : x = x' := by
        by_contra hne
        have : x ∈ (s ∪ t).erase x' := Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hx⟩
        rw [him'] at this
        exact (Finset.mem_erase.1 this).1 rfl
      subst hxx
      intro y hy
      rw [hP.swap_comp_mem_iff_swap_comp_mem h hw hx hy hy' him]
      have e : Equiv.swap x y' ∘ (Equiv.swap x y' ∘ v) = v := by
        funext i
        exact Equiv.swap_apply_self _ _ _
      rw [e]
      exact hv
  · intro hall
    obtain ⟨y, hy⟩ := h.nonempty
    refine Or.inr ⟨_, hall y hy, x, hx, y, hy, ?_, ?_, ?_⟩
    · rw [h.image_swap_comp_of_erase_left hx hy him]
      exact fun z hz => Finset.mem_erase.2 ⟨h.ne_of_mem hz hy, Finset.mem_union_left _ hz⟩
    · rw [h.image_swap_comp_of_erase_left hx hy him]
      exact fun h' => (Finset.mem_erase.1 h').1 rfl
    · funext i
      exact (Equiv.swap_apply_self _ _ _).symm

/-- An ordering of a tetrahedron of `K` is positive for the induced orientation of a flip
exactly when it is positive for the given orientation and the tetrahedron survives. -/
theorem IsOrientation.mem_flipOrientation_iff_of_image_mem (hP : K.IsOrientation P)
    (h : K.Flippable s t) (hcard : s.card + t.card = 5) {w : Fin 4 → V}
    (hK : Finset.univ.image w ∈ K) :
    w ∈ flipOrientation P s t ↔ w ∈ P ∧ ¬ s ⊆ Finset.univ.image w := by
  constructor
  · rintro (hw | ⟨v, hv, x', hx', y', hy', hsv, hy'v, rfl⟩)
    · exact hw
    · have hvim := h.eq_erase_of_subset hcard (hP.1 v hv).2
        (card_image_of_injective_ordering (hP.1 v hv).1) hsv hy' hy'v
      rw [h.image_swap_comp_of_erase_right hx' hy' hvim] at hK
      exact absurd hK (h.erase_notMem hx')
  · exact fun hw => Or.inl hw

/-- For the induced orientation of a flip: replacing a vertex of an ordering of a new
tetrahedron by a point such that the result is an ordering of a tetrahedron that survives the
flip turns positive orderings into non-positive ones and conversely. -/
theorem IsOrientation.flipOrientation_swap_aux (hP : K.IsOrientation P) (h : K.Flippable s t)
    (hcard : s.card + t.card = 5) {v : Fin 4 → V} (hv : Function.Injective v) {x₁ : V}
    (hx₁ : x₁ ∈ s) (him : Finset.univ.image v = (s ∪ t).erase x₁) {x y : V}
    (hx : x ∈ Finset.univ.image v) (hy : y ∉ Finset.univ.image v)
    (hK' : Finset.univ.image (Equiv.swap x y ∘ v) ∈ K)
    (hs : ¬ s ⊆ Finset.univ.image (Equiv.swap x y ∘ v)) :
    Equiv.swap x y ∘ v ∈ flipOrientation P s t ↔ v ∉ flipOrientation P s t := by
  have hT2 := image_swap_comp hx hy
  have hxt : x ∈ t := by
    by_contra hxt
    refine h.not_subset_of_mem hK' fun z hz => ?_
    rw [hT2]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun hzx => hxt (hzx ▸ hz), ?_⟩)
    rw [him]
    exact Finset.mem_erase.2 ⟨(h.ne_of_mem hx₁ hz).symm, Finset.mem_union_right _ hz⟩
  have hyst : y ∉ s ∪ t := by
    intro hyst
    have hyx₁ : y = x₁ := by
      by_contra hne
      exact hy (by rw [him]; exact Finset.mem_erase.2 ⟨hne, hyst⟩)
    subst hyx₁
    apply hs
    rw [hT2, him, insert_erase_erase (Finset.mem_union_left _ hx₁) (h.ne_of_mem hx₁ hxt)]
    exact fun z hz => Finset.mem_erase.2 ⟨h.ne_of_mem hz hxt, Finset.mem_union_left _ hz⟩
  have hrinj : Function.Injective (Equiv.swap x₁ x ∘ v) := (Equiv.injective _).comp hv
  have hrim := h.image_swap_comp_of_erase_left hx₁ hxt him
  have hrK : Finset.univ.image (Equiv.swap x₁ x ∘ v) ∈ K := hrim ▸ h.erase_mem hxt
  have hx₁r : x₁ ∈ Finset.univ.image (Equiv.swap x₁ x ∘ v) := by
    rw [hrim]
    exact Finset.mem_erase.2 ⟨h.ne_of_mem hx₁ hxt, Finset.mem_union_left _ hx₁⟩
  have hyr : y ∉ Finset.univ.image (Equiv.swap x₁ x ∘ v) := by
    rw [hrim]
    exact fun h' => hyst (Finset.mem_of_mem_erase h')
  have e : Equiv.swap x₁ y ∘ (Equiv.swap x₁ x ∘ v) = Equiv.swap x y ∘ v := by
    funext i
    have hvx₁ : v i ≠ x₁ := by
      intro h'
      have : x₁ ∈ Finset.univ.image v := mem_image_univ_iff.2 ⟨i, h'⟩
      rw [him] at this
      exact (Finset.mem_erase.1 this).1 rfl
    have hvy : v i ≠ y := fun h' => hy (mem_image_univ_iff.2 ⟨i, h'⟩)
    simp only [Function.comp]
    rcases eq_or_ne (v i) x with hu | hu
    · rw [hu, Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne hvx₁ hu, Equiv.swap_apply_of_ne_of_ne hvx₁ hvy,
        Equiv.swap_apply_of_ne_of_ne hu hvy]
  have h2 := hP.swap_comp_mem_iff_of_notMem hrinj hrK hx₁r hyr (by rw [e]; exact hK')
  rw [e] at h2
  have key : (∀ y' ∈ t, Equiv.swap x₁ y' ∘ v ∈ P) ↔ Equiv.swap x₁ x ∘ v ∈ P :=
    ⟨fun H => H x hxt, fun H y' hy' =>
      (hP.swap_comp_mem_iff_swap_comp_mem h hv hx₁ hxt hy' him).1 H⟩
  rw [hP.mem_flipOrientation_iff_of_image_mem h hcard hK',
    hP.mem_flipOrientation_iff_of_image_eq h hcard hv hx₁ him, key]
  tauto

/-- The orientation induced on a flip exchanging simplices with five vertices in total is an
orientation of the flipped complex. -/
theorem IsOrientation.flip (hP : K.IsOrientation P) (h : K.Flippable s t)
    (hcard : s.card + t.card = 5) : (K.flip s t).IsOrientation (flipOrientation P s t) := by
  refine isOrientation_of_swap ?_ ?_ ?_ ⟨(hP.2.2.2.1.union (s ∪ t).powerset.finite_toSet).subset
    fun f hf => hf.2.imp id fun h' => Finset.mem_powerset.2 h'.2, fun f hf => hf.2.elim
      (hP.2.2.2.2 f) fun h' => Nat.lt_succ_iff.1 ((Finset.card_lt_card
        ⟨h'.2, fun hh => hf.1 (Finset.subset_union_left.trans hh)⟩).trans_le
          ((Finset.card_union_le s t).trans_eq hcard))⟩
  · rintro w (⟨hwP, hsw⟩ | ⟨v, hv, x, hx, y, hy, hsv, hyv, rfl⟩)
    · exact ⟨(hP.1 w hwP).1, mem_flip.2 ⟨hsw, Or.inl (hP.1 w hwP).2⟩⟩
    · have hvim := h.eq_erase_of_subset hcard (hP.1 v hv).2
        (card_image_of_injective_ordering (hP.1 v hv).1) hsv hy hyv
      refine ⟨(Equiv.injective _).comp (hP.1 v hv).1, ?_⟩
      rw [h.image_swap_comp_of_erase_right hx hy hvim]
      exact h.erase_mem_flip hx
  · intro v hv hK π
    by_cases hvK : Finset.univ.image v ∈ K
    · rw [hP.mem_flipOrientation_iff_of_image_mem h hcard
          (by rw [image_comp_perm]; exact hvK),
        hP.mem_flipOrientation_iff_of_image_mem h hcard hvK, image_comp_perm,
        hP.2.1 v hv hvK π]
      have := hK.1
      tauto
    · obtain ⟨x, hx, him⟩ := h.exists_eq_erase_of_mem_flip hcard hK hvK
        (card_image_of_injective_ordering hv)
      obtain ⟨y, hy⟩ := h.nonempty
      have key : ∀ u : Fin 4 → V, Function.Injective u →
          Finset.univ.image u = (s ∪ t).erase x →
          ((∀ y' ∈ t, Equiv.swap x y' ∘ u ∈ P) ↔ Equiv.swap x y ∘ u ∈ P) := fun u hu hu' =>
        ⟨fun H => H y hy, fun H y' hy' =>
          (hP.swap_comp_mem_iff_swap_comp_mem h hu hx hy hy' hu').1 H⟩
      have him' : Finset.univ.image (v ∘ π) = (s ∪ t).erase x := by
        rw [image_comp_perm]
        exact him
      rw [hP.mem_flipOrientation_iff_of_image_eq h hcard (hv.comp (Equiv.injective π)) hx him',
        hP.mem_flipOrientation_iff_of_image_eq h hcard hv hx him,
        key _ (hv.comp (Equiv.injective π)) him', key v hv him]
      exact hP.2.1 (Equiv.swap x y ∘ v) ((Equiv.injective _).comp hv)
        (by rw [h.image_swap_comp_of_erase_left hx hy him]; exact h.erase_mem hy) π
  · intro v hv hK x hx y hy hK'
    have hT2 := image_swap_comp hx hy
    have hw' : Function.Injective (Equiv.swap x y ∘ v) := (Equiv.injective _).comp hv
    have hxy : x ≠ y := fun hxy => hy (hxy ▸ hx)
    by_cases h1 : Finset.univ.image v ∈ K
    · by_cases h2 : Finset.univ.image (Equiv.swap x y ∘ v) ∈ K
      · rw [hP.mem_flipOrientation_iff_of_image_mem h hcard h2,
          hP.mem_flipOrientation_iff_of_image_mem h hcard h1]
        have h3 := hP.swap_comp_mem_iff_of_notMem hv h1 hx hy h2
        have h4 := hK.1
        have h5 := hK'.1
        tauto
      · obtain ⟨x₂, hx₂, him2⟩ := h.exists_eq_erase_of_mem_flip hcard hK' h2
          (card_image_of_injective_ordering hw')
        have e : Equiv.swap y x ∘ (Equiv.swap x y ∘ v) = v := by
          funext i
          simp only [Function.comp]
          rw [Equiv.swap_comm, Equiv.swap_apply_self]
        have hyw : y ∈ Finset.univ.image (Equiv.swap x y ∘ v) := by
          rw [hT2]
          exact Finset.mem_insert_self _ _
        have hxw : x ∉ Finset.univ.image (Equiv.swap x y ∘ v) := by
          rw [hT2, Finset.mem_insert, Finset.mem_erase]
          rintro (h' | ⟨h', -⟩)
          · exact hxy h'
          · exact h' rfl
        have h3 := hP.flipOrientation_swap_aux h hcard hw' hx₂ him2 hyw hxw
          (by rw [e]; exact h1) (by rw [e]; exact hK.1)
        rw [e] at h3
        exact ⟨fun h4 h5 => h3.1 h5 h4, fun h4 => by_contra fun h5 => h4 (h3.2 h5)⟩
    · obtain ⟨x₁, hx₁, him⟩ := h.exists_eq_erase_of_mem_flip hcard hK h1
        (card_image_of_injective_ordering hv)
      by_cases h2 : Finset.univ.image (Equiv.swap x y ∘ v) ∈ K
      · exact hP.flipOrientation_swap_aux h hcard hv hx₁ him hx hy h2 hK'.1
      · obtain ⟨x₂, hx₂, him2⟩ := h.exists_eq_erase_of_mem_flip hcard hK' h2
          (card_image_of_injective_ordering hw')
        have hyx₁ : y = x₁ := by
          by_contra hne
          have h3 : y ∈ Finset.univ.image (Equiv.swap x y ∘ v) := by
            rw [hT2]
            exact Finset.mem_insert_self _ _
          rw [him2] at h3
          exact hy (by rw [him]; exact Finset.mem_erase.2 ⟨hne, Finset.mem_of_mem_erase h3⟩)
        have hxx₂ : x = x₂ := by
          by_contra hne
          have h3 : x ∈ (s ∪ t).erase x₂ := by
            rw [him] at hx
            exact Finset.mem_erase.2 ⟨hne, Finset.mem_of_mem_erase hx⟩
          rw [← him2, hT2, Finset.mem_insert, Finset.mem_erase] at h3
          rcases h3 with h3 | ⟨h3, -⟩
          · exact hxy h3
          · exact h3 rfl
        subst hyx₁ hxx₂
        obtain ⟨y₀, hy₀⟩ := h.nonempty
        have hxy₀ := h.ne_of_mem hx₂ hy₀
        have hyy₀ := h.ne_of_mem hx₁ hy₀
        have key : ∀ (z : V) (u : Fin 4 → V), z ∈ s → Function.Injective u →
            Finset.univ.image u = (s ∪ t).erase z →
            ((∀ y' ∈ t, Equiv.swap z y' ∘ u ∈ P) ↔ Equiv.swap z y₀ ∘ u ∈ P) :=
          fun z u hz hu hu' => ⟨fun H => H y₀ hy₀, fun H y' hy' =>
            (hP.swap_comp_mem_iff_swap_comp_mem h hu hz hy₀ hy' hu').1 H⟩
        rw [hP.mem_flipOrientation_iff_of_image_eq h hcard hw' hx₂ him2,
          hP.mem_flipOrientation_iff_of_image_eq h hcard hv hx₁ him,
          key x _ hx₂ hw' him2, key y v hx₁ hv him]
        have hr1inj : Function.Injective (Equiv.swap y y₀ ∘ v) := (Equiv.injective _).comp hv
        have hr1im := h.image_swap_comp_of_erase_left hx₁ hy₀ him
        have hr1K : Finset.univ.image (Equiv.swap y y₀ ∘ v) ∈ K := hr1im ▸ h.erase_mem hy₀
        have hxr : x ∈ Finset.univ.image (Equiv.swap y y₀ ∘ v) := by
          rw [hr1im]
          exact Finset.mem_erase.2 ⟨hxy₀, Finset.mem_union_left _ hx₂⟩
        have hyr : y ∈ Finset.univ.image (Equiv.swap y y₀ ∘ v) := by
          rw [hr1im]
          exact Finset.mem_erase.2 ⟨hyy₀, Finset.mem_union_left _ hx₁⟩
        have e : Equiv.swap x y ∘ (Equiv.swap y y₀ ∘ v) =
            Equiv.swap x y₀ ∘ (Equiv.swap x y ∘ v) := by
          funext i
          have hvy : v i ≠ y := fun h' => hy (mem_image_univ_iff.2 ⟨i, h'⟩)
          simp only [Function.comp]
          rcases eq_or_ne (v i) x with hu | hu
          · rw [hu, Equiv.swap_apply_of_ne_of_ne hxy hxy₀, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hxy.symm hyy₀]
          · rcases eq_or_ne (v i) y₀ with hu' | hu'
            · rw [hu', Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hxy₀.symm hyy₀.symm, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hvy hu', Equiv.swap_apply_of_ne_of_ne hu hvy,
                Equiv.swap_apply_of_ne_of_ne hu hu']
        rw [← e]
        exact hP.swap_comp_mem_iff_of_mem hr1inj hr1K hxr hyr hxy

/-- An ordering of a new tetrahedron of a flip, which misses the point `x` of `s`, is positive
for the induced orientation exactly when replacing one point `y` of `t` by `x` gives a positive
ordering of a removed tetrahedron. -/
theorem IsOrientation.mem_flipOrientation_iff_swap_comp_mem (hP : K.IsOrientation P)
    (h : K.Flippable s t) (hcard : s.card + t.card = 5) {w : Fin 4 → V}
    (hw : Function.Injective w) {x y : V} (hx : x ∈ s) (hy : y ∈ t)
    (him : Finset.univ.image w = (s ∪ t).erase x) :
    w ∈ flipOrientation P s t ↔ Equiv.swap x y ∘ w ∈ P := by
  rw [hP.mem_flipOrientation_iff_of_image_eq h hcard hw hx him]
  exact ⟨fun H => H y hy, fun H y' hy' =>
    (hP.swap_comp_mem_iff_swap_comp_mem h hw hx hy hy' him).1 H⟩

/-- Flipping back returns the orientation one started from. -/
theorem IsOrientation.flipOrientation_flipOrientation (hP : K.IsOrientation P)
    (h : K.Flippable s t) (hcard : s.card + t.card = 5) :
    flipOrientation (flipOrientation P s t) t s = P := by
  have hP' := hP.flip h hcard
  have hcard' : t.card + s.card = 5 := by omega
  have hP'' := hP'.flip h.symm hcard'
  rw [h.flip_flip] at hP''
  refine (hP.eq_of_subset hP'' fun w hw => ?_).symm
  obtain ⟨hinj, hK⟩ := hP.1 w hw
  by_cases hs : s ⊆ Finset.univ.image w
  · obtain ⟨y, hy, hyw⟩ : ∃ y ∈ t, y ∉ Finset.univ.image w := by
      by_contra hcon
      exact h.not_subset_of_mem hK fun y hy => by_contra fun hyw => hcon ⟨y, hy, hyw⟩
    have him := h.eq_erase_of_subset hcard hK (card_image_of_injective_ordering hinj) hs hy hyw
    obtain ⟨x, hx⟩ := h.nonempty_left
    have him' : Finset.univ.image w = (t ∪ s).erase y := by
      rw [Finset.union_comm]
      exact him
    have him2 : Finset.univ.image (Equiv.swap y x ∘ w) = (s ∪ t).erase x := by
      rw [Equiv.swap_comm]
      exact h.image_swap_comp_of_erase_right hx hy him
    have e : Equiv.swap x y ∘ (Equiv.swap y x ∘ w) = w := by
      funext i
      simp only [Function.comp]
      rw [Equiv.swap_comm y x, Equiv.swap_apply_self]
    rw [hP'.mem_flipOrientation_iff_swap_comp_mem h.symm hcard' hinj hy hx him',
      hP.mem_flipOrientation_iff_swap_comp_mem h hcard ((Equiv.injective _).comp hinj) hx hy
        him2, e]
    exact hw
  · exact Or.inl ⟨Or.inl ⟨hw, hs⟩, h.not_subset_of_mem hK⟩

end

end PreAbstractSimplicialComplex

/-!
# The signs of the five tetrahedra of an elementary move

An elementary move of a complex of dimension three exchanges two parts of the boundary of a
4-simplex.  List its five vertices in any order as `u 0, …, u 4` and let the `i`-th tetrahedron
be ordered by omitting `u i` from the list.  The tetrahedra that are removed are those omitting
a vertex of `t`, the new ones those omitting a vertex of `s`.  For an orientation `P` and the
orientation it induces on the flip there is one sign `ε` such that a removed tetrahedron is
positive exactly when `(-1) ^ i = ε` and a new one exactly when `(-1) ^ i = -ε`: the two parts
of the boundary carry opposite orientations of the boundary of the 4-simplex.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Omitting the entry at position `i` of an injective tuple removes that entry from its set of
entries. -/
theorem image_comp_succAbove {n : ℕ} {u : Fin (n + 1) → V} (hu : Function.Injective u)
    (i : Fin (n + 1)) :
    Finset.univ.image (u ∘ i.succAbove) = (Finset.univ.image u).erase (u i) := by
  ext z
  rw [Finset.mem_erase, mem_image_univ_iff, mem_image_univ_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne i k (hu h), _, rfl⟩
  · rintro ⟨hz, j, rfl⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = i => hz (h ▸ rfl))
    exact ⟨k, rfl⟩

/-- Omitting the entry at position `i + 1` of an injective 5-tuple gives the same as omitting
the entry at position `i` and then replacing the entry that was at position `i + 1` by the one
that was at position `i`. -/
theorem comp_succAbove_succ {u : Fin 5 → V} (hu : Function.Injective u) (i : Fin 4) :
    u ∘ i.succ.succAbove =
      Equiv.swap (u i.succ) (u i.castSucc) ∘ (u ∘ i.castSucc.succAbove) := by
  rw [← Function.comp_assoc, swap_comp_eq_comp_swap hu]
  have key : ∀ i : Fin 4, ∀ k : Fin 4,
      Equiv.swap i.succ i.castSucc (i.castSucc.succAbove k) = i.succ.succAbove k := by decide
  funext k
  simp only [Function.comp, key]

section

variable {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {s t : Finset V}

/-- The signs of the five tetrahedra of an elementary move.  Let `u` list the five vertices of
`s ∪ t`.  There is a sign `ε` such that the ordering omitting `u i ∈ t`, of a tetrahedron that
is removed, is positive exactly when `(-1) ^ i = ε`, and the ordering omitting `u j ∈ s`, of a
new tetrahedron, is positive for the induced orientation exactly when `(-1) ^ j = -ε`. -/
theorem IsOrientation.exists_sign_flip (hP : K.IsOrientation P) (h : K.Flippable s t)
    (hcard : s.card + t.card = 5) {u : Fin 5 → V} (hu : Function.Injective u)
    (him : Finset.univ.image u = s ∪ t) :
    ∃ ε : ℤˣ, (∀ i, u i ∈ t → (u ∘ i.succAbove ∈ P ↔ (-1 : ℤˣ) ^ (i : ℕ) = ε)) ∧
      ∀ j, u j ∈ s → (u ∘ j.succAbove ∈ flipOrientation P s t ↔ (-1 : ℤˣ) ^ (j : ℕ) = -ε) := by
  have hP' : (K.flip s t).IsOrientation (flipOrientation P s t) := hP.flip h hcard
  have hmemu : ∀ i, u i ∈ s ∪ t := fun i =>
    him ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)
  have hTinj : ∀ i : Fin 5, Function.Injective (u ∘ i.succAbove) := fun i =>
    hu.comp Fin.succAbove_right_injective
  have hTim : ∀ i : Fin 5, Finset.univ.image (u ∘ i.succAbove) = (s ∪ t).erase (u i) :=
    fun i => by
    rw [image_comp_succAbove hu, him]
  have hst : ∀ i, u i ∈ s → u i ∉ t := fun i hs ht => h.ne_of_mem hs ht rfl
  -- `B i`: the `i`-th tetrahedron is removed and positive, or new and not positive
  obtain ⟨B, hBt, hBs⟩ : ∃ B : Fin 5 → Prop, (∀ i, u i ∈ t → (B i ↔ u ∘ i.succAbove ∈ P)) ∧
      ∀ i, u i ∈ s → (B i ↔ u ∘ i.succAbove ∉ flipOrientation P s t) :=
    ⟨fun i => if u i ∈ t then u ∘ i.succAbove ∈ P else u ∘ i.succAbove ∉ flipOrientation P s t,
      fun i hi => by simp only [if_pos hi], fun i hi => by simp only [if_neg (hst i hi)]⟩
  have key : ∀ i : Fin 4, B i.succ ↔ ¬ B i.castSucc := by
    intro i
    have e := comp_succAbove_succ hu i
    have hne : u i.succ ≠ u i.castSucc := fun h' =>
      (Fin.castSucc_lt_succ (i := i)).ne (hu h').symm
    have hx : u i.succ ∈ Finset.univ.image (u ∘ i.castSucc.succAbove) := by
      rw [hTim]
      exact Finset.mem_erase.2 ⟨hne, hmemu _⟩
    have hy : u i.castSucc ∉ Finset.univ.image (u ∘ i.castSucc.succAbove) := by
      rw [hTim]
      exact fun h' => (Finset.mem_erase.1 h').1 rfl
    rcases Finset.mem_union.1 (hmemu i.castSucc) with h0 | h0 <;>
      rcases Finset.mem_union.1 (hmemu i.succ) with h1 | h1
    · -- both tetrahedra are new
      have h2 := hP'.swap_comp_mem_iff_of_notMem (hTinj i.castSucc)
        (by rw [hTim]; exact h.erase_mem_flip h0) hx hy
        (by rw [← e, hTim]; exact h.erase_mem_flip h1)
      rw [← e] at h2
      rw [hBs _ h1, hBs _ h0]
      exact not_congr h2
    · -- the first is new, the second is removed
      have h2 := hP.mem_flipOrientation_iff_swap_comp_mem h hcard (hTinj i.castSucc) h0 h1
        (hTim i.castSucc)
      rw [Equiv.swap_comm, ← e] at h2
      rw [hBt _ h1, hBs _ h0, not_not]
      exact h2.symm
    · -- the first is removed, the second is new
      have h2 := hP.mem_flipOrientation_iff_swap_comp_mem h hcard (hTinj i.succ) h1 h0
        (hTim i.succ)
      have e' : Equiv.swap (u i.succ) (u i.castSucc) ∘ (u ∘ i.succ.succAbove) =
          u ∘ i.castSucc.succAbove := by
        rw [e]
        funext k
        exact Equiv.swap_apply_self _ _ _
      rw [e'] at h2
      rw [hBs _ h1, hBt _ h0]
      exact not_congr h2
    · -- both tetrahedra are removed
      have h2 := hP.swap_comp_mem_iff_of_notMem (hTinj i.castSucc)
        (by rw [hTim]; exact h.erase_mem h0) hx hy
        (by rw [← e, hTim]; exact h.erase_mem h1)
      rw [← e] at h2
      rw [hBt _ h1, hBt _ h0]
      exact h2
  have hunit : ∀ a ε : ℤˣ, ¬ a = ε ↔ a * -1 = ε := by
    intro a ε
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hall : ∃ ε : ℤˣ, ∀ i : Fin 5, B i ↔ (-1 : ℤˣ) ^ (i : ℕ) = ε := by
    by_cases h0 : B 0
    · refine ⟨1, fun i => ?_⟩
      induction i using Fin.induction with
      | zero => simpa using h0
      | succ i ih => rw [key i, ih, Fin.val_succ, Fin.val_castSucc, pow_succ, hunit]
    · refine ⟨-1, fun i => ?_⟩
      induction i using Fin.induction with
      | zero =>
        refine iff_of_false h0 ?_
        rw [Fin.val_zero, pow_zero]
        decide
      | succ i ih => rw [key i, ih, Fin.val_succ, Fin.val_castSucc, pow_succ, hunit]
  obtain ⟨ε, hε⟩ := hall
  refine ⟨ε, fun i hi => ?_, fun j hj => ?_⟩
  · rw [← hε i, hBt i hi]
  · rw [← neg_eq_iff_eq_neg, ← mul_neg_one, ← hunit, ← hε j, hBs j hj, not_not]

end

end PreAbstractSimplicialComplex
