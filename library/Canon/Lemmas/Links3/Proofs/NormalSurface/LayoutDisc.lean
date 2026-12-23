import Canon.Bridge.Proofs.NormalSurface.DiscTypes
import Canon.Other.Proofs.Lemmas.Complexity.UnknottingInNP
import Canon.Published3.NormalSurface.UnknottednessCertificate

/-!
# Vertex discs and certificates of unknottedness

The proof that the unknotting problem is in NP tests a string that codes a planar knot diagram, a
layout of the diagram and the coordinates of a normal disc in the grid exterior of the lattice
polygon that the layout gives.  The tetrahedra there have grid points as vertices and a disc is
counted at the set of vertices that it cuts off; the official certificates have numbered vertices
and numbered types of discs.

With the vertices numbered in increasing order the coordinates that pass the test are the official
certificates with a single point on each meridian.  The official notion asks for an odd number of
points on one meridian.

## Main definitions and results

* `complex`, `numbered`: the tetrahedra with their faces, and a curve of edges, on numbered
  vertices.
* `isVertexDisc_iff`: vertex discs are official certificates with single points on the meridians.
* `exists_acceptsLayoutDisc_iff`: the test of a layout of a planar knot diagram.
-/

noncomputable section

open Finset NormalSurface

namespace Published3.Links.LayoutDisc

open Canon Canon.TetraComplex Canon.Complexity Published3.NormalSurface

variable {V : Type} [LinearOrder V] (C : TetraComplex V)

/-- The vertices of the tetrahedra. -/
def vertices : Finset V := C.tets.biUnion id

/-- The vertices in increasing order. -/
def place : Fin #(vertices C) ↪o V := (vertices C).orderEmbOfFin rfl

/-- The vertices with given numbers. -/
def withNumbers (A : Finset (Fin #(vertices C))) : Finset V := A.map (place C).toEmbedding

variable {C}

private theorem mem_range_place {a : V} : (∃ i, place C i = a) ↔ a ∈ vertices C := by
  rw [← Set.mem_range, place, Finset.range_orderEmbOfFin, Finset.mem_coe]

private theorem subset_vertices {s : Finset V} (hs : s ∈ C.tets) : s ⊆ vertices C :=
  Finset.subset_biUnion_of_mem id hs

private theorem exists_withNumbers {A : Finset V} (hA : A ⊆ vertices C) :
    ∃ B, withNumbers C B = A := by
  obtain ⟨B, -, hB⟩ := Finset.subset_map_iff.1
    (hA.trans_eq (Finset.map_orderEmbOfFin_univ (vertices C) rfl).symm)
  exact ⟨B, hB.symm⟩

private theorem withNumbers_injective : Function.Injective (withNumbers C) :=
  Finset.map_injective _

private theorem card_withNumbers (A : Finset (Fin #(vertices C))) : #(withNumbers C A) = A.card :=
  Finset.card_map _

private theorem withNumbers_subset_iff {A B : Finset (Fin #(vertices C))} :
    withNumbers C A ⊆ withNumbers C B ↔ A ⊆ B :=
  Finset.map_subset_map

variable (C) in
/-- The tetrahedra and their faces, as a simplicial complex on the numbers of the vertices. -/
def complex : AbstractSimplicialComplex (Fin #(vertices C)) where
  faces := {A | A.Nonempty ∧ ∃ s ∈ C.tets, withNumbers C A ⊆ s}
  isRelLowerSet_faces := fun _ ⟨h, s, hs, hA⟩ => ⟨h, fun B hB hne =>
    ⟨hne, s, hs, (withNumbers_subset_iff.2 hB).trans hA⟩⟩
  singleton_mem i := by
    obtain ⟨s, hs, hi⟩ := Finset.mem_biUnion.1 (mem_range_place.1 ⟨i, rfl⟩)
    exact ⟨Finset.singleton_nonempty i, s, hs, by simpa [withNumbers] using hi⟩

variable (C) in
/-- The tetrahedra of the complex with numbered vertices. -/
abbrev Tetra : Type := {s : Finset (Fin #(vertices C)) // s ∈ complex C ∧ s.card = 4}

private theorem withNumbers_mem_tets (s : Tetra C) : withNumbers C s.1 ∈ C.tets := by
  obtain ⟨⟨-, t, ht, hs⟩, h4⟩ := s.2
  rwa [Finset.eq_of_subset_of_card_le hs (by rw [C.card_of_mem t ht, card_withNumbers, h4])]

private theorem exists_tetra {s : Finset V} (hs : s ∈ C.tets) :
    ∃ t : Tetra C, withNumbers C t.1 = s := by
  obtain ⟨B, rfl⟩ := exists_withNumbers (subset_vertices hs)
  have h := C.card_of_mem _ hs
  rw [card_withNumbers] at h
  exact ⟨⟨B, ⟨Finset.card_pos.1 (by omega), _, hs, subset_rfl⟩, h⟩, rfl⟩

/-- The side of a numbered disc type is a part that a disc cuts off. -/
private theorem withNumbers_discCut_mem (s : Tetra C) (k : Fin 7) :
    withNumbers C (discCut s.1 k) ∈ discParts (withNumbers C s.1) := by
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (withNumbers_subset_iff.2 (discCut_subset _ _)), ?_⟩
  rw [card_withNumbers]
  refine (discCut_card_cases s.2.2 k).imp_right fun ⟨h, a, ha, hmin⟩ =>
    ⟨h, place C a, Finset.mem_map_of_mem _ ha, fun b hb => ?_⟩
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
  exact (place C).le_iff_le.2 (hmin b hb')

/-- Every part that a disc cuts off is the side of a numbered disc type. -/
private theorem exists_discCut (s : Tetra C) {U : Finset V}
    (hU : U ∈ discParts (withNumbers C s.1)) : ∃ k, withNumbers C (discCut s.1 k) = U := by
  obtain ⟨hU, h⟩ := Finset.mem_filter.1 hU
  obtain ⟨U, rfl⟩ := exists_withNumbers
    ((Finset.mem_powerset.1 hU).trans (subset_vertices (withNumbers_mem_tets s)))
  rw [card_withNumbers] at h
  obtain ⟨k, hk⟩ := exists_discCut_eq s.2.2 (withNumbers_subset_iff.1 (Finset.mem_powerset.1 hU))
    (h.imp_right fun ⟨h, a, ha, hmin⟩ => by
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
      exact ⟨h, a, ha', fun b hb => (place C).le_iff_le.1 (hmin _ (Finset.mem_map_of_mem _ hb))⟩)
  exact ⟨k, by rw [hk]⟩

/-- A sum over the parts of a tetrahedron is a sum over the numbered disc types. -/
private theorem sum_discParts {M : Type*} [AddCommMonoid M] (s : Tetra C) (g : Finset V → M) :
    ∑ U ∈ discParts (withNumbers C s.1), g U = ∑ k, g (withNumbers C (discCut s.1 k)) :=
  (Finset.sum_bij (fun k _ => withNumbers C (discCut s.1 k))
    (fun k _ => withNumbers_discCut_mem s k)
    (fun _ _ _ _ h => discCut_injective s.2.2 (withNumbers_injective h))
    (fun _ hU => let ⟨k, hk⟩ := exists_discCut s hU; ⟨k, Finset.mem_univ k, hk⟩)
    fun _ _ => rfl).symm

variable (C) in
/-- The official vector with given coordinates. -/
def coords {R : Type*} (v : Finset V → Finset V → R) (i : Tetra C × Fin 7) : R :=
  v (withNumbers C i.1.1) (withNumbers C (discCut i.1.1 i.2))

/-- The arcs round a corner of a triangle. -/
private theorem arcCount_coords (x : Finset V → Finset V → ℤ) (s : Tetra C)
    {F : Finset (Fin #(vertices C))} {a : Fin #(vertices C)} (ha : a ∈ F) :
    NormalSurface.arcCount (complex C) (coords C x) s F a =
      arcTotal x (withNumbers C s.1) (withNumbers C F) (place C a) := by
  have h : ∀ U : Finset (Fin #(vertices C)), (U ∩ F = {a} ∨ F \ U = {a}) ↔
      (withNumbers C U ∩ withNumbers C F = {place C a} ∨
        withNumbers C U ∩ withNumbers C F = (withNumbers C F).erase (place C a)) := fun U => by
    have h₁ : ({place C a} : Finset V) = withNumbers C {a} := (Finset.map_singleton _ _).symm
    have h₂ : (withNumbers C F).erase (place C a) = withNumbers C (F.erase a) :=
      (Finset.map_erase _ _ _).symm
    rw [h₁, h₂, withNumbers, withNumbers, ← Finset.map_inter]
    refine or_congr (Finset.map_injective _).eq_iff.symm (Iff.trans ?_
      (Finset.map_injective _).eq_iff.symm)
    simp only [Finset.ext_iff, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase,
      Finset.mem_singleton]
    refine forall_congr' fun x => ?_
    by_cases hx : x = a <;> by_cases hF : x ∈ F <;> simp_all
  rw [arcTotal, Finset.sum_filter, sum_discParts]
  exact Finset.sum_congr rfl fun k _ => if_congr (h _) rfl rfl

/-- The matching equations. -/
theorem isMatching_coords_iff (x : Finset V → Finset V → ℤ) :
    NormalSurface.IsMatching (complex C) (coords C x) ↔
      ∀ s ∈ C.tets, ∀ t ∈ C.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s → F ⊆ t → ∀ a ∈ F,
        arcTotal x s F a = arcTotal x t F a := by
  constructor
  · intro h s hs t ht F hF hFs hFt a ha
    obtain ⟨F, rfl⟩ := exists_withNumbers (hFs.trans (subset_vertices hs))
    obtain ⟨s, rfl⟩ := exists_tetra hs
    obtain ⟨t, rfl⟩ := exists_tetra ht
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
    have := h s t F ((card_withNumbers F).symm.trans hF) (withNumbers_subset_iff.1 hFs)
      (withNumbers_subset_iff.1 hFt) a ha'
    rwa [arcCount_coords x s ha', arcCount_coords x t ha'] at this
  · intro h s t F hF hFs hFt a ha
    rw [arcCount_coords x s ha, arcCount_coords x t ha]
    exact h _ (withNumbers_mem_tets s) _ (withNumbers_mem_tets t) _
      ((card_withNumbers F).trans hF) (withNumbers_subset_iff.2 hFs) (withNumbers_subset_iff.2 hFt)
      _ (Finset.mem_map_of_mem _ ha)

/-- The cells in a face, when all tetrahedra at it have equally many. -/
private theorem cellCount_eq {x : Tetra C × Fin 7 → ℤ} {A : Finset (Fin #(vertices C))} {w : ℤ}
    (h : ∀ s : Tetra C, A ⊆ s.1 →
      ∑ k with (A ∩ discCut s.1 k).Nonempty ∧ (A \ discCut s.1 k).Nonempty, x (s, k) = w)
    (hA : ∃ s : Tetra C, A ⊆ s.1) : cellCount (complex C) x A = w := by
  classical
  have h₁ : (∑ i : Tetra C × Fin 7 with A ⊆ i.1.1 ∧ (A ∩ discCut i.1.1 i.2).Nonempty ∧
      (A \ discCut i.1.1 i.2).Nonempty, x i) = #{s : Tetra C | A ⊆ s.1} * w := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : A ⊆ s.1
    · simp only [hs, true_and, if_true]
      rw [← Finset.sum_filter, ← h s hs]
    · simp [hs]
  rw [cellCount]
  convert Int.mul_ediv_cancel_left w _ using 2
  obtain ⟨s, hs⟩ := hA
  exact_mod_cast Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)

variable {v : Finset V → Finset V → ℕ}

variable (C v) in
/-- The official vector of natural coordinates. -/
abbrev vector : Tetra C × Fin 7 → ℤ := coords C fun s U => (v s U : ℤ)

private theorem vector_nonneg (i : Tetra C × Fin 7) : 0 ≤ vector C v i := Int.natCast_nonneg _

/-- A part of a set of two elements is proper when it has one element. -/
private theorem card_inter_eq_one_iff {A D : Finset V} (hA : A.card = 2) :
    #(D ∩ A) = 1 ↔ (A ∩ D).Nonempty ∧ (A \ D).Nonempty := by
  have h := Finset.card_inter_add_card_sdiff A D
  rw [Finset.inter_comm, ← Finset.card_pos, ← Finset.card_pos]
  omega

/-- Separation by a numbered disc type. -/
private theorem separates_iff {A D : Finset (Fin #(vertices C))} :
    (A ∩ D).Nonempty ∧ (A \ D).Nonempty ↔ (withNumbers C A ∩ withNumbers C D).Nonempty ∧
      (withNumbers C A \ withNumbers C D).Nonempty := by
  rw [withNumbers, withNumbers, ← Finset.map_inter, ← Finset.map_sdiff, Finset.map_nonempty,
    Finset.map_nonempty]

/-- The cells that the discs in one tetrahedron have in one of its faces. -/
private theorem sum_separates (s : Tetra C) (A : Finset (Fin #(vertices C))) :
    ∑ k with (A ∩ discCut s.1 k).Nonempty ∧ (A \ discCut s.1 k).Nonempty, vector C v (s, k) =
      ((∑ U ∈ discParts (withNumbers C s.1) with (withNumbers C A ∩ U).Nonempty ∧
        (withNumbers C A \ U).Nonempty, v (withNumbers C s.1) U : ℕ) : ℤ) := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_discParts, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.cast_ite, Nat.cast_zero]
  exact if_congr separates_iff rfl rfl

private theorem exists_tetra_of_mem {A : Finset (Fin #(vertices C))} (hA : A ∈ complex C) :
    ∃ s : Tetra C, A ⊆ s.1 := by
  obtain ⟨-, t, ht, hAt⟩ := hA
  obtain ⟨s, rfl⟩ := exists_tetra ht
  exact ⟨s, withNumbers_subset_iff.1 hAt⟩

/-- The points on an edge. -/
theorem cellCount_edge (hC : C.IsPseudoManifold) (hv : C.IsAdmissible v)
    {A : Finset (Fin #(vertices C))} (hA : A ∈ complex C) (h2 : A.card = 2) :
    cellCount (complex C) (vector C v) A = C.edgeWeight v (withNumbers C A) := by
  have h2' : #(withNumbers C A) = 2 := (card_withNumbers A).trans h2
  refine cellCount_eq (fun s hs => ?_) (exists_tetra_of_mem hA)
  rw [sum_separates, hv.edgeWeight_eq hC (withNumbers_mem_tets s) (withNumbers_subset_iff.2 hs) h2',
    crossing]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun U _ => (card_inter_eq_one_iff h2').symm)
    fun _ _ => rfl

/-- The points on the sides of a triangle are the ends of its arcs. -/
private theorem two_mul_sum_separates (s : Finset V) {F : Finset V} (hF : F.card = 3) :
    2 * ∑ U ∈ discParts s with (F ∩ U).Nonempty ∧ (F \ U).Nonempty, v s U =
      ∑ e ∈ F.powersetCard 2, crossing v s e := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hF
  have hp : ({a, b, c} : Finset V).powersetCard 2 = {{a, b}, {b, c}, {a, c}} := by
    ext e
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => (Pattern.subset_three_iff hab hac hbc h.2).1 h.1, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp [Finset.insert_subset_iff, hab, hac, hbc]
  have h₁ : ({a, b} : Finset V) ∉ ({{b, c}, {a, c}} : Finset (Finset V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.ext_iff, not_or, not_forall]
    exact ⟨⟨a, by simp [hab, hac]⟩, ⟨b, by simp [hab.symm, hbc]⟩⟩
  have h₂ : ({b, c} : Finset V) ∉ ({{a, c}} : Finset (Finset V)) := by
    simp only [Finset.mem_singleton, Finset.ext_iff, not_forall]
    exact ⟨a, by simp [hab, hac]⟩
  rw [hp, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
  simp only [crossing, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    card_inter_pair_eq_one hab, card_inter_pair_eq_one hac, card_inter_pair_eq_one hbc]
  refine Finset.sum_congr rfl fun U _ => ?_
  have h : (({a, b, c} : Finset V) ∩ U).Nonempty ∧ (({a, b, c} : Finset V) \ U).Nonempty ↔
      (a ∈ U ∨ b ∈ U ∨ c ∈ U) ∧ (a ∉ U ∨ b ∉ U ∨ c ∉ U) := by
    simp [Finset.Nonempty, or_and_right, exists_or]
  simp only [h]
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hc : c ∈ U <;>
    simp [ha, hb, hc, two_mul]

/-- Twice the arcs in a triangle. -/
theorem cellCount_triangle (hC : C.IsPseudoManifold) (hv : C.IsAdmissible v)
    {F : Finset (Fin #(vertices C))} (hF : F ∈ complex C) (h3 : F.card = 3) :
    2 * cellCount (complex C) (vector C v) F =
      ∑ e ∈ (withNumbers C F).powersetCard 2, (C.edgeWeight v e : ℤ) := by
  have h3' : #(withNumbers C F) = 3 := (card_withNumbers F).trans h3
  have key : ∀ s : Tetra C, F ⊆ s.1 →
      2 * ∑ U ∈ discParts (withNumbers C s.1) with (withNumbers C F ∩ U).Nonempty ∧
        (withNumbers C F \ U).Nonempty, v (withNumbers C s.1) U =
      ∑ e ∈ (withNumbers C F).powersetCard 2, C.edgeWeight v e := fun s hs => by
    rw [two_mul_sum_separates _ h3']
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he, he2⟩ := Finset.mem_powersetCard.1 he
    exact (hv.edgeWeight_eq hC (withNumbers_mem_tets s)
      (he.trans (withNumbers_subset_iff.2 hs)) he2).symm
  obtain ⟨s, hs⟩ := exists_tetra_of_mem hF
  rw [cellCount_eq (w := ((∑ U ∈ discParts (withNumbers C s.1) with
    (withNumbers C F ∩ U).Nonempty ∧ (withNumbers C F \ U).Nonempty,
      v (withNumbers C s.1) U : ℕ) : ℤ)) (fun t ht => ?_) ⟨s, hs⟩]
  · exact_mod_cast key s hs
  · rw [sum_separates]
    have := (key t ht).trans (key s hs).symm
    exact_mod_cast Nat.eq_of_mul_eq_mul_left two_pos this

/-- The discs in a tetrahedron. -/
theorem cellCount_tetra {A : Finset (Fin #(vertices C))} (hA : A ∈ complex C) (h4 : A.card = 4) :
    cellCount (complex C) (vector C v) A =
      ∑ U ∈ discParts (withNumbers C A), (v (withNumbers C A) U : ℤ) := by
  refine cellCount_eq (fun s hs => ?_) (exists_tetra_of_mem hA)
  obtain rfl : A = s.1 := Finset.eq_of_subset_of_card_le hs (by rw [h4, s.2.2])
  rw [sum_separates, Nat.cast_sum]
  refine Finset.sum_congr (Finset.filter_true_of_mem fun U hU => ?_) fun _ _ => rfl
  obtain ⟨hU, h⟩ := Finset.mem_filter.1 hU
  rw [Finset.mem_powerset] at hU
  rw [Finset.inter_eq_right.2 hU, ← Finset.card_pos, ← Finset.card_pos,
    Finset.card_sdiff_of_subset hU, card_withNumbers]
  omega

/-- There are no cells in a vertex. -/
private theorem cellCount_vertex (x : Tetra C × Fin 7 → ℤ) {A : Finset (Fin #(vertices C))}
    (h1 : A.card = 1) : cellCount (complex C) x A = 0 := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
  rw [cellCount, Finset.sum_eq_zero, Int.zero_ediv]
  intro i hi
  obtain ⟨-, -, ⟨x, hx⟩, y, hy⟩ := Finset.mem_filter.1 hi
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton] at hx hy
  exact absurd (hy.1.trans hx.1.symm ▸ hx.2) hy.2

open scoped Classical in
/-- A sum over the faces with a given number of vertices. -/
private theorem sum_faces {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 0 < m) (g : Finset V → M) :
    ∑ A with A ∈ complex C ∧ A.card = m, g (withNumbers C A) =
      ∑ e ∈ C.tets.biUnion (·.powersetCard m), g e := by
  refine Finset.sum_bij (fun A _ => withNumbers C A) (fun A hA => ?_)
    (fun _ _ _ _ h => withNumbers_injective h) (fun e he => ?_) fun _ _ => rfl
  · obtain ⟨-, ⟨-, s, hs, hA⟩, hm⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_powersetCard.2
      ⟨hA, (card_withNumbers A).trans hm⟩⟩
  · obtain ⟨s, hs, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨he, hem⟩ := Finset.mem_powersetCard.1 he
    obtain ⟨A, rfl⟩ := exists_withNumbers (he.trans (subset_vertices hs))
    rw [card_withNumbers] at hem
    exact ⟨A, Finset.mem_filter.2 ⟨Finset.mem_univ A, ⟨Finset.card_pos.1 (hem ▸ hm), s, hs, he⟩,
      hem⟩, rfl⟩

/-- The Euler characteristic. -/
theorem two_mul_eulerChar (hC : C.IsPseudoManifold) (hv : C.IsAdmissible v) :
    2 * eulerChar (complex C) (vector C v) =
      2 * ∑ e ∈ C.edges, (C.edgeWeight v e : ℤ) -
        ∑ e ∈ C.edges, (C.edgeWeight v e : ℤ) * #(C.trianglesAt e) +
      2 * ∑ s ∈ C.tets, ∑ U ∈ discParts s, (v s U : ℤ) := by
  classical
  have hsplit : eulerChar (complex C) (vector C v) =
      ∑ m ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ A with A ∈ complex C ∧ A.card = m,
        (-1) ^ A.card * cellCount (complex C) (vector C v) A := by
    rw [eulerChar, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := {1, 2, 3, 4})
      fun A hA => ?_]
    · exact Finset.sum_congr rfl fun m _ => by rw [Finset.filter_filter]
    · obtain ⟨-, h, s, hs, hA⟩ := Finset.mem_filter.1 hA
      have h₁ := Finset.card_pos.2 h
      have h₂ := Finset.card_le_card hA
      rw [C.card_of_mem s hs, card_withNumbers] at h₂
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have hswap : ∑ F ∈ C.triangles, ∑ e ∈ F.powersetCard 2, (C.edgeWeight v e : ℤ) =
      ∑ e ∈ C.edges, (C.edgeWeight v e : ℤ) * #(C.trianglesAt e) := by
    rw [Finset.sum_comm' (t' := C.edges) (s' := C.trianglesAt) fun F e => ?_]
    · exact Finset.sum_congr rfl fun e _ => by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp only [trianglesAt, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨fun ⟨hF, he, he2⟩ => ⟨⟨hF, he⟩, ?_⟩, fun ⟨⟨hF, he⟩, h⟩ => ⟨hF, he, ?_⟩⟩
      · obtain ⟨s, hs, hFs, -⟩ := C.mem_triangles.1 hF
        exact C.mem_edges.2 ⟨s, hs, he.trans hFs, he2⟩
      · obtain ⟨-, -, -, h⟩ := C.mem_edges.1 h
        exact h
  have h₁ : ∑ A with A ∈ complex C ∧ A.card = 1,
      (-1) ^ A.card * cellCount (complex C) (vector C v) A = 0 :=
    Finset.sum_eq_zero fun A hA => by rw [cellCount_vertex _ (Finset.mem_filter.1 hA).2.2, mul_zero]
  have h₂ : ∑ A with A ∈ complex C ∧ A.card = 2,
      (-1) ^ A.card * cellCount (complex C) (vector C v) A =
        ∑ e ∈ C.edges, (C.edgeWeight v e : ℤ) := by
    rw [edges, ← sum_faces two_pos]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨-, hA, h2⟩ := Finset.mem_filter.1 hA
    rw [cellCount_edge hC hv hA h2, h2]
    ring
  have h₃ : 2 * ∑ A with A ∈ complex C ∧ A.card = 3,
      (-1) ^ A.card * cellCount (complex C) (vector C v) A =
        -∑ F ∈ C.triangles, ∑ e ∈ F.powersetCard 2, (C.edgeWeight v e : ℤ) := by
    rw [triangles, ← sum_faces three_pos, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨-, hA, h3⟩ := Finset.mem_filter.1 hA
    rw [← cellCount_triangle hC hv hA h3, h3]
    ring
  have h₄ : ∑ A with A ∈ complex C ∧ A.card = 4,
      (-1) ^ A.card * cellCount (complex C) (vector C v) A =
        ∑ s ∈ C.tets, ∑ U ∈ discParts s, (v s U : ℤ) := by
    have ht : C.tets = C.tets.biUnion (·.powersetCard 4) := by
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
      refine ⟨fun hs => ⟨s, hs, subset_rfl, C.card_of_mem s hs⟩, fun ⟨t, ht, hst, h4⟩ => ?_⟩
      rwa [Finset.eq_of_subset_of_card_le hst (by rw [C.card_of_mem t ht, h4])]
    rw [ht, ← sum_faces four_pos]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨-, hA, h4⟩ := Finset.mem_filter.1 hA
    rw [cellCount_tetra hA h4, h4]
    ring
  rw [hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h₁, h₂, h₄, mul_add, mul_add, mul_add, h₃,
    hswap]
  ring

/-- Every official vector is given by coordinates. -/
private theorem exists_coords {R : Type*} [Zero R] (z : Tetra C × Fin 7 → R) :
    ∃ x, coords C x = z := by
  let f : Tetra C × Fin 7 → Finset V × Finset V := fun i =>
    (withNumbers C i.1.1, withNumbers C (discCut i.1.1 i.2))
  have hf : Function.Injective f := by
    rintro ⟨s, k⟩ ⟨t, l⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain rfl : s = t := Subtype.ext (withNumbers_injective h₁)
    exact Prod.ext rfl (discCut_injective s.2.2 (withNumbers_injective h₂))
  exact ⟨fun s U => Function.extend f z 0 (s, U), funext fun i => hf.extend_apply z 0 i⟩

/-- A property of the coordinates of all discs. -/
private theorem forall_coords {P : Finset V → Finset V → Prop} :
    (∀ s ∈ C.tets, ∀ U ∈ discParts s, P s U) ↔
      ∀ i : Tetra C × Fin 7, P (withNumbers C i.1.1) (withNumbers C (discCut i.1.1 i.2)) := by
  refine ⟨fun h i => h _ (withNumbers_mem_tets i.1) _ (withNumbers_discCut_mem i.1 i.2),
    fun h s hs U hU => ?_⟩
  obtain ⟨s, rfl⟩ := exists_tetra hs
  obtain ⟨k, rfl⟩ := exists_discCut s hU
  exact h (s, k)

/-- The arcs of the image of a vector under an additive map. -/
private theorem arcCount_map {R S : Type*} [AddCommMonoid R] [AddCommMonoid S] (φ : R →+ S)
    (x : Tetra C × Fin 7 → R) (s : Tetra C) (F : Finset (Fin #(vertices C)))
    (a : Fin #(vertices C)) :
    NormalSurface.arcCount (complex C) (fun i => φ (x i)) s F a =
      φ (NormalSurface.arcCount (complex C) x s F a) := by
  rw [NormalSurface.arcCount, NormalSurface.arcCount, map_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- Integer vectors are matching when they are as real vectors. -/
private theorem isMatching_cast_iff {x : Tetra C × Fin 7 → ℤ} :
    NormalSurface.IsMatching (complex C) (fun i => (x i : ℝ)) ↔
      NormalSurface.IsMatching (complex C) x := by
  refine forall₂_congr fun s t => forall₄_congr fun F _ _ _ => forall₂_congr fun a _ => ?_
  have h := arcCount_map (Int.castAddHom ℝ) x
  simp only [Int.coe_castAddHom] at h
  rw [h, h, Int.cast_inj]

/-- On an extremal ray also the real solutions of the matching equations with the given support are
proportional. -/
private theorem mul_eq_mul_of_isVertexVector (hv : C.IsVertexVector v) {y : Tetra C × Fin 7 → ℝ}
    (hy : NormalSurface.IsMatching (complex C) y) (h0 : ∀ i, vector C v i = 0 → y i = 0)
    (i j : Tetra C × Fin 7) : y i * vector C v j = y j * vector C v i := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun i => φ (y i)
  choose z hz using hN
  have hN0 : ((N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero N.2)
  have hz' : ∀ i, (z i : ℚ) = ((N : ℤ) • φ).toAddMonoidHom (y i) := hz
  have hm : NormalSurface.IsMatching (complex C) z := fun s t F hF hs ht a ha => by
    have h₁ := arcCount_map (Int.castAddHom ℚ) z
    have h₂ := arcCount_map ((N : ℤ) • φ).toAddMonoidHom y
    simp only [Int.coe_castAddHom, hz'] at h₁
    exact Int.cast_injective (α := ℚ) (by rw [← h₁, ← h₁, h₂, h₂, hy s t F hF hs ht a ha])
  obtain ⟨x, rfl⟩ := exists_coords z
  have h := hv x (forall_coords.2 fun i hi => ?_) ((isMatching_coords_iff x).1 hm)
  · have hij : coords C x i * vector C v j = coords C x j * vector C v i :=
      h _ (withNumbers_mem_tets i.1) _ (withNumbers_discCut_mem i.1 i.2) _
        (withNumbers_mem_tets j.1) _ (withNumbers_discCut_mem j.1 j.2)
    have hφ : ∀ k : ℤ, ∀ r : ℝ, φ (r * k) = k * φ r := fun k r => by
      rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have hij' : ((coords C x i : ℤ) : ℚ) * vector C v j = ((coords C x j : ℤ) : ℚ) *
        vector C v i := by
      exact_mod_cast hij
    rw [hz', hz'] at hij'
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, zsmul_eq_mul] at hij'
    rw [map_sub, hφ, hφ]
    refine mul_left_cancel₀ hN0 ?_
    linear_combination hij'
  · have h := hz i
    rw [h0 i (congrArg Nat.cast hi), map_zero, smul_zero] at h
    exact Int.cast_injective (α := ℚ) (h.trans Int.cast_zero.symm)

/-- The points of a ray. -/
private theorem mem_hull_iff {ι : Type*} {x y : ι → ℝ} :
    y ∈ PointedCone.hull ℝ {x} ↔ ∃ r : ℝ, 0 ≤ r ∧ ∀ i, y i = r * x i := by
  rw [PointedCone.hull, Submodule.mem_span_singleton]
  exact ⟨fun ⟨⟨r, hr⟩, h⟩ => ⟨r, hr, fun i => (congrFun h i).symm⟩,
    fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, funext fun i => (h i).symm⟩⟩

/-- Coordinates that span a face of the normal cone are on an extremal ray. -/
theorem isVertexVector_of_isFaceOf
    (h : (PointedCone.hull ℝ {fun i => (vector C v i : ℝ)}).IsFaceOf (hakenCone (complex C))) :
    C.IsVertexVector v := by
  classical
  intro x h0 hx
  have hm := (h.le (PointedCone.subset_hull rfl)).2
  have hy := isMatching_cast_iff.2 ((isMatching_coords_iff x).2 hx)
  have h0' : ∀ i, vector C v i = 0 → coords C x i = 0 := fun i hi =>
    forall_coords.1 h0 i (Int.natCast_eq_zero.1 hi)
  have hxy : ∀ i j, coords C x i * vector C v j = coords C x j * vector C v i := by
    generalize coords C x = y at hy h0'
    set N : ℝ := ∑ i, |(y i : ℝ)| with hN
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hle : ∀ i, |(y i : ℝ)| ≤ N * vector C v i := fun i => by
      by_cases hi : vector C v i = 0
      · simp [h0' i hi, hi]
      · have h₁ : (1 : ℝ) ≤ vector C v i := by
          exact_mod_cast (vector_nonneg i).lt_of_ne' hi
        exact (Finset.single_le_sum (f := fun i => |(y i : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (le_mul_of_one_le_right hN0 h₁)
    have hsum : ∀ σ : ℝ, |σ| = 1 →
        (fun i => N * (vector C v i : ℝ) + σ * y i) ∈ hakenCone (complex C) := fun σ hσ => by
      refine ⟨fun i => ?_, fun s t F hF hs ht a ha => ?_⟩
      · have h₁ : |σ * y i| ≤ N * vector C v i := by rw [abs_mul, hσ, one_mul]; exact hle i
        linarith [neg_abs_le (σ * (y i : ℝ))]
      · change NormalSurface.arcCount (complex C)
          (N • (fun i => (vector C v i : ℝ)) + σ • fun i => (y i : ℝ)) s F a =
            NormalSurface.arcCount (complex C)
              (N • (fun i => (vector C v i : ℝ)) + σ • fun i => (y i : ℝ)) t F a
        rw [arcCount_add, arcCount_add, arcCount_smul, arcCount_smul, arcCount_smul, arcCount_smul,
          hm s t F hF hs ht a ha, hy s t F hF hs ht a ha]
    obtain ⟨r, -, hr⟩ := mem_hull_iff.1 (h.mem_of_add_mem_left (hsum 1 (by simp))
      (hsum (-1) (by simp)) (mem_hull_iff.2 ⟨2 * N, by positivity, fun i => by
        simp only [Pi.add_apply]; ring⟩))
    intro i j
    have key : (y i : ℝ) * vector C v j = y j * vector C v i := by
      linear_combination (vector C v j : ℝ) * hr i - (vector C v i : ℝ) * hr j
    exact_mod_cast key
  exact forall_coords.2 fun i => forall_coords.2 fun j => hxy i j

/-- Coordinates on an extremal ray, one of which is `1`, are a minimal vertex solution. -/
theorem isMinimalVertexSolution_of_isVertexVector (hv : C.IsVertexVector v)
    (hm : NormalSurface.IsMatching (complex C) (vector C v)) {i₀ : Tetra C × Fin 7}
    (h1 : vector C v i₀ = 1) :
    IsMinimalVertexSolution (hakenCone (complex C)) (vector C v) := by
  refine ⟨fun h => by simp [h] at h1, ⟨?_, ?_⟩, fun w hw => ?_⟩
  · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨fun i => ?_, isMatching_cast_iff.2 hm⟩)
    exact Int.cast_nonneg (vector_nonneg i)
  · intro a b c ha hb hc h
    obtain ⟨r, hr, h⟩ := mem_hull_iff.1 h
    have h0 : ∀ i, vector C v i = 0 → a i = 0 := fun i hi => by
      have h := h i
      simp only [hi, Int.cast_zero, mul_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      have := mul_nonneg hc.le (ha.1 i)
      have hc0 : c * a i = 0 := by linarith [hb.1 i]
      exact (mul_eq_zero.1 hc0).resolve_left hc.ne'
    refine mem_hull_iff.2 ⟨a i₀, ha.1 i₀, fun i => ?_⟩
    have := mul_eq_mul_of_isVertexVector hv ha.2 h0 i i₀
    rwa [h1, Int.cast_one, mul_one] at this
  · obtain ⟨r, hr, h⟩ := mem_hull_iff.1 hw
    have hr' : (w i₀ : ℝ) = r := by rw [h, h1, Int.cast_one, mul_one]
    have hw0 : 0 ≤ w i₀ := by exact_mod_cast hr'.symm ▸ hr
    refine ⟨(w i₀).toNat, funext fun i => ?_⟩
    rw [Pi.smul_apply, nsmul_eq_mul, Int.natCast_toNat_eq_self.2 hw0]
    have h := h i
    rw [← hr'] at h
    exact_mod_cast h

/-- The quadrilaterals are the disc types with the numbers from `4` on. -/
private theorem card_discCut_eq_two_iff (s : Tetra C) (k : Fin 7) :
    #(withNumbers C (discCut s.1 k)) = 2 ↔ 4 ≤ k := by
  rw [card_withNumbers, discCut_eq_map s.2.2, Finset.card_map]
  revert k
  decide

/-- The matching equations and the condition on the quadrilaterals. -/
theorem isAdmissible_iff : C.IsAdmissible v ↔
    NormalSurface.IsMatching (complex C) (vector C v) ∧
      ∀ s k l, 4 ≤ k → 4 ≤ l → vector C v (s, k) ≠ 0 → vector C v (s, l) ≠ 0 → k = l := by
  have harc : ∀ s F a, arcTotal (fun s U => (v s U : ℤ)) s F a = TetraComplex.arcCount v s F a :=
    fun s F a => NormalDisc.arcTotal_eq_arcCount (fun _ _ => rfl) F a
  rw [isMatching_coords_iff, and_comm]
  simp only [harc, Int.natCast_inj]
  refine ⟨fun h => ⟨fun s k l hk hl hvk hvl => ?_, h.matching⟩,
    fun h => ⟨fun s hs U hU W hW hU2 hW2 hvU hvW => ?_, h.2⟩⟩
  · exact discCut_injective s.2.2 (withNumbers_injective (h.quad _ (withNumbers_mem_tets s) _
      (withNumbers_discCut_mem s k) _ (withNumbers_discCut_mem s l)
      ((card_discCut_eq_two_iff s k).2 hk) ((card_discCut_eq_two_iff s l).2 hl)
      (fun h => hvk (congrArg Nat.cast h)) fun h => hvl (congrArg Nat.cast h)))
  · obtain ⟨s, rfl⟩ := exists_tetra hs
    obtain ⟨k, rfl⟩ := exists_discCut s hU
    obtain ⟨l, rfl⟩ := exists_discCut s hW
    rw [h.1 s k l ((card_discCut_eq_two_iff s k).1 hU2) ((card_discCut_eq_two_iff s l).1 hW2)
      (Int.natCast_ne_zero.2 hvU) (Int.natCast_ne_zero.2 hvW)]

variable (C) in
/-- The edges of a curve, with numbered ends. -/
def numbered (μ : Finset (Finset V)) : Finset (Finset (Fin #(vertices C))) :=
  {A | withNumbers C A ∈ μ}

/-- The points on a curve of edges. -/
theorem sum_numbered (hC : C.IsPseudoManifold) (hv : C.IsAdmissible v) {μ : Finset (Finset V)}
    (hμ : ∀ e ∈ μ, e ∈ C.edges) :
    ∑ e ∈ numbered C μ, cellCount (complex C) (vector C v) e =
      (∑ e ∈ μ, C.edgeWeight v e : ℕ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_bij (fun A _ => withNumbers C A) (fun A hA => (Finset.mem_filter.1 hA).2)
    (fun _ _ _ _ h => withNumbers_injective h) (fun e he => ?_) fun A hA => ?_
  · obtain ⟨s, hs, hes, -⟩ := C.mem_edges.1 (hμ e he)
    obtain ⟨A, rfl⟩ := exists_withNumbers (hes.trans (subset_vertices hs))
    exact ⟨A, Finset.mem_filter.2 ⟨Finset.mem_univ A, he⟩, rfl⟩
  · obtain ⟨s, hs, hes, h2⟩ := C.mem_edges.1 (hμ _ (Finset.mem_filter.1 hA).2)
    rw [card_withNumbers] at h2
    exact cellCount_edge hC hv ⟨Finset.card_pos.1 (by omega), s, hs, hes⟩ h2

/-- **Vertex discs.** Coordinates are those of a vertex disc for some curves of edges exactly when
they are an official certificate for each of these curves, with a single point on it. -/
theorem isVertexDisc_iff (hC : C.IsPseudoManifold) {Ms : Finset (Finset (Finset V))}
    (hMs : ∀ μ ∈ Ms, ∀ e ∈ μ, e ∈ C.edges) (hne : Ms.Nonempty) :
    NormalDisc.IsVertexDisc C Ms v ↔ ∀ μ ∈ Ms,
      IsUnknottednessCertificate (complex C) (numbered C μ) (vector C v) ∧
        ∑ e ∈ numbered C μ, cellCount (complex C) (vector C v) e = 1 := by
  have heuler : ∀ hv : C.IsAdmissible v, eulerChar (complex C) (vector C v) = 1 ↔
      2 * ∑ e ∈ C.edges, C.edgeWeight v e + 2 * ∑ s ∈ C.tets, ∑ U ∈ discParts s, v s U =
        2 + ∑ e ∈ C.edges, C.edgeWeight v e * #(C.trianglesAt e) := fun hv => by
    have h := two_mul_eulerChar hC hv
    zify
    constructor <;> intro <;> linarith
  constructor
  · intro h μ hμ
    obtain ⟨s, hs, U, hU, h1⟩ := h.exists_eq_one hne
    obtain ⟨s, rfl⟩ := exists_tetra hs
    obtain ⟨k, rfl⟩ := exists_discCut s hU
    have hsum := sum_numbered hC h.admissible (hMs μ hμ)
    rw [h.unit μ hμ, Nat.cast_one] at hsum
    obtain ⟨hm, hq⟩ := isAdmissible_iff.1 h.admissible
    exact ⟨⟨isMinimalVertexSolution_of_isVertexVector h.vertex hm (i₀ := (s, k))
      (congrArg Nat.cast h1), hq, (heuler h.admissible).2 h.euler, hsum ▸ odd_one⟩, hsum⟩
  · intro h
    obtain ⟨μ, hμ⟩ := hne
    obtain ⟨⟨hmin, hq, hχ, -⟩, -⟩ := h μ hμ
    have ha := isAdmissible_iff.2
      ⟨isMatching_cast_iff.1 (hmin.2.1.le (PointedCone.subset_hull rfl)).2, hq⟩
    refine ⟨ha, fun μ hμ => ?_, (heuler ha).1 hχ, isVertexVector_of_isFaceOf hmin.2.1⟩
    have := (h μ hμ).2
    rw [sum_numbered hC ha (hMs μ hμ)] at this
    exact_mod_cast this

/-- Curves of edges have a vertex disc exactly when they have a common official certificate with a
single point on each of them. -/
theorem exists_isVertexDisc_iff (hC : C.IsPseudoManifold) {Ms : Finset (Finset (Finset V))}
    (hMs : ∀ μ ∈ Ms, ∀ e ∈ μ, e ∈ C.edges) (hne : Ms.Nonempty) :
    (∃ v, NormalDisc.IsVertexDisc C Ms v) ↔ ∃ x, ∀ μ ∈ Ms,
      IsUnknottednessCertificate (complex C) (numbered C μ) x ∧
        ∑ e ∈ numbered C μ, cellCount (complex C) x e = 1 := by
  refine ⟨fun ⟨v, hv⟩ => ⟨_, (isVertexDisc_iff hC hMs hne).1 hv⟩, fun ⟨x, hx⟩ => ?_⟩
  have h0 : ∀ i, 0 ≤ x i := fun i => by
    obtain ⟨μ, hμ⟩ := hne
    exact Int.cast_nonneg_iff.1 (((hx μ hμ).1.1.2.1.le (PointedCone.subset_hull rfl)).1 i)
  obtain ⟨v, hv⟩ := exists_coords fun i => (x i).toNat
  have h : x = vector C v := funext fun i =>
    (Int.toNat_of_nonneg (h0 i)).symm.trans (congrArg Nat.cast (congrFun hv i).symm)
  exact ⟨v, (isVertexDisc_iff hC hMs hne).2 (h ▸ hx)⟩

/-- **The test of a layout.** For a valid layout of a planar knot diagram with crossings some
coordinates pass the test `acceptsLayoutDisc` exactly when there is an official certificate of
unknottedness for the exterior of the lattice polygon of the layout, with respect to every meridian
and with a single point on it. -/
theorem exists_acceptsLayoutDisc_iff {D : UnorientedDiagram} {P : D.Layout} (hD : D.IsPlanar)
    (hk : D.IsKnotDiagram) (hn : 0 < D.numCrossings) (hP : P.IsValid) :
    (∃ c, acceptsLayoutDisc ⟨D.code⟩ (LayoutTable.ofLayout P, c) = true) ↔
      ∃ v, ∀ μ ∈ LatticePolygon.meridians P.latticePolygon,
        IsUnknottednessCertificate (complex (LatticePolygon.exterior P.latticePolygon))
          (numbered _ μ) v ∧
        ∑ e ∈ numbered _ μ, cellCount (complex (LatticePolygon.exterior P.latticePolygon)) v e =
          1 := by
  have h := hP.isLatticePolygon_latticePolygon hk hn
  have hcode : isPlanarKnotCode ⟨D.code⟩ = true := (isPlanarKnotCode_iff _).2 ⟨D, hD, hk, rfl⟩
  have hin := layoutInput_code D (LayoutTable.ofLayout P)
  have hn' : crossingsIn ⟨D.code⟩ = D.numCrossings := congrArg Prod.fst hin
  have hval : LayoutTable.isValid (layoutInput ⟨D.code⟩ (LayoutTable.ofLayout P)) = true := by
    rw [hin]
    exact (LayoutTable.isValid_iff _).2 ((LayoutTable.toLayout_ofLayout P).symm ▸ hP)
  have hpol : LayoutTable.polygon (layoutInput ⟨D.code⟩ (LayoutTable.ofLayout P)) =
      P.latticePolygon := by
    rw [hin, LayoutTable.polygon_eq, LayoutTable.toLayout_ofLayout]
  have hlist := ExteriorList.lists_tets _ _
    (radius_polygon_le (layoutInput ⟨D.code⟩ (LayoutTable.ofLayout P)))
  rw [hpol] at hlist
  have hloops := ExteriorList.listsLoops_meridians h
  rw [← exists_isVertexDisc_iff h.isPseudoManifold_exterior h.hasEqualParity_meridians.mem_edges
    h.meridians_nonempty]
  simp only [acceptsLayoutDisc, hcode, hn', hn.ne', hval, hpol, layoutTets, Bool.true_and,
    decide_false, Bool.false_or]
  constructor
  · rintro ⟨c, hc⟩
    exact hlist.exists_isVertexDisc_of_check h.isPseudoManifold_exterior hloops hc
  · rintro ⟨v, hv⟩
    obtain ⟨B, hB⟩ := NormalDisc.exists_certificate (V := GridPoint)
    obtain ⟨c, hc, -⟩ := hB _ _ _ _ hlist h.isPseudoManifold_exterior hloops h.meridians_nonempty
      v hv
    exact ⟨c, hc⟩

end Published3.Links.LayoutDisc
