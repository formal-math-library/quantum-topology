/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollarStarring
import Canon.Lemmas.SimplicialComplex.ConeCompletion

/-!
# The cells of a cone cylinder over a surface

Let `K` be a three-manifold pair with boundary the image of a surface `L` under `ι`.  A
tetrahedron of the cone cylinder over `L` below `K` is one of three cells over an ordered triangle
`(a, b, c)` of `L`, in each of two sides: `a, b, c` and the centre of the triangle; `a, b` and
the centres of `ab` and of the triangle; `a` and the centres of `a`, `ab` and of the triangle.

## Main definitions

* `PreAbstractSimplicialComplex.boundaryTriples`: the ordered triangles of the boundary that
  continue inward to a positive tetrahedron.
* `PreAbstractSimplicialComplex.collarCell`: the cells of the cylinder.

## Main results

* `PreAbstractSimplicialComplex.mem_boundaryTriples_iff_notMem`: two triangles of the boundary
  induce opposite orientations on their common edge.
* `PreAbstractSimplicialComplex.exists_collarCell`: every simplex off the top lies in a cell.
-/

open Finset Function

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U V : Type*} [DecidableEq U] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex U} {ι : U → V}

/-- The ordered triangles of `L` that continue into `K` to a positive tetrahedron. -/
def boundaryTriples (L : PreAbstractSimplicialComplex U) (ι : U → V) (P : Set (Fin 4 → V)) :
    Set (Fin 3 → U) :=
  {r | univ.image r ∈ L.faces ∧ ∃ d, ![ι (r 0), ι (r 1), ι (r 2), d] ∈ P}

/-- The vertex of the bottom, for `false`, or of the top, for `true`, over a vertex of `L`. -/
def sideVertex (ι : U → V) : Bool → U → CollarVertex U V
  | false, u => bottom u
  | true, u => top (ι u)

/-- The centre of a point. -/
def centre₁ (a : U) : CollarVertex U V := centre ⟨{a}, singleton_nonempty a⟩

/-- The centre of an edge. -/
def centre₂ (a b : U) : CollarVertex U V := centre ⟨{a, b}, insert_nonempty _ _⟩

/-- The centre of a triangle. -/
def centre₃ (a b c : U) : CollarVertex U V := centre ⟨{a, b, c}, insert_nonempty _ _⟩

/-- The cells of a cone cylinder over an ordered triangle of the bottom. -/
def collarCell (ι : U → V) (s : Bool) : Fin 3 → U → U → U → Fin 4 → CollarVertex U V
  | 0, a, b, c => ![sideVertex ι s a, sideVertex ι s b, sideVertex ι s c, centre₃ a b c]
  | 1, a, b, c => ![sideVertex ι s a, sideVertex ι s b, centre₂ a b, centre₃ a b c]
  | 2, a, b, c => ![sideVertex ι s a, centre₁ a, centre₂ a b, centre₃ a b c]

/-- Whether two vertices of a cone cylinder are compatible: centres are comparable, a vertex of
an end lies under every centre, and the two ends do not meet. -/
def CollarCompat (ι : U → V) : CollarVertex U V → CollarVertex U V → Prop
  | centre σ, centre τ => σ.1 ⊆ τ.1 ∨ τ.1 ⊆ σ.1
  | centre σ, bottom u => u ∈ σ.1
  | bottom u, centre σ => u ∈ σ.1
  | centre σ, top v => v ∈ σ.1.image ι
  | top v, centre σ => v ∈ σ.1.image ι
  | bottom _, top _ => False
  | top _, bottom _ => False
  | bottom _, bottom _ => True
  | top _, top _ => True

/-- Three distinct vertices of a triangle of a complex. -/
def IsTriple (L : PreAbstractSimplicialComplex U) (a b c : U) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a, b, c} : Finset U) ∈ L.faces

namespace IsTriple

variable {a b c : U} (h : IsTriple L a b c)
include h

theorem swap12 : IsTriple L b a c :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Finset.insert_comm]; exact h.2.2.2⟩

theorem swap23 : IsTriple L a c b :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.pair_comm c b]; exact h.2.2.2⟩

theorem card : ({a, b, c} : Finset U).card = 3 :=
  card_eq_three.2 ⟨a, b, c, h.1, h.2.1, h.2.2.1, rfl⟩

theorem mem_faces {s : Finset U} (hs : s ⊆ {a, b, c}) (hne : s.Nonempty) : s ∈ L.faces :=
  mem_faces_of_subset h.2.2.2 hs hne

end IsTriple

/-- A nonempty family of comparable parts of a triangle lies in a flag of it. -/
theorem exists_corner_flag {T : Finset U} (hT : T.card = 3) {D : Finset (Finset U)}
    (hsub : ∀ σ ∈ D, σ ⊆ T ∧ σ.Nonempty) (hchain : ∀ σ ∈ D, ∀ τ ∈ D, σ ⊆ τ ∨ τ ⊆ σ) :
    ∃ a b c, T = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ σ ∈ D, σ = {a} ∨ σ = {a, b} ∨ σ = {a, b, c} := by
  have hcard : ∀ σ ∈ D, σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := fun σ hσ => by
    have h1 := card_pos.2 (hsub σ hσ).2
    have h2 := card_le_card (hsub σ hσ).1
    omega
  have huniq : ∀ σ ∈ D, ∀ τ ∈ D, σ.card = τ.card → σ = τ := fun σ hσ τ hτ h =>
    (hchain σ hσ τ hτ).elim (fun h' => eq_of_subset_of_card_le h' h.ge)
      (fun h' => (eq_of_subset_of_card_le h' h.le).symm)
  obtain ⟨p, e, hpe, he, he2, heD, hpD⟩ : ∃ p e, p ∈ e ∧ e ⊆ T ∧ e.card = 2 ∧
      (∀ σ ∈ D, σ.card = 2 → σ = e) ∧ ∀ σ ∈ D, σ.card = 1 → σ = {p} := by
    have hsing : ∀ {p}, ({p} : Finset U) ∈ D → ∀ σ ∈ D, σ.card = 1 → σ = {p} :=
      fun hp σ hσ h => huniq σ hσ _ hp (h.trans (card_singleton _).symm)
    by_cases h2 : ∃ σ ∈ D, σ.card = 2
    · obtain ⟨e, he, he2⟩ := h2
      have heD : ∀ σ ∈ D, σ.card = 2 → σ = e := fun σ hσ h =>
        huniq σ hσ e he (h.trans he2.symm)
      by_cases h1 : ∃ σ ∈ D, σ.card = 1
      · obtain ⟨σ, hσ, h⟩ := h1
        obtain ⟨p, rfl⟩ := card_eq_one.1 h
        refine ⟨p, e, ?_, (hsub e he).1, he2, heD, hsing hσ⟩
        rcases hchain _ hσ e he with h' | h'
        · exact singleton_subset_iff.1 h'
        · have := card_le_card h'
          simp only [card_singleton] at this
          omega
      · obtain ⟨p, hp⟩ := (hsub e he).2
        exact ⟨p, e, hp, (hsub e he).1, he2, heD, fun σ hσ h => (h1 ⟨σ, hσ, h⟩).elim⟩
    · obtain ⟨p, hpT, hpD⟩ : ∃ p ∈ T, ∀ σ ∈ D, σ.card = 1 → σ = {p} := by
        by_cases h1 : ∃ σ ∈ D, σ.card = 1
        · obtain ⟨σ, hσ, h⟩ := h1
          obtain ⟨p, rfl⟩ := card_eq_one.1 h
          exact ⟨p, singleton_subset_iff.1 (hsub _ hσ).1, hsing hσ⟩
        · obtain ⟨p, hp⟩ := card_pos.1 (show 0 < T.card by omega)
          exact ⟨p, hp, fun σ hσ h => (h1 ⟨σ, hσ, h⟩).elim⟩
      obtain ⟨e, hpe, heT, he2⟩ := Finset.exists_subsuperset_card_eq
        (singleton_subset_iff.2 hpT) (show ({p} : Finset U).card ≤ 2 by simp)
        (show 2 ≤ T.card by omega)
      exact ⟨p, e, singleton_subset_iff.1 hpe, heT, he2,
        fun σ hσ h => (h2 ⟨σ, hσ, h⟩).elim, hpD⟩
  obtain ⟨q, hq⟩ := card_eq_one.1 (show (e.erase p).card = 1 by
    rw [card_erase_of_mem hpe, he2])
  obtain rfl : e = {p, q} := by rw [← hq, insert_erase hpe]
  obtain ⟨r, hr⟩ := card_eq_one.1 (show (T \ {p, q}).card = 1 by
    rw [card_sdiff_of_subset he, hT, he2])
  obtain rfl : T = {p, q, r} := by
    rw [← sdiff_union_of_subset he, hr]
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have hpq : p ≠ q := fun h => by simp [h] at he2
  have hr' : r ≠ p ∧ r ≠ q := by
    have hm := mem_singleton_self r
    rw [← hr, mem_sdiff] at hm
    simpa [mem_insert, not_or] using hm.2
  refine ⟨p, q, r, rfl, hpq, hr'.1.symm, hr'.2.symm, fun σ hσ => ?_⟩
  rcases hcard σ hσ with h | h | h
  · exact Or.inl (hpD σ hσ h)
  · exact Or.inr (Or.inl (heD σ hσ h))
  · exact Or.inr (Or.inr (eq_of_subset_of_card_le (hsub σ hσ).1 (by omega)))

/-! ### The boundary surface -/

section Boundary

variable (hι : Injective ι) (h : IsManifoldPair K (L.map ι))
include hι h

omit [DecidableEq U] in
/-- A face of the surface gives a face of the complex. -/
theorem image_mem_of_boundary {σ : Finset U} (hσ : σ ∈ L.faces) : σ.image ι ∈ K.faces :=
  h.le ((image_mem_faces_map hι).2 hσ)

omit [DecidableEq U] in
theorem boundary_card_le {σ : Finset U} (hσ : σ ∈ L.faces) : σ.card ≤ 3 := by
  have := h.card_le_three _ ((image_mem_faces_map hι).2 hσ)
  rwa [card_image_of_injective _ hι] at this

omit [DecidableEq U] in
theorem finite_boundary : L.faces.Finite :=
  Set.Finite.of_finite_image
    (h.finite.subset fun _ ⟨_, hσ, e⟩ => e ▸ image_mem_of_boundary hι h hσ)
    (Finset.image_injective hι).injOn

omit h in
/-- The link of a vertex in the surface, read in the surface. -/
theorem isTriple_iff_link {a b : U} (hab : a ≠ b) {w : V} :
    (w ≠ ι b ∧ ({ι b, w} : Finset V) ∈ ((L.map ι).link {ι a}).faces) ↔
      ∃ x, ι x = w ∧ IsTriple L a b x := by
  constructor
  · rintro ⟨hwb, -, hd, hu⟩
    obtain ⟨x, hx⟩ : ∃ x, ι x = w := by
      obtain ⟨σ, -, hσ⟩ := mem_faces_map.1 hu
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (show w ∈ σ.image ι by rw [hσ]; simp)
      exact ⟨x, hx⟩
    subst hx
    have hxa : x ≠ a := fun e => (Finset.disjoint_left.1 hd
      (by rw [e]; simp : ι a ∈ ({ι b, ι x} : Finset V))) (mem_singleton_self _)
    refine ⟨x, rfl, hab, hxa.symm, fun e => hwb (congrArg ι e.symm), ?_⟩
    have e : ({ι b, ι x} : Finset V) ∪ {ι a} = ({a, b, x} : Finset U).image ι := by
      ext; simp; tauto
    rw [e, image_mem_faces_map hι] at hu
    exact hu
  · rintro ⟨x, rfl, h1, h2, h3, h4⟩
    refine ⟨hι.ne h3.symm, insert_nonempty _ _, ?_, ?_⟩
    · simp [hι.eq_iff, h1, h2]
    · rw [show ({ι b, ι x} : Finset V) ∪ {ι a} = ({a, b, x} : Finset U).image ι by
        ext; simp; tauto]
      exact (image_mem_faces_map hι).2 h4

/-- An edge of the surface lies on two triangles. -/
theorem exists_two_triples {a b : U} (hab : a ≠ b) (he : ({a, b} : Finset U) ∈ L.faces) :
    ∃ c d, c ≠ d ∧ ∀ x, IsTriple L a b x ↔ (x = c ∨ x = d) := by
  have hb : ι b ∈ ((L.map ι).link {ι a}).vertices := mem_vertices_link.2 ⟨by simp [hι.ne hab.symm],
    by
      rw [show insert (ι b) ({ι a} : Finset V) = ({a, b} : Finset U).image ι by
        simp [Finset.pair_comm]]
      exact (image_mem_faces_map hι).2 he⟩
  have hva := (image_mem_faces_map hι).2
    (mem_faces_of_subset he (singleton_subset_iff.2 (mem_insert_self a {b})) (singleton_nonempty a))
  rw [image_singleton] at hva
  obtain ⟨p, q, hpq, hiff⟩ := (h.isCircle_link (ι a) hva).exists_two_neighbours hb
  obtain ⟨c, rfl, hc⟩ := (isTriple_iff_link hι hab).1 ((hiff p).2 (Or.inl rfl))
  obtain ⟨d, rfl, hd⟩ := (isTriple_iff_link hι hab).1 ((hiff q).2 (Or.inr rfl))
  refine ⟨c, d, fun e => hpq (congrArg ι e), fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact ((hiff (ι x)).1 ((isTriple_iff_link hι hab).2 ⟨x, rfl, hx⟩)).imp
      (fun e => hι e) (fun e => hι e)
  · rintro (rfl | rfl) <;> assumption

/-- Every face of the surface lies in a triangle. -/
theorem exists_triple {σ : Finset U} (hσ : σ ∈ L.faces) :
    ∃ a b c, IsTriple L a b c ∧ σ ⊆ {a, b, c} := by
  have edge : ∀ {a b : U}, a ≠ b → ({a, b} : Finset U) ∈ L.faces →
      ∃ c, IsTriple L a b c := fun hab he => by
    obtain ⟨c, d, -, hiff⟩ := exists_two_triples hι h hab he
    exact ⟨c, (hiff c).2 (Or.inl rfl)⟩
  have h1 := card_pos.2 (L.isRelLowerSet_faces hσ).1
  have h3 := boundary_card_le hι h hσ
  obtain hc | hc | hc : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
  · obtain ⟨a, rfl⟩ := card_eq_one.1 hc
    have hv : ({ι a} : Finset V) ∈ (L.map ι).faces := by
      simpa using (image_mem_faces_map hι).2 hσ
    obtain ⟨t, ⟨-, hd, hu⟩, ht2⟩ := (h.isCircle_link (ι a) hv).exists_edge
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 ht2
    obtain ⟨τ, hτ, hτe⟩ := mem_faces_map.1 hu
    obtain ⟨b, hb, hbp⟩ := Finset.mem_image.1 (show p ∈ τ.image ι by rw [hτe]; simp)
    obtain ⟨a', ha', haa⟩ := Finset.mem_image.1 (show ι a ∈ τ.image ι by rw [hτe]; simp)
    obtain rfl : a' = a := hι haa
    have hab : a' ≠ b := fun e => Finset.disjoint_left.1 hd (mem_insert_self p {q})
      (mem_singleton.2 (by rw [← hbp, e]))
    obtain ⟨c, hc⟩ := edge hab (mem_faces_of_subset hτ
      (by simp [Finset.insert_subset_iff, ha', hb]) (insert_nonempty _ _))
    exact ⟨a', b, c, hc, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
    obtain ⟨c, hc⟩ := edge hab hσ
    exact ⟨a, b, c, hc, by simp [Finset.insert_subset_iff]⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hc
    exact ⟨a, b, c, ⟨hab, hac, hbc, hσ⟩, Subset.rfl⟩

/-- The triangles round a vertex of the surface are connected. -/
theorem reflTransGen_triples {a b b' : U} (hab : a ≠ b) (he : ({a, b} : Finset U) ∈ L.faces)
    (hab' : a ≠ b') (he' : ({a, b'} : Finset U) ∈ L.faces) :
    Relation.ReflTransGen (fun x y => IsTriple L a x y) b b' := by
  have hvert : ∀ {x}, a ≠ x → ({a, x} : Finset U) ∈ L.faces →
      ι x ∈ ((L.map ι).link {ι a}).vertices := fun {x} hx he =>
    mem_vertices_link.2 ⟨by simp [hι.ne hx.symm], by
      rw [show insert (ι x) ({ι a} : Finset V) = ({a, x} : Finset U).image ι by
        simp [Finset.pair_comm]]
      exact (image_mem_faces_map hι).2 he⟩
  have hv := (image_mem_faces_map hι).2
    (mem_faces_of_subset he (singleton_subset_iff.2 (mem_insert_self a {b})) (singleton_nonempty a))
  rw [image_singleton] at hv
  let S : Set V := {w | ∃ x, ι x = w ∧ a ≠ x ∧
    Relation.ReflTransGen (fun x y => IsTriple L a x y) b x}
  have hstep : ∀ w w' : V, ({w, w'} : Finset V) ∈ ((L.map ι).link {ι a}).faces →
      w ∈ S → w' ∈ S := by
    rintro w w' hww ⟨x, rfl, hax, hx⟩
    rcases eq_or_ne w' (ι x) with rfl | hne
    · exact ⟨x, rfl, hax, hx⟩
    obtain ⟨y, rfl, hy⟩ := (isTriple_iff_link hι hax).1 ⟨hne, hww⟩
    exact ⟨y, rfl, hy.2.1, hx.tail hy⟩
  obtain ⟨y, hy, hby⟩ := (h.isCircle_link (ι a) hv).mem_of_forall_edge S
    ⟨ι b, hvert hab he, b, rfl, hab, .refl⟩ hstep (hvert hab' he')
  exact hι hy ▸ hby.2

/-- The apex inside the complex over a triangle of the surface. -/
theorem exists_apex {a b c : U} (ht : IsTriple L a b c) : ∃ d : V, ∀ x,
    (x ∉ ({ι a, ι b, ι c} : Finset V) ∧ insert x ({ι a, ι b, ι c} : Finset V) ∈ K.faces) ↔
      x = d := by
  have hm := (image_mem_faces_map (K := L) hι).2 ht.2.2.2
  have hcard := (card_image_of_injective _ hι).trans ht.card
  simp only [image_insert, image_singleton] at hm hcard
  exact h.apex _ hm hcard

omit h in
/-- The list of a triangle and an apex is a list of a tetrahedron. -/
theorem injective_and_image_apex {a b c : U} (ht : IsTriple L a b c) {d : V}
    (hd : d ∉ ({ι a, ι b, ι c} : Finset V)) :
    Injective ![ι a, ι b, ι c, d] ∧
      univ.image ![ι a, ι b, ι c, d] = insert d ({ι a, ι b, ι c} : Finset V) := by
  simp only [mem_insert, mem_singleton, not_or] at hd
  refine ⟨fun i j e => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp_all [hι.eq_iff, ht.1, ht.2.1, ht.2.2.1, ht.1.symm, ht.2.1.symm, ht.2.2.1.symm,
        eq_comm]
  · ext x; simp [Fin.exists_fin_succ, eq_comm]; tauto

section Signs

variable {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)
include hP

omit hι h in
/-- A positive triple is a triangle of the surface. -/
theorem isTriple_of_mem {a b c : U} (hr : ![a, b, c] ∈ boundaryTriples L ι P) :
    IsTriple L a b c := by
  obtain ⟨hf, d, hd⟩ := hr
  have hinj := (hP.1 _ hd).1
  have key : ∀ i j : Fin 4, i ≠ j → ![ι a, ι b, ι c, d] i ≠ ![ι a, ι b, ι c, d] j :=
    fun i j => hinj.ne
  refine ⟨fun e => key 0 1 (by decide) (by simp [e]), fun e => key 0 2 (by decide) (by simp [e]),
    fun e => key 1 2 (by decide) (by simp [e]), ?_⟩
  convert hf using 1
  ext x; simp [Fin.exists_fin_succ, eq_comm]

/-- The sign of a triangle is the one of the tetrahedron at its apex. -/
theorem mem_boundaryTriples_iff {a b c : U} (ht : IsTriple L a b c) {d : V}
    (hd : d ∉ ({ι a, ι b, ι c} : Finset V))
    (hdK : insert d ({ι a, ι b, ι c} : Finset V) ∈ K.faces) :
    ![a, b, c] ∈ boundaryTriples L ι P ↔ ![ι a, ι b, ι c, d] ∈ P := by
  refine ⟨fun ⟨_, d', hd'⟩ => ?_, fun hmem => ⟨?_, d, hmem⟩⟩
  · replace hd' : ![ι a, ι b, ι c, d'] ∈ P := hd'
    obtain ⟨hinj, hf⟩ := hP.1 _ hd'
    obtain ⟨e, he⟩ := exists_apex hι h ht
    have hd'' : d' ∉ ({ι a, ι b, ι c} : Finset V) := by
      have key : ∀ i : Fin 4, i ≠ 3 → d' ≠ ![ι a, ι b, ι c, d'] i := fun i hi =>
        Ne.symm (hinj.ne hi : ![ι a, ι b, ι c, d'] i ≠ ![ι a, ι b, ι c, d'] 3)
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨key 0 (by decide), key 1 (by decide), key 2 (by decide)⟩
    rw [(injective_and_image_apex hι ht hd'').2] at hf
    rwa [(he d).1 ⟨hd, hdK⟩, ← (he d').1 ⟨hd'', hf⟩]
  · convert ht.2.2.2 using 1
    ext x; simp [Fin.exists_fin_succ, eq_comm]

/-- Exchanging the first two vertices changes the sign. -/
theorem swap12_mem_boundaryTriples {a b c : U} (ht : IsTriple L a b c) :
    ![b, a, c] ∈ boundaryTriples L ι P ↔ ![a, b, c] ∉ boundaryTriples L ι P := by
  obtain ⟨d, hd⟩ := exists_apex hι h ht
  obtain ⟨h1, h2⟩ := (hd d).2 rfl
  obtain ⟨hinj, himg⟩ := injective_and_image_apex hι ht h1
  have hset : ({ι b, ι a, ι c} : Finset V) = {ι a, ι b, ι c} := Finset.insert_comm _ _ _
  rw [mem_boundaryTriples_iff hι h hP ht h1 h2,
    mem_boundaryTriples_iff hι h hP ht.swap12 (d := d) (by rwa [hset]) (by rwa [hset]),
    show ![ι b, ι a, ι c, d] = ![ι a, ι b, ι c, d] ∘ Equiv.swap 0 1 from by
      funext i; fin_cases i <;> rfl]
  exact hP.comp_swap_mem_iff hinj (by rwa [himg]) (by decide)

/-- Exchanging the last two vertices changes the sign. -/
theorem swap23_mem_boundaryTriples {a b c : U} (ht : IsTriple L a b c) :
    ![a, c, b] ∈ boundaryTriples L ι P ↔ ![a, b, c] ∉ boundaryTriples L ι P := by
  obtain ⟨d, hd⟩ := exists_apex hι h ht
  obtain ⟨h1, h2⟩ := (hd d).2 rfl
  obtain ⟨hinj, himg⟩ := injective_and_image_apex hι ht h1
  have hset : ({ι a, ι c, ι b} : Finset V) = {ι a, ι b, ι c} := by
    rw [Finset.pair_comm (ι c) (ι b)]
  rw [mem_boundaryTriples_iff hι h hP ht h1 h2,
    mem_boundaryTriples_iff hι h hP ht.swap23 (d := d) (by rwa [hset]) (by rwa [hset]),
    show ![ι a, ι c, ι b, d] = ![ι a, ι b, ι c, d] ∘ Equiv.swap 1 2 from by
      funext i; fin_cases i <;> rfl]
  exact hP.comp_swap_mem_iff hinj (by rwa [himg]) (by decide)

/-- The two triangles on an edge induce opposite orientations on it. -/
theorem mem_boundaryTriples_iff_notMem {a b c c' : U} (ht : IsTriple L a b c)
    (ht' : IsTriple L a b c') (hcc : c ≠ c') :
    ![a, b, c] ∈ boundaryTriples L ι P ↔ ![a, b, c'] ∉ boundaryTriples L ι P := by
  let f : V → WithTop V := (↑)
  have hf : Injective f := WithTop.coe_injective
  have hg : ({⊤} : Finset (WithTop V)) ∉ (K.map f).faces := by
    intro hm
    obtain ⟨σ, -, hσ⟩ := mem_faces_map.1 hm
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (show (⊤ : WithTop V) ∈ σ.image f by rw [hσ]; simp)
    exact WithTop.coe_ne_top hx
  have hM := h.map hf
  have hP' := hP.map hf
  have hO := hM.isOrientation_coneOrientation hg hP'
  have key : ∀ {x : U}, IsTriple L a b x →
      Injective ![f (ι a), f (ι b), f (ι x), ⊤] ∧
      univ.image ![f (ι a), f (ι b), f (ι x), ⊤] ∈
        ((K.map f).coneCompletion ((L.map ι).map f) ⊤).faces ∧
      (![f (ι a), f (ι b), f (ι x), ⊤] ∈
          coneOrientation (K.map f) ((L.map ι).map f) ⊤ ((f ∘ ·) '' P) ↔
        ![a, b, x] ∉ boundaryTriples L ι P) := fun {x} hx => by
    obtain ⟨d, hd⟩ := exists_apex hι h hx
    obtain ⟨h1, h2⟩ := (hd d).2 rfl
    obtain ⟨hinj, himg⟩ := injective_and_image_apex hι hx h1
    have hinj' : Injective ![f (ι a), f (ι b), f (ι x), ⊤] := by
      intro i j e
      fin_cases i <;> fin_cases j <;>
        simp_all [f, hι.eq_iff, hx.1, hx.2.1, hx.2.2.1, hx.1.symm, hx.2.1.symm, hx.2.2.1.symm]
    have hset : univ.image ![f (ι a), f (ι b), f (ι x), ⊤] =
        insert ⊤ ((({a, b, x} : Finset U).image ι).image f) := by
      ext y; simp [Fin.exists_fin_succ, eq_comm]; tauto
    have hface : univ.image ![f (ι a), f (ι b), f (ι x), ⊤] ∈
        ((K.map f).coneCompletion ((L.map ι).map f) ⊤).faces := by
      rw [hset, insert_mem_coneCompletion hg (by simp [f])
          ((insert_nonempty _ _).image ι |>.image f)]
      exact (image_mem_faces_map hf).2 ((image_mem_faces_map hι).2 hx.2.2.2)
    refine ⟨hinj', hface, ?_⟩
    obtain ⟨a', -, -, huniq, hiff⟩ :=
      hM.exists_mem_coneOrientation_iff hg hP' hinj' hface (i := 3) rfl
    have hu : f d = a' := huniq (f d) (fun hm => ?_) ?_
    · subst hu
      rw [hiff, mem_boundaryTriples_iff hι h hP hx h1 h2,
        show update ![f (ι a), f (ι b), f (ι x), ⊤] 3 (f d) = f ∘ ![ι a, ι b, ι x, d] from by
          funext i; fin_cases i <;> simp]
      exact not_congr (hf.comp_left.mem_set_image)
    · rw [hset, Finset.erase_insert (by simp [f]), mem_image] at hm
      obtain ⟨y, hy, hyd⟩ := hm
      obtain rfl := hf hyd
      exact h1 (by simpa using hy)
    · refine mem_faces_map.2 ⟨insert d (({a, b, x} : Finset U).image ι), by simpa using h2, ?_⟩
      rw [hset, Finset.erase_insert (by simp [f]), image_insert]
  obtain ⟨i1, f1, e1⟩ := key ht
  obtain ⟨i2, f2, e2⟩ := key ht'
  have := hO.mem_iff_notMem_of_eq_off i1 f1 i2 f2 2 (by simpa [f] using hι.ne hcc)
    (fun j hj => by fin_cases j <;> simp_all)
  rw [e1, e2] at this
  tauto

end Signs

end Boundary

/-! ### The cells -/

omit [DecidableEq U] [DecidableEq V] in
theorem sideVertex_injective (hι : Injective ι) (s : Bool) : Injective (sideVertex ι s) := by
  cases s
  · exact fun x y e => bottom.inj e
  · exact fun x y e => hι (top.inj e)

omit [DecidableEq U] in
/-- The entries of a list of four points. -/
theorem image_univ_vec4 {α : Type*} [DecidableEq α] (p q r s : α) :
    univ.image ![p, q, r, s] = {p, q, r, s} := by
  ext x; simp [Fin.exists_fin_succ, eq_comm]

section Cells

variable (hι : Injective ι) (h : IsManifoldPair K (L.map ι))
include hι h

/-- With a centre, a set is a simplex of the collared complex when its points are compatible. -/
theorem mem_collared_iff_of_centre {t : Finset (CollarVertex U V)}
    {σ₀ : {σ : Finset U // σ.Nonempty}} (h₀ : centre σ₀ ∈ t) :
    t ∈ (collared L K (singleton : V → Finset V) ι).faces ↔
      (∀ σ, centre σ ∈ t → σ.1 ∈ L.faces) ∧ ∀ x ∈ t, ∀ y ∈ t, CollarCompat ι x y := by
  rw [mem_collared, Finset.biUnion_singleton_eq_self]
  have hC : centrePart t ≠ ∅ := Finset.ne_empty_of_mem (mem_centrePart.2 h₀)
  constructor
  · rintro ⟨-, -, ⟨-, hc⟩ | ⟨hch, hB, -, hle⟩⟩
    · exact absurd hc hC
    refine ⟨fun σ hσ => (hch σ (mem_centrePart.2 hσ)).1, ?_⟩
    have htb : ∀ {v u}, top v ∈ t → bottom u ∈ t → False := fun hv hu => by
      rcases hB with hb | ⟨hb, -⟩
      · exact Finset.notMem_empty _ (hb ▸ mem_bottomPart.2 hu)
      · exact hb ⟨_, mem_topPart.2 hv⟩
    rintro (v | u | σ) hx (v' | u' | σ') hy
    · trivial
    · exact htb hx hy
    · exact (hle σ' (mem_centrePart.2 hy)).2 (mem_topPart.2 hx)
    · exact htb hy hx
    · trivial
    · exact (hle σ' (mem_centrePart.2 hy)).1 (mem_bottomPart.2 hx)
    · exact (hle σ (mem_centrePart.2 hx)).2 (mem_topPart.2 hy)
    · exact (hle σ (mem_centrePart.2 hx)).1 (mem_bottomPart.2 hy)
    · exact (hch σ (mem_centrePart.2 hx)).2 σ' (mem_centrePart.2 hy)
  · rintro ⟨hL, hcomp⟩
    have hle : ∀ σ ∈ centrePart t, bottomPart t ⊆ σ.1 ∧ topPart t ⊆ σ.1.image ι := fun σ hσ =>
      ⟨fun u hu => hcomp _ (mem_centrePart.1 hσ) _ (mem_bottomPart.1 hu),
        fun v hv => hcomp _ (mem_centrePart.1 hσ) _ (mem_topPart.1 hv)⟩
    have h₀' := hle σ₀ (mem_centrePart.2 h₀)
    refine ⟨⟨_, h₀⟩, ?_, Or.inr ⟨fun σ hσ => ⟨hL σ (mem_centrePart.1 hσ), fun τ hτ =>
      hcomp _ (mem_centrePart.1 hσ) _ (mem_centrePart.1 hτ)⟩, ?_,
      fun _ => ⟨σ₀.1, hL σ₀ h₀, h₀'.2⟩, hle⟩⟩
    · rcases (topPart t).eq_empty_or_nonempty with he | hne
      · exact Or.inl he
      · exact Or.inr (mem_faces_of_subset (image_mem_of_boundary hι h (hL σ₀ h₀)) h₀'.2 hne)
    · rcases (bottomPart t).eq_empty_or_nonempty with he | ⟨u, hu⟩
      · exact Or.inl he
      · exact Or.inr ⟨fun ⟨v, hv⟩ => hcomp _ (mem_topPart.1 hv) _ (mem_bottomPart.1 hu),
          mem_faces_of_subset (hL σ₀ h₀) h₀'.1 ⟨u, hu⟩⟩

omit hι h in
theorem image_top_mem_collared {a : Finset V} (ha : a ∈ K.faces) :
    a.image top ∈ (collared L K (singleton : V → Finset V) ι).faces :=
  Or.inl ⟨a, ha, rfl⟩

omit hι h in
theorem image_bottom_mem_collared {σ : Finset U} (hσ : σ ∈ L.faces) :
    σ.image bottom ∈ (collared L K (singleton : V → Finset V) ι).faces := by
  have h1 : topPart (σ.image (bottom : U → CollarVertex U V)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun v => by simp
  have h2 : centrePart (σ.image (bottom : U → CollarVertex U V)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun v => by simp
  have h3 : bottomPart (σ.image (bottom : U → CollarVertex U V)) = σ := by ext; simp
  refine mem_collared.2 ⟨(L.isRelLowerSet_faces hσ).1.image _, Or.inl h1,
    Or.inr ⟨?_, Or.inr ⟨?_, by rwa [h3]⟩, ?_, ?_⟩⟩ <;> simp [h1, h2]

omit hι h in
/-- A simplex without centres lies in the top or in the bottom. -/
theorem eq_image_of_forall_not_centre {t : Finset (CollarVertex U V)}
    (ht : t ∈ (collared L K (singleton : V → Finset V) ι).faces) (hc : ∀ σ, centre σ ∉ t) :
    (∃ a ∈ K.faces, t = a.image top) ∨ ∃ σ ∈ L.faces, t = σ.image bottom := by
  obtain ⟨hne, htop, hcond⟩ := mem_collared.1 ht
  by_cases hb : bottomPart t = ∅
  · have e : t = (topPart t).image top := Finset.ext fun x => by
      rcases x with v | u | σ
      · simp
      · simpa using fun hu => Finset.notMem_empty u (hb ▸ mem_bottomPart.2 hu)
      · simpa using hc σ
    refine Or.inl ⟨_, htop.resolve_left fun h0 => hne.ne_empty ?_, e⟩
    rw [e, h0, Finset.image_empty]
  · rcases hcond with ⟨h', -⟩ | ⟨-, h', -, -⟩
    · exact absurd h' hb
    obtain ⟨hne', hbL⟩ := h'.resolve_left hb
    refine Or.inr ⟨_, hbL, Finset.ext fun x => ?_⟩
    rcases x with v | u | σ
    · simpa using fun hv => hne' ⟨v, mem_topPart.2 hv⟩
    · simp
    · simpa using hc σ

omit h [DecidableEq V] in
theorem collarCell_injective {a b c : U} (ht : IsTriple L a b c) (s : Bool) (k : Fin 3) :
    Injective (collarCell ι s k a b c) := by
  intro i j e
  have c1 : ∀ x : U, ({x} : Finset U) ≠ {a, b} := fun x e => by
    have := congrArg Finset.card e
    simp [ht.1] at this
  have c2 : ∀ x : U, ({x} : Finset U) ≠ {a, b, c} := fun x e => by
    have := congrArg Finset.card e
    simp [ht.card] at this
  have c3 : ({a, b} : Finset U) ≠ {a, b, c} := fun e => by
    have := congrArg Finset.card e
    simp [ht.card, ht.1] at this
  fin_cases k <;> cases s <;> fin_cases i <;> fin_cases j <;>
    simp_all [collarCell, sideVertex, centre₁, centre₂, centre₃, hι.eq_iff, ht.1, ht.2.1,
      ht.2.2.1, ht.1.symm, ht.2.1.symm, ht.2.2.1.symm, (c1 a).symm, (c2 a).symm,
      c3.symm]

theorem collarCell_mem {a b c : U} (ht : IsTriple L a b c) (s : Bool) (k : Fin 3) :
    univ.image (collarCell ι s k a b c) ∈ (collared L K (singleton : V → Finset V) ι).faces := by
  have hL : ∀ {σ : Finset U}, σ ⊆ {a, b, c} → σ.Nonempty → σ ∈ L.faces :=
    fun h1 h2 => ht.mem_faces h1 h2
  rw [mem_collared_iff_of_centre hι h (σ₀ := ⟨{a, b, c}, insert_nonempty _ _⟩)
    (mem_image.2 ⟨3, mem_univ _, by fin_cases k <;> rfl⟩)]
  refine ⟨fun σ hσ => hL ?_ σ.2, ?_⟩
  · obtain ⟨σ, hne⟩ := σ
    fin_cases k <;> cases s <;>
      simp [collarCell, sideVertex, centre₁, centre₂, centre₃, Fin.exists_fin_succ,
        Subtype.ext_iff] at hσ <;>
      first
      | (subst hσ; simp)
      | (rcases hσ with rfl | rfl <;> simp [Finset.insert_subset_iff])
      | (rcases hσ with rfl | rfl | rfl <;> simp [Finset.insert_subset_iff])
  · fin_cases k <;> cases s <;>
      simp [collarCell, image_univ_vec4, sideVertex, centre₁, centre₂, centre₃, CollarCompat,
        Finset.insert_subset_iff]

/-- A simplex off the top lies in a cell. -/
theorem exists_collarCell {t : Finset (CollarVertex U V)}
    (ht : t ∈ (collared L K (singleton : V → Finset V) ι).faces)
    (hoff : ∃ x ∈ t, ∀ v, x ≠ top v) :
    ∃ (s : Bool) (k : Fin 3) (a b c : U), IsTriple L a b c ∧
      t ⊆ univ.image (collarCell ι s k a b c) := by
  by_cases hc : ∀ σ, centre σ ∉ t
  · rcases eq_image_of_forall_not_centre ht hc with ⟨a, -, rfl⟩ | ⟨σ, hσ, rfl⟩
    · obtain ⟨x, hx, hxv⟩ := hoff
      obtain ⟨v, -, rfl⟩ := mem_image.1 hx
      exact absurd rfl (hxv v)
    · obtain ⟨a, b, c, hT, hsub⟩ := exists_triple hι h hσ
      refine ⟨false, 0, a, b, c, hT, fun x hx => ?_⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      have := hsub hu
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> simp [collarCell, sideVertex, Fin.exists_fin_succ]
  push Not at hc
  obtain ⟨σ₀, h₀⟩ := hc
  obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h h₀).1 ht
  obtain ⟨s, low, hlow⟩ : ∃ (s : Bool) (low : Finset U), ∀ x ∈ t,
      (∃ σ, x = centre σ) ∨ ∃ u ∈ low, x = sideVertex ι s u ∧
        ∀ σ, centre σ ∈ t → low ⊆ σ.1 := by
    by_cases hb : ∃ u, bottom u ∈ t
    · obtain ⟨u₀, hu₀⟩ := hb
      refine ⟨false, bottomPart t, ?_⟩
      rintro (v | u | σ) hx
      · exact (hcomp _ hu₀ _ hx).elim
      · exact Or.inr ⟨u, mem_bottomPart.2 hx, rfl,
          fun σ hσ u' hu' => hcomp _ hσ _ (mem_bottomPart.1 hu')⟩
      · exact Or.inl ⟨σ, rfl⟩
    · push Not at hb
      refine ⟨true, (topPart t).preimage ι hι.injOn, ?_⟩
      rintro (v | u | σ) hx
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 (hcomp _ h₀ _ hx)
        refine Or.inr ⟨u, mem_preimage.2 (mem_topPart.2 hx), rfl, fun σ hσ u' hu' => ?_⟩
        exact hι.mem_finset_image.1 (hcomp _ hσ _ (mem_topPart.1 (mem_preimage.1 hu')))
      · exact absurd hx (hb u)
      · exact Or.inl ⟨σ, rfl⟩
  let C : Finset (Finset U) := (centrePart t).image Subtype.val
  obtain ⟨m, hm, hmax⟩ := C.exists_max_image Finset.card
    ⟨σ₀.1, mem_image_of_mem _ (mem_centrePart.2 h₀)⟩
  have hC : ∀ σ ∈ C, ∃ hσ : σ.Nonempty, centre ⟨σ, hσ⟩ ∈ t := fun σ hσ => by
    obtain ⟨⟨τ, hτ⟩, hmem, rfl⟩ := mem_image.1 hσ
    exact ⟨hτ, mem_centrePart.1 hmem⟩
  obtain ⟨a, b, c, hT, hsub⟩ := exists_triple hι h (hL _ (hC m hm).2)
  have hsubC : ∀ σ ∈ C, σ ⊆ m := fun σ hσ => by
    rcases hcomp _ (hC σ hσ).2 _ (hC m hm).2 with h' | h'
    · exact h'
    · exact (eq_of_subset_of_card_le h' (hmax σ hσ)).ge
  let D := C ∪ (if low.Nonempty then {low} else ∅)
  have hD : ∀ σ ∈ D, σ ∈ C ∨ (σ = low ∧ low.Nonempty) := fun σ hσ => by
    simp only [D, mem_union] at hσ
    refine hσ.imp id fun h' => ?_
    split_ifs at h' with hn
    · exact ⟨mem_singleton.1 h', hn⟩
    · exact absurd h' (Finset.notMem_empty σ)
  have hlowC : low.Nonempty → (∃ x ∈ t, ∀ σ, x ≠ centre σ) → ∀ σ ∈ C, low ⊆ σ := by
    rintro - ⟨x, hx, hxc⟩ σ hσ
    rcases hlow x hx with ⟨τ, rfl⟩ | ⟨u, -, -, hle⟩
    · exact absurd rfl (hxc τ)
    · exact hle _ (hC σ hσ).2
  by_cases hside : ∃ x ∈ t, ∀ σ, x ≠ centre σ
  · obtain ⟨x, hx, hxc⟩ := hside
    have hlne : low.Nonempty := by
      rcases hlow x hx with ⟨τ, rfl⟩ | ⟨u, hu, -⟩
      · exact absurd rfl (hxc τ)
      · exact ⟨u, hu⟩
    have hlc := hlowC hlne ⟨x, hx, hxc⟩
    have hsubD : ∀ σ ∈ D, σ ⊆ ({a, b, c} : Finset U) ∧ σ.Nonempty := fun σ hσ => by
      rcases hD σ hσ with h' | ⟨rfl, hn⟩
      · exact ⟨(hsubC σ h').trans hsub, (hC σ h').1⟩
      · exact ⟨((hlc m hm).trans hsub), hn⟩
    obtain ⟨a', b', c', e, h1, h2, h3, hflag⟩ :=
        exists_corner_flag hT.card hsubD fun σ hσ τ hτ => by
      rcases hD σ hσ with h' | ⟨rfl, -⟩ <;> rcases hD τ hτ with h'' | ⟨rfl, -⟩
      · exact hcomp _ (hC σ h').2 _ (hC τ h'').2
      · exact Or.inr (hlc σ h')
      · exact Or.inl (hlc τ h'')
      · exact Or.inl Subset.rfl
    have hT' : IsTriple L a' b' c' := ⟨h1, h2, h3, e ▸ hT.2.2.2⟩
    have hlow' := hflag low (by simp [D, hlne])
    rcases hlow' with rfl | rfl | rfl
    · refine ⟨s, 2, a', b', c', hT', fun y hy => ?_⟩
      rcases hlow y hy with ⟨⟨σ, hσne⟩, rfl⟩ | ⟨u, hu, rfl, -⟩
      · rcases hflag σ (by
          exact mem_union_left _ (mem_image.2 ⟨_, mem_centrePart.2 hy, rfl⟩)) with rfl | rfl | rfl
              <;>
          simp [collarCell, centre₁, centre₂, centre₃, Fin.exists_fin_succ]
      · obtain rfl := mem_singleton.1 hu
        simp [collarCell, Fin.exists_fin_succ]
    · refine ⟨s, 1, a', b', c', hT', fun y hy => ?_⟩
      rcases hlow y hy with ⟨⟨σ, hσne⟩, rfl⟩ | ⟨u, hu, rfl, -⟩
      · have hge := card_le_card (hlc σ (mem_image.2 ⟨_, mem_centrePart.2 hy, rfl⟩))
        rcases hflag σ (by
          exact mem_union_left _ (mem_image.2 ⟨_, mem_centrePart.2 hy, rfl⟩)) with rfl | rfl | rfl
        · simp [h1] at hge
        all_goals simp [collarCell, centre₂, centre₃, Fin.exists_fin_succ]
      · simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> simp [collarCell, Fin.exists_fin_succ]
    · refine ⟨s, 0, a', b', c', hT', fun y hy => ?_⟩
      rcases hlow y hy with ⟨⟨σ, hσne⟩, rfl⟩ | ⟨u, hu, rfl, -⟩
      · have hge := card_le_card (hlc σ (mem_image.2 ⟨_, mem_centrePart.2 hy, rfl⟩))
        rcases hflag σ (by
          exact mem_union_left _ (mem_image.2 ⟨_, mem_centrePart.2 hy, rfl⟩)) with rfl | rfl | rfl
        · simp [hT'.card] at hge
        · simp [hT'.card, h1] at hge
        · simp [collarCell, centre₃, Fin.exists_fin_succ]
      · simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> simp [collarCell, Fin.exists_fin_succ]
  · push Not at hside
    obtain ⟨a', b', c', e, h1, h2, h3, hflag⟩ := exists_corner_flag hT.card
      (D := C) (fun σ hσ => ⟨(hsubC σ hσ).trans hsub, (hC σ hσ).1⟩)
      fun σ hσ τ hτ => hcomp _ (hC σ hσ).2 _ (hC τ hτ).2
    refine ⟨false, 2, a', b', c', ⟨h1, h2, h3, e ▸ hT.2.2.2⟩, fun y hy => ?_⟩
    obtain ⟨⟨σ, hσne⟩, rfl⟩ := hside y hy
    rcases hflag σ (mem_image.2 ⟨_, mem_centrePart.2 hy, rfl⟩) with rfl | rfl | rfl <;>
      simp [collarCell, centre₁, centre₂, centre₃, Fin.exists_fin_succ]

end Cells

end PreAbstractSimplicialComplex
