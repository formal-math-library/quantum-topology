import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Kuhn
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Sign

/-!
# Stars in the Kuhn complex of a set of cells

A triangle of a Kuhn tetrahedron lies in one further tetrahedron of the grid: in the same cell
with two neighbouring axes exchanged, or in the next cell across the square that contains it. So
the complex of any set of cells has at most two tetrahedra at a triangle and is oriented by the
parity of the order of the axes; it is a pseudo-manifold when no two of its cells meet only along
an edge of the grid.

## Main definitions

* `Canon.GridPoint.face`: the triangle of a Kuhn tetrahedron opposite one of its vertices.
* `Canon.GridPoint.acrossCell`, `Canon.GridPoint.acrossPerm`: the tetrahedron across a face.
* `Canon.GridPoint.HasNoPinch`: no two cells of a set meet only along an edge.
-/

namespace Canon.GridPoint

open Finset Equiv

/-- The orders of the axes of the tetrahedra across the four faces. -/
def acrossPerm (σ : Perm (Fin 3)) : Fin 4 → Perm (Fin 3) :=
  ![σ * finRotate 3, σ * swap 0 1, σ * swap 1 2, σ * (finRotate 3)⁻¹]

/-- The moves of the cell across the four faces. -/
def acrossShift (σ : Perm (Fin 3)) : Fin 4 → Fin 3 → ℤ :=
  ![Pi.single (σ 0) 1, 0, 0, Pi.single (σ 2) (-1)]

/-- The cell of the tetrahedron across a face. -/
def acrossCell (c : GridPoint) (σ : Perm (Fin 3)) (k : Fin 4) : GridPoint :=
  ofCoord (coord c + acrossShift σ k)

/-- The place of the vertex off a face in the tetrahedron across it. -/
def acrossVertex : Fin 4 → Fin 4 := ![3, 1, 2, 0]

/-- The face of a Kuhn tetrahedron opposite its `k`-th vertex. -/
def face (c : GridPoint) (σ : Perm (Fin 3)) (k : Fin 4) : Finset GridPoint :=
  (univ.erase k).image fun j => corner c (leadingAxes σ j)

/-- One where an axis leads, zero elsewhere. -/
private def ind (σ : Perm (Fin 3)) (j : Fin 4) (i : Fin 3) : ℤ :=
  if i ∈ leadingAxes σ j then 1 else 0

/-- The coordinates of a vertex of a Kuhn tetrahedron. -/
private theorem coord_vertex (c : GridPoint) (σ : Perm (Fin 3)) (j : Fin 4) (i : Fin 3) :
    coord (corner c (leadingAxes σ j)) i = coord c i + ind σ j i := coord_corner c _ i

/-- Tetrahedra at a face, by their cells relative to a vertex of the face. -/
private theorem classify : ∀ σ σ' : Perm (Fin 3), ∀ k l : Fin 4,
    (∀ j, j ≠ k → ∃ m, ∀ i, ind σ j i + ind σ' l i =
      ind σ (if k = 0 then 1 else 0) i + ind σ' m i) →
    (σ' = σ ∧ ∀ i, ind σ' l i = ind σ (if k = 0 then 1 else 0) i) ∨
    (σ' = acrossPerm σ k ∧
      ∀ i, ind σ (if k = 0 then 1 else 0) i = acrossShift σ k i + ind σ' l i) := by
  decide +kernel

/-- The tetrahedron across a face has the vertices of the face. -/
private theorem across_spec : ∀ σ : Perm (Fin 3), ∀ k j : Fin 4, j ≠ k →
    ∃ m, m ≠ acrossVertex k ∧ ∀ i, ind σ j i = acrossShift σ k i + ind (acrossPerm σ k) m i := by
  decide +kernel

/-- The order of the axes changes across every face. -/
theorem acrossPerm_ne : ∀ (σ : Perm (Fin 3)) (k : Fin 4), acrossPerm σ k ≠ σ := by decide +kernel

/-- The parity of an order of the axes. -/
private def parity (σ : Perm (Fin 3)) : ZMod 2 := if Perm.sign σ = 1 then 0 else 1

/-- Parities across a face. -/
private theorem parity_across : ∀ (σ : Perm (Fin 3)) (k : Fin 4),
    parity σ + (k : ℕ) + (parity (acrossPerm σ k) + (acrossVertex k : ℕ)) = 1 := by
  decide +kernel

/-- Leading axes grow with their number. -/
theorem leadingAxes_mono : ∀ (σ : Perm (Fin 3)) (j k : Fin 4), j ≤ k →
    leadingAxes σ j ⊆ leadingAxes σ k := by
  decide +kernel

/-- Points in increasing order of every coordinate are in increasing order. -/
theorem le_of_coord_le {a b : GridPoint} (h : ∀ i, coord a i ≤ coord b i) : a ≤ b := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [coord] at h0 h1 h2
  simp only [Prod.Lex.le_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 ⊢
  omega

/-- More raised axes give greater coordinates. -/
theorem coord_corner_le (c : GridPoint) {S T : Finset (Fin 3)} (h : S ⊆ T) (i : Fin 3) :
    coord (corner c S) i ≤ coord (corner c T) i := by
  simp only [coord_corner]
  by_cases hi : i ∈ S
  · simp [hi, h hi]
  · split_ifs <;> omega

/-- The vertices of a Kuhn tetrahedron are met in lexicographic order. -/
theorem strictMono_vertex (c : GridPoint) (σ : Perm (Fin 3)) :
    StrictMono fun j => corner c (leadingAxes σ j) := fun j k h =>
  (le_of_coord_le (coord_corner_le c (leadingAxes_mono σ j k h.le))).lt_of_ne fun e =>
    h.ne (leadingAxes_injective σ (corner_injective c e))

/-- The vertices of a Kuhn tetrahedron. -/
theorem mem_kuhnTet {c a : GridPoint} {σ : Perm (Fin 3)} :
    a ∈ kuhnTet c σ ↔ ∃ j, corner c (leadingAxes σ j) = a := by
  simp [kuhnTet]

/-- A face of a Kuhn tetrahedron is in it. -/
theorem face_subset (c : GridPoint) (σ : Perm (Fin 3)) (k : Fin 4) : face c σ k ⊆ kuhnTet c σ :=
  image_subset_image (erase_subset _ _)

/-- A face has three vertices. -/
theorem card_face (c : GridPoint) (σ : Perm (Fin 3)) (k : Fin 4) : (face c σ k).card = 3 := by
  rw [face, card_image_of_injective _ (strictMono_vertex c σ).injective,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- A face is the tetrahedron without one vertex. -/
theorem kuhnTet_sdiff_face (c : GridPoint) (σ : Perm (Fin 3)) (k : Fin 4) :
    kuhnTet c σ \ face c σ k = {corner c (leadingAxes σ k)} := by
  rw [kuhnTet, face, ← image_sdiff _ _ (strictMono_vertex c σ).injective,
    sdiff_erase_self (mem_univ k), image_singleton]

/-- A set of three vertices of a Kuhn tetrahedron is a face. -/
theorem exists_face {c : GridPoint} {σ : Perm (Fin 3)} {F : Finset GridPoint}
    (hF : F ⊆ kuhnTet c σ) (h3 : F.card = 3) : ∃ k, face c σ k = F := by
  obtain ⟨v, hv⟩ := card_eq_one.1 (show (kuhnTet c σ \ F).card = 1 by
    rw [card_sdiff_of_subset hF, card_kuhnTet, h3])
  obtain ⟨k, rfl⟩ := mem_kuhnTet.1 (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
  refine ⟨k, ?_⟩
  rw [← Finset.sdiff_sdiff_eq_self hF, hv, ← kuhnTet_sdiff_face,
    Finset.sdiff_sdiff_eq_self (face_subset c σ k)]

/-- The tetrahedron across a face contains it. -/
theorem face_subset_across (c : GridPoint) (σ : Perm (Fin 3)) (k : Fin 4) :
    face c σ k = face (acrossCell c σ k) (acrossPerm σ k) (acrossVertex k) := by
  refine eq_of_subset_of_card_le (fun a ha => ?_) (by simp [card_face])
  simp only [face, mem_image, mem_erase, mem_univ, and_true] at ha ⊢
  obtain ⟨j, hj, rfl⟩ := ha
  obtain ⟨m, hm, h⟩ := across_spec σ k j hj
  refine ⟨m, hm, GridPoint.ext fun i => ?_⟩
  simp only [coord_vertex, acrossCell, coord_ofCoord, Pi.add_apply, h i]
  ring

/-- Only two tetrahedra of the grid contain a face. -/
theorem eq_or_eq_across {c c' : GridPoint} {σ σ' : Perm (Fin 3)} {k : Fin 4}
    (h : face c σ k ⊆ kuhnTet c' σ') :
    (c' = c ∧ σ' = σ) ∨ (c' = acrossCell c σ k ∧ σ' = acrossPerm σ k) := by
  have hj : ∀ j, j ≠ k → ∃ m, ∀ i, coord c i + ind σ j i = coord c' i + ind σ' m i := fun j hj => by
    obtain ⟨m, hm⟩ := mem_kuhnTet.1 (h (mem_image.2 ⟨j, by simp [hj], rfl⟩))
    exact ⟨m, fun i => by rw [← coord_vertex, ← coord_vertex, hm]⟩
  obtain ⟨l, hl⟩ := hj (if k = 0 then 1 else 0)
    ((by decide : ∀ k : Fin 4, (if k = 0 then 1 else 0) ≠ k) k)
  rcases classify σ σ' k l (fun j hj' => by
    obtain ⟨m, hm⟩ := hj j hj'
    exact ⟨m, fun i => by linarith [hm i, hl i]⟩) with ⟨e, h'⟩ | ⟨e, h'⟩
  · exact .inl ⟨GridPoint.ext fun i => by linarith [hl i, h' i], e⟩
  · exact .inr ⟨GridPoint.ext fun i => by
      simp only [acrossCell, coord_ofCoord, Pi.add_apply]; linarith [hl i, h' i], e⟩

/-- A Kuhn tetrahedron determines its cell and its order of the axes. -/
theorem kuhnTet_inj {c c' : GridPoint} {σ σ' : Perm (Fin 3)} (h : kuhnTet c σ = kuhnTet c' σ') :
    c' = c ∧ σ' = σ := by
  have hc : c' = c := by
    rcases eq_or_eq_across (k := 1) (h ▸ face_subset c σ 1) with ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact e.trans (GridPoint.ext fun i => by simp [acrossCell, acrossShift])
  rcases eq_or_eq_across (k := 0) (h ▸ face_subset c σ 0) with e | ⟨e, -⟩
  · exact e
  · have := congrArg (coord · (σ 0)) (hc.symm.trans e)
    simp [acrossCell, acrossShift] at this

/-- Two vertices of a Kuhn tetrahedron are comparable in every coordinate alike. -/
theorem le_or_ge_of_mem_kuhnTet {a b c : GridPoint} {σ : Perm (Fin 3)} (ha : a ∈ kuhnTet c σ)
    (hb : b ∈ kuhnTet c σ) :
    (∀ i, coord a i ≤ coord b i) ∨ ∀ i, coord b i ≤ coord a i := by
  obtain ⟨j, rfl⟩ := mem_kuhnTet.1 ha
  obtain ⟨j', rfl⟩ := mem_kuhnTet.1 hb
  exact (le_total j j').imp (fun h => coord_corner_le c (leadingAxes_mono σ j j' h))
    fun h => coord_corner_le c (leadingAxes_mono σ j' j h)

variable {Q : Finset GridPoint}

/-- The faces of the cells of a set are the triangles of its complex. -/
theorem face_mem_triangles {c : GridPoint} (hc : c ∈ Q) (σ : Perm (Fin 3)) (k : Fin 4) :
    face c σ k ∈ (kuhnComplex Q).triangles :=
  (kuhnComplex Q).mem_triangles.2
    ⟨_, mem_kuhnComplex.2 ⟨c, hc, σ, rfl⟩, face_subset c σ k, card_face c σ k⟩

/-- Every triangle of the complex is a face of one of its cells. -/
theorem exists_face_of_mem_triangles {F : Finset GridPoint} (hF : F ∈ (kuhnComplex Q).triangles) :
    ∃ c ∈ Q, ∃ σ k, face c σ k = F := by
  obtain ⟨s, hs, hFs, h3⟩ := (kuhnComplex Q).mem_triangles.1 hF
  obtain ⟨c, hc, σ, rfl⟩ := mem_kuhnComplex.1 hs
  exact ⟨c, hc, σ, exists_face hFs h3⟩

/-- The tetrahedra of the complex at a face: its own and, when that cell is in the set, the one
across. -/
theorem tetsAt_face {c : GridPoint} (hc : c ∈ Q) (σ : Perm (Fin 3)) (k : Fin 4) :
    (kuhnComplex Q).tetsAt (face c σ k) =
      if acrossCell c σ k ∈ Q then {kuhnTet c σ, kuhnTet (acrossCell c σ k) (acrossPerm σ k)}
      else {kuhnTet c σ} := by
  ext s
  simp only [TetraComplex.tetsAt, mem_filter]
  constructor
  · rintro ⟨hs, hFs⟩
    obtain ⟨c', hc', σ', rfl⟩ := mem_kuhnComplex.1 hs
    rcases eq_or_eq_across hFs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split_ifs <;> simp
    · simp [hc']
  · have own : kuhnTet c σ ∈ (kuhnComplex Q).tets ∧ face c σ k ⊆ kuhnTet c σ :=
      ⟨mem_kuhnComplex.2 ⟨c, hc, σ, rfl⟩, face_subset c σ k⟩
    intro hs
    split_ifs at hs with h
    · rcases mem_insert.1 hs with rfl | hs
      · exact own
      · rw [mem_singleton.1 hs, face_subset_across c σ k]
        exact ⟨mem_kuhnComplex.2 ⟨_, h, _, rfl⟩, face_subset _ _ _⟩
    · exact mem_singleton.1 hs ▸ own

/-- The two tetrahedra at a face differ. -/
theorem kuhnTet_across_ne (c : GridPoint) (σ : Perm (Fin 3)) (k : Fin 4) :
    kuhnTet c σ ≠ kuhnTet (acrossCell c σ k) (acrossPerm σ k) := fun e =>
  acrossPerm_ne σ k (kuhnTet_inj e).2

/-- The boundary triangles are the faces towards cells outside the set. -/
theorem isBoundaryTriangle_face_iff {c : GridPoint} (hc : c ∈ Q) (σ : Perm (Fin 3)) (k : Fin 4) :
    (kuhnComplex Q).IsBoundaryTriangle (face c σ k) ↔ acrossCell c σ k ∉ Q := by
  rw [TetraComplex.IsBoundaryTriangle, tetsAt_face hc σ k]
  split_ifs with h
  · simp [h, card_pair (kuhnTet_across_ne c σ k)]
  · simp [h, face_mem_triangles hc σ k]

/-- The parity of the order of the axes orients the complex of any set of cells. -/
theorem exists_isOrientation (Q : Finset GridPoint) :
    ∃ ε, (kuhnComplex Q).IsOrientation ε := by
  classical
  let ε : Finset GridPoint → ZMod 2 := fun s =>
    if ∃ c σ, kuhnTet c σ = s ∧ parity σ = 1 then 1 else 0
  have hε : ∀ c σ, ε (kuhnTet c σ) = parity σ := fun c σ => by
    simp only [ε]
    split_ifs with h
    · obtain ⟨c', σ', e, hp⟩ := h
      rw [(kuhnTet_inj e).2, hp]
    · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (parity σ) with hp | hp
      · exact hp.symm
      · exact absurd ⟨c, σ, rfl, hp⟩ h
  have hk : ∀ c σ k, TetraComplex.faceSign (kuhnTet c σ) (face c σ k) = ((k : ℕ) : ZMod 2) := by
    intro c σ k
    rw [TetraComplex.faceSign, kuhnTet_sdiff_face, sum_singleton, face,
      sum_image fun a _ b _ e => (strictMono_vertex c σ).injective e]
    simp only [(strictMono_vertex c σ).lt_iff_lt]
    revert k
    decide
  refine ⟨ε, fun F hF => ?_⟩
  obtain ⟨c, hc, σ, k, rfl⟩ := exists_face_of_mem_triangles hF
  have key : ε (kuhnTet c σ) + TetraComplex.faceSign (kuhnTet c σ) (face c σ k) +
      (ε (kuhnTet (acrossCell c σ k) (acrossPerm σ k)) +
        TetraComplex.faceSign (kuhnTet (acrossCell c σ k) (acrossPerm σ k)) (face c σ k)) = 1 := by
    rw [hε, hε, hk, face_subset_across c σ k, hk]
    exact parity_across σ k
  intro s hs t ht hst
  rw [tetsAt_face hc σ k] at hs ht
  split_ifs at hs ht
  · simp only [mem_insert, mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    exacts [absurd rfl hst, key, (add_comm _ _).trans key, absurd rfl hst]
  · exact absurd ((mem_singleton.1 hs).trans (mem_singleton.1 ht).symm) hst

/-- Two cells of the set that differ by one on two axes have a common neighbour in it. -/
def HasNoPinch (Q : Finset GridPoint) : Prop :=
  ∀ c ∈ Q, ∀ c' ∈ Q, ∀ i j : Fin 3, i ≠ j → |coord c' i - coord c i| = 1 →
    |coord c' j - coord c j| = 1 → (∀ l, l ≠ i → l ≠ j → coord c' l = coord c l) →
      ofCoord (Function.update (coord c) i (coord c' i)) ∈ Q ∨
        ofCoord (Function.update (coord c) j (coord c' j)) ∈ Q

/-- A point lies on the cell at `c`. -/
def InCell (a c : GridPoint) : Prop := ∀ i, coord a i = coord c i ∨ coord a i = coord c i + 1

/-- The vertices of a Kuhn tetrahedron lie on its cell. -/
theorem inCell_of_mem_kuhnTet {a c : GridPoint} {σ : Perm (Fin 3)} (h : a ∈ kuhnTet c σ) :
    InCell a c := by
  obtain ⟨j, rfl⟩ := mem_kuhnTet.1 h
  intro i
  simp only [coord_corner]
  split_ifs <;> simp

/-- Nested sets of axes lead in a common order. -/
private theorem exists_order : ∀ A B : Finset (Fin 3), A ⊆ B →
    ∃ σ : Perm (Fin 3), ∃ j j', leadingAxes σ j = A ∧ leadingAxes σ j' = B := by
  decide +kernel

/-- Two comparable points of a cell lie on one of its tetrahedra. -/
theorem exists_kuhnTet_of_inCell {a b x : GridPoint} (ha : InCell a x) (hb : InCell b x)
    (hab : ∀ i, coord a i ≤ coord b i) : ∃ σ, a ∈ kuhnTet x σ ∧ b ∈ kuhnTet x σ := by
  have hc : ∀ {p}, InCell p x → corner x {i | coord p i = coord x i + 1} = p := fun {p} hp =>
    GridPoint.ext fun i => by rcases hp i with h | h <;> simp [h]
  obtain ⟨σ, j, j', hj, hj'⟩ := exists_order {i | coord a i = coord x i + 1}
    {i | coord b i = coord x i + 1} (fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rcases hb i with h | h <;> linarith [hab i])
  exact ⟨σ, mem_kuhnTet.2 ⟨j, hj ▸ hc ha⟩, mem_kuhnTet.2 ⟨j', hj' ▸ hc hb⟩⟩

set_option synthInstance.maxSize 1024 in
/-- Tetrahedra of two cells across a square share a triangle at an edge of both. -/
private theorem exists_shift : ∀ σ : Perm (Fin 3), ∀ j j' : Fin 4, ∀ i : Fin 3,
    ((i ∈ leadingAxes σ j ∧ i ∈ leadingAxes σ j') →
      ∃ τ : Perm (Fin 3), ∃ m m' : Fin 4, m ≠ 0 ∧ m' ≠ 0 ∧ τ 0 = i ∧
        leadingAxes τ m = leadingAxes σ j ∧ leadingAxes τ m' = leadingAxes σ j') ∧
    ((i ∉ leadingAxes σ j ∧ i ∉ leadingAxes σ j') →
      ∃ τ : Perm (Fin 3), ∃ m m' : Fin 4, m ≠ 3 ∧ m' ≠ 3 ∧ τ 2 = i ∧
        leadingAxes τ m = leadingAxes σ j ∧ leadingAxes τ m' = leadingAxes σ j') := by
  decide +kernel

/-- An edge of a tetrahedron that lies on a neighbouring cell lies on a face towards it. -/
theorem exists_face_towards {a b c x : GridPoint} {σ : Perm (Fin 3)} (ha : a ∈ kuhnTet c σ)
    (hb : b ∈ kuhnTet c σ) (hax : InCell a x) (hbx : InCell b x) {i : Fin 3}
    (hi : |coord x i - coord c i| = 1) (hne : ∀ l, l ≠ i → coord x l = coord c l) :
    ∃ τ k, a ∈ face c τ k ∧ b ∈ face c τ k ∧ acrossCell c τ k = x := by
  obtain ⟨j, rfl⟩ := mem_kuhnTet.1 ha
  obtain ⟨j', rfl⟩ := mem_kuhnTet.1 hb
  have hx : ∀ k τ, acrossShift τ k = Pi.single i (coord x i - coord c i) → acrossCell c τ k = x :=
    fun k τ e => GridPoint.ext fun l => by
      simp only [acrossCell, coord_ofCoord, Pi.add_apply, e, Pi.single_apply]
      split_ifs with h
      · subst h; ring
      · rw [hne l h, add_zero]
  have h₁ := hax i
  have h₂ := hbx i
  simp only [coord_corner] at h₁ h₂
  rcases (abs_eq zero_le_one).1 hi with hup | hdown
  · obtain ⟨τ, m, m', hm, hm', hτ, e, e'⟩ := (exists_shift σ j j' i).1
      ⟨by by_contra h; simp [h] at h₁; omega, by by_contra h; simp [h] at h₂; omega⟩
    exact ⟨τ, 0, mem_image.2 ⟨m, by simp [hm], by rw [e]⟩,
      mem_image.2 ⟨m', by simp [hm'], by rw [e']⟩,
      hx 0 τ (by simp [acrossShift, hτ, hup])⟩
  · obtain ⟨τ, m, m', hm, hm', hτ, e, e'⟩ := (exists_shift σ j j' i).2
      ⟨fun h => by simp [h] at h₁; omega, fun h => by simp [h] at h₂; omega⟩
    exact ⟨τ, 3, mem_image.2 ⟨m, by simp [hm], by rw [e]⟩,
      mem_image.2 ⟨m', by simp [hm'], by rw [e']⟩,
      hx 3 τ (by simp [acrossShift, hτ, hdown])⟩

/-- An edge of a tetrahedron of the set that lies on a neighbouring cell outside it is on the
boundary. -/
theorem isBoundaryEdge_of_neighbour {a b c x : GridPoint} {σ : Perm (Fin 3)}
    (ha : a ∈ kuhnTet c σ) (hb : b ∈ kuhnTet c σ) (hc : c ∈ Q) (hax : InCell a x)
    (hbx : InCell b x) (hx : x ∉ Q) {i : Fin 3} (hi : |coord x i - coord c i| = 1)
    (hne : ∀ l, l ≠ i → coord x l = coord c l) : (kuhnComplex Q).IsBoundaryEdge {a, b} := by
  obtain ⟨τ, k, hFa, hFb, e⟩ := exists_face_towards ha hb hax hbx hi hne
  exact ⟨face c τ k,
    mem_filter.2 ⟨face_mem_triangles hc τ k, by simp [insert_subset_iff, hFa, hFb]⟩,
    (isBoundaryTriangle_face_iff hc τ k).2 (e ▸ hx)⟩

/-- The exchanges of neighbouring axes, by the vertex that they move. -/
private def midSwap : Fin 4 → Perm (Fin 3) := ![1, swap 0 1, swap 1 2, 1]

/-- The exchanges that keep the vertices `j` and `j'`. -/
private def IsFree (j j' k : Fin 4) : Prop := k = 0 ∨ (k ≠ j ∧ k ≠ j' ∧ k ≠ 3)

private instance (j j' k : Fin 4) : Decidable (IsFree j j' k) :=
  inferInstanceAs (Decidable (_ ∨ _))

set_option synthInstance.maxSize 1024 in
/-- Orders with two common sets of leading axes differ by exchanges keeping those vertices. -/
private theorem exists_word : ∀ (σ τ : Perm (Fin 3)) (j j' m m' : Fin 4),
    leadingAxes τ m = leadingAxes σ j → leadingAxes τ m' = leadingAxes σ j' →
    ∃ k₁ k₂ k₃ : Fin 4, IsFree j j' k₁ ∧ IsFree j j' k₂ ∧ IsFree j j' k₃ ∧
      τ = σ * midSwap k₁ * midSwap k₂ * midSwap k₃ := by
  decide +kernel

/-- An exchange keeps the other vertices. -/
private theorem leadingAxes_midSwap : ∀ (σ : Perm (Fin 3)) (j k : Fin 4), k = 0 ∨ k ≠ j →
    leadingAxes (σ * midSwap k) j = leadingAxes σ j := by
  decide +kernel

/-- Without pinches the complex of a set of cells is a pseudo-manifold. -/
theorem isPseudoManifold_kuhnComplex (hQ : HasNoPinch Q) :
    (kuhnComplex Q).IsPseudoManifold := by
  constructor
  · intro F hF
    obtain ⟨c, hc, σ, k, rfl⟩ := exists_face_of_mem_triangles hF
    rw [tetsAt_face hc σ k]
    split_ifs
    exacts [card_le_two, by simp]
  intro e he d hd
  obtain ⟨u, hu, heu, he2⟩ := (kuhnComplex Q).mem_edges.1 he
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
  -- tetrahedra on the two sides of a face at the edge carry the same label
  have step : ∀ c ∈ Q, ∀ σ k, a ∈ face c σ k → b ∈ face c σ k → acrossCell c σ k ∈ Q →
      d (kuhnTet c σ) = d (kuhnTet (acrossCell c σ k) (acrossPerm σ k)) := by
    intro c hc σ k hFa hFb hx
    have h := tetsAt_face hc σ k
    rw [if_pos hx] at h
    exact hd _ (mem_filter.2 ⟨face_mem_triangles hc σ k, by simp [insert_subset_iff, hFa, hFb]⟩)
      _ (by simp [h]) _ (by simp [h])
  have same : ∀ c ∈ Q, ∀ σ τ, a ∈ kuhnTet c σ → b ∈ kuhnTet c σ → a ∈ kuhnTet c τ →
      b ∈ kuhnTet c τ → d (kuhnTet c σ) = d (kuhnTet c τ) := by
    intro c hc σ τ ha hb ha' hb'
    obtain ⟨j, rfl⟩ := mem_kuhnTet.1 ha
    obtain ⟨j', rfl⟩ := mem_kuhnTet.1 hb
    obtain ⟨m, hm⟩ := mem_kuhnTet.1 ha'
    obtain ⟨m', hm'⟩ := mem_kuhnTet.1 hb'
    obtain ⟨k₁, k₂, k₃, f₁, f₂, f₃, rfl⟩ := exists_word σ τ j j' m m' (corner_injective c hm)
      (corner_injective c hm')
    have one : ∀ ρ k, IsFree j j' k → leadingAxes ρ j = leadingAxes σ j →
        leadingAxes ρ j' = leadingAxes σ j' → d (kuhnTet c ρ) = d (kuhnTet c (ρ * midSwap k)) ∧
          leadingAxes (ρ * midSwap k) j = leadingAxes σ j ∧
          leadingAxes (ρ * midSwap k) j' = leadingAxes σ j' := by
      intro ρ k hk h h'
      refine ⟨?_, by rw [leadingAxes_midSwap ρ j k (hk.imp_right (·.1)), h],
        by rw [leadingAxes_midSwap ρ j' k (hk.imp_right (·.2.1)), h']⟩
      by_cases h0 : k = 0
      · simp [h0, midSwap]
      obtain ⟨hkj, hkj', hk3⟩ := hk.resolve_left h0
      have hacr : acrossCell c ρ k = c ∧ acrossPerm ρ k = ρ * midSwap k := by
        fin_cases k <;>
          simp_all [acrossCell, acrossShift, acrossPerm, midSwap]
      have := step c hc ρ k (mem_image.2 ⟨j, by simp [Ne.symm hkj], by rw [h]⟩)
        (mem_image.2 ⟨j', by simp [Ne.symm hkj'], by rw [h']⟩) (hacr.1.symm ▸ hc)
      rwa [hacr.1, hacr.2] at this
    obtain ⟨e₁, p₁, q₁⟩ := one σ k₁ f₁ rfl rfl
    obtain ⟨e₂, p₂, q₂⟩ := one _ k₂ f₂ p₁ q₁
    exact (e₁.trans e₂).trans (one _ k₃ f₃ p₂ q₂).1
  have next_ : ∀ c ∈ Q, ∀ x ∈ Q, ∀ σ τ, a ∈ kuhnTet c σ → b ∈ kuhnTet c σ → a ∈ kuhnTet x τ →
      b ∈ kuhnTet x τ → ∀ i, |coord x i - coord c i| = 1 →
      (∀ l, l ≠ i → coord x l = coord c l) → d (kuhnTet c σ) = d (kuhnTet x τ) := by
    intro c hc x hx σ τ ha hb ha' hb' i hi hne
    obtain ⟨ρ, k, hFa, hFb, e⟩ := exists_face_towards ha hb (inCell_of_mem_kuhnTet ha')
      (inCell_of_mem_kuhnTet hb') hi hne
    have hg := face_subset_across c ρ k
    rw [same c hc σ ρ ha hb (face_subset c ρ k hFa) (face_subset c ρ k hFb),
      step c hc ρ k hFa hFb (e ▸ hx), e]
    refine same x hx _ τ ?_ ?_ ha' hb' <;> rw [← e]
    exacts [face_subset _ _ _ (hg ▸ hFa), face_subset _ _ _ (hg ▸ hFb)]
  intro s hs t ht
  obtain ⟨hs, hes⟩ := mem_filter.1 hs
  obtain ⟨ht, het⟩ := mem_filter.1 ht
  obtain ⟨c, hc, σ, rfl⟩ := mem_kuhnComplex.1 hs
  obtain ⟨x, hx, τ, rfl⟩ := mem_kuhnComplex.1 ht
  simp only [insert_subset_iff, singleton_subset_iff] at hes het
  -- the cells at an edge differ on at most two axes, as the edge moves on one at least
  have hca := inCell_of_mem_kuhnTet hes.1
  have hcb := inCell_of_mem_kuhnTet hes.2
  have hxa := inCell_of_mem_kuhnTet het.1
  have hxb := inCell_of_mem_kuhnTet het.2
  obtain ⟨l, hl⟩ : ∃ l, coord a l ≠ coord b l := by
    by_contra h
    push Not at h
    exact hab (GridPoint.ext h)
  have hxl : coord x l = coord c l := by
    rcases hca l with h₁ | h₁ <;> rcases hcb l with h₂ | h₂ <;> rcases hxa l with h₃ | h₃ <;>
      rcases hxb l with h₄ | h₄ <;> omega
  obtain ⟨i, j, hij, hil, hjl, huniv⟩ :=
    (by decide : ∀ l : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∀ m, m = i ∨ m = j ∨ m = l) l
  have hbd : ∀ m, coord x m = coord c m ∨ |coord x m - coord c m| = 1 := fun m => by
    rw [abs_eq zero_le_one]
    rcases hca m with h₁ | h₁ <;> rcases hxa m with h₂ | h₂ <;> omega
  have others : ∀ m, m ≠ i → m ≠ j → coord x m = coord c m := fun m hmi hmj => by
    rcases huniv m with h | h | h
    exacts [absurd h hmi, absurd h hmj, h ▸ hxl]
  rcases hbd i with hi | hi <;> rcases hbd j with hj | hj
  · obtain rfl : x = c := GridPoint.ext fun m => by
      rcases huniv m with rfl | rfl | rfl
      exacts [hi, hj, hxl]
    exact same x hx σ τ hes.1 hes.2 het.1 het.2
  · exact next_ c hc x hx σ τ hes.1 hes.2 het.1 het.2 j hj fun m hm => by
      rcases huniv m with rfl | rfl | rfl
      exacts [hi, absurd rfl hm, hxl]
  · exact next_ c hc x hx σ τ hes.1 hes.2 het.1 het.2 i hi fun m hm => by
      rcases huniv m with rfl | rfl | rfl
      exacts [absurd rfl hm, hj, hxl]
  · -- the cell between
    have via : ∀ p q, p ≠ q → (∀ m, m ≠ p → m ≠ q → coord x m = coord c m) →
        |coord x p - coord c p| = 1 → |coord x q - coord c q| = 1 →
        ofCoord (Function.update (coord c) p (coord x p)) ∈ Q →
        d (kuhnTet c σ) = d (kuhnTet x τ) := by
      intro p q hpq hrest hp hq hy
      set y := ofCoord (Function.update (coord c) p (coord x p)) with hy'
      have hin : ∀ {v}, InCell v c → InCell v x → InCell v y := fun {v} h₁ h₂ m => by
        by_cases hm : m = p
        · subst hm; simpa [hy'] using h₂ m
        · simpa [hy', hm] using h₁ m
      have hcomp := le_or_ge_of_mem_kuhnTet hes.1 hes.2
      obtain ⟨ρ, hρa, hρb⟩ : ∃ ρ, a ∈ kuhnTet y ρ ∧ b ∈ kuhnTet y ρ := by
        rcases hcomp with h | h
        · exact exists_kuhnTet_of_inCell (hin hca hxa) (hin hcb hxb) h
        · obtain ⟨ρ, h₁, h₂⟩ := exists_kuhnTet_of_inCell (hin hcb hxb) (hin hca hxa) h
          exact ⟨ρ, h₂, h₁⟩
      refine (next_ c hc y hy σ ρ hes.1 hes.2 hρa hρb p (by simpa [hy'] using hp)
        fun m hm => by simp [hy', hm]).trans ?_
      refine next_ y hy x hx ρ τ hρa hρb het.1 het.2 q (by simpa [hy', hpq.symm] using hq)
        fun m hm => ?_
      by_cases hm' : m = p
      · subst hm'; simp [hy']
      · simpa [hy', hm'] using hrest m hm' hm
    rcases hQ c hc x hx i j hij hi hj others with h | h
    · exact via i j hij others hi hj h
    · exact via j i hij.symm (fun m h₁ h₂ => others m h₂ h₁) hj hi h

end Canon.GridPoint
