/-
Vertex balls, edge columns, face plates and cut cores in the space of a gluing.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Basic
import Canon.Lemmas.NormalSurfaces.Crushing.Cells
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Cells for closing a gluing

In a tetrahedron the corner `a` has the part `3 / 4 ≤ y a`, the edge `i j` the part where both
coordinates are at most `3 / 4` and their sum at least `15 / 16`, and what is left is
`NormalSurfaces.crushedCore`, of which the part `y a ≤ 1 / 64` lies along the face `a`.  In the
glued space these make vertex balls, edge columns and face plates; a core with the plates of
some faces taken away is a cut core.  A growing set of edge classes and spent faces has as body
the vertex balls, the columns of the edges and the plates of the faces.

## Main definitions and results

* `NormalSurfaces.vertexBall`, `NormalSurfaces.edgeColumn`, `NormalSurfaces.facePlate`,
  `NormalSurfaces.cutCores`, `NormalSurfaces.grownBody`.
* `NormalSurfaces.mk_mem_glueImage_iff`: membership is read in each tetrahedron.
* `NormalSurfaces.eq_or_mate_of_mk_eq`: what is glued to a point on one face only.

This file contains lemmas and auxiliary definitions only.
-/

open Set TetrahedralGluing

namespace NormalSurfaces

/-- A point of a core: no coordinate above `3 / 4`, no pair of them below `1 / 16`. -/
theorem mem_crushedCore_iff {y : stdSimplex ℝ (Fin 4)} :
    y ∈ crushedCore ↔ (∀ a, (y : Fin 4 → ℝ) a ≤ 3 / 4) ∧
      ∀ i j, i ≠ j → 1 / 16 ≤ (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) j := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun i j hij => ?_⟩
    · have := h (.inr (.inl a))
      simp only [crushedForm] at this
      linarith
    · have := h (.inr (.inr ⟨{i, j}, Finset.card_pair hij⟩))
      simp only [crushedForm, Finset.sum_pair hij] at this
      linarith
  · rintro ⟨h1, h2⟩ (a | a | ⟨P, hP⟩)
    · exact y.2.1 a
    · simp only [crushedForm]
      linarith [h1 a]
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hP
      simp only [crushedForm, Finset.sum_pair hij]
      linarith [h2 i j hij]

/-- Any two different labels have two others, and the four are all the labels. -/
theorem exists_others : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4,
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ∀ e, e = a ∨ e = b ∨ e = c ∨ e = d := by
  decide

/-- The sum of the coordinates at four different labels. -/
theorem add_four_eq_one (y : stdSimplex ℝ (Fin 4)) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b + (y : Fin 4 → ℝ) c + (y : Fin 4 → ℝ) d = 1 := by
  have h : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd, Fintype.card_fin])
  have hs : ∑ e, (y : Fin 4 → ℝ) e = 1 := y.2.2
  rw [← h, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd] at hs
  linarith

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The image in the space of a set of points of the tetrahedra. -/
def glueImage (P : Set (Σ _ : τ, stdSimplex ℝ (Fin 4))) : Set g.space :=
  Quot.mk g.Glued '' P

/-- The points of one tetrahedron in the image of a set that glued points share. -/
theorem mk_mem_glueImage_iff {P : Set (Σ _ : τ, stdSimplex ℝ (Fin 4))}
    (hP : ∀ p ∈ P, ∀ q, g.Glued p q → q ∈ P) {p : Σ _ : τ, stdSimplex ℝ (Fin 4)} :
    Quot.mk g.Glued p ∈ glueImage g P ↔ p ∈ P :=
  ⟨fun ⟨_, hq, h⟩ => mem_of_mk_eq hP hq h, fun h => ⟨p, h, rfl⟩⟩

/-- The image of a closed set is closed. -/
theorem isClosed_glueImage [Finite τ] {P : Set (Σ _ : τ, stdSimplex ℝ (Fin 4))}
    (hP : IsClosed P) : IsClosed (glueImage g P) := by
  have := g.t2Space_space
  exact (hP.isCompact.image continuous_quot_mk).isClosed

/-- A glued point, with the face across which it is glued. -/
theorem exists_face_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) :
    ∃ a, (p.2 : Fin 4 → ℝ) a = 0 ∧ (g.partner (p.1, a)).1 = q.1 ∧
      (q.2 : Fin 4 → ℝ) (g.partner (p.1, a)).2 = 0 ∧
      ∀ c, (q.2 : Fin 4 → ℝ) (g.vertexMap (p.1, a) c) = (p.2 : Fin 4 → ℝ) c := by
  obtain ⟨a, ha, hq, hc⟩ := h
  exact ⟨a, ha, hq, by rw [← g.vertexMap_self (p.1, a), hc, ha], hc⟩

/-- Membership in the core is kept across a face. -/
theorem mem_crushedCore_of_map {y z : stdSimplex ℝ (Fin 4)} (e : Equiv.Perm (Fin 4))
    (hc : ∀ c, (z : Fin 4 → ℝ) (e c) = (y : Fin 4 → ℝ) c) (hy : y ∈ crushedCore) :
    z ∈ crushedCore := by
  rw [mem_crushedCore_iff] at hy ⊢
  refine ⟨fun a => ?_, fun i j hij => ?_⟩
  · obtain ⟨b, rfl⟩ := e.surjective a
    exact (hc b).trans_le (hy.1 b)
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hc, hc]
    exact hy.2 i j fun h => hij (congrArg e h)

/-- A point on one face only has the image of itself and of its mate alone. -/
theorem eq_or_mate_of_mk_eq {t s : τ} {y z : stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hy : ∀ c, (y : Fin 4 → ℝ) c = 0 → c = a)
    (h : Quot.mk g.Glued ⟨t, y⟩ = Quot.mk g.Glued ⟨s, z⟩) :
    (s = t ∧ z = y) ∨ ((g.partner (t, a)).1 = s ∧
      ∀ c, (z : Fin 4 → ℝ) (g.vertexMap (t, a) c) = (y : Fin 4 → ℝ) c) := by
  set m : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
    ⟨(g.partner (t, a)).1, relabelPoint (g.vertexMap (t, a))⁻¹ y⟩ with hm
  have hmem : (⟨s, z⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) ∈ ({⟨t, y⟩, m} : Set _) := by
    refine mem_of_mk_eq (fun p hp q hpq => ?_) (Or.inl rfl) h
    rcases hp with rfl | rfl
    · exact Or.inr (eq_of_glued_of_unique hy hpq)
    · refine Or.inl ((eq_of_glued_of_unique (a := (g.partner (t, a)).2) (fun c hc => ?_)
        hpq).trans ?_)
      · rw [← g.vertexMap_self (t, a)]
        have := hy _ (by simpa [hm] using hc)
        simpa [Equiv.Perm.inv_def, Equiv.symm_apply_eq] using this
      · simp only [hm, Prod.mk.eta, g.partner_partner, g.vertexMap_partner]
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext c
        simp
  rcases hmem with he | he
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he
    exact Or.inl ⟨h1, eq_of_heq h2⟩
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he
    refine Or.inr ⟨h1.symm, fun c => ?_⟩
    rw [eq_of_heq h2]
    simp

/-- A point of a core has at most one vanishing coordinate. -/
theorem eq_of_apply_eq_zero {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ crushedCore) {a b : Fin 4}
    (ha : (y : Fin 4 → ℝ) a = 0) (hb : (y : Fin 4 → ℝ) b = 0) : a = b := by
  by_contra h
  linarith [(mem_crushedCore_iff.1 hy).2 a b h]

/-- Two points of a core with one image are equal or mates across one of its faces. -/
theorem eq_or_mate_of_mem_crushedCore {t s : τ} {y z : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ crushedCore) (h : Quot.mk g.Glued ⟨t, y⟩ = Quot.mk g.Glued ⟨s, z⟩) :
    (s = t ∧ z = y) ∨ ∃ a, (y : Fin 4 → ℝ) a = 0 ∧ (g.partner (t, a)).1 = s ∧
      ∀ c, (z : Fin 4 → ℝ) (g.vertexMap (t, a) c) = (y : Fin 4 → ℝ) c := by
  by_cases h0 : ∀ c, (y : Fin 4 → ℝ) c ≠ 0
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_mk_eq_of_interior h0 h)
    exact Or.inl ⟨h1.symm, (eq_of_heq h2).symm⟩
  · push Not at h0
    obtain ⟨a, ha⟩ := h0
    exact (eq_or_mate_of_mk_eq g (fun c hc => eq_of_apply_eq_zero hy hc ha) h).imp_right
      fun h => ⟨a, ha, h⟩

/-- The points of the tetrahedra near a vertex. -/
def vertexPart (v : g.space) : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  {q | ∃ a, g.vertex q.1 a = v ∧ 3 / 4 ≤ (q.2 : Fin 4 → ℝ) a}

/-- The ball at a vertex. -/
def vertexBall (v : g.space) : Set g.space :=
  glueImage g (vertexPart g v)

/-- The points of the tetrahedra along an edge class. -/
def columnPart (C : g.EndPair) : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  {q | ∃ i j, i ≠ j ∧ g.endPair (q.1, i, j) = C ∧ (q.2 : Fin 4 → ℝ) i ≤ 3 / 4 ∧
    (q.2 : Fin 4 → ℝ) j ≤ 3 / 4 ∧ 15 / 16 ≤ (q.2 : Fin 4 → ℝ) i + (q.2 : Fin 4 → ℝ) j}

/-- The column along an edge class. -/
def edgeColumn (C : g.EndPair) : Set g.space :=
  glueImage g (columnPart g C)

/-- The points of a core along a face. -/
def plateHalf (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | y ∈ crushedCore ∧ (y : Fin 4 → ℝ) a ≤ 1 / 64}

/-- The points of the tetrahedra in the plates of some faces. -/
def platePart (F : Finset (τ × Fin 4)) : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  {q | ∃ a, (q.1, a) ∈ F ∧ q.2 ∈ plateHalf a}

/-- The plate of a face, on both of its sides. -/
def facePlate [DecidableEq τ] (f : τ × Fin 4) : Set g.space :=
  glueImage g (platePart {f, g.partner f})

/-- The points of the cores of some tetrahedra off the plates of some faces. -/
def corePart (F : Finset (τ × Fin 4)) (D : Set τ) : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  {q | q.1 ∈ D ∧ q.2 ∈ crushedCore ∧
    ∀ a, (q.1, a) ∈ F → 1 / 64 ≤ (q.2 : Fin 4 → ℝ) a}

/-- The union of the cut cores of some tetrahedra. -/
def cutCores (F : Finset (τ × Fin 4)) (D : Set τ) : Set g.space :=
  glueImage g (corePart F D)

/-- The points of the tetrahedra in the body of some edges and faces. -/
def grownPart (K : Set g.EndPair) (F : Finset (τ × Fin 4)) :
    Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
  {q | (∃ a, 3 / 4 ≤ (q.2 : Fin 4 → ℝ) a) ∨
    (∃ i j, i ≠ j ∧ g.endPair (q.1, i, j) ∈ K ∧
      15 / 16 ≤ (q.2 : Fin 4 → ℝ) i + (q.2 : Fin 4 → ℝ) j) ∨ q ∈ platePart F}

/-- The body: vertex balls, columns and plates. -/
def grownBody (K : Set g.EndPair) (F : Finset (τ × Fin 4)) : Set g.space :=
  glueImage g (grownPart g K F)

/-- An edge part of a point near a face avoids that face. -/
theorem ne_of_column {y : stdSimplex ℝ (Fin 4)} {i j a : Fin 4}
    (hi : (y : Fin 4 → ℝ) i ≤ 3 / 4) (hj : (y : Fin 4 → ℝ) j ≤ 3 / 4)
    (h : 15 / 16 ≤ (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) j) (ha : (y : Fin 4 → ℝ) a = 0) :
    a ≠ i ∧ a ≠ j := by
  constructor <;> rintro rfl <;> linarith

/-- Glued points share the vertex parts. -/
theorem glued_mem_vertexPart {v : g.space} :
    ∀ p ∈ vertexPart g v, ∀ q, g.Glued p q → q ∈ vertexPart g v := by
  rintro p ⟨a, hv, ha⟩ q h
  obtain ⟨i, hi, hq, -, hc⟩ := exists_face_of_glued g h
  refine ⟨g.vertexMap (p.1, i) a, ?_, (hc a).symm ▸ ha⟩
  rw [← hq, ← hv]
  refine (g.vertex_eq_vertex_iff ((g.partner (p.1, i)).1, g.vertexMap (p.1, i) a) (p.1, a)).2 ?_
  have hia : i ≠ a := fun e => by
    subst e
    linarith
  exact g.endPair_map hia hia

/-- Glued points share the columns. -/
theorem glued_mem_columnPart {C : g.EndPair} :
    ∀ p ∈ columnPart g C, ∀ q, g.Glued p q → q ∈ columnPart g C := by
  rintro p ⟨i, j, hij, hC, hi, hj, hs⟩ q h
  obtain ⟨a, ha, hq, -, hc⟩ := exists_face_of_glued g h
  obtain ⟨hai, haj⟩ := ne_of_column hi hj hs ha
  refine ⟨g.vertexMap (p.1, a) i, g.vertexMap (p.1, a) j, fun e => hij ((Equiv.injective _) e),
    ?_, by rwa [hc], by rwa [hc], by rwa [hc, hc]⟩
  rw [← hq, g.endPair_map hai haj, hC]

/-- Glued points share the plates of a set of faces that holds both sides of each. -/
theorem glued_mem_platePart {F : Finset (τ × Fin 4)} (hF : ∀ f ∈ F, g.partner f ∈ F) :
    ∀ p ∈ platePart F, ∀ q, g.Glued p q → q ∈ platePart F := by
  rintro p ⟨a, haF, hy, ha⟩ q h
  obtain ⟨i, hi, hq, hq0, hc⟩ := exists_face_of_glued g h
  obtain rfl : i = a := by
    by_contra hne
    linarith [(mem_crushedCore_iff.1 hy).2 i a hne]
  refine ⟨(g.partner (p.1, i)).2, ?_, mem_crushedCore_of_map _ hc hy, hq0 ▸ by norm_num⟩
  rw [← hq, Prod.mk.eta]
  exact hF _ haF

/-- Glued points share the cut cores of tetrahedra closed under the faces not cut. -/
theorem glued_mem_corePart {F : Finset (τ × Fin 4)} (hF : ∀ f ∈ F, g.partner f ∈ F) {D : Set τ}
    (hD : ∀ f : τ × Fin 4, f.1 ∈ D → f ∉ F → (g.partner f).1 ∈ D) :
    ∀ p ∈ corePart F D, ∀ q, g.Glued p q → q ∈ corePart F D := by
  rintro p ⟨hpD, hy, hF'⟩ q h
  obtain ⟨i, hi, hq, -, hc⟩ := exists_face_of_glued g h
  have hiF : (p.1, i) ∉ F := fun hm => by
    have := hF' i hm
    linarith
  refine ⟨hq ▸ hD _ hpD hiF, mem_crushedCore_of_map _ hc hy, fun b hb => ?_⟩
  obtain ⟨b, rfl⟩ := (g.vertexMap (p.1, i)).surjective b
  rw [hc]
  rcases eq_or_ne b i with rfl | hne
  · refine absurd ?_ hiF
    have := hF _ hb
    rwa [← hq, g.vertexMap_self, Prod.mk.eta, g.partner_partner] at this
  · have := (mem_crushedCore_iff.1 hy).2 b i hne
    linarith

/-- Glued points share a body. -/
theorem glued_mem_grownPart {K : Set g.EndPair} {F : Finset (τ × Fin 4)}
    (hF : ∀ f ∈ F, g.partner f ∈ F) :
    ∀ p ∈ grownPart g K F, ∀ q, g.Glued p q → q ∈ grownPart g K F := by
  rintro p hp q h
  obtain ⟨a, ha, hq, -, hc⟩ := exists_face_of_glued g h
  rcases hp with ⟨b, hb⟩ | ⟨i, j, hij, hK, hs⟩ | hp
  · exact Or.inl ⟨_, (hc b).symm ▸ hb⟩
  · by_cases hbig : 3 / 4 ≤ (p.2 : Fin 4 → ℝ) i ∨ 3 / 4 ≤ (p.2 : Fin 4 → ℝ) j
    · rcases hbig with hb | hb <;> exact Or.inl ⟨_, (hc _).symm ▸ hb⟩
    · push Not at hbig
      obtain ⟨hai, haj⟩ := ne_of_column hbig.1.le hbig.2.le hs ha
      refine Or.inr (Or.inl ⟨g.vertexMap (p.1, a) i, g.vertexMap (p.1, a) j,
        fun e => hij ((Equiv.injective _) e), ?_, by rwa [hc, hc]⟩)
      rwa [← hq, g.endPair_map hai haj]
  · exact Or.inr (Or.inr (glued_mem_platePart g hF p hp q h))

/-- The body of all edges and the cut cores cover the space. -/
theorem grownBody_union_cutCores {K : Set g.EndPair}
    {F : Finset (τ × Fin 4)} (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K) :
    grownBody g K F ∪ cutCores g F univ = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep p
  by_cases h1 : ∃ a, 3 / 4 ≤ (y : Fin 4 → ℝ) a
  · exact Or.inl ⟨_, Or.inl h1, rfl⟩
  by_cases h2 : ∃ i j, i ≠ j ∧ (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) j < 1 / 16
  · obtain ⟨i, j, hij, hlt⟩ := h2
    obtain ⟨c, d, hic, hid, hjc, hjd, hcd, -⟩ := exists_others i j hij
    refine Or.inl ⟨_, Or.inr (Or.inl ⟨c, d, hcd, hK t c d hcd, ?_⟩), rfl⟩
    linarith [add_four_eq_one y hij hic hid hjc hjd hcd]
  push Not at h1 h2
  have hy : y ∈ crushedCore := mem_crushedCore_iff.2 ⟨fun a => (h1 a).le, h2⟩
  by_cases h3 : ∃ a, (t, a) ∈ F ∧ (y : Fin 4 → ℝ) a ≤ 1 / 64
  · obtain ⟨a, ha, ha'⟩ := h3
    exact Or.inl ⟨_, Or.inr (Or.inr ⟨a, ha, hy, ha'⟩), rfl⟩
  push Not at h3
  exact Or.inr ⟨_, ⟨mem_univ t, hy, fun a ha => (h3 a ha).le⟩, rfl⟩

end NormalSurfaces
