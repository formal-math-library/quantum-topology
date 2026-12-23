/-
The edges of the two sides of a 3-2 move.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo

/-!
# The edges of a 3-2 move

The edges of the side of two tetrahedra are those of the side of three tetrahedra except the edge
around which the move is made, which is internal and balanced; the weights are the same.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMove.exists_edge`
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

namespace ThreeTwoData

variable (D : ThreeTwoData X Y B)

/-- The two points of an edge of one of the three tetrahedra, or the tetrahedron and the edge
outside the bipyramid. -/
def labelThree (x : X.Tet × TetEdge) : Finset (Fin 5) ⊕ D.Rest × TetEdge :=
  Sum.map (fun r => x.2.1.image r.1.succAbove) (fun o => (o, x.2)) (D.u.symm x.1)

/-- The two points of an edge of one of the two tetrahedra, or the tetrahedron and the edge
outside the bipyramid. -/
def labelTwo (y : Y.Tet × TetEdge) : Finset (Fin 5) ⊕ D.Rest × TetEdge :=
  Sum.map (fun r => y.2.1.image r.1.succAbove) (fun o => (o, y.2)) (D.v.symm y.1)

@[simp] theorem labelThree_inl (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (s : TetEdge) :
    D.labelThree (D.u (.inl r), s) = .inl (s.1.image r.1.succAbove) := by
  simp [labelThree]

@[simp] theorem labelThree_inr (o : D.Rest) (s : TetEdge) :
    D.labelThree (D.u (.inr o), s) = .inr (o, s) := by
  simp [labelThree]

@[simp] theorem labelTwo_inl (r : {r : Fin 5 // r = D.p ∨ r = D.q}) (s : TetEdge) :
    D.labelTwo (D.v (.inl r), s) = .inl (s.1.image r.1.succAbove) := by
  simp [labelTwo]

@[simp] theorem labelTwo_inr (o : D.Rest) (s : TetEdge) :
    D.labelTwo (D.v (.inr o), s) = .inr (o, s) := by
  simp [labelTwo]

/-- An edge common to the tetrahedra that omit `r` and `r'` is an edge of their common side, at the
same place in both. -/
theorem exists_edge_of_image_eq : ∀ (r r' : Fin 5) (k l : Fin 4), r.succAbove k = r' →
    r'.succAbove l = r → ∀ s s' : TetEdge, s.1.image r.succAbove = s'.1.image r'.succAbove →
      ∃ i j : Fin 3, s.1 = {k.succAbove i, k.succAbove j} ∧
        s'.1 = {l.succAbove i, l.succAbove j} := by
  decide +kernel

/-- The common side of two of the five tetrahedra has the same points in both. -/
theorem succAbove_succAbove_eq : ∀ (r r' : Fin 5) (k l : Fin 4), r.succAbove k = r' →
    r'.succAbove l = r →
      ∀ i : Fin 3, r.succAbove (k.succAbove i) = r'.succAbove (l.succAbove i) := by
  decide +kernel

theorem image_succAbove_injective : ∀ (r : Fin 5) (s s' : TetEdge),
    s.1.image r.succAbove = s'.1.image r.succAbove → s = s' := by
  decide +kernel

/-- Edges of tetrahedra of `X` with the same label form the same edge. -/
theorem edge_eq_of_labelThree {x x' : X.Tet × TetEdge} (h : D.labelThree x = D.labelThree x') :
    X.edge x.1 x.2 = X.edge x'.1 x'.2 := by
  obtain ⟨t, s⟩ := x
  obtain ⟨t', s'⟩ := x'
  obtain ⟨a, rfl⟩ := D.u.surjective t
  obtain ⟨a', rfl⟩ := D.u.surjective t'
  rcases a with r | o <;> rcases a' with r' | o' <;> simp at h
  · rcases eq_or_ne r r' with rfl | hne
    · rw [image_succAbove_injective _ _ _ h]
    · have hne' : r.1 ≠ r'.1 := fun e => hne (Subtype.ext e)
      have hk := succAbove_sidePos hne'
      have hl := succAbove_sidePos hne'.symm
      have hg := D.glue_three r r' _ _ hk hl
      obtain ⟨i, j, hi, hj⟩ := exists_edge_of_image_eq _ _ _ _ hk hl s s' h
      refine Quot.sound ⟨sidePos r r', i, j, ?_, ?_, hi, ?_⟩
      · rw [hg]
        simp [hne.symm]
      · rw [hg]
      · rw [hg]
        exact hj
  · rw [h.1, h.2]

/-- Edges of tetrahedra of `Y` with the same label form the same edge. -/
theorem edge_eq_of_labelTwo {y y' : Y.Tet × TetEdge} (h : D.labelTwo y = D.labelTwo y') :
    Y.edge y.1 y.2 = Y.edge y'.1 y'.2 := by
  obtain ⟨t, s⟩ := y
  obtain ⟨t', s'⟩ := y'
  obtain ⟨a, rfl⟩ := D.v.surjective t
  obtain ⟨a', rfl⟩ := D.v.surjective t'
  rcases a with r | o <;> rcases a' with r' | o' <;> simp at h
  · rcases eq_or_ne r r' with rfl | hne
    · rw [image_succAbove_injective _ _ _ h]
    · have hne' : r.1 ≠ r'.1 := fun e => hne (Subtype.ext e)
      have hk := succAbove_sidePos hne'
      have hl := succAbove_sidePos hne'.symm
      have hg := D.glue_two r r' _ _ hk hl
      obtain ⟨i, j, hi, hj⟩ := exists_edge_of_image_eq _ _ _ _ hk hl s s' h
      refine Quot.sound ⟨sidePos r r', i, j, ?_, ?_, hi, ?_⟩
      · rw [hg]
        simp [hne.symm]
      · rw [hg]
      · rw [hg]
        exact hj
  · rw [h.1, h.2]

/-- Edges at the same place in corresponding sides have the same label. -/
theorem labelThree_eq_labelTwo {s : X.Tet × Fin 4} {s' : Y.Tet × Fin 4} (h : D.Corr s s')
    {i j : Fin 3} {e e' : TetEdge} (he : e.1 = {s.2.succAbove i, s.2.succAbove j})
    (he' : e'.1 = {s'.2.succAbove i, s'.2.succAbove j}) :
    D.labelThree (s.1, e) = D.labelTwo (s'.1, e') := by
  rcases (D.corr_iff _ _).1 h with ⟨r, c, k, l, hk, hl, rfl, rfl⟩ | ⟨o, k, rfl, rfl⟩
  · simp only [labelThree_inl, labelTwo_inl, he, he', Finset.image_insert, Finset.image_singleton,
      succAbove_succAbove_eq _ _ k l hk hl]
  · simp only [labelThree_inr, labelTwo_inr, Subtype.ext (he.trans he'.symm)]

/-- A side of `X` corresponds to one of `Y` or is common to two of the three tetrahedra. -/
theorem corr_or_three (s : X.Tet × Fin 4) : (∃ s', D.Corr s s') ∨
    ∃ (r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (k l : Fin 4), r.1.succAbove k = r'.1 ∧
      r'.1.succAbove l = r.1 ∧ s = (D.u (.inl r), k) := by
  obtain ⟨t, k⟩ := s
  obtain ⟨r | o, rfl⟩ := D.u.surjective t
  · have hne : r.1.succAbove k ≠ r.1 := Fin.succAbove_ne _ _
    by_cases h : r.1.succAbove k ≠ D.p ∧ r.1.succAbove k ≠ D.q
    · exact Or.inr ⟨r, ⟨_, h⟩, k, _, rfl, succAbove_sidePos hne, rfl⟩
    · refine Or.inl ⟨_, (D.corr_iff _ _).2 (Or.inl ⟨r, ⟨r.1.succAbove k, by tauto⟩, k, _, rfl,
        succAbove_sidePos hne, rfl, rfl⟩)⟩
  · exact Or.inl ⟨_, (D.corr_iff _ _).2 (Or.inr ⟨o, k, rfl, rfl⟩)⟩

/-- A side of `Y` corresponds to one of `X` or is common to the two tetrahedra. -/
theorem corr_or_two (s' : Y.Tet × Fin 4) : (∃ s, D.Corr s s') ∨
    ∃ (c c' : {r : Fin 5 // r = D.p ∨ r = D.q}) (k l : Fin 4), c.1.succAbove k = c'.1 ∧
      c'.1.succAbove l = c.1 ∧ s' = (D.v (.inl c), k) := by
  obtain ⟨t, k⟩ := s'
  obtain ⟨c | o, rfl⟩ := D.v.surjective t
  · have hne : c.1.succAbove k ≠ c.1 := Fin.succAbove_ne _ _
    by_cases h : c.1.succAbove k = D.p ∨ c.1.succAbove k = D.q
    · exact Or.inr ⟨c, ⟨_, h⟩, k, _, rfl, succAbove_sidePos hne, rfl⟩
    · refine Or.inl ⟨_, (D.corr_iff _ _).2 (Or.inl ⟨⟨c.1.succAbove k, by tauto⟩, c, _, k,
        succAbove_sidePos hne, rfl, rfl, rfl⟩)⟩
  · exact Or.inl ⟨_, (D.corr_iff _ _).2 (Or.inr ⟨o, k, rfl, rfl⟩)⟩

/-- The edge at the places `i`, `j` of the side opposite to the vertex `k`. -/
def sidePair (k : Fin 4) {i j : Fin 3} (h : i ≠ j) : TetEdge :=
  ⟨{k.succAbove i, k.succAbove j}, Finset.card_pair fun e => h (Fin.succAbove_right_injective e)⟩

theorem ne_of_eq_pair {k : Fin 4} {i j : Fin 3} {e : TetEdge}
    (h : e.1 = {k.succAbove i, k.succAbove j}) : i ≠ j := by
  rintro rfl
  have := e.2
  rw [h] at this
  simp at this

open Classical in
/-- The edge of `Y` that corresponds to an edge of a tetrahedron of `X`, if there is one. -/
def toTwo (x : X.Tet × TetEdge) : Option Y.Edge :=
  if h : ∃ y, D.labelTwo y = D.labelThree x then some (Y.edge h.choose.1 h.choose.2) else none

theorem toTwo_eq_some {x : X.Tet × TetEdge} {y : Y.Tet × TetEdge}
    (h : D.labelTwo y = D.labelThree x) : D.toTwo x = some (Y.edge y.1 y.2) := by
  have h' : ∃ y, D.labelTwo y = D.labelThree x := ⟨y, h⟩
  rw [toTwo, dif_pos h', D.edge_eq_of_labelTwo (h'.choose_spec.trans h.symm)]

theorem toTwo_eq_of_edgeStep {x x' : X.Tet × TetEdge} (h : X.EdgeStep x x') :
    D.toTwo x = D.toTwo x' := by
  obtain ⟨t, e⟩ := x
  obtain ⟨t', e'⟩ := x'
  obtain ⟨k, i, j, hne, rfl, he, he'⟩ := h
  have hij := ne_of_eq_pair he
  rcases D.corr_or_three (t, k) with ⟨s', hs⟩ | ⟨r, r', k', l, hk, hl, hs⟩
  · obtain ⟨hp, hc⟩ := (D.corr_partner _ _ hs).2 hne
    have h1 := D.labelThree_eq_labelTwo hs he (e' := sidePair s'.2 hij) rfl
    have h2 := D.labelThree_eq_labelTwo hc he' (e' := sidePair (Y.partner s').2 hij) rfl
    rw [D.toTwo_eq_some h1.symm, D.toTwo_eq_some h2.symm]
    exact congrArg some (Quot.sound ⟨s'.2, i, j, hp, rfl, rfl, rfl⟩)
  · simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hg := D.glue_three r r' k l hk hl
    replace he : e.1 = {k.succAbove i, k.succAbove j} := he
    have hl' : D.labelThree (D.u (.inl r), e) =
        D.labelThree ((X.partner (D.u (.inl r), k)).1, e') := by
      simp only [hg] at he' ⊢
      simp only [labelThree_inl, he, he', Finset.image_insert, Finset.image_singleton,
        succAbove_succAbove_eq _ _ k l hk hl]
    rw [toTwo, toTwo, hl']

/-- The edge of `Y` that corresponds to an edge of `X`, if there is one. -/
def edgeTwo : X.Edge → Option Y.Edge :=
  Quot.lift D.toTwo fun _ _ h => D.toTwo_eq_of_edgeStep h

theorem edgeTwo_edge {x : X.Tet × TetEdge} {y : Y.Tet × TetEdge}
    (h : D.labelTwo y = D.labelThree x) :
    D.edgeTwo (X.edge x.1 x.2) = some (Y.edge y.1 y.2) :=
  D.toTwo_eq_some h

theorem exists_labelThree (y : Y.Tet × TetEdge) : ∃ x, D.labelThree x = D.labelTwo y := by
  have key : ∀ p q c : Fin 5, p < q → (c = p ∨ c = q) → ∀ s : TetEdge,
      ∃ r : Fin 5, (r ≠ p ∧ r ≠ q) ∧ ∃ s' : TetEdge,
        s'.1.image r.succAbove = s.1.image c.succAbove := by
    decide +kernel
  obtain ⟨t, s⟩ := y
  obtain ⟨c | o, rfl⟩ := D.v.surjective t
  · obtain ⟨r, hr, s', h⟩ := key _ _ _ D.pq_lt c.2 s
    exact ⟨(D.u (.inl ⟨r, hr⟩), s'), by simpa using h⟩
  · exact ⟨(D.u (.inr o), s), by simp⟩

theorem exists_labelTwo (x : X.Tet × TetEdge) :
    (∃ y, D.labelTwo y = D.labelThree x) ∨ D.labelThree x = .inl {D.p, D.q} := by
  have key : ∀ p q r : Fin 5, p < q → (r ≠ p ∧ r ≠ q) → ∀ s : TetEdge,
      (∃ c : Fin 5, (c = p ∨ c = q) ∧ ∃ s' : TetEdge,
        s'.1.image c.succAbove = s.1.image r.succAbove) ∨ s.1.image r.succAbove = {p, q} := by
    decide +kernel
  obtain ⟨t, s⟩ := x
  obtain ⟨r | o, rfl⟩ := D.u.surjective t
  · rcases key _ _ _ D.pq_lt r.2 s with ⟨c, hc, s', h⟩ | h
    · exact Or.inl ⟨(D.v (.inl ⟨c, hc⟩), s'), by simpa using h⟩
    · exact Or.inr (by simpa using h)
  · exact Or.inl ⟨(D.v (.inr o), s), by simp⟩

theorem labelTwo_ne (y : Y.Tet × TetEdge) : D.labelTwo y ≠ .inl {D.p, D.q} := by
  obtain ⟨t, s⟩ := y
  obtain ⟨c | o, rfl⟩ := D.v.surjective t
  · intro h
    have hc : c.1 ∈ s.1.image c.1.succAbove := by
      rw [Sum.inl.inj ((D.labelTwo_inl c s).symm.trans h)]
      rcases c.2 with h | h <;> simp [h]
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hc
    exact Fin.succAbove_ne _ _ hk
  · simp

/-- The edge of `X` that corresponds to an edge of a tetrahedron of `Y`. -/
def toThree (y : Y.Tet × TetEdge) : X.Edge :=
  X.edge (D.exists_labelThree y).choose.1 (D.exists_labelThree y).choose.2

theorem toThree_eq {x : X.Tet × TetEdge} {y : Y.Tet × TetEdge}
    (h : D.labelThree x = D.labelTwo y) : D.toThree y = X.edge x.1 x.2 :=
  D.edge_eq_of_labelThree ((D.exists_labelThree y).choose_spec.trans h.symm)

theorem toThree_eq_of_edgeStep {y y' : Y.Tet × TetEdge} (h : Y.EdgeStep y y') :
    D.toThree y = D.toThree y' := by
  obtain ⟨t, e⟩ := y
  obtain ⟨t', e'⟩ := y'
  obtain ⟨k, i, j, hne, rfl, he, he'⟩ := h
  have hij := ne_of_eq_pair he
  rcases D.corr_or_two (t, k) with ⟨s, hs⟩ | ⟨r, r', k', l, hk, hl, hs⟩
  · have hp : X.partner s ≠ s := fun hp => hne ((D.corr_partner _ _ hs).1 hp)
    have hc := ((D.corr_partner _ _ hs).2 hp).2
    have h1 := D.labelThree_eq_labelTwo hs (e := sidePair s.2 hij) rfl he
    have h2 := D.labelThree_eq_labelTwo hc (e := sidePair (X.partner s).2 hij) rfl he'
    rw [D.toThree_eq h1, D.toThree_eq h2]
    exact Quot.sound ⟨s.2, i, j, hp, rfl, rfl, rfl⟩
  · simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hg := D.glue_two r r' k l hk hl
    replace he : e.1 = {k.succAbove i, k.succAbove j} := he
    have hl' : D.labelTwo (D.v (.inl r), e) =
        D.labelTwo ((Y.partner (D.v (.inl r), k)).1, e') := by
      simp only [hg] at he' ⊢
      simp only [labelTwo_inl, he, he', Finset.image_insert, Finset.image_singleton,
        succAbove_succAbove_eq _ _ k l hk hl]
    obtain ⟨x, hx⟩ := D.exists_labelThree (D.v (.inl r), e)
    rw [D.toThree_eq hx, D.toThree_eq (hx.trans hl')]

/-- The edge of `X` that corresponds to an edge of `Y`. -/
def edgeThree : Y.Edge → X.Edge :=
  Quot.lift D.toThree fun _ _ h => D.toThree_eq_of_edgeStep h

theorem edgeThree_edge {x : X.Tet × TetEdge} {y : Y.Tet × TetEdge}
    (h : D.labelThree x = D.labelTwo y) : D.edgeThree (Y.edge y.1 y.2) = X.edge x.1 x.2 :=
  D.toThree_eq h

theorem edgeTwo_edgeThree (d : Y.Edge) : D.edgeTwo (D.edgeThree d) = some d := by
  induction d using Quot.ind with
  | _ y =>
    obtain ⟨x, hx⟩ := D.exists_labelThree y
    exact (congrArg D.edgeTwo (D.edgeThree_edge hx)).trans (D.edgeTwo_edge hx.symm)

/-- Corresponding edges of tetrahedra form corresponding edges. -/
theorem edge_eq_edgeThree_iff {x : X.Tet × TetEdge} {d : Y.Edge} :
    X.edge x.1 x.2 = D.edgeThree d ↔
      ∃ y, D.labelTwo y = D.labelThree x ∧ Y.edge y.1 y.2 = d := by
  constructor
  · intro h
    rcases D.exists_labelTwo x with ⟨y, hy⟩ | hx
    · refine ⟨y, hy, Option.some_injective _ ?_⟩
      rw [← D.edgeTwo_edge hy, h, D.edgeTwo_edgeThree]
    · have h1 : D.edgeTwo (X.edge x.1 x.2) = none := dif_neg fun ⟨y, hy⟩ =>
        D.labelTwo_ne y (hy.trans hx)
      rw [h, D.edgeTwo_edgeThree] at h1
      cases h1
  · rintro ⟨y, hy, rfl⟩
    exact (D.edgeThree_edge hy.symm).symm

theorem exists_pivot : ∃ x, D.labelThree x = .inl {D.p, D.q} := by
  have key : ∀ p q r : Fin 5, p < q → (r ≠ p ∧ r ≠ q) →
      ∃ s : TetEdge, s.1.image r.succAbove = {p, q} := by
    decide +kernel
  obtain ⟨s, hs⟩ := key _ _ _ D.pq_lt D.mem_a
  exact ⟨(D.u (.inl ⟨D.a, D.mem_a⟩), s), by simpa using hs⟩

/-- The edge around which the move is made. -/
def pivot : X.Edge :=
  X.edge D.exists_pivot.choose.1 D.exists_pivot.choose.2

theorem edge_eq_pivot_iff {x : X.Tet × TetEdge} :
    X.edge x.1 x.2 = D.pivot ↔ D.labelThree x = .inl {D.p, D.q} := by
  have h0 := D.exists_pivot.choose_spec
  constructor
  · intro h
    refine (D.exists_labelTwo x).resolve_left ?_
    rintro ⟨y, hy⟩
    have h1 : D.edgeTwo D.pivot = none := dif_neg fun ⟨y, hy⟩ => D.labelTwo_ne y (hy.trans h0)
    rw [← h, D.edgeTwo_edge hy] at h1
    cases h1
  · intro h
    exact D.edge_eq_of_labelThree (h.trans h0.symm)

theorem range_edgeThree : Set.range D.edgeThree = {D.pivot}ᶜ := by
  ext d
  obtain ⟨x, rfl⟩ : ∃ x : X.Tet × TetEdge, X.edge x.1 x.2 = d := Quot.exists_rep d
  have h1 : X.edge x.1 x.2 ∈ Set.range D.edgeThree ↔ ∃ y, D.labelTwo y = D.labelThree x := by
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨y, hy, -⟩ := D.edge_eq_edgeThree_iff.1 hd.symm
      exact ⟨y, hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨_, D.edgeThree_edge hy.symm⟩
  rw [h1, Set.mem_compl_iff, Set.mem_singleton_iff, D.edge_eq_pivot_iff]
  constructor
  · rintro ⟨y, hy⟩ h
    exact D.labelTwo_ne y (hy.trans h)
  · exact (D.exists_labelTwo x).resolve_right

theorem isInternalEdge_pivot : X.IsInternalEdge D.pivot := by
  intro t k s hk hs h
  have hx := (D.edge_eq_pivot_iff (x := (t, s))).1 h
  rcases D.corr_or_three (t, k) with ⟨s', hc⟩ | ⟨r, r', k', l, hkr, hl, hr⟩
  · rcases (D.corr_iff _ _).1 hc with ⟨r, c, k', l, hkr, hl, hr, -⟩ | ⟨o, k', hr, -⟩
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hc : c.1 ∈ s.1.image r.1.succAbove := by
        rw [Sum.inl.inj ((D.labelThree_inl r s).symm.trans hx)]
        rcases c.2 with h | h <;> simp [h]
      obtain ⟨m, hm, hmc⟩ := Finset.mem_image.1 hc
      exact hs (Fin.succAbove_right_injective (hmc.trans hkr.symm) ▸ hm)
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp at hx
  · simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hg := D.glue_three r r' k l hkr hl
    rw [hk] at hg
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at hg
    exact Fin.succAbove_ne _ _ (hkr.trans (congrArg Subtype.val hg.1).symm)

/-- A sum over the edges of the tetrahedron that omits `a`, sorted by their points. -/
theorem sum_ite_image (χ : Finset (Fin 5) → Prop) [DecidablePred χ] (a : Fin 5) (w : Fin 3 → ℝ) :
    ∑ s : TetEdge, (if χ (s.1.image a.succAbove) then w s.parameterIndex else 0) =
      ∑ x : Fin 5 × Fin 5 with x.1 < x.2, if χ {x.1, x.2} then fiveAngle a x.1 x.2 w else 0 := by
  have hcount : ∀ (a : Fin 5) (s : TetEdge), ((Finset.univ.filter fun x : Fin 5 × Fin 5 =>
      x.1 < x.2).filter fun x => s.1.image a.succAbove = {x.1, x.2}).card = 1 := by
    decide +kernel
  have h : ∀ x : Fin 5 × Fin 5, (if χ {x.1, x.2} then fiveAngle a x.1 x.2 w else 0) =
      ∑ s : TetEdge, if s.1.image a.succAbove = {x.1, x.2} then
        (if χ (s.1.image a.succAbove) then w s.parameterIndex else 0) else 0 := by
    intro x
    by_cases hx : χ {x.1, x.2}
    · rw [if_pos hx]
      refine Finset.sum_congr rfl fun s _ => ?_
      split
      · rw [if_pos (by simp_all)]
      · rfl
    · rw [if_neg hx]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      split
      · rw [if_neg (by simp_all)]
      · rfl
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by
    rw [← Finset.sum_filter, Finset.sum_const, hcount, one_smul]

theorem sum_labelThree (α : X.Shape) (χ : Finset (Fin 5) ⊕ D.Rest × TetEdge → Prop)
    [DecidablePred χ] : ∑ x : X.Tet × TetEdge,
        (if χ (D.labelThree x) then α.angle x.1 x.2.parameterIndex else 0) =
      (∑ x : Fin 5 × Fin 5 with x.1 < x.2, if χ (.inl {x.1, x.2}) then
        ∑ r, fiveAngle r.1 x.1 x.2 (α.angle (D.u (.inl r))) else 0) +
      ∑ o, ∑ s, if χ (.inr (o, s)) then α.angle (D.u (.inr o)) s.parameterIndex else 0 := by
  rw [Fintype.sum_prod_type, ← D.u.sum_comp, Fintype.sum_sum_type]
  simp only [labelThree_inl, labelThree_inr]
  congr 1
  simp only [sum_ite_image fun P => χ (.inl P)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp

theorem sum_labelTwo (β : Y.Shape) (χ : Finset (Fin 5) ⊕ D.Rest × TetEdge → Prop)
    [DecidablePred χ] : ∑ y : Y.Tet × TetEdge,
        (if χ (D.labelTwo y) then β.angle y.1 y.2.parameterIndex else 0) =
      (∑ x : Fin 5 × Fin 5 with x.1 < x.2, if χ (.inl {x.1, x.2}) then
        ∑ r, fiveAngle r.1 x.1 x.2 (β.angle (D.v (.inl r))) else 0) +
      ∑ o, ∑ s, if χ (.inr (o, s)) then β.angle (D.v (.inr o)) s.parameterIndex else 0 := by
  rw [Fintype.sum_prod_type, ← D.v.sum_comp, Fintype.sum_sum_type]
  simp only [labelTwo_inl, labelTwo_inr]
  congr 1
  simp only [sum_ite_image fun P => χ (.inl P)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp

theorem edgeThree_injective : Function.Injective D.edgeThree := fun d d' hd =>
  Option.some_injective _ ((D.edgeTwo_edgeThree d).symm.trans
    ((congrArg D.edgeTwo hd).trans (D.edgeTwo_edgeThree d')))

/-- The weight of the edge around which the move is made. -/
theorem weight_pivot (α : X.Shape) :
    α.weight D.pivot = ∑ r, fiveAngle r.1 D.p D.q (α.angle (D.u (.inl r))) := by
  classical
  have h1 := D.sum_labelThree α fun z => z = .inl {D.p, D.q}
  simp only [← D.edge_eq_pivot_iff, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero,
    Sum.inl.injEq] at h1
  refine h1.trans ((Finset.sum_eq_single (D.p, D.q) ?_ ?_).trans (if_pos rfl))
  · rintro ⟨i, j⟩ hx hne
    refine if_neg fun he => hne ?_
    have key : ∀ i j p q : Fin 5, i < j → p < q → ({i, j} : Finset (Fin 5)) = {p, q} →
        (i, j) = (p, q) := by
      decide +kernel
    exact key _ _ _ _ (Finset.mem_filter.1 hx).2 D.pq_lt he
  · intro hn
    simp [D.pq_lt] at hn

/-- The other edges keep their weights if the angles have the same sums at them. -/
theorem weight_edgeThree {α : X.Shape} {β : Y.Shape}
    (hang : ∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o)))
    (hedge : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
      ∑ r, fiveAngle r.1 i j (α.angle (D.u (.inl r))) =
        ∑ r, fiveAngle r.1 i j (β.angle (D.v (.inl r)))) (d : Y.Edge) :
    α.weight (D.edgeThree d) = β.weight d := by
  classical
  let χ : Finset (Fin 5) ⊕ D.Rest × TetEdge → Prop := fun z =>
    ∃ y, D.labelTwo y = z ∧ Y.edge y.1 y.2 = d
  have hX : ∀ x : X.Tet × TetEdge, X.edge x.1 x.2 = D.edgeThree d ↔ χ (D.labelThree x) :=
    fun x => D.edge_eq_edgeThree_iff
  have hY : ∀ y : Y.Tet × TetEdge, Y.edge y.1 y.2 = d ↔ χ (D.labelTwo y) := fun y =>
    ⟨fun hy => ⟨y, rfl, hy⟩, fun ⟨y', hy', he⟩ => (D.edge_eq_of_labelTwo hy').symm.trans he⟩
  simp only [Shape.weight, hX, hY]
  rw [D.sum_labelThree α χ, D.sum_labelTwo β χ]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    split
    · next hχ =>
      refine hedge _ _ (Finset.mem_filter.1 hx).2.ne fun he => ?_
      obtain ⟨y, hy, -⟩ := hχ
      exact D.labelTwo_ne y (hy.trans (congrArg _ he))
    · rfl
  · simp only [hang]

end ThreeTwoData

/-- **The edges of a 3-2 move**: the edges of the new triangulation are those of the old one, with
the same weights, except one, which is internal and balanced. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMove.exists_edge {α : X.Shape} {β : Y.Shape}
    {ℓ ℓ' : ℝ} (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    ∃ (e : X.Edge) (f : Y.Edge → X.Edge), X.IsInternalEdge e ∧ α.weight e = 2 * Real.pi ∧
      Function.Injective f ∧ Set.range f = {e}ᶜ ∧ ∀ d, α.weight (f d) = β.weight d := by
  obtain ⟨D, σ, -, -, hang, h2π, hedge, -⟩ := h.exists_data
  exact ⟨D.pivot, D.edgeThree, D.isInternalEdge_pivot, (D.weight_pivot α).trans h2π,
    D.edgeThree_injective, D.range_edgeThree, D.weight_edgeThree hang hedge⟩

end QuantumTeichmuller

end
