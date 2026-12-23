/-
The faces of the two sides of a 3-2 move.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.FiveSimplex
import Canon.QuantumTeichmuller.LeveledMoves
import Canon.QuantumTeichmuller.PartitionFunction

/-!
# The faces of a 3-2 move

The faces of the side of three tetrahedra are those off the new edge, which correspond to faces
of the other side, and the three inner ones; the side of two tetrahedra has one inner face.

## Main results

* `QuantumTeichmuller.ThreeTwoData`: the combinatorial part of a 3-2 move.
* `QuantumTeichmuller.ThreeTwoData.faceSplit₃`, `QuantumTeichmuller.ThreeTwoData.faceSplit₂`
-/

noncomputable section

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-- Two sides with the same face are equal or glued. -/
theorem eq_or_eq_partner_of_face_eq {s t : X.Tet × Fin 4} (h : X.face s.1 s.2 = X.face t.1 t.2) :
    t = s ∨ t = X.partner s := by
  let F : X.Face → Sym2 (X.Tet × Fin 4) :=
    Quot.lift (fun s => s(s, X.partner s)) fun s s' (hs : X.partner s = s') => by
      rw [← hs, X.partner_involutive, Sym2.eq_swap]
  have hF : s(s, X.partner s) = s(t, X.partner t) := congrArg F h
  rcases Sym2.eq_iff.1 hF with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

/-- Glued sides have the same face. -/
theorem face_partner (s : X.Tet × Fin 4) :
    X.face (X.partner s).1 (X.partner s).2 = X.face s.1 s.2 :=
  (Quot.sound (r := fun u u' : X.Tet × Fin 4 => X.partner u = u') (a := s) rfl).symm

/-- The correspondence of the sides off the new edge, as in
`OrderedTriangulation.Shape.IsThreeTwoMove`. -/
def OuterCorr {Rest : Type} {p q : Fin 5} (u : {r : Fin 5 // r ≠ p ∧ r ≠ q} ⊕ Rest ≃ X.Tet)
    (v : {r : Fin 5 // r = p ∨ r = q} ⊕ Rest ≃ Y.Tet) (s : X.Tet × Fin 4) (s' : Y.Tet × Fin 4) :
    Prop :=
  (∃ (r : {r : Fin 5 // r ≠ p ∧ r ≠ q}) (c : {r : Fin 5 // r = p ∨ r = q})
    (k l : Fin 4), r.1.succAbove k = c.1 ∧ c.1.succAbove l = r.1 ∧
      s = (u (.inl r), k) ∧ s' = (v (.inl c), l)) ∨
    ∃ (o : Rest) (i : Fin 4), s = (u (.inr o), i) ∧ s' = (v (.inr o), i)

/-- The combinatorial part of a 3-2 move from `X` to `Y`: the five points are `p < q` and
`a < a' < a''`. -/
structure ThreeTwoData (X Y : OrderedTriangulation) (B : X.BoundaryFace ≃ Y.BoundaryFace) where
  /-- The index type of the other tetrahedra. -/
  Rest : Type
  /-- The first point omitted by a tetrahedron of `Y`. -/
  p : Fin 5
  /-- The second point omitted by a tetrahedron of `Y`. -/
  q : Fin 5
  /-- The first point omitted by a tetrahedron of `X`. -/
  a : Fin 5
  /-- The second point omitted by a tetrahedron of `X`. -/
  a' : Fin 5
  /-- The third point omitted by a tetrahedron of `X`. -/
  a'' : Fin 5
  /-- The tetrahedra of `X`. -/
  u : {r : Fin 5 // r ≠ p ∧ r ≠ q} ⊕ Rest ≃ X.Tet
  /-- The tetrahedra of `Y`. -/
  v : {r : Fin 5 // r = p ∨ r = q} ⊕ Rest ≃ Y.Tet
  pq_lt : p < q
  a_lt : a < a'
  a'_lt : a' < a''
  mem_iff : ∀ r, (r ≠ p ∧ r ≠ q) ↔ (r = a ∨ r = a' ∨ r = a'')
  sign_rest : ∀ o, Y.sign (v (.inr o)) = X.sign (u (.inr o))
  glue_three : ∀ (r r' : {r : Fin 5 // r ≠ p ∧ r ≠ q}) (k l : Fin 4),
    r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
      X.partner (u (.inl r), k) = (u (.inl r'), l)
  glue_two : ∀ (c c' : {r : Fin 5 // r = p ∨ r = q}) (k l : Fin 4),
    c.1.succAbove k = c'.1 → c'.1.succAbove l = c.1 →
      Y.partner (v (.inl c), k) = (v (.inl c'), l)
  corr_partner : ∀ s s', OuterCorr u v s s' →
    (X.partner s = s → Y.partner s' = s') ∧
      (X.partner s ≠ s → Y.partner s' ≠ s' ∧ OuterCorr u v (X.partner s) (Y.partner s'))
  corr_boundary : ∀ s : X.BoundaryFace, OuterCorr u v s.1 (B s).1

namespace ThreeTwoData

variable {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B)

include D in
theorem finite_rest : Finite D.Rest :=
  Finite.of_injective (fun o => D.u (.inr o)) fun _ _ h => by simpa using h

instance : Fintype D.Rest :=
  haveI := D.finite_rest
  Fintype.ofFinite _

theorem mem_a : D.a ≠ D.p ∧ D.a ≠ D.q := (D.mem_iff D.a).2 (Or.inl rfl)

theorem mem_a' : D.a' ≠ D.p ∧ D.a' ≠ D.q := (D.mem_iff D.a').2 (Or.inr (Or.inl rfl))

theorem mem_a'' : D.a'' ≠ D.p ∧ D.a'' ≠ D.q := (D.mem_iff D.a'').2 (Or.inr (Or.inr rfl))

/-- The correspondence of the sides off the new edge. -/
abbrev Corr : X.Tet × Fin 4 → Y.Tet × Fin 4 → Prop :=
  OuterCorr D.u D.v

theorem corr_iff (s : X.Tet × Fin 4) (s' : Y.Tet × Fin 4) : D.Corr s s' ↔
    ((∃ (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (c : {r : Fin 5 // r = D.p ∨ r = D.q})
      (k l : Fin 4), r.1.succAbove k = c.1 ∧ c.1.succAbove l = r.1 ∧
        s = (D.u (.inl r), k) ∧ s' = (D.v (.inl c), l)) ∨
      ∃ (o : D.Rest) (i : Fin 4), s = (D.u (.inr o), i) ∧ s' = (D.v (.inr o), i)) :=
  Iff.rfl

/-- A point is one of the five. -/
theorem cases_five (r : Fin 5) : r = D.p ∨ r = D.q ∨ r = D.a ∨ r = D.a' ∨ r = D.a'' := by
  by_cases h : r ≠ D.p ∧ r ≠ D.q
  · exact Or.inr (Or.inr ((D.mem_iff r).1 h))
  · tauto

/-- A sum over the five points. -/
theorem sum_five {M : Type*} [AddCommMonoid M] (g : Fin 5 → M) :
    ∑ r, g r = g D.a + g D.a' + g D.a'' + (g D.p + g D.q) := by
  have hu : (Finset.univ : Finset (Fin 5)) = {D.a, D.a', D.a'', D.p, D.q} := by
    ext r
    have := D.cases_five r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    tauto
  have h12 : D.a ≠ D.a' := D.a_lt.ne
  have h13 : D.a ≠ D.a'' := (D.a_lt.trans D.a'_lt).ne
  rw [hu, Finset.sum_insert (by simp [h12, h13, D.mem_a.1, D.mem_a.2]),
    Finset.sum_insert (by simp [D.a'_lt.ne, D.mem_a'.1, D.mem_a'.2]),
    Finset.sum_insert (by simp [D.mem_a''.1, D.mem_a''.2]),
    Finset.sum_pair D.pq_lt.ne, ← add_assoc, ← add_assoc (g D.a + g D.a')]

/-- The correspondence is a partial bijection. -/
theorem corr_unique {s t : X.Tet × Fin 4} {s' t' : Y.Tet × Fin 4} (h : D.Corr s s')
    (h' : D.Corr t t') : s = t ↔ s' = t' := by
  rw [D.corr_iff] at h h'
  rcases h with ⟨r, c, k, l, hk, hl, rfl, rfl⟩ | ⟨o, i, rfl, rfl⟩ <;>
    rcases h' with ⟨r₁, c₁, k₁, l₁, hk₁, hl₁, rfl, rfl⟩ | ⟨o₁, i₁, rfl, rfl⟩
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      obtain rfl : c = c₁ := Subtype.ext (hk.symm.trans hk₁)
      exact ⟨rfl, Fin.succAbove_right_injective (hl.trans hl₁.symm)⟩
    · rintro ⟨rfl, rfl⟩
      obtain rfl : r = r₁ := Subtype.ext (hl.symm.trans hl₁)
      exact ⟨rfl, Fin.succAbove_right_injective (hk.trans hk₁.symm)⟩
  · simp
  · simp
  · simp

/-- Corresponding sides have equal faces on one side if they do on the other. -/
theorem corr_face_eq_iff {s t : X.Tet × Fin 4} {s' t' : Y.Tet × Fin 4} (h : D.Corr s s')
    (h' : D.Corr t t') :
    X.face s.1 s.2 = X.face t.1 t.2 ↔ Y.face s'.1 s'.2 = Y.face t'.1 t'.2 := by
  obtain ⟨h1, h2⟩ := D.corr_partner s s' h
  constructor <;> intro he
  · rcases eq_or_eq_partner_of_face_eq he with rfl | rfl
    · rw [(D.corr_unique h h').1 rfl]
    · by_cases hs : X.partner s = s
      · rw [(D.corr_unique h h').1 hs.symm]
      · rw [← (D.corr_unique (h2 hs).2 h').1 rfl, face_partner]
  · rcases eq_or_eq_partner_of_face_eq he with rfl | rfl
    · rw [(D.corr_unique h h').2 rfl]
    · by_cases hs : X.partner s = s
      · rw [(D.corr_unique h h').2 (h1 hs).symm]
      · rw [← (D.corr_unique (h2 hs).2 h').2 rfl, face_partner]

/-- The faces of `X` off the new edge. -/
abbrev Outer : Type :=
  {f : X.Face // ∃ s s', D.Corr s s' ∧ X.face s.1 s.2 = f}

instance : Fintype D.Outer := Fintype.ofFinite _

/-- The corresponding face of `Y`. -/
def outerTwo (o : D.Outer) : Y.Face :=
  Y.face o.2.choose_spec.choose.1 o.2.choose_spec.choose.2

theorem outerTwo_of_corr {s : X.Tet × Fin 4} {s' : Y.Tet × Fin 4} (h : D.Corr s s') :
    D.outerTwo ⟨X.face s.1 s.2, s, s', h, rfl⟩ = Y.face s'.1 s'.2 := by
  have hspec := (⟨X.face s.1 s.2, s, s', h, rfl⟩ : D.Outer).2.choose_spec.choose_spec
  exact (D.corr_face_eq_iff hspec.1 h).1 hspec.2

/-- The values of `x` and `y` agree on the outer faces. -/
def Agree (x : X.Face → ℝ) (y : Y.Face → ℝ) : Prop :=
  ∀ o : D.Outer, x o.1 = y (D.outerTwo o)

theorem Agree.corr {x : X.Face → ℝ} {y : Y.Face → ℝ} (h : D.Agree x y) {s : X.Tet × Fin 4}
    {s' : Y.Tet × Fin 4} (hs : D.Corr s s') : x (X.face s.1 s.2) = y (Y.face s'.1 s'.2) := by
  rw [← D.outerTwo_of_corr hs]
  exact h ⟨_, s, s', hs, rfl⟩

theorem Agree.boundaryValues {x : X.Face → ℝ} {y : Y.Face → ℝ} (h : D.Agree x y) :
    (fun s => Y.boundaryValues y (B s)) = X.boundaryValues x :=
  funext fun s => (h.corr D (D.corr_boundary s)).symm

theorem Agree.rest {x : X.Face → ℝ} {y : Y.Face → ℝ} (h : D.Agree x y) (o : D.Rest) (i : Fin 4) :
    x (X.face (D.u (.inr o)) i) = y (Y.face (D.v (.inr o)) i) :=
  h.corr D ((D.corr_iff _ _).2 (Or.inr ⟨o, i, rfl, rfl⟩))

/-- The values of the faces of the five-point configuration that lie in `X`. -/
def valueThree (x : X.Face → ℝ) (r s : Fin 5) : ℝ :=
  if h : r ≠ D.p ∧ r ≠ D.q then x (X.face (D.u (.inl ⟨r, h⟩)) (sidePos r s))
  else if h' : s ≠ D.p ∧ s ≠ D.q then x (X.face (D.u (.inl ⟨s, h'⟩)) (sidePos s r))
  else 0

/-- The values of the faces of the five-point configuration that lie in `Y`. -/
def valueTwo (y : Y.Face → ℝ) (r s : Fin 5) : ℝ :=
  if h : r = D.p ∨ r = D.q then y (Y.face (D.v (.inl ⟨r, h⟩)) (sidePos r s))
  else if h' : s = D.p ∨ s = D.q then y (Y.face (D.v (.inl ⟨s, h'⟩)) (sidePos s r))
  else 0

theorem valueThree_of_mem (x : X.Face → ℝ) {r : Fin 5} (h : r ≠ D.p ∧ r ≠ D.q) (s : Fin 5) :
    D.valueThree x r s = x (X.face (D.u (.inl ⟨r, h⟩)) (sidePos r s)) :=
  dif_pos h

theorem valueTwo_of_mem (y : Y.Face → ℝ) {r : Fin 5} (h : r = D.p ∨ r = D.q) (s : Fin 5) :
    D.valueTwo y r s = y (Y.face (D.v (.inl ⟨r, h⟩)) (sidePos r s)) :=
  dif_pos h

theorem valueThree_symm (x : X.Face → ℝ) (r s : Fin 5) :
    D.valueThree x r s = D.valueThree x s r := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  by_cases h : r ≠ D.p ∧ r ≠ D.q <;> by_cases h' : s ≠ D.p ∧ s ≠ D.q
  · rw [D.valueThree_of_mem x h, D.valueThree_of_mem x h']
    have hp := D.glue_three ⟨r, h⟩ ⟨s, h'⟩ _ _ (succAbove_sidePos hrs)
      (succAbove_sidePos hrs.symm)
    exact congrArg x (Quot.sound hp)
  · rw [D.valueThree_of_mem x h, valueThree, dif_neg h', dif_pos h]
  · rw [D.valueThree_of_mem x h', valueThree, dif_neg h, dif_pos h']
  · rw [valueThree, dif_neg h, dif_neg h', valueThree, dif_neg h', dif_neg h]

theorem valueTwo_symm (y : Y.Face → ℝ) (r s : Fin 5) :
    D.valueTwo y r s = D.valueTwo y s r := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  by_cases h : r = D.p ∨ r = D.q <;> by_cases h' : s = D.p ∨ s = D.q
  · rw [D.valueTwo_of_mem y h, D.valueTwo_of_mem y h']
    have hp := D.glue_two ⟨r, h⟩ ⟨s, h'⟩ _ _ (succAbove_sidePos hrs)
      (succAbove_sidePos hrs.symm)
    exact congrArg y (Quot.sound hp)
  · rw [D.valueTwo_of_mem y h, valueTwo, dif_neg h', dif_pos h]
  · rw [D.valueTwo_of_mem y h', valueTwo, dif_neg h, dif_pos h']
  · rw [valueTwo, dif_neg h, dif_neg h', valueTwo, dif_neg h', dif_neg h]

theorem corr_side {r s : Fin 5} (hr : r ≠ D.p ∧ r ≠ D.q) (hs : s = D.p ∨ s = D.q) :
    D.Corr (D.u (.inl ⟨r, hr⟩), sidePos r s) (D.v (.inl ⟨s, hs⟩), sidePos s r) :=
  have hne : r ≠ s := by rintro rfl; tauto
  (D.corr_iff _ _).2 (Or.inl ⟨⟨r, hr⟩, ⟨s, hs⟩, _, _, succAbove_sidePos hne,
    succAbove_sidePos hne.symm, rfl, rfl⟩)

theorem Agree.value {x : X.Face → ℝ} {y : Y.Face → ℝ} (h : D.Agree x y) {r s : Fin 5}
    (hr : r ≠ D.p ∧ r ≠ D.q) (hs : s = D.p ∨ s = D.q) :
    D.valueThree x r s = D.valueTwo y r s := by
  rw [D.valueThree_of_mem x hr, D.valueTwo_symm y r s, D.valueTwo_of_mem y hs]
  exact h.corr D (D.corr_side hr hs)

/-- The values on all faces of the five-point configuration. -/
def value (x : X.Face → ℝ) (y : Y.Face → ℝ) (r s : Fin 5) : ℝ :=
  if r ≠ D.p ∧ r ≠ D.q then D.valueThree x r s else D.valueTwo y r s

theorem Agree.value_symm {x : X.Face → ℝ} {y : Y.Face → ℝ} (h : D.Agree x y) (r s : Fin 5) :
    D.value x y r s = D.value x y s r := by
  by_cases hr : r ≠ D.p ∧ r ≠ D.q <;> by_cases hs : s ≠ D.p ∧ s ≠ D.q
  · rw [ThreeTwoData.value, if_pos hr, ThreeTwoData.value, if_pos hs, D.valueThree_symm]
  · rw [ThreeTwoData.value, if_pos hr, ThreeTwoData.value, if_neg hs,
      h.value D hr (by tauto), D.valueTwo_symm]
  · rw [ThreeTwoData.value, if_neg hr, ThreeTwoData.value, if_pos hs,
      h.value D hs (by tauto), D.valueTwo_symm]
  · rw [ThreeTwoData.value, if_neg hr, ThreeTwoData.value, if_neg hs, D.valueTwo_symm]

theorem faceForms_three (x : X.Face → ℝ) {r : Fin 5} (h : r ≠ D.p ∧ r ≠ D.q) :
    X.faceForms x (D.u (.inl ⟨r, h⟩)) = fiveForm r (D.valueThree x) := by
  simp only [fiveForm, D.valueThree_of_mem x h, sidePos_succAbove]
  rfl

theorem faceForms_two (y : Y.Face → ℝ) {r : Fin 5} (h : r = D.p ∨ r = D.q) :
    Y.faceForms y (D.v (.inl ⟨r, h⟩)) = fiveForm r (D.valueTwo y) := by
  simp only [fiveForm, D.valueTwo_of_mem y h, sidePos_succAbove]
  rfl

theorem faceForms_rest {x : X.Face → ℝ} {y : Y.Face → ℝ} (h : D.Agree x y) (o : D.Rest) :
    Y.faceForms y (D.v (.inr o)) = X.faceForms x (D.u (.inr o)) := by
  change y (Y.face _ 0) - y (Y.face _ 1) + y (Y.face _ 2) = _
  rw [← h.rest D, ← h.rest D, ← h.rest D]
  rfl

theorem fiveForm_value_three (x : X.Face → ℝ) (y : Y.Face → ℝ) {r : Fin 5}
    (h : r ≠ D.p ∧ r ≠ D.q) : fiveForm r (D.value x y) = fiveForm r (D.valueThree x) := by
  simp only [fiveForm, ThreeTwoData.value, if_pos h]

theorem fiveForm_value_two (x : X.Face → ℝ) (y : Y.Face → ℝ) {r : Fin 5}
    (h : r = D.p ∨ r = D.q) : fiveForm r (D.value x y) = fiveForm r (D.valueTwo y) := by
  simp only [fiveForm, ThreeTwoData.value, if_neg (show ¬(r ≠ D.p ∧ r ≠ D.q) by tauto)]

/-- The combination of the forms of the three tetrahedra free of the inner faces. -/
def outerForm (x : X.Face → ℝ) : ℝ :=
  (fiveSign D.a : ℝ) * fiveForm D.a (D.valueThree x) +
    (fiveSign D.a' : ℝ) * fiveForm D.a' (D.valueThree x) +
    (fiveSign D.a'' : ℝ) * fiveForm D.a'' (D.valueThree x)

theorem Agree.outerForm_eq {x : X.Face → ℝ} {y : Y.Face → ℝ} (h : D.Agree x y) :
    D.outerForm x = -((fiveSign D.p : ℝ) * fiveForm D.p (D.valueTwo y) +
      (fiveSign D.q : ℝ) * fiveForm D.q (D.valueTwo y)) := by
  have h0 := sum_fiveForm_eq_zero (h.value_symm D)
  rw [D.sum_five, D.fiveForm_value_three x y D.mem_a, D.fiveForm_value_three x y D.mem_a',
    D.fiveForm_value_three x y D.mem_a'', D.fiveForm_value_two x y (Or.inl rfl),
    D.fiveForm_value_two x y (Or.inr rfl)] at h0
  rw [outerForm]
  linarith

/-- The face of `X` common to the tetrahedra omitting `r` and `s`. -/
def innerThree (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (s : Fin 5) : X.Face :=
  X.face (D.u (.inl r)) (sidePos r.1 s)

theorem innerThree_not_outer {r s : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}} (h : r.1 ≠ s.1) :
    ¬∃ t t', D.Corr t t' ∧ X.face t.1 t.2 = D.innerThree r s := by
  rintro ⟨t, t', ht, he⟩
  have hs : ∀ (r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (k : Fin 4) w,
      (r'.1.succAbove k ≠ D.p ∧ r'.1.succAbove k ≠ D.q) → ¬D.Corr (D.u (.inl r'), k) w := by
    intro r' k w hk hc
    rcases (D.corr_iff _ _).1 hc with ⟨r₁, c, k₁, l, hk₁, -, e, -⟩ | ⟨o, i, e, -⟩
    · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases c.2 with hc' | hc'
      · exact hk.1 (hk₁.trans hc')
      · exact hk.2 (hk₁.trans hc')
    · simp at e
  rcases eq_or_eq_partner_of_face_eq
    (s := (D.u (.inl r), sidePos r.1 s.1)) (t := t) he.symm with rfl | rfl
  · exact hs r _ _ (by rw [succAbove_sidePos h]; exact s.2) ht
  · rw [D.glue_three r s _ _ (succAbove_sidePos h) (succAbove_sidePos h.symm)] at ht
    exact hs s _ _ (by rw [succAbove_sidePos h.symm]; exact r.2) ht

theorem innerThree_eq_iff {r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}} {s s' : Fin 5}
    (hs : s ≠ D.p ∧ s ≠ D.q) (h : r.1 ≠ s) (h' : r'.1 ≠ s')
    (he : D.innerThree r s = D.innerThree r' s') :
    (r'.1 = r.1 ∧ s' = s) ∨ (r'.1 = s ∧ s' = r.1) := by
  rcases eq_or_eq_partner_of_face_eq (s := (D.u (.inl r), sidePos r.1 s))
    (t := (D.u (.inl r'), sidePos r'.1 s')) he with e | e
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact Or.inl ⟨rfl, by rw [← succAbove_sidePos h', e, succAbove_sidePos h]⟩
  · rw [D.glue_three r ⟨s, hs⟩ _ (sidePos s r.1) (succAbove_sidePos h)
      (succAbove_sidePos h.symm)] at e
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact Or.inr ⟨rfl, by rw [← succAbove_sidePos h', e, succAbove_sidePos h.symm]⟩

/-- The inner coordinates of `X`: the free one `a'a''` and the pivots `aa'`, `aa''`. -/
def splitThree : (D.Outer ⊕ Fin 1) ⊕ Fin 2 → X.Face :=
  Sum.elim (Sum.elim Subtype.val fun _ => D.innerThree ⟨D.a', D.mem_a'⟩ D.a'')
    ![D.innerThree ⟨D.a, D.mem_a⟩ D.a', D.innerThree ⟨D.a, D.mem_a⟩ D.a'']

theorem splitThree_bijective : Function.Bijective D.splitThree := by
  have h12 : D.a ≠ D.a' := D.a_lt.ne
  have h13 : D.a ≠ D.a'' := (D.a_lt.trans D.a'_lt).ne
  have h23 : D.a' ≠ D.a'' := D.a'_lt.ne
  have hno : ∀ (o : D.Outer) (r s : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}), r.1 ≠ s.1 →
      o.1 ≠ D.innerThree r s := fun o r s h e => D.innerThree_not_outer h (e ▸ o.2)
  have e1 : D.innerThree ⟨D.a', D.mem_a'⟩ D.a'' ≠ D.innerThree ⟨D.a, D.mem_a⟩ D.a' := fun e => by
    rcases D.innerThree_eq_iff D.mem_a'' h23 h12 e with h | h
    exacts [h12 h.1, h13 h.1]
  have e2 : D.innerThree ⟨D.a', D.mem_a'⟩ D.a'' ≠ D.innerThree ⟨D.a, D.mem_a⟩ D.a'' := fun e => by
    rcases D.innerThree_eq_iff D.mem_a'' h23 h13 e with h | h
    exacts [h12 h.1, h13 h.1]
  have e3 : D.innerThree ⟨D.a, D.mem_a⟩ D.a' ≠ D.innerThree ⟨D.a, D.mem_a⟩ D.a'' := fun e => by
    rcases D.innerThree_eq_iff D.mem_a' h12 h13 e with h | h
    exacts [h23 h.2.symm, h12 h.1]
  constructor
  · rintro ((o | j) | k) ((o₁ | j₁) | k₁) h
    · rw [show o = o₁ from Subtype.ext h]
    · exact absurd h (hno o ⟨D.a', D.mem_a'⟩ ⟨D.a'', D.mem_a''⟩ h23)
    · fin_cases k₁
      · exact absurd h (hno o ⟨D.a, D.mem_a⟩ ⟨D.a', D.mem_a'⟩ h12)
      · exact absurd h (hno o ⟨D.a, D.mem_a⟩ ⟨D.a'', D.mem_a''⟩ h13)
    · exact absurd h.symm (hno o₁ ⟨D.a', D.mem_a'⟩ ⟨D.a'', D.mem_a''⟩ h23)
    · rw [Subsingleton.elim j j₁]
    · fin_cases k₁
      exacts [absurd h e1, absurd h e2]
    · fin_cases k
      · exact absurd h.symm (hno o₁ ⟨D.a, D.mem_a⟩ ⟨D.a', D.mem_a'⟩ h12)
      · exact absurd h.symm (hno o₁ ⟨D.a, D.mem_a⟩ ⟨D.a'', D.mem_a''⟩ h13)
    · fin_cases k
      exacts [absurd h.symm e1, absurd h.symm e2]
    · fin_cases k <;> fin_cases k₁
      exacts [rfl, absurd h e3, absurd h.symm e3, rfl]
  · intro f
    obtain ⟨⟨t, k⟩, rfl⟩ := Quot.exists_rep f
    obtain ⟨t, rfl⟩ := D.u.surjective t
    rcases t with ⟨r, hr⟩ | o
    · have hne : r ≠ r.succAbove k := (Fin.succAbove_ne r k).symm
      by_cases hc : r.succAbove k = D.p ∨ r.succAbove k = D.q
      · have := D.corr_side hr hc
        rw [sidePos_succAbove] at this
        exact ⟨.inl (.inl ⟨_, _, _, this, rfl⟩), rfl⟩
      · have hs : r.succAbove k ≠ D.p ∧ r.succAbove k ≠ D.q := by tauto
        have key : D.innerThree ⟨r, hr⟩ (r.succAbove k) =
            D.innerThree ⟨r.succAbove k, hs⟩ r :=
          Quot.sound (D.glue_three ⟨r, hr⟩ ⟨r.succAbove k, hs⟩ _ _
            (succAbove_sidePos hne) (succAbove_sidePos hne.symm))
        have hk : D.innerThree ⟨r, hr⟩ (r.succAbove k) = Quot.mk _ (D.u (.inl ⟨r, hr⟩), k) := by
          simp only [innerThree, sidePos_succAbove]
          rfl
        have hr' := (D.mem_iff r).1 hr
        have hs' := (D.mem_iff _).1 hs
        rw [← hk]
        generalize r.succAbove k = s at *
        rcases hr' with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hne
          | exact ⟨.inr 0, rfl⟩
          | exact ⟨.inr 1, rfl⟩
          | exact ⟨.inl (.inr 0), rfl⟩
          | exact ⟨.inr 0, key.symm⟩
          | exact ⟨.inr 1, key.symm⟩
          | exact ⟨.inl (.inr 0), key.symm⟩
    · exact ⟨.inl (.inl ⟨_, _, _, (D.corr_iff _ _).2 (Or.inr ⟨o, k, rfl, rfl⟩), rfl⟩), rfl⟩

/-- The faces of `X`. -/
def faceSplit₃ : (D.Outer ⊕ Fin 1) ⊕ Fin 2 ≃ X.Face :=
  Equiv.ofBijective _ D.splitThree_bijective

/-- The coordinates of `Y`: the outer faces and the inner one. -/
def splitTwo : (D.Outer ⊕ Fin 0) ⊕ Fin 1 → Y.Face :=
  Sum.elim (Sum.elim D.outerTwo Fin.elim0)
    fun _ => Y.face (D.v (.inl ⟨D.q, Or.inr rfl⟩)) (sidePos D.q D.p)

theorem splitTwo_bijective : Function.Bijective D.splitTwo := by
  have hne : D.q ≠ D.p := D.pq_lt.ne'
  have hno : ∀ o : D.Outer, D.outerTwo o ≠
      Y.face (D.v (.inl ⟨D.q, Or.inr rfl⟩)) (sidePos D.q D.p) := by
    rintro ⟨f, s, s', hs, rfl⟩ e
    rw [D.outerTwo_of_corr hs] at e
    have hin : ∀ (c c' : {r : Fin 5 // r = D.p ∨ r = D.q}) w, c.1 ≠ c'.1 →
        ¬D.Corr w (D.v (.inl c), sidePos c.1 c'.1) := by
      intro c c' w hcc hc
      rcases (D.corr_iff _ _).1 hc with ⟨r₁, c₁, k₁, l, -, hl, -, e'⟩ | ⟨o, i, -, e'⟩
      · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        rw [succAbove_sidePos hcc] at hl
        rcases c'.2 with h | h
        · exact r₁.2.1 (hl.symm.trans h)
        · exact r₁.2.2 (hl.symm.trans h)
      · simp at e'
    rcases eq_or_eq_partner_of_face_eq
      (s := (D.v (.inl ⟨D.q, Or.inr rfl⟩), sidePos D.q D.p)) (t := s') e.symm with rfl | rfl
    · exact hin ⟨D.q, Or.inr rfl⟩ ⟨D.p, Or.inl rfl⟩ _ hne hs
    · rw [D.glue_two ⟨D.q, Or.inr rfl⟩ ⟨D.p, Or.inl rfl⟩ _ _ (succAbove_sidePos hne)
        (succAbove_sidePos hne.symm)] at hs
      exact hin ⟨D.p, Or.inl rfl⟩ ⟨D.q, Or.inr rfl⟩ _ hne.symm hs
  constructor
  · rintro ((o | j) | k) ((o₁ | j₁) | k₁) h
    · obtain ⟨f, s, s', hs, rfl⟩ := o
      obtain ⟨f₁, t, t', ht, rfl⟩ := o₁
      change D.outerTwo _ = D.outerTwo _ at h
      rw [D.outerTwo_of_corr hs, D.outerTwo_of_corr ht] at h
      exact congrArg (fun o : D.Outer => (Sum.inl (Sum.inl o) : (D.Outer ⊕ Fin 0) ⊕ Fin 1))
        (Subtype.ext ((D.corr_face_eq_iff hs ht).2 h))
    · exact j₁.elim0
    · exact absurd h (hno o)
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · exact absurd h.symm (hno o₁)
    · exact j₁.elim0
    · rw [Subsingleton.elim k k₁]
  · intro f
    obtain ⟨⟨t, k⟩, rfl⟩ := Quot.exists_rep f
    obtain ⟨t, rfl⟩ := D.v.surjective t
    rcases t with ⟨c, hc⟩ | o
    · by_cases hr : c.succAbove k ≠ D.p ∧ c.succAbove k ≠ D.q
      · have := D.corr_side hr hc
        rw [sidePos_succAbove] at this
        refine ⟨.inl (.inl ⟨_, _, _, this, rfl⟩), ?_⟩
        exact D.outerTwo_of_corr this
      · refine ⟨.inr 0, ?_⟩
        have hk : sidePos c (c.succAbove k) = k := sidePos_succAbove c k
        have hne' := Fin.succAbove_ne c k
        rcases hc with rfl | rfl
        · have hq : D.p.succAbove k = D.q := by tauto
          rw [hq] at hk
          subst hk
          have e := D.glue_two ⟨D.p, Or.inl rfl⟩ ⟨D.q, Or.inr rfl⟩ _ _
            (succAbove_sidePos hne.symm) (succAbove_sidePos hne)
          exact (Quot.sound (r := fun w w' => Y.partner w = w') e).symm
        · have hp : D.q.succAbove k = D.p := by tauto
          rw [hp] at hk
          subst hk
          rfl
    · refine ⟨.inl (.inl ⟨_, _, _, (D.corr_iff _ _).2 (Or.inr ⟨o, k, rfl, rfl⟩), rfl⟩), ?_⟩
      exact D.outerTwo_of_corr ((D.corr_iff _ _).2 (Or.inr ⟨o, k, rfl, rfl⟩))

/-- The faces of `Y`. -/
def faceSplit₂ : (D.Outer ⊕ Fin 0) ⊕ Fin 1 ≃ Y.Face :=
  Equiv.ofBijective _ D.splitTwo_bijective

end ThreeTwoData

end QuantumTeichmuller

end
