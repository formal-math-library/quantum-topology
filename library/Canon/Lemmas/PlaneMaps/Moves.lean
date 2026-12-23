/-
Moves between drawings keep the graph.
-/
import Canon.Lemmas.PlaneMaps.Steps

/-!
# Moves between drawings keep the graph

A drawing to which moves lead from another shows the same graph: names for the edges of one give
names for the edges of the other, with the same vertices.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.CarriesNames`: names for one drawing are names for another.
* `CategoryTheory.PivotalCategoryB.HasNames.exists_of_eqvGen_sphereMove`: moves keep the graph.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

section Layers

variable {a b : List (L × Bool)} {r s : List ((L × Bool) × E)}

/-- Names for one piece. -/
theorem PieceHasNames.hasNames {x : DrawingPiece obj X} {t : NamedVertex obj E ⊕ E}
    (h : PieceHasNames X x r s t) (ha : [] ++ (pieceDom K x ++ []) = a)
    (hb : [] ++ (pieceCod K x ++ []) = b) :
    HasNames K (drawingLayer K [] x [] a b ha hb) r s [t] := by
  have h' : HasNames K (𝟙 (drawingRow K a)) ([] ++ (r ++ [])) ([] ++ (r ++ [])) [] :=
    .id_of_eq (by rw [← ha, ← h.map_dom]; simp)
  have := h'.cons (l := ⟨([], x, []), ha, hb⟩) rfl h rfl
  simp only [List.nil_append, List.append_nil] at this
  exact this

/-- The names of one piece. -/
theorem HasNames.exists_pieceHasNames {x : DrawingPiece obj X} {T : List (NamedVertex obj E ⊕ E)}
    {ha : [] ++ (pieceDom K x ++ []) = a} {hb : [] ++ (pieceCod K x ++ []) = b}
    (h : HasNames K (drawingLayer K [] x [] a b ha hb) r s T) :
    ∃ t, T = [t] ∧ PieceHasNames X x r s t := by
  obtain ⟨P, M, N, Q, T', t, h₁, hP, hx, hQ, rfl, rfl⟩ := HasNames.exists_of_cons (d := 𝟙 _) h
  obtain ⟨rfl, rfl⟩ := h₁.of_nil
  obtain rfl := List.map_eq_nil_iff.1 hP
  obtain rfl := List.map_eq_nil_iff.1 hQ
  exact ⟨t, rfl, by simpa using hx⟩

/-- The names of a lowest point. -/
theorem hasNames_cupRight_iff {x : L} {i : Bool} {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (cupRight K x i) r s T ↔
      ∃ e, r = [] ∧ s = [((x, i), e), ((x, !i), e)] ∧ T = [.inr e] := by
  constructor
  · intro h
    obtain ⟨t, rfl, h'⟩ := HasNames.exists_pieceHasNames h
    cases h' with
    | cup x i e => exact ⟨e, rfl, rfl, rfl⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    exact (PieceHasNames.cup x i e).hasNames _ _

/-- The names of a lowest point. -/
theorem hasNames_cupLeft_iff {x : L} {i : Bool} {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (cupLeft K x i) r s T ↔
      ∃ e, r = [] ∧ s = [((x, !i), e), ((x, i), e)] ∧ T = [.inr e] := by
  constructor
  · intro h
    obtain ⟨t, rfl, h'⟩ := HasNames.exists_pieceHasNames h
    cases h' with
    | cup x i e => exact ⟨e, rfl, by rw [Bool.not_not], rfl⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    have := PieceHasNames.cup (obj := obj) (X := X) x (!i) e
    rw [Bool.not_not] at this
    exact this.hasNames _ _

/-- The names of a highest point. -/
theorem hasNames_capRight_iff {x : L} {i : Bool} {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (capRight K x i) r s T ↔
      ∃ e, r = [((x, i), e), ((x, !i), e)] ∧ s = [] ∧ T = [.inr e] := by
  constructor
  · intro h
    obtain ⟨t, rfl, h'⟩ := HasNames.exists_pieceHasNames h
    cases h' with
    | cap x i e => exact ⟨e, rfl, rfl, rfl⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    exact (PieceHasNames.cap x i e).hasNames _ _

/-- The names of a highest point. -/
theorem hasNames_capLeft_iff {x : L} {i : Bool} {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (capLeft K x i) r s T ↔
      ∃ e, r = [((x, !i), e), ((x, i), e)] ∧ s = [] ∧ T = [.inr e] := by
  constructor
  · intro h
    obtain ⟨t, rfl, h'⟩ := HasNames.exists_pieceHasNames h
    cases h' with
    | cap x i e => exact ⟨e, by rw [Bool.not_not], rfl, rfl⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    have := PieceHasNames.cap (obj := obj) (X := X) x (!i) e
    rw [Bool.not_not] at this
    exact this.hasNames _ _

/-- The names of a vertex. -/
theorem hasNames_vertexLayer_iff {n : List (L × Bool)} {φ : 𝟙_ C ⟶ rowObj (endRow obj n)}
    {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (vertexLayer K n φ) r s T ↔ ∃ v : NamedVertex obj E, r = [] ∧ s = v.1 ∧
      (⟨v.1.map _root_.Prod.fst, v.2⟩ : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) =
        ⟨n, φ⟩ ∧ T = [.inl v] := by
  constructor
  · intro h
    obtain ⟨t, rfl, h'⟩ := HasNames.exists_pieceHasNames h
    generalize hx : (⟨n, φ⟩ : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = x at h' ⊢
    cases h' with
    | vertex v => exact ⟨v, rfl, rfl, rfl, rfl⟩
  · rintro ⟨v, rfl, rfl, hv, rfl⟩
    cases hv
    exact (PieceHasNames.vertex v).hasNames _ _

end Layers

private theorem exists_of_map_eq_singleton {r : List ((L × Bool) × E)} {y : L × Bool}
    (h : r.map _root_.Prod.fst = [y]) : ∃ e, r = [(y, e)] := by
  obtain ⟨⟨z, e⟩, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length h)
  obtain rfl : z = y := by simpa using h
  exact ⟨e, rfl⟩

private theorem append_inj_of_map {P P' Q Q' : List ((L × Bool) × E)} (h : P ++ Q = P' ++ Q')
    (hP : P.map _root_.Prod.fst = P'.map _root_.Prod.fst) : P = P' ∧ Q = Q' :=
  List.append_inj h (by simpa using congrArg List.length hP)

/-- The names of a zigzag. -/
theorem hasNames_zigzag_iff {x : L} {b : Bool} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K ((rightStrands [(x, b)]).map (cupRight K x b) ≫
      (leftStrands [(x, b)]).map (capLeft K x b)) r s T ↔
        ∃ e, r = [((x, b), e)] ∧ s = [((x, b), e)] ∧ T = [.inr e, .inr e] := by
  constructor
  · intro hT
    obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := hT.exists_of_comp
    obtain ⟨Q, r₁, s₁, hQ, rfl, rfl, h₃⟩ := h₁.exists_of_rightStrands
    obtain ⟨P, r₂, s₂, hP, hm, rfl, h₄⟩ := h₂.exists_of_leftStrands
    obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_cupRight_iff.1 h₃
    obtain ⟨e', rfl, rfl, rfl⟩ := hasNames_capLeft_iff.1 h₄
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hP)
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hQ)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and,
      and_true] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨e, rfl, rfl, rfl⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    exact ((hasNames_cupRight_iff.2 ⟨e, rfl, rfl, rfl⟩).rightStrands (Q := [((x, b), e)]) rfl).comp
      ((hasNames_capLeft_iff.2 ⟨e, rfl, rfl, rfl⟩).leftStrands (P := [((x, b), e)]) rfl)

/-- The names of the other zigzag. -/
theorem hasNames_zagzig_iff {x : L} {b : Bool} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K ((leftStrands [(x, b)]).map (cupLeft K x b) ≫
      (rightStrands [(x, b)]).map (capRight K x b)) r s T ↔
        ∃ e, r = [((x, b), e)] ∧ s = [((x, b), e)] ∧ T = [.inr e, .inr e] := by
  constructor
  · intro hT
    obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := hT.exists_of_comp
    obtain ⟨P, r₁, s₁, hP, rfl, rfl, h₃⟩ := h₁.exists_of_leftStrands
    obtain ⟨Q, r₂, s₂, hQ, hm, rfl, h₄⟩ := h₂.exists_of_rightStrands
    obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_cupLeft_iff.1 h₃
    obtain ⟨e', rfl, rfl, rfl⟩ := hasNames_capRight_iff.1 h₄
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hP)
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hQ)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and,
      and_true] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨e, rfl, rfl, rfl⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    exact ((hasNames_cupLeft_iff.2 ⟨e, rfl, rfl, rfl⟩).leftStrands (P := [((x, b), e)]) rfl).comp
      ((hasNames_capRight_iff.2 ⟨e, rfl, rfl, rfl⟩).rightStrands (Q := [((x, b), e)]) rfl)

/-- The names of a vertex with its first edge carried round below it. -/
theorem hasNames_bendVertex_iff {x : L} {b : Bool} {l : List (L × Bool)}
    {φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (bendVertex K x b l φ) r s T ↔ ∃ (e : E) (n : List ((L × Bool) × E))
      (ψ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: n.map _root_.Prod.fst))),
        (⟨(x, b) :: n.map _root_.Prod.fst, ψ⟩ :
          Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = ⟨(x, b) :: l, φ⟩ ∧ r = [] ∧
            s = n ++ [((x, b), e)] ∧
              T = [.inr e, .inl ⟨((x, b), e) :: n, ψ⟩, .inr e] := by
  constructor
  · intro hT
    obtain ⟨m, T₁, T', h₁, h', rfl⟩ := hT.exists_of_comp
    obtain ⟨m', T₂, T₃, h₂, h₃, rfl⟩ := h'.exists_of_comp
    obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_cupLeft_iff.1 h₁
    obtain ⟨P, r₂, s₂, hP, hm, rfl, h₄⟩ := h₂.exists_of_leftStrands
    obtain ⟨Q, r₃, N, hQ, rfl, rfl, h₅⟩ := h₄.exists_of_rightStrands
    obtain ⟨⟨_, ψ⟩, rfl, rfl, hv, rfl⟩ := hasNames_vertexLayer_iff.1 h₅
    obtain ⟨Q', r₄, s₄, hQ', hm', rfl, h₆⟩ := h₃.exists_of_rightStrands
    obtain ⟨e', rfl, rfl, rfl⟩ := hasNames_capLeft_iff.1 h₆
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hP)
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hQ)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨h₇, hm'⟩ := hm'
    obtain rfl : e = e' := by simpa using h₇
    have hN := congrArg Sigma.fst hv
    cases N with
    | nil => cases hN
    | cons p n =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hm'
      exact ⟨e, n, ψ, hv, rfl, rfl, rfl⟩
  · rintro ⟨e, n, ψ, hv, rfl, rfl, rfl⟩
    cases hv
    have h := (hasNames_vertexLayer_iff (K := K)).2 ⟨⟨((x, b), e) :: n, ψ⟩, rfl, rfl, rfl, rfl⟩
    exact (hasNames_cupLeft_iff.2 ⟨e, rfl, rfl, rfl⟩).comp
      (((h.rightStrands (Q := [((x, b), e)]) rfl).leftStrands (P := [((x, !b), e)]) rfl).comp
        ((hasNames_capLeft_iff.2 ⟨e, rfl, rfl, rfl⟩).rightStrands (Q := n ++ [((x, b), e)])
          (by simp)))

/-- The names of a drawing closed on the right. -/
theorem hasNames_closeRight_iff {x : L} {b : Bool}
    {d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (closeRight K x b d) r s T ↔ ∃ (e : E) (T' : List (NamedVertex obj E ⊕ E)),
      HasNames K d [((x, b), e)] [((x, b), e)] T' ∧ r = [] ∧ s = [] ∧
        T = .inr e :: (T' ++ [.inr e]) := by
  constructor
  · intro hT
    obtain ⟨m, T₁, T', h₁, h', rfl⟩ := hT.exists_of_comp
    obtain ⟨m', T₂, T₃, h₂, h₃, rfl⟩ := h'.exists_of_comp
    obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_cupRight_iff.1 h₁
    obtain ⟨e', rfl, rfl, rfl⟩ := hasNames_capRight_iff.1 h₃
    obtain ⟨Q, r₂, s₂, hQ, hm, hm', h₄⟩ := h₂.exists_of_rightStrands
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hQ)
    obtain ⟨rfl, hq⟩ := List.append_inj' (s₁ := [((x, b), e)]) (t₁ := [((x, !b), e)]) hm rfl
    obtain ⟨rfl, hq'⟩ := List.append_inj' (s₁ := [((x, b), e')]) (t₁ := [((x, !b), e')]) hm' rfl
    obtain rfl : e = e' := by
      rw [← hq] at hq'
      simpa using hq'.symm
    exact ⟨e, T₂, h₄, rfl, rfl, rfl⟩
  · rintro ⟨e, T', h, rfl, rfl, rfl⟩
    exact (hasNames_cupRight_iff.2 ⟨e, rfl, rfl, rfl⟩).comp
      ((h.rightStrands (Q := [((x, !b), e)]) rfl).comp
        (hasNames_capRight_iff.2 ⟨e, rfl, rfl, rfl⟩))

/-- The names of a drawing closed on the left. -/
theorem hasNames_closeLeft_iff {x : L} {b : Bool}
    {d : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} :
    HasNames K (closeLeft K x b d) r s T ↔ ∃ (e : E) (T' : List (NamedVertex obj E ⊕ E)),
      HasNames K d [((x, b), e)] [((x, b), e)] T' ∧ r = [] ∧ s = [] ∧
        T = .inr e :: (T' ++ [.inr e]) := by
  constructor
  · intro hT
    obtain ⟨m, T₁, T', h₁, h', rfl⟩ := hT.exists_of_comp
    obtain ⟨m', T₂, T₃, h₂, h₃, rfl⟩ := h'.exists_of_comp
    obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_cupLeft_iff.1 h₁
    obtain ⟨e', rfl, rfl, rfl⟩ := hasNames_capLeft_iff.1 h₃
    obtain ⟨P, r₂, s₂, hP, hm, hm', h₄⟩ := h₂.exists_of_leftStrands
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hP)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨hm', rfl⟩ := hm'
    simp only [Prod.mk.injEq, true_and] at hm'
    subst hm'
    exact ⟨_, T₂, h₄, rfl, rfl, rfl⟩
  · rintro ⟨e, T', h, rfl, rfl, rfl⟩
    exact (hasNames_cupLeft_iff.2 ⟨e, rfl, rfl, rfl⟩).comp
      ((h.leftStrands (P := [((x, !b), e)]) rfl).comp
        (hasNames_capLeft_iff.2 ⟨e, rfl, rfl, rfl⟩))

variable [PivotalCategoryB C]

private theorem forall₂_trans {A : Type*} {R : A → A → Prop}
    (hR : ∀ x y z, R x y → R y z → R x z) : ∀ {l m n : List A}, List.Forall₂ R l m →
      List.Forall₂ R m n → List.Forall₂ R l n
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ h₂, .cons h₁' h₂' => .cons (hR _ _ _ h₁ h₁') (forall₂_trans hR h₂ h₂')

theorem SameVertices.of_perm {V V' : List (NamedVertex obj E)} (h : V.Perm V') :
    SameVertices K V V' :=
  ⟨V', h, List.forall₂_same.2 fun _ _ => .refl _⟩

theorem SameVertices.trans {V V' V'' : List (NamedVertex obj E)} (h : SameVertices K V V')
    (h' : SameVertices K V' V'') : SameVertices K V V'' := by
  obtain ⟨W, h₁, h₂⟩ := h
  obtain ⟨W', h₁', h₂'⟩ := h'
  obtain ⟨U, h₃, h₄⟩ : Relation.Comp List.Perm
      (List.Forall₂ (Relation.EqvGen fun v v' => v' = NamedVertex.turn K v)) W W' := by
    rw [← List.forall₂_comp_perm_eq_perm_comp_forall₂]
    exact ⟨V', h₂, h₁'⟩
  exact ⟨U, h₁.trans h₃, forall₂_trans Relation.EqvGen.trans h₄ h₂'⟩

theorem SameVertices.append {V V' U U' : List (NamedVertex obj E)} (h : SameVertices K V V')
    (h' : SameVertices K U U') : SameVertices K (V ++ U) (V' ++ U') := by
  obtain ⟨W, h₁, h₂⟩ := h
  obtain ⟨W', h₁', h₂'⟩ := h'
  exact ⟨W ++ W', h₁.append h₁', List.rel_append h₂ h₂'⟩

variable (E) in
/-- Names for the edges of `d` are names for the edges of `d'`, and the vertices are the same. -/
def CarriesNames {a b : Drawings K} (d d' : a ⟶ b) : Prop :=
  ∀ ⦃r s : List ((L × Bool) × E)⦄ ⦃T : List (NamedVertex obj E ⊕ E)⦄, HasNames K d r s T →
    ∃ T', HasNames K d' r s T' ∧ SameVertices K (verticesOf T) (verticesOf T')

theorem CarriesNames.refl {a b : Drawings K} (d : a ⟶ b) : CarriesNames E d d :=
  fun _ _ T h => ⟨T, h, .of_perm (.refl _)⟩

theorem CarriesNames.trans {a b : Drawings K} {d d' d'' : a ⟶ b} (h : CarriesNames E d d')
    (h' : CarriesNames E d' d'') : CarriesNames E d d'' := by
  intro r s T hT
  obtain ⟨T', hT', hv⟩ := h hT
  obtain ⟨T'', hT'', hv'⟩ := h' hT'
  exact ⟨T'', hT'', hv.trans hv'⟩

theorem CarriesNames.comp {a b c : Drawings K} {d d' : a ⟶ b} {e e' : b ⟶ c}
    (h : CarriesNames E d d') (h' : CarriesNames E e e') : CarriesNames E (d ≫ e) (d' ≫ e') := by
  intro r s T hT
  obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := hT.exists_of_comp
  obtain ⟨T₁', h₁', hv₁⟩ := h h₁
  obtain ⟨T₂', h₂', hv₂⟩ := h' h₂
  refine ⟨_, h₁'.comp h₂', ?_⟩
  rw [verticesOf_append, verticesOf_append]
  exact hv₁.append hv₂

theorem CarriesNames.leftStrands (p : List (L × Bool)) {a b : Drawings K} {d d' : a ⟶ b}
    (h : CarriesNames E d d') :
    CarriesNames E ((leftStrands p).map d) ((leftStrands p).map d') := by
  intro r s T hT
  obtain ⟨P, r', s', hP, rfl, rfl, h₁⟩ := hT.exists_of_leftStrands
  obtain ⟨T', h₂, hv⟩ := h h₁
  exact ⟨T', h₂.leftStrands hP, hv⟩

theorem CarriesNames.rightStrands (q : List (L × Bool)) {a b : Drawings K} {d d' : a ⟶ b}
    (h : CarriesNames E d d') :
    CarriesNames E ((rightStrands q).map d) ((rightStrands q).map d') := by
  intro r s T hT
  obtain ⟨Q, r', s', hQ, rfl, rfl, h₁⟩ := hT.exists_of_rightStrands
  obtain ⟨T', h₂, hv⟩ := h h₁
  exact ⟨T', h₂.rightStrands hQ, hv⟩

theorem CarriesNames.of_differBy {D D' : drawingRow K [] ⟶ drawingRow K []} {a b : List (L × Bool)}
    {d d' : drawingRow K a ⟶ drawingRow K b} (h : DifferBy K D D' d d') (hd : CarriesNames E d d') :
    CarriesNames E D D' := by
  obtain ⟨p, q, pre, post, rfl, rfl⟩ := h
  exact (CarriesNames.refl pre).comp (((hd.rightStrands q).leftStrands p).comp (.refl post))

section Moves

/-- Two pieces side by side exchange their heights. -/
theorem carriesNames_exchange {a a' c c' : List (L × Bool)} (d : drawingRow K a ⟶ drawingRow K a')
    (e : drawingRow K c ⟶ drawingRow K c') :
    CarriesNames E ((rightStrands c).map d ≫ (leftStrands a').map e)
      ((leftStrands a).map e ≫ (rightStrands c').map d) := by
  intro r s T hT
  obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := hT.exists_of_comp
  obtain ⟨Q, r₁, s₁, hQ, rfl, rfl, h₃⟩ := h₁.exists_of_rightStrands
  obtain ⟨P, r₂, s₂, hP, hm, rfl, h₄⟩ := h₂.exists_of_leftStrands
  obtain ⟨rfl, rfl⟩ := append_inj_of_map hm (h₃.map_eq.2.trans hP.symm)
  refine ⟨_, (h₄.leftStrands h₃.map_eq.1).comp (h₃.rightStrands h₄.map_eq.2), .of_perm ?_⟩
  rw [verticesOf_append, verticesOf_append]
  exact List.perm_append_comm

/-- Two pieces side by side exchange their heights. -/
theorem carriesNames_exchange' {a a' c c' : List (L × Bool)} (d : drawingRow K a ⟶ drawingRow K a')
    (e : drawingRow K c ⟶ drawingRow K c') :
    CarriesNames E ((leftStrands a).map e ≫ (rightStrands c').map d)
      ((rightStrands c).map d ≫ (leftStrands a').map e) := by
  intro r s T hT
  obtain ⟨m, T₁, T₂, h₁, h₂, rfl⟩ := hT.exists_of_comp
  obtain ⟨P, r₁, s₁, hP, rfl, rfl, h₃⟩ := h₁.exists_of_leftStrands
  obtain ⟨Q, r₂, s₂, hQ, hm, rfl, h₄⟩ := h₂.exists_of_rightStrands
  obtain ⟨rfl, rfl⟩ := append_inj_of_map hm (hP.trans h₄.map_eq.1.symm)
  refine ⟨_, (h₄.rightStrands h₃.map_eq.1).comp (h₃.leftStrands h₄.map_eq.2), .of_perm ?_⟩
  rw [verticesOf_append, verticesOf_append]
  exact List.perm_append_comm

omit [PivotalCategoryB C] in
private theorem eq_comp_eqToHom {n m : List (L × Bool)} (h : m = n)
    (φ : 𝟙_ C ⟶ rowObj (endRow obj m)) (ψ : 𝟙_ C ⟶ rowObj (endRow obj n))
    (e : rowObj (endRow obj m) = rowObj (endRow obj n)) :
    ψ = φ ≫ eqToHom e ↔
      (⟨n, ψ⟩ : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = ⟨m, φ⟩ := by
  subst h
  simp

/-- A vertex may be read from another first edge. -/
theorem carriesNames_bendVertex (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    CarriesNames E (bendVertex K x b l φ)
      (vertexLayer K (l ++ [(x, b)]) ((denote K).map (bendVertex K x b l φ))) := by
  intro r s T hT
  obtain ⟨e, n, ψ, hv, rfl, rfl, rfl⟩ := hasNames_bendVertex_iff.1 hT
  cases hv
  refine ⟨_, hasNames_vertexLayer_iff.2
    ⟨NamedVertex.turn K ⟨((x, b), e) :: n, ψ⟩, rfl, rfl, ?_, rfl⟩,
    [⟨((x, b), e) :: n, ψ⟩], .refl _, .cons (.rel _ _ rfl) .nil⟩
  exact (eq_comp_eqToHom List.map_append.symm _ _ _).1 rfl

/-- A vertex may be read from another first edge. -/
theorem carriesNames_bendVertex' (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    CarriesNames E (vertexLayer K (l ++ [(x, b)]) ((denote K).map (bendVertex K x b l φ)))
      (bendVertex K x b l φ) := by
  intro r s T hT
  obtain ⟨⟨N, ψ⟩, rfl, rfl, hv, rfl⟩ := hasNames_vertexLayer_iff.1 hT
  obtain ⟨n, q, rfl, rfl, hq⟩ := List.map_eq_append_iff.1 (congrArg Sigma.fst hv)
  obtain ⟨e, rfl⟩ := exists_of_map_eq_singleton hq
  refine ⟨_, hasNames_bendVertex_iff.2 ⟨e, n, φ, rfl, rfl, rfl, rfl⟩, _, .refl _,
    .cons (.symm _ _ (.rel _ _ ?_)) .nil⟩
  exact congrArg (Sigma.mk _) ((eq_comp_eqToHom List.map_append.symm _ _ _).2 hv)

/-- A move keeps the names and the vertices, in both directions. -/
theorem carriesNames_of_sphereMove {D D' : drawingRow K [] ⟶ drawingRow K []}
    (h : SphereMove K D D') : CarriesNames E D D' ∧ CarriesNames E D' D := by
  have swap : ∀ {a b : List (L × Bool)} {d d' : drawingRow K a ⟶ drawingRow K b},
      DifferBy K D D' d d' → DifferBy K D' D d' d := fun ⟨p, q, pre, post, h, h'⟩ =>
    ⟨p, q, pre, post, h', h⟩
  obtain ⟨a, a', c, c', d, e, h⟩ | ⟨x, b, h⟩ | ⟨x, b, h⟩ | ⟨x, b, l, φ, h⟩ |
    ⟨x, b, d, rfl, rfl⟩ := h
  · exact ⟨.of_differBy h (carriesNames_exchange d e),
      .of_differBy (swap h) (carriesNames_exchange' d e)⟩
  · refine ⟨.of_differBy h ?_, .of_differBy (swap h) ?_⟩
    · intro r s T hT
      obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_zigzag_iff.1 hT
      exact ⟨[], .id_of_eq rfl, .of_perm (.refl _)⟩
    · intro r s T hT
      obtain ⟨rfl, rfl⟩ := hT.of_nil
      obtain ⟨e, rfl⟩ := exists_of_map_eq_singleton hT.map_eq.1
      exact ⟨_, hasNames_zigzag_iff.2 ⟨e, rfl, rfl, rfl⟩, .of_perm (.refl _)⟩
  · refine ⟨.of_differBy h ?_, .of_differBy (swap h) ?_⟩
    · intro r s T hT
      obtain ⟨e, rfl, rfl, rfl⟩ := hasNames_zagzig_iff.1 hT
      exact ⟨[], .id_of_eq rfl, .of_perm (.refl _)⟩
    · intro r s T hT
      obtain ⟨rfl, rfl⟩ := hT.of_nil
      obtain ⟨e, rfl⟩ := exists_of_map_eq_singleton hT.map_eq.1
      exact ⟨_, hasNames_zagzig_iff.2 ⟨e, rfl, rfl, rfl⟩, .of_perm (.refl _)⟩
  · exact ⟨.of_differBy h (carriesNames_bendVertex x b l φ),
      .of_differBy (swap h) (carriesNames_bendVertex' x b l φ)⟩
  · constructor
    · intro r s T hT
      exact ⟨T, hasNames_closeLeft_iff.2 (hasNames_closeRight_iff.1 hT), .of_perm (.refl _)⟩
    · intro r s T hT
      exact ⟨T, hasNames_closeRight_iff.2 (hasNames_closeLeft_iff.1 hT), .of_perm (.refl _)⟩

/-- **Moves between drawings keep the graph**: names for the edges of one drawing give names for
the edges of the other, with the same vertices. -/
theorem HasNames.exists_of_eqvGen_sphereMove {D D' : drawingRow K [] ⟶ drawingRow K []}
    (h : Relation.EqvGen (SphereMove K) D D') {T : List (NamedVertex obj E ⊕ E)}
    (hT : HasNames K D [] [] T) :
    ∃ T', HasNames K D' [] [] T' ∧ SameVertices K (verticesOf T) (verticesOf T') := by
  have key : CarriesNames E D D' ∧ CarriesNames E D' D := by
    clear hT
    induction h with
    | rel _ _ h => exact carriesNames_of_sphereMove h
    | refl _ => exact ⟨.refl _, .refl _⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  exact key.1 hT

end Moves

end CategoryTheory.PivotalCategoryB
