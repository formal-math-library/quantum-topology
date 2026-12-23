/-
Names for the edges of a drawing, layer by layer.
-/
import Canon.Lemmas.PlaneMaps.Rename

/-!
# Names for the edges of a part of a drawing

Names for the edges of a drawing are names for the edges of its layers that agree on the rows. So a
drawing made of two parts, one above the other, has names when both parts have, and strands beside a
drawing have one name each.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.PieceHasNames`: a piece with names for its ends.
* `CategoryTheory.PivotalCategoryB.HasNames.comp`,
  `CategoryTheory.PivotalCategoryB.HasNames.exists_of_comp`: the names of one drawing above another.
* `CategoryTheory.PivotalCategoryB.HasNames.leftStrands`,
  `CategoryTheory.PivotalCategoryB.HasNames.exists_of_leftStrands`: the names of a drawing with
  strands on its left, and likewise on its right.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

variable (X) in
/-- A piece with names for its ends: first those below, then those above. -/
inductive PieceHasNames : DrawingPiece obj X → List ((L × Bool) × E) → List ((L × Bool) × E) →
    NamedVertex obj E ⊕ E → Prop
  /-- A vertex. -/
  | vertex (v : NamedVertex obj E) :
      PieceHasNames (.inl ⟨v.1.map _root_.Prod.fst, v.2⟩) [] v.1 (.inl v)
  /-- A lowest point. -/
  | cup (x : L) (i : Bool) (e : E) :
      PieceHasNames (.inr (.inl (x, i, false))) [] [((x, i), e), ((x, !i), e)] (.inr e)
  /-- A highest point. -/
  | cap (x : L) (i : Bool) (e : E) :
      PieceHasNames (.inr (.inl (x, i, true))) [((x, i), e), ((x, !i), e)] [] (.inr e)

/-- The ends below a piece with names. -/
theorem PieceHasNames.map_dom {x : DrawingPiece obj X} {M N : List ((L × Bool) × E)}
    {t : NamedVertex obj E ⊕ E} (h : PieceHasNames X x M N t) :
    M.map _root_.Prod.fst = pieceDom K x := by
  cases h <;> rfl

/-- Names for a drawing with one layer more. -/
theorem HasNames.cons {a b c : Drawings K} {d : a ⟶ b} {r P M N Q : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r (P ++ (M ++ Q)) T)
    {l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c} {t : NamedVertex obj E ⊕ E}
    (hP : P.map _root_.Prod.fst = l.1.1) (hx : PieceHasNames X l.1.2.1 M N t)
    (hQ : Q.map _root_.Prod.fst = l.1.2.2) :
    HasNames K (Quiver.Path.cons d l) r (P ++ (N ++ Q)) (T ++ [t]) := by
  obtain ⟨⟨p, x, q⟩, ha, hb⟩ := l
  cases hx with
  | vertex v => exact HasNames.vertex_of_eq h hP hQ rfl ha hb
  | cup x i e => exact HasNames.cup_of_eq h hP hQ x i e ha hb
  | cap x i e => exact HasNames.cap_of_eq h hP hQ ha hb

/-- Names for a drawing without layers. -/
theorem HasNames.of_nil {a : Drawings K} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K (𝟙 a) r s T) : s = r ∧ T = [] := by
  let m : ∀ {b : Drawings K} (f : a ⟶ b), List ((L × Bool) × E) → List ((L × Bool) × E) →
      List (NamedVertex obj E ⊕ E) → Prop := fun {b} f r s T =>
    match b, f with
    | _, .nil => s = r ∧ T = []
    | _, .cons d l => True
  have key : ∀ {b : Drawings K} {f : a ⟶ b} {r s T}, HasNames K f r s T → m f r s T := by
    intro b f r s T h
    cases h with
    | id r => exact ⟨rfl, rfl⟩
    | vertex p q v ha hb h => trivial
    | cup p q x i e ha hb h => trivial
    | cap p q x i e ha hb h => trivial
  exact key h

/-- Names for a drawing with at least one layer. -/
theorem HasNames.exists_of_cons {a b c : Drawings K} {d : a ⟶ b}
    {l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K (Quiver.Path.cons d l) r s T) :
    ∃ P M N Q T' t, HasNames K d r (P ++ (M ++ Q)) T' ∧ P.map _root_.Prod.fst = l.1.1 ∧
      PieceHasNames X l.1.2.1 M N t ∧ Q.map _root_.Prod.fst = l.1.2.2 ∧ s = P ++ (N ++ Q) ∧
        T = T' ++ [t] := by
  let m : ∀ {b : Drawings K} (f : a ⟶ b), List ((L × Bool) × E) → List ((L × Bool) × E) →
      List (NamedVertex obj E ⊕ E) → Prop := fun {b} f r s T =>
    match b, f with
    | _, .nil => True
    | _, .cons d l => ∃ P M N Q T' t, HasNames K d r (P ++ (M ++ Q)) T' ∧
        P.map _root_.Prod.fst = l.1.1 ∧ PieceHasNames X l.1.2.1 M N t ∧
          Q.map _root_.Prod.fst = l.1.2.2 ∧ s = P ++ (N ++ Q) ∧ T = T' ++ [t]
  have key : ∀ {b : Drawings K} {f : a ⟶ b} {r s T}, HasNames K f r s T → m f r s T := by
    intro b f r s T h
    cases h with
    | id r => trivial
    | vertex p q v ha hb h => exact ⟨p, [], v.1, q, _, _, h, rfl, .vertex v, rfl, rfl, rfl⟩
    | cup p q x i e ha hb h => exact ⟨p, [], _, q, _, _, h, rfl, .cup x i e, rfl, rfl, rfl⟩
    | cap p q x i e ha hb h => exact ⟨p, _, [], q, _, _, h, rfl, .cap x i e, rfl, rfl, rfl⟩
  exact key h

/-- The named ends of a drawing are the ends of its rows. -/
theorem HasNames.map_eq {a b : Drawings K} {d : a ⟶ b} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r s T) :
    r.map _root_.Prod.fst = a ∧ s.map _root_.Prod.fst = b := by
  induction h with
  | id r => exact ⟨rfl, rfl⟩
  | vertex p q v ha hb h ih => exact ⟨ih.1, by simpa [pieceCod, drawingRow] using hb⟩
  | cup p q x i e ha hb h ih => exact ⟨ih.1, by simpa [pieceCod, drawingRow] using hb⟩
  | cap p q x i e ha hb h ih => exact ⟨ih.1, by simpa [pieceCod, drawingRow] using hb⟩

/-- **Names for one drawing above another.** -/
theorem HasNames.comp {a b : Drawings K} {d : a ⟶ b} {r m : List ((L × Bool) × E)}
    {T₁ : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r m T₁) : ∀ {c : Drawings K} {e : b ⟶ c}
      {s : List ((L × Bool) × E)} {T₂ : List (NamedVertex obj E ⊕ E)}, HasNames K e m s T₂ →
        HasNames K (d ≫ e) r s (T₁ ++ T₂)
  | _, .nil, s, T₂, h' => by
    obtain ⟨rfl, rfl⟩ := h'.of_nil
    rw [List.append_nil]
    exact h
  | _, .cons e l, s, T₂, h' => by
    obtain ⟨P, M, N, Q, T', t, h₁, hP, hx, hQ, rfl, rfl⟩ := h'.exists_of_cons
    rw [← List.append_assoc T₁]
    exact (h.comp h₁).cons hP hx hQ

/-- **The names of one drawing above another.** -/
theorem HasNames.exists_of_comp {a b : Drawings K} {d : a ⟶ b} {r : List ((L × Bool) × E)} :
    ∀ {c : Drawings K} {e : b ⟶ c} {s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)},
      HasNames K (d ≫ e) r s T →
        ∃ m T₁ T₂, HasNames K d r m T₁ ∧ HasNames K e m s T₂ ∧ T = T₁ ++ T₂
  | _, .nil, s, T, h => ⟨s, T, [], h, .id_of_eq h.map_eq.2, (List.append_nil T).symm⟩
  | _, .cons e l, s, T, h => by
    obtain ⟨P, M, N, Q, T', t, h₁, hP, hx, hQ, rfl, rfl⟩ := HasNames.exists_of_cons (d := d ≫ e) h
    obtain ⟨m, T₁, T₂, h₂, h₃, rfl⟩ := h₁.exists_of_comp
    exact ⟨m, T₁, T₂ ++ [t], h₂, h₃.cons hP hx hQ, List.append_assoc _ _ _⟩

/-- **Names for a drawing with strands on its left.** -/
theorem HasNames.leftStrands {a : Drawings K} {P r : List ((L × Bool) × E)}
    {p : List (L × Bool)} (hp : P.map _root_.Prod.fst = p) : ∀ {b : Drawings K} {d : a ⟶ b}
      {s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}, HasNames K d r s T →
        HasNames K ((leftStrands p).map d) (P ++ r) (P ++ s) T
  | _, .nil, s, T, h => by
    obtain ⟨rfl, rfl⟩ := h.of_nil
    exact .id_of_eq ((List.map_append).trans (congrArg₂ _ hp h.map_eq.1))
  | _, .cons d l, s, T, h => by
    obtain ⟨P', M, N, Q, T', t, h₁, hP, hx, hQ, rfl, rfl⟩ := h.exists_of_cons
    have := h₁.leftStrands hp
    rw [← List.append_assoc] at this ⊢
    exact this.cons (l := leftStrandsHom p l) (List.map_append.trans (congrArg₂ _ hp hP)) hx hQ

/-- **The names of a drawing with strands on its left.** -/
theorem HasNames.exists_of_leftStrands {p : List (L × Bool)} {a : Drawings K}
    {r : List ((L × Bool) × E)} : ∀ {b : Drawings K} {d : a ⟶ b} {s : List ((L × Bool) × E)}
      {T : List (NamedVertex obj E ⊕ E)}, HasNames K ((StringDiagram.leftStrands p).map d) r s T →
        ∃ P r' s', P.map _root_.Prod.fst = p ∧ r = P ++ r' ∧ s = P ++ s' ∧ HasNames K d r' s' T
  | _, .nil, s, T, h => by
    obtain ⟨rfl, rfl⟩ := HasNames.of_nil h
    obtain ⟨P, r', rfl, hP, hr⟩ := List.map_eq_append_iff.1 h.map_eq.1
    exact ⟨P, r', r', hP, rfl, rfl, .id_of_eq hr⟩
  | _, .cons d l, s, T, h => by
    obtain ⟨P', M, N, Q, T', t, h₁, hP, hx, hQ, rfl, rfl⟩ :=
      HasNames.exists_of_cons (l := leftStrandsHom p l) h
    obtain ⟨P₁, r', s', hP₁, rfl, hs, h₂⟩ := h₁.exists_of_leftStrands
    obtain ⟨P₂, P₃, rfl, hP₂, hP₃⟩ := List.map_eq_append_iff.1 hP
    obtain ⟨rfl, rfl⟩ : P₂ = P₁ ∧ P₃ ++ (M ++ Q) = s' := by
      refine List.append_inj (by rw [← List.append_assoc, hs]) ?_
      rw [← List.length_map (f := _root_.Prod.fst), hP₂, ← hP₁, List.length_map]
    exact ⟨P₂, r', P₃ ++ (N ++ Q), hP₁, rfl, List.append_assoc _ _ _, h₂.cons hP₃ hx hQ⟩

/-- **Names for a drawing with strands on its right.** -/
theorem HasNames.rightStrands {a : Drawings K} {Q r : List ((L × Bool) × E)}
    {q : List (L × Bool)} (hq : Q.map _root_.Prod.fst = q) : ∀ {b : Drawings K} {d : a ⟶ b}
      {s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}, HasNames K d r s T →
        HasNames K ((rightStrands q).map d) (r ++ Q) (s ++ Q) T
  | _, .nil, s, T, h => by
    obtain ⟨rfl, rfl⟩ := h.of_nil
    exact .id_of_eq ((List.map_append).trans (congrArg₂ _ h.map_eq.1 hq))
  | _, .cons d l, s, T, h => by
    obtain ⟨P, M, N, Q', T', t, h₁, hP, hx, hQ, rfl, rfl⟩ := h.exists_of_cons
    have := h₁.rightStrands hq
    rw [List.append_assoc, List.append_assoc] at this ⊢
    exact this.cons (l := rightStrandsHom q l) hP hx (List.map_append.trans (congrArg₂ _ hQ hq))

/-- **The names of a drawing with strands on its right.** -/
theorem HasNames.exists_of_rightStrands {q : List (L × Bool)} {a : Drawings K}
    {r : List ((L × Bool) × E)} : ∀ {b : Drawings K} {d : a ⟶ b} {s : List ((L × Bool) × E)}
      {T : List (NamedVertex obj E ⊕ E)}, HasNames K ((StringDiagram.rightStrands q).map d) r s T →
        ∃ Q r' s', Q.map _root_.Prod.fst = q ∧ r = r' ++ Q ∧ s = s' ++ Q ∧ HasNames K d r' s' T
  | _, .nil, s, T, h => by
    obtain ⟨rfl, rfl⟩ := HasNames.of_nil h
    obtain ⟨r', Q, rfl, hr, hQ⟩ := List.map_eq_append_iff.1 h.map_eq.1
    exact ⟨Q, r', r', hQ, rfl, rfl, .id_of_eq hr⟩
  | _, .cons d l, s, T, h => by
    obtain ⟨P, M, N, Q, T', t, h₁, hP, hx, hQ, rfl, rfl⟩ :=
      HasNames.exists_of_cons (l := rightStrandsHom q l) h
    obtain ⟨Q₁, r', s', hQ₁, rfl, hs, h₂⟩ := h₁.exists_of_rightStrands
    obtain ⟨Q₂, Q₃, rfl, hQ₂, hQ₃⟩ := List.map_eq_append_iff.1 hQ
    obtain ⟨rfl, rfl⟩ : P ++ (M ++ Q₂) = s' ∧ Q₃ = Q₁ := by
      refine List.append_inj' (by rw [← hs]; simp) ?_
      rw [← List.length_map (f := _root_.Prod.fst), hQ₃, ← hQ₁, List.length_map]
    exact ⟨Q₃, r', P ++ (N ++ Q₂), hQ₁, rfl, by simp, h₂.cons hP hx hQ₂⟩

end CategoryTheory.PivotalCategoryB
