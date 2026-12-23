/-
Other names for the edges of a drawing.
-/
import Canon.Lemmas.PlaneMaps.Names

/-!
# Other names for the edges of a drawing

A map between two sets of names carries names of the edges of a drawing to other names.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.NamedVertex.rename`: a vertex with other names.
* `CategoryTheory.PivotalCategoryB.HasNames.rename`: a drawing with other names.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u z y

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z} {F : Type y}

/-- Ends with other names. -/
abbrev renameEnds (g : E → F) (r : List ((L × Bool) × E)) : List ((L × Bool) × F) :=
  r.map fun a => (a.1, g a.2)

theorem map_fst_renameEnds (g : E → F) (r : List ((L × Bool) × E)) :
    (renameEnds g r).map _root_.Prod.fst = r.map _root_.Prod.fst := by
  simp

/-- A vertex with other names. -/
def NamedVertex.rename (g : E → F) (v : NamedVertex obj E) : NamedVertex obj F :=
  ⟨renameEnds g v.1, v.2 ≫
    eqToHom (congrArg (fun a => rowObj (endRow obj a)) (map_fst_renameEnds g v.1).symm)⟩

/-- Pieces with other names. -/
def renamePiece (g : E → F) : NamedVertex obj E ⊕ E → NamedVertex obj F ⊕ F :=
  Sum.map (NamedVertex.rename g) g

theorem pieceNames_renamePiece (g : E → F) (t : NamedVertex obj E ⊕ E) :
    pieceNames (renamePiece g t) = (pieceNames t).map g := by
  rcases t with v | e
  · simp [renamePiece, pieceNames, NamedVertex.rename]
  · rfl

theorem verticesOf_map_renamePiece (g : E → F) (T : List (NamedVertex obj E ⊕ E)) :
    verticesOf (T.map (renamePiece g)) = (verticesOf T).map (NamedVertex.rename g) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with v | e
    · exact congrArg (v.rename g :: ·) ih
    · exact ih

/-- The named ends above are the ends above. -/
theorem HasNames.map_fst {a b : Drawings K} {d : a ⟶ b} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r s T) : s.map _root_.Prod.fst = b := by
  cases h with
  | id => rfl
  | vertex p q v ha hb h => exact (List.map_append.trans (congrArg _ List.map_append)).trans hb
  | cup p q x i e ha hb h => exact (List.map_append.trans (congrArg _ List.map_append)).trans hb
  | cap p q x i e ha hb h => exact List.map_append.trans hb

section Layers

variable {a b c p q : List (L × Bool)} {d : drawingRow K a ⟶ drawingRow K b}
  {r P Q : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}

theorem HasNames.id_of_eq (h : r.map _root_.Prod.fst = a) :
    HasNames K (𝟙 (drawingRow K a)) r r [] := by
  subst h
  exact .id r

/-- A vertex more. -/
theorem HasNames.vertex_of_eq (h : HasNames K d r (P ++ Q) T) (hP : P.map _root_.Prod.fst = p)
    (hQ : Q.map _root_.Prod.fst = q) {v : NamedVertex obj E}
    {x : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))}
    (hx : ⟨v.1.map _root_.Prod.fst, v.2⟩ = x)
    (ha : p ++ (pieceDom K (.inl x) ++ q) = b) (hb : p ++ (pieceCod K (.inl x) ++ q) = c) :
    HasNames K (d ≫ drawingLayer K p (.inl x) q b c ha hb) r (P ++ (v.1 ++ Q)) (T ++ [.inl v]) := by
  subst hP hQ hx
  exact .vertex P Q v ha hb h

/-- A lowest point more. -/
theorem HasNames.cup_of_eq (h : HasNames K d r (P ++ Q) T) (hP : P.map _root_.Prod.fst = p)
    (hQ : Q.map _root_.Prod.fst = q) (x : L) (i : Bool) (e : E)
    (ha : p ++ (pieceDom K (.inr (.inl (x, i, false))) ++ q) = b)
    (hb : p ++ (pieceCod K (.inr (.inl (x, i, false))) ++ q) = c) :
    HasNames K (d ≫ drawingLayer K p (.inr (.inl (x, i, false))) q b c ha hb) r
      (P ++ ([((x, i), e), ((x, !i), e)] ++ Q)) (T ++ [.inr e]) := by
  subst hP hQ
  exact .cup P Q x i e ha hb h

/-- A highest point more. -/
theorem HasNames.cap_of_eq {x : L} {i : Bool} {e : E}
    (h : HasNames K d r (P ++ ([((x, i), e), ((x, !i), e)] ++ Q)) T)
    (hP : P.map _root_.Prod.fst = p) (hQ : Q.map _root_.Prod.fst = q)
    (ha : p ++ (pieceDom K (.inr (.inl (x, i, true))) ++ q) = b)
    (hb : p ++ (pieceCod K (.inr (.inl (x, i, true))) ++ q) = c) :
    HasNames K (d ≫ drawingLayer K p (.inr (.inl (x, i, true))) q b c ha hb) r (P ++ Q)
      (T ++ [.inr e]) := by
  subst hP hQ
  exact .cap P Q x i e ha hb h

end Layers

/-- A vector read in an equal row. -/
theorem mk_comp_eqToHom {n n' : List (L × Bool)} (h : n' = n)
    (φ : 𝟙_ C ⟶ rowObj (endRow obj n)) (e : rowObj (endRow obj n) = rowObj (endRow obj n')) :
    (⟨n', φ ≫ eqToHom e⟩ : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = ⟨n, φ⟩ :=
  Sigma.ext h (comp_eqToHom_heq φ e)

/-- **A drawing with other names.** -/
theorem HasNames.rename (g : E → F) {a b : Drawings K} {d : a ⟶ b} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r s T) :
    HasNames K d (renameEnds g r) (renameEnds g s) (T.map (renamePiece g)) := by
  induction h with
  | id r => exact .id_of_eq (map_fst_renameEnds g r)
  | vertex p q v ha hb h ih =>
    simp only [renameEnds, List.map_append] at ih ⊢
    exact ih.vertex_of_eq (map_fst_renameEnds g p) (map_fst_renameEnds g q)
      (v := v.rename g) (mk_comp_eqToHom (map_fst_renameEnds g v.1) _ _) ha hb
  | cup p q x i e ha hb h ih =>
    simp only [renameEnds, List.map_append] at ih ⊢
    exact ih.cup_of_eq (map_fst_renameEnds g p) (map_fst_renameEnds g q) x i (g e) ha hb
  | cap p q x i e ha hb h ih =>
    simp only [renameEnds, List.map_append] at ih ⊢
    exact HasNames.cap_of_eq ih (map_fst_renameEnds g p) (map_fst_renameEnds g q) ha hb

end CategoryTheory.PivotalCategoryB
