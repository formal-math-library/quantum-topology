/-
A drawing with names for its edges as a planar picture.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Contract
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Node
import Canon.Lemmas.PlaneMaps.Fresh
import Canon.Lemmas.PlaneMaps.Steps

/-!
# The layers of a drawing make a planar picture

The letters of the rows of a drawing are the ends of strands, with their colours and directions.
When they have cups and caps in some monoidal category and the vertices have values there, a drawing
has a value, computed layer by layer.  The drawing of a connected graph is, with this value, a
planar picture of its vertices, the names of the edges being the keys.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.oppositeEnd`: the other end of a strand.
* `CategoryTheory.PivotalCategoryB.layersValue`: the value of a drawing, layer by layer.
* `CategoryTheory.PivotalCategoryB.isPicture_of_hasNames`: it is the value of a planar picture.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets

universe w t v u z v' u'

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

/-- The end of a strand that meets a given one. -/
abbrev oppositeEnd (a : L × Bool) : L × Bool := (a.1, !a.2)

variable {G : Type u'} [Category.{v'} G] [MonoidalCategory G] {o : L × Bool → G}

/-- The value of a drawing, layer by layer. -/
def layersValue (val : ∀ x : DrawingPiece obj X,
    listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)) {a : Drawings K} :
    ∀ {b : Drawings K}, (a ⟶ b) →
      (listObj o (show List (L × Bool) from a) ⟶ listObj o (show List (L × Bool) from b))
  | _, .nil => 𝟙 _
  | _, .cons d l => layersValue val d ≫ inWord l.1.1 l.1.2.2 l.2.1.symm l.2.2.symm (val l.1.2.1)

variable (P : LetterPairing o oppositeEnd)

/-- The value of a vertex with named edges. -/
abbrev vertexValue (val : ∀ x : DrawingPiece obj X,
    listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)) (v : NamedVertex obj E) :
    listObj o [] ⟶ listObj o (v.1.map _root_.Prod.fst) :=
  val (.inl ⟨v.1.map _root_.Prod.fst, v.2⟩)

/-- The values of the turning points are the coevaluations and the evaluations of the ends. -/
def HasTurnValues (val : ∀ x : DrawingPiece obj X,
    listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)) : Prop :=
  ∀ x : L, (∀ i : Bool, val (.inr (.inl (x, i, true))) = P.counit (x, i)) ∧
    val (.inr (.inl (x, true, false))) = P.unit (x, false) ∧
      val (.inr (.inl (x, false, false))) = P.unit (x, true)

/-- A piece with other names for its ends. -/
theorem PieceHasNames.rename {F : Type*} (g : E → F) {x : DrawingPiece obj X}
    {M N : List ((L × Bool) × E)} {t : NamedVertex obj E ⊕ E} (h : PieceHasNames X x M N t) :
    PieceHasNames X x (renameEnds g M) (renameEnds g N) (renamePiece g t) := by
  cases h with
  | vertex v =>
    have h := PieceHasNames.vertex (X := X) (v.rename g)
    have e : (⟨(v.rename g).1.map _root_.Prod.fst, (v.rename g).2⟩ :
        Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = ⟨v.1.map _root_.Prod.fst, v.2⟩ :=
      mk_comp_eqToHom (map_fst_renameEnds g v.1) _ _
    rwa [e] at h
  | cup x i e => exact .cup x i (g e)
  | cap x i e => exact .cap x i (g e)

/-- A part of a drawing from nothing has a closed edge without vertices: the names of the edges can
be `true` there and `false` everywhere else. -/
def HasCircle {b : Drawings K} (d : drawingRow K [] ⟶ b) (T : List (NamedVertex obj E ⊕ E)) :
    Prop :=
  ∃ (s : List ((L × Bool) × Bool)) (T' : List (NamedVertex obj Bool ⊕ Bool)),
    HasNames K d [] s T' ∧ (∀ a ∈ s, a.2 = false) ∧ (∀ v ∈ verticesOf T', ∀ a ∈ v.1, a.2 = false) ∧
      .inr true ∈ T' ∧ (verticesOf T').length = (verticesOf T).length

/-- Ends that all have the same name. -/
theorem eq_renameEnds_false {R : List ((L × Bool) × E)} {S : List ((L × Bool) × Bool)}
    (h : S.map _root_.Prod.fst = R.map _root_.Prod.fst) (hS : ∀ a ∈ S, a.2 = false) :
    S = renameEnds (fun _ => false) R := by
  have e : S.map (fun a => (a.1, false)) = S := by
    conv_rhs => rw [← List.map_id' S]
    exact List.map_congr_left fun a ha => Prod.ext rfl (hS a ha).symm
  rw [← e]
  simpa [renameEnds, Function.comp_def] using congrArg (List.map fun a => (a, false)) h

/-- A closed edge stays when the drawing goes on. -/
theorem HasCircle.cons {b c : Drawings K} {d : drawingRow K [] ⟶ b}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasCircle d T)
    {l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c} {t : NamedVertex obj E ⊕ E}
    {M N : List ((L × Bool) × E)} (hx : PieceHasNames X l.1.2.1 M N t) :
    HasCircle (Quiver.Path.cons d l) (T ++ [t]) := by
  obtain ⟨s, T', h, hs, hv, hT, hl⟩ := h
  obtain ⟨P, s', rfl, hP, hs'⟩ := List.map_eq_append_iff.1 (h.map_eq.2.trans l.2.1.symm)
  obtain ⟨M', Q, rfl, hM, hQ⟩ := List.map_eq_append_iff.1 hs'
  obtain rfl := eq_renameEnds_false (hM.trans (hx.map_dom (K := K)).symm) fun a ha =>
    hs a (by simp [ha])
  have hx' := hx.rename fun _ => false
  refine ⟨_, _, h.cons hP hx' hQ, fun a ha => ?_, fun v hv' a ha => ?_, List.mem_append_left _ hT,
    ?_⟩
  · simp only [renameEnds, List.mem_append, List.mem_map] at ha hs
    rcases ha with ha | ⟨_, -, rfl⟩ | ha
    · exact hs a (.inl ha)
    · rfl
    · exact hs a (.inr (.inr ha))
  · rcases t with t | e
    · simp only [renamePiece, Sum.map_inl, verticesOf_append, verticesOf_inl, List.mem_append,
        List.mem_singleton] at hv'
      rcases hv' with hv' | rfl
      · exact hv v hv' a ha
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
        rfl
    · exact hv v (by simpa [renamePiece] using hv') a ha
  · rcases t with t | e <;> simp [hl, renamePiece]

/-- Ends with numbers, from `m` on, added to their names. -/
def keyEnds : ℕ → List ((L × Bool) × E) → List ((L × Bool) × E × ℕ)
  | _, [] => []
  | m, a :: R => (a.1, a.2, m) :: keyEnds (m + 1) R

theorem map_fst_keyEnds : ∀ (m : ℕ) (R : List ((L × Bool) × E)),
    (keyEnds m R).map _root_.Prod.fst = R.map _root_.Prod.fst
  | _, [] => rfl
  | m, a :: R => congrArg (a.1 :: ·) (map_fst_keyEnds (m + 1) R)

theorem renameEnds_keyEnds : ∀ (m : ℕ) (R : List ((L × Bool) × E)),
    renameEnds _root_.Prod.fst (keyEnds m R) = R
  | _, [] => rfl
  | m, a :: R => congrArg (a :: ·) (renameEnds_keyEnds (m + 1) R)

theorem le_of_mem_keyEnds : ∀ {m : ℕ} {R : List ((L × Bool) × E)} {a : (L × Bool) × E × ℕ},
    a ∈ keyEnds m R → m ≤ a.2.2
  | _, [], _, h => absurd h List.not_mem_nil
  | m, _ :: R, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (Nat.le_succ m).trans (le_of_mem_keyEnds h)

theorem nodup_keyEnds : ∀ (m : ℕ) (R : List ((L × Bool) × E)),
    ((keyEnds m R).map _root_.Prod.snd).Nodup
  | _, [] => List.nodup_nil
  | m, a :: R => by
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_keyEnds (m + 1) R⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    have := le_of_mem_keyEnds hb
    rw [e] at this
    exact absurd this (Nat.not_succ_le_self m)

/-- A vertex with numbers added to the names of its edges. -/
def NamedVertex.key (m : ℕ) (v : NamedVertex obj E) : NamedVertex obj (E × ℕ) :=
  ⟨keyEnds m v.1, v.2 ≫
    eqToHom (congrArg (fun a => rowObj (endRow obj a)) (map_fst_keyEnds m v.1).symm)⟩

/-- A vector read in equal rows of named ends. -/
theorem NamedVertex.mk_congr {R R' : List ((L × Bool) × E)} (h : R = R') {W W' : C} (φ : 𝟙_ C ⟶ W)
    (e₁ : W = W') (e : W' = rowObj (endRow obj (R.map _root_.Prod.fst)))
    (e' : W = rowObj (endRow obj (R'.map _root_.Prod.fst))) :
    (⟨R, (φ ≫ eqToHom e₁) ≫ eqToHom e⟩ : NamedVertex obj E) = ⟨R', φ ≫ eqToHom e'⟩ := by
  subst h e₁
  simp

theorem NamedVertex.rename_rename {F G : Type*} (g : E → F) (g' : F → G) (v : NamedVertex obj E) :
    (v.rename g).rename g' = v.rename (g' ∘ g) :=
  NamedVertex.mk_congr (by simp [NamedVertex.rename]) v.2 _ _ _

theorem NamedVertex.rename_key (m : ℕ) (v : NamedVertex obj E) :
    (v.key m).rename _root_.Prod.fst = v :=
  (NamedVertex.mk_congr (renameEnds_keyEnds m v.1) v.2 _ _ rfl).trans
    (congrArg (Sigma.mk v.1) (Category.comp_id v.2))

/-- Two equal vertices have the same value. -/
theorem val_inl_congr (val : ∀ x : DrawingPiece obj X,
    listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x))
    {y y' : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))} (e : y = y') (h : y.1 = y'.1) :
    (show listObj o [] ⟶ listObj o y.1 from val (.inl y)) ≫ (castIso o h).hom = val (.inl y') := by
  subst e
  exact Category.comp_id _

/-- A vertex with other names is the same node. -/
theorem isTurnedNode_rename {F : Type*} (val : ∀ x : DrawingPiece obj X,
    listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)) (σ : E → F) (v : NamedVertex obj E) :
    P.IsTurnedNode (fun v : NamedVertex obj E => v.1) (fun v : NamedVertex obj F => v.1)
      (vertexValue val) (vertexValue val) σ v (v.rename σ) := by
  refine ⟨[], renameEnds σ v.1, rfl, by simp, List.append_nil _, ?_⟩
  refine (congrArg (· ≫ _) (P.turn_nil _ _ _ _)).trans ?_
  rw [Category.assoc, castIso_hom_trans]
  exact val_inl_congr val (mk_comp_eqToHom (map_fst_renameEnds σ v.1) _ _)
    (map_fst_renameEnds σ v.1)

/-- Vertices with other names are the same nodes. -/
theorem rel_isTurnedNode_rename {F : Type*} (val : ∀ x : DrawingPiece obj X,
    listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)) (σ : E → F)
    (V : List (NamedVertex obj E)) :
    Multiset.Rel (P.IsTurnedNode (fun v : NamedVertex obj E => v.1)
      (fun v : NamedVertex obj F => v.1) (vertexValue val) (vertexValue val) σ) V
        (V.map (NamedVertex.rename σ) : List (NamedVertex obj F)) := by
  rw [← Multiset.map_coe, Multiset.rel_map_right]
  exact Multiset.rel_refl_of_refl_on fun v _ => isTurnedNode_rename P val σ v

/-- A part of a drawing from nothing is, with its value, a planar picture of its vertices, the names
of the edges being the keys. -/
def IsKeyedPicture (val : ∀ x : DrawingPiece obj X,
    listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)) {b : Drawings K} (d : drawingRow K [] ⟶ b)
    (l : List ((L × Bool) × E)) (T : List (NamedVertex obj E ⊕ E)) : Prop :=
  HasNames K d [] l T ∧ P.IsPicture (fun v : NamedVertex obj E => v.1) (vertexValue val)
    (verticesOf T) l b (layersValue val d)

namespace IsKeyedPicture

variable {P} {val : ∀ x : DrawingPiece obj X, listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)}
  {b c : Drawings K} {d : drawingRow K [] ⟶ b} {A B : List ((L × Bool) × E)}
  {T : List (NamedVertex obj E ⊕ E)}

/-- A vertex more. -/
theorem vertex (hP : P.IsCyclic) (h : IsKeyedPicture P val d (A ++ B) T) {v : NamedVertex obj E}
    (hv : (v.1.map _root_.Prod.snd).Nodup)
    (hd : ∀ k ∈ v.1.map _root_.Prod.snd,
      k ∉ pictureKeys (fun v : NamedVertex obj E => v.1) (verticesOf T) (A ++ B))
    {l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c} (hA : A.map _root_.Prod.fst = l.1.1)
    (hB : B.map _root_.Prod.fst = l.1.2.2)
    (hl : .inl ⟨v.1.map _root_.Prod.fst, v.2⟩ = l.1.2.1) :
    IsKeyedPicture P val (Quiver.Path.cons d l) (A ++ (v.1 ++ B)) (T ++ [.inl v]) := by
  obtain ⟨⟨p, x, q⟩, hb, hc⟩ := l
  obtain rfl : .inl ⟨v.1.map _root_.Prod.fst, v.2⟩ = x := hl
  obtain rfl : A.map _root_.Prod.fst = p := hA
  obtain rfl : B.map _root_.Prod.fst = q := hB
  refine ⟨h.1.cons (M := []) rfl (.vertex v) rfl, ?_⟩
  refine (h.2.insertNode hP v hv hd hb.symm hc.symm).congr ?_ rfl rfl (Category.comp_id _)
  simpa using (List.perm_append_singleton _ _).symm

/-- An arc more. -/
theorem cup (hP : P.IsCyclic) (hval : HasTurnValues P val) (h : IsKeyedPicture P val d (A ++ B) T)
    {e : E} (he : e ∉ pictureKeys (fun v : NamedVertex obj E => v.1) (verticesOf T) (A ++ B))
    {l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c} (hA : A.map _root_.Prod.fst = l.1.1)
    (hB : B.map _root_.Prod.fst = l.1.2.2) {x : L} {i : Bool}
    (hl : .inr (.inl (x, i, false)) = l.1.2.1) :
    IsKeyedPicture P val (Quiver.Path.cons d l) (A ++ ([((x, i), e), ((x, !i), e)] ++ B))
      (T ++ [.inr e]) := by
  obtain ⟨⟨p, y, q⟩, hb, hc⟩ := l
  obtain rfl : .inr (.inl (x, i, false)) = y := hl
  obtain rfl : A.map _root_.Prod.fst = p := hA
  obtain rfl : B.map _root_.Prod.fst = q := hB
  refine ⟨h.1.cons (M := []) rfl (.cup x i e) rfl, ?_⟩
  have hd : ∀ a : L × Bool, Disjoint
      (pictureKeys (fun v : NamedVertex obj E => v.1) (verticesOf T) (A ++ B))
      (pictureKeys (fun v : NamedVertex obj E => v.1) 0 [(oppositeEnd a, e), (a, e)]) := fun a =>
    Multiset.disjoint_right.2 (by simpa [pictureKeys] using he)
  cases i
  · refine (h.2.insertAt hP (.arc (x, true) e) (hd _) hb.symm hc.symm).congr (by simp) rfl rfl ?_
    refine (Category.comp_id _).trans ?_
    rw [← (hval x).2.2]
    rfl
  · refine (h.2.insertAt hP (.arc (x, false) e) (hd _) hb.symm hc.symm).congr (by simp) rfl rfl ?_
    refine (Category.comp_id _).trans ?_
    rw [← (hval x).2.1]
    rfl

/-- A highest point more, over two different edges, which become one. -/
theorem cap (hP : P.IsCyclic) (hval : HasTurnValues P val) {x : L} {i : Bool} {e e' : E}
    (h : IsKeyedPicture P val d (A ++ ([((x, i), e), ((x, !i), e')] ++ B)) T) (he : e ≠ e')
    {F : Type*} {σ : E → F} (hσ : σ e = σ e') (hσ' : Set.InjOn σ {k | k ≠ e})
    {l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c} (hA : A.map _root_.Prod.fst = l.1.1)
    (hB : B.map _root_.Prod.fst = l.1.2.2) (hl : .inr (.inl (x, i, true)) = l.1.2.1) :
    IsKeyedPicture P val (Quiver.Path.cons d l) (renameEnds σ (A ++ B))
      ((T.map (renamePiece σ)) ++ [.inr (σ e)]) := by
  obtain ⟨⟨p, y, q⟩, hb, hc⟩ := l
  obtain rfl : .inr (.inl (x, i, true)) = y := hl
  obtain rfl : A.map _root_.Prod.fst = p := hA
  obtain rfl : B.map _root_.Prod.fst = q := hB
  have h₁ := h.1.rename σ
  refine ⟨?_, ?_⟩
  · simp only [renameEnds, List.map_append, List.map_cons, List.map_nil, ← hσ] at h₁ ⊢
    exact h₁.cons (N := []) (map_fst_renameEnds σ A) (.cap x i (σ e)) (map_fst_renameEnds σ B)
  · refine (h.2.contractAt (N' := fun v : NamedVertex obj F => v.1) (f' := vertexValue val)
      (a := (x, i)) hP he (rel_isTurnedNode_rename P val σ _) hσ hσ' hb.symm hc.symm).congr ?_ rfl
        rfl ?_
    · simp [verticesOf_map_renamePiece]
    · refine (Category.comp_id _).trans ?_
      rw [← (hval x).1 i]
      rfl

/-- A highest point over one edge closes it. -/
theorem hasCircle {x : L} {i : Bool} {e : E}
    (h : IsKeyedPicture P val d (A ++ ([((x, i), e), ((x, !i), e)] ++ B)) T)
    {l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c} (hA : A.map _root_.Prod.fst = l.1.1)
    (hB : B.map _root_.Prod.fst = l.1.2.2) (hl : .inr (.inl (x, i, true)) = l.1.2.1)
    {E' : Type*} (e' : E') {T' : List (NamedVertex obj E' ⊕ E')}
    (hT : (verticesOf T).length = (verticesOf T').length) :
    HasCircle (Quiver.Path.cons d l) (T' ++ [.inr e']) := by
  classical
  have hk := h.2.count_keys e
  simp only [pictureKeys, Multiset.count_add, Multiset.coe_count, List.map_append, List.map_cons,
    List.map_nil, List.count_append, List.count_cons_self, List.count_nil] at hk
  have h₁ := h.1.rename fun k => decide (k = e)
  simp only [renameEnds, List.map_append, List.map_cons, List.map_nil, decide_true] at h₁
  have hx : PieceHasNames X l.1.2.1 [((x, i), true), ((x, !i), true)] [] (.inr true) :=
    hl ▸ .cap x i true
  have hs : ∀ {R : List ((L × Bool) × E)}, (R.map _root_.Prod.snd).count e = 0 →
      ∀ a ∈ R.map fun a => (a.1, decide (a.2 = e)), a.2 = false := by
    intro R hR a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact decide_eq_false fun hbe => List.count_eq_zero.1 hR (hbe ▸ List.mem_map_of_mem hb)
  refine ⟨_, _, h₁.cons (N := []) ((map_fst_renameEnds (fun k => decide (k = e)) A).trans hA) hx
    ((map_fst_renameEnds (fun k => decide (k = e)) B).trans hB), fun a ha => ?_, fun v hv => ?_,
      by simp, ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact hs (by omega) a ha
    · exact hs (by omega) a ha
  · rw [verticesOf_append, verticesOf_inr, List.append_nil, verticesOf_map_renamePiece] at hv
    obtain ⟨v, hvT, rfl⟩ := List.mem_map.1 hv
    refine hs (List.count_eq_zero.2 fun hve => ?_)
    have h₂ : e ∈ ((verticesOf T : Multiset (NamedVertex obj E)).bind fun a =>
        ((a.1.map _root_.Prod.snd : List E) : Multiset E)) :=
      Multiset.mem_bind.2 ⟨v, hvT, hve⟩
    have := Multiset.count_pos.2 h₂
    omega
  · simp [verticesOf_map_renamePiece, hT]

end IsKeyedPicture

/-- A part of a drawing is a planar picture of its vertices, with names and numbers as keys, or it
has a closed edge without vertices. -/
theorem exists_isKeyedPicture_or_hasCircle (hP : P.IsCyclic)
    {val : ∀ x : DrawingPiece obj X, listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)}
    (hval : HasTurnValues P val) : ∀ {b : Drawings K} (d : drawingRow K [] ⟶ b)
      {s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}, HasNames K d [] s T →
        (∃ (l : List ((L × Bool) × E × ℕ)) (Q : List (NamedVertex obj (E × ℕ) ⊕ E × ℕ)),
          IsKeyedPicture P val d l Q ∧ renameEnds _root_.Prod.fst l = s ∧
            Q.map (renamePiece _root_.Prod.fst) = T) ∨ HasCircle d T
  | _, .nil, s, T, h => by
    obtain ⟨rfl, rfl⟩ := h.of_nil
    exact .inl ⟨[], [], ⟨.id_of_eq rfl, .nil⟩, rfl, rfl⟩
  | c, .cons d l, s, T, h => by
    obtain ⟨P', M, N, Q', T', t, h₁, hp, hx, hq, rfl, rfl⟩ := h.exists_of_cons
    obtain ⟨l', Q, h₂, hl, rfl⟩ | hd := exists_isKeyedPicture_or_hasCircle hP hval d h₁
    · obtain ⟨A, l₁, rfl, rfl, hl₁⟩ := List.map_eq_append_iff.1 hl
      obtain ⟨R, B, rfl, hM, rfl⟩ := List.map_eq_append_iff.1 hl₁
      have hA := (map_fst_renameEnds _ A).symm.trans hp
      have hB := (map_fst_renameEnds _ B).symm.trans hq
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ k ∈ pictureKeys (fun v : NamedVertex obj (E × ℕ) => v.1)
          (verticesOf Q) (A ++ (R ++ B)), k.2 < m :=
        ⟨_, fun k hk => Nat.lt_succ_of_le (Multiset.le_sup (Multiset.mem_map_of_mem _ hk))⟩
      generalize hx' : l.1.2.1 = x at hx
      cases hx with
      | vertex v =>
        obtain rfl := List.map_eq_nil_iff.1 hM
        refine .inl ⟨_, _, h₂.vertex hP (v := v.key m) (nodup_keyEnds m v.1) (fun k hk hk' => ?_) hA
          hB ((congrArg Sum.inl (mk_comp_eqToHom (map_fst_keyEnds m v.1) _ _)).trans hx'.symm), ?_,
            ?_⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
          exact absurd (hm _ hk') (le_of_mem_keyEnds ha).not_gt
        · simpa [NamedVertex.key] using renameEnds_keyEnds m v.1
        · simp [renamePiece, NamedVertex.rename_key]
      | cup x i e =>
        obtain rfl := List.map_eq_nil_iff.1 hM
        refine .inl ⟨_, _, h₂.cup hP hval (e := (e, m)) (fun hk => (hm _ hk).false) hA hB hx'.symm,
          ?_, ?_⟩
        · simp
        · simp [renamePiece]
      | cap x i e =>
        obtain ⟨⟨a, e, n⟩, R, rfl, ha, hR⟩ := List.map_eq_cons_iff.1 hM
        obtain ⟨⟨a', e', n'⟩, R, rfl, ha', hR⟩ := List.map_eq_cons_iff.1 hR
        obtain rfl := List.map_eq_nil_iff.1 hR
        simp only [Prod.mk.injEq] at ha ha'
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, rfl⟩ := ha'
        by_cases hn : n = n'
        · subst hn
          exact .inr (h₂.hasCircle hA hB hx'.symm _ (by simp [verticesOf_map_renamePiece]))
        · obtain ⟨σ, h₁, h₃, hσ⟩ : ∃ σ : E × ℕ → E × ℕ, σ (e', n) = σ (e', n') ∧
              Set.InjOn σ {k | k ≠ (e', n)} ∧ ∀ k, (σ k).1 = k.1 := by
            classical
            refine ⟨fun k => if k = (e', n) then (e', n') else k, by simp, fun k hk k' hk' h => ?_,
              fun k => ?_⟩
            · simpa [show k ≠ (e', n) from hk, show k' ≠ (e', n) from hk'] using h
            · dsimp only
              split_ifs with h
              · exact (congrArg _root_.Prod.fst h).symm
              · rfl
          refine .inl ⟨_, _, h₂.cap hP hval (by simpa using hn) h₁ h₃ hA hB hx'.symm, ?_, ?_⟩
          · simp [hσ, Function.comp_def]
          · have hσ' : _root_.Prod.fst ∘ σ = _root_.Prod.fst := funext hσ
            have e : ∀ t : NamedVertex obj (E × ℕ) ⊕ E × ℕ,
                renamePiece _root_.Prod.fst (renamePiece σ t) = renamePiece _root_.Prod.fst t := by
              rintro (v | k)
              · exact congrArg Sum.inl ((v.rename_rename _ _).trans (by rw [hσ']))
              · exact congrArg Sum.inr (hσ k)
            simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
              Function.comp_def, e]
            exact congrArg (fun k => _ ++ [Sum.inr k]) (hσ _)
    · exact .inr (hd.cons hx)

/-- A drawing with a closed edge without vertices and with a vertex is not connected. -/
theorem IsConnectedDrawing.not_hasCircle {D : drawingRow K [] ⟶ drawingRow K []}
    (hD : IsConnectedDrawing K D) {T : List (NamedVertex obj E ⊕ E)} (hv : verticesOf T ≠ []) :
    ¬HasCircle D T := by
  rintro ⟨s, T', h, -, hf, hT, hl⟩
  obtain rfl : s = [] := List.map_eq_nil_iff.1 h.map_eq.2
  obtain ⟨i, hi⟩ := hD T' h fun t ht => by
    rcases t with v | e
    · have h₁ : ∀ i ∈ pieceNames (.inl v), i = false := fun i hi => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
        exact hf v (mem_verticesOf.2 ht) a ha
      exact fun i hi j hj => (h₁ i hi).trans (h₁ j hj).symm
    · simp [pieceNames]
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (hl ▸ List.length_pos_iff.2 hv)
  have h₁ := hi _ (mem_verticesOf.1 hv)
  rcases hn : v.1 with _ | ⟨a, R⟩
  · simp [h₁.2 (congrArg _ hn)] at hT
  · have ha : a ∈ v.1 := hn ▸ List.mem_cons_self
    have h₂ := h₁.1 _ (List.mem_map_of_mem ha)
    have h₃ := (hi _ hT).1 true (List.mem_singleton_self _)
    exact absurd ((hf v hv a ha).symm.trans (h₂.trans h₃.symm)) (by decide)

/-- **A drawing of a connected graph is a planar picture of its vertices.** -/
theorem isPicture_of_hasNames (hP : P.IsCyclic)
    {val : ∀ x : DrawingPiece obj X, listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)}
    (hval : HasTurnValues P val) {D : drawingRow K [] ⟶ drawingRow K []}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K D [] [] T) (hD : IsConnectedDrawing K D)
    (hn : (vertexEnds T).Nodup) (hv : verticesOf T ≠ []) :
    P.IsPicture (fun v : NamedVertex obj E => v.1) (vertexValue val) (verticesOf T) [] []
      (layersValue val D) := by
  classical
  obtain ⟨l, Q, h₁, hl, rfl⟩ | hc := exists_isKeyedPicture_or_hasCircle P hP hval D h
  · obtain rfl := List.map_eq_nil_iff.1 hl
    rw [vertexEnds_map] at hn
    refine (h₁.2.map hP (rel_isTurnedNode_rename P val _root_.Prod.fst _) ?_).congr
      (by rw [verticesOf_map_renamePiece]) rfl rfl (Category.comp_id _)
    have h₂ : ∀ k ∈ pictureKeys (fun v : NamedVertex obj (E × ℕ) => v.1) (verticesOf Q) [],
        (true, k) ∈ vertexEnds Q := fun k hk => by
      refine mem_of_two_le_count hn.of_map ?_
      have h₃ : ((vertexEnds Q).map _root_.Prod.snd : Multiset (E × ℕ)) =
          pictureKeys (fun v : NamedVertex obj (E × ℕ) => v.1) (verticesOf Q) [] :=
        (map_snd_vertexEnds Q).trans (add_zero _).symm
      rw [← Multiset.coe_count, h₃]
      have h₄ := Multiset.count_pos.2 hk
      rcases h₁.2.count_keys k with h₅ | h₅ <;> omega
    intro k hk k' hk' h
    exact congrArg _root_.Prod.snd (List.inj_on_of_nodup_map hn (h₂ k hk) (h₂ k' hk')
      (congrArg (Prod.mk true) h))
  · exact absurd hc (hD.not_hasCircle hv)

end CategoryTheory.PivotalCategoryB
