/-
The picture of a connected drawing is connected.
-/
import Canon.Lemmas.PlaneMaps.Circle

/-!
# The picture of a connected drawing

The figure in the plane of a drawing is connected exactly when the drawing shows a connected graph.

## Main results

* `CategoryTheory.PivotalCategoryB.isPreconnected_picture_iff`
* `CategoryTheory.PivotalCategoryB.IsConnectedDrawing.eq_id_or_eq_id`: a connected drawing is not
  made of two drawings, one above the other.
-/

open CategoryTheory MonoidalCategory StringDiagram Set

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

section Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

/-- The names at a piece are those of its ends. -/
theorem PieceHasNames.mem_pieceNames {x : DrawingPiece obj X} {M N : List ((L × Bool) × E)}
    {t : NamedVertex obj E ⊕ E} (h : PieceHasNames X x M N t) {i : E} :
    i ∈ pieceNames t ↔ ∃ y ∈ M ++ N, y.2 = i := by
  cases h with
  | vertex v => simp [pieceNames]
  | cup x i e => simp [pieceNames, eq_comm]
  | cap x i e => simp [pieceNames, eq_comm]

/-- The names at a piece whose ends have one name. -/
theorem PieceHasNames.eq_of_forall {x : DrawingPiece obj X} {M N : List ((L × Bool) × E)}
    {t : NamedVertex obj E ⊕ E} (h : PieceHasNames X x M N t) {n : E} (hM : ∀ e ∈ M, e.2 = n)
    (hN : ∀ e ∈ N, e.2 = n) {i : E} (hi : i ∈ pieceNames t) : i = n := by
  obtain ⟨y, hy, rfl⟩ := h.mem_pieceNames.1 hi
  exact (List.mem_append.1 hy).elim (hM y) (hN y)

/-- Names for a drawing of one piece. -/
theorem HasNames.exists_of_layer {x : DrawingPiece obj X} {a b : List (L × Bool)}
    {ha : [] ++ (pieceDom K x ++ []) = a} {hb : [] ++ (pieceCod K x ++ []) = b}
    {r s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}
    (h : HasNames K (drawingLayer K [] x [] a b ha hb) r s T) :
    ∃ t, PieceHasNames X x r s t ∧ T = [t] := by
  obtain ⟨P, M, N, Q, T', t, h₁, hP, hx, hQ, rfl, rfl⟩ := HasNames.exists_of_cons h
  obtain ⟨rfl, rfl⟩ := HasNames.of_nil h₁
  obtain rfl := List.map_eq_nil_iff.1 hP
  obtain rfl := List.map_eq_nil_iff.1 hQ
  exact ⟨t, by simpa using hx, rfl⟩

end Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {K : Empty → SignedCoupon obj}

/-- Names that are constant on the connected parts of a figure name the edges of the drawing, and
every point of the figure has the name of a piece, unless a vertex has no ends. -/
theorem exists_hasNames_of_forall_isPreconnected {E : Type*} {name : ℂ → E} :
    ∀ {b : Drawings K} (d : drawingRow K [] ⟶ b),
      (∀ S ⊆ picture K d, _root_.IsPreconnected S → ∀ x ∈ S, ∀ y ∈ S, name x = name y) →
        ∃ T, HasNames K d [] (rowWithNames name d.length 0 b) T ∧
          (∀ t ∈ T, ∀ i ∈ pieceNames t, ∀ j ∈ pieceNames t, i = j) ∧
          (∀ i < List.length b, ∃ t ∈ T, name ⟨i, d.length⟩ ∈ pieceNames t) ∧
          ∀ x ∈ picture K d, ∃ t ∈ T, name x ∈ pieceNames t ∨ pieceNames t = []
  | _, .nil, _ => ⟨[], .id [], by simp, by simp [drawingRow], by simp [picture]⟩
  | c, .cons (b := b) d ⟨(p, x, q), ha, hb⟩, H => by
    obtain ⟨T, hT, h₁, h₂, h₃⟩ :=
      exists_hasNames_of_forall_isPreconnected d fun S hS => H S (hS.trans subset_union_left)
    have hbl : List.length b = p.length + ((pieceDom K x).length + q.length) := by simp [← ha]
    have hcl : List.length c = p.length + ((pieceCod K x).length + q.length) := by simp [← hb]
    -- the two halves of the strands of the last layer
    have low : ∀ i < List.length b, ∀ y ∈ segment ℝ (⟨i, d.length⟩ : ℂ)
        ⟨midPlace p.length (pieceDom K x).length i, d.length + 1 / 2⟩,
        name y = name ⟨i, d.length⟩ := fun i hi y hy =>
      H _ (fun z hz => .inr (.inl (.inr (mem_biUnion hi hz)))) (convex_segment _ _).isPreconnected
        y hy _ (left_mem_segment _ _ _)
    have up : ∀ i < List.length c, ∀ y ∈ segment ℝ
        (⟨midPlace p.length (pieceCod K x).length i, d.length + 1 / 2⟩ : ℂ) ⟨i, d.length + 1⟩,
        name y = name ⟨i, d.length + 1⟩ := fun i hi y hy =>
      H _ (fun z hz => .inr (.inr (mem_biUnion hi hz))) (convex_segment _ _).isPreconnected
        y hy _ (right_mem_segment _ _ _)
    have low' := fun i hi => low i hi _ (right_mem_segment _ _ _)
    have up' := fun i hi => up i hi _ (left_mem_segment _ _ _)
    have hdom : ∀ i < (pieceDom K x).length, name ⟨p.length + i, d.length⟩ =
        name ⟨p.length, d.length + 1 / 2⟩ := fun i hi => by
      have h := low' (p.length + i) (by omega)
      rw [show midPlace p.length (pieceDom K x).length (p.length + i) = p.length by
        simp [midPlace, hi]] at h
      exact_mod_cast h.symm
    have hcod : ∀ i < (pieceCod K x).length, name ⟨p.length + i, d.length + 1⟩ =
        name ⟨p.length, d.length + 1 / 2⟩ := fun i hi => by
      have h := up' (p.length + i) (by omega)
      rw [show midPlace p.length (pieceCod K x).length (p.length + i) = p.length by
        simp [midPlace, hi]] at h
      exact_mod_cast h.symm
    have hleft : ∀ i < p.length, name ⟨i, d.length⟩ = name ⟨i, d.length + 1⟩ := fun i hi => by
      have h : ∀ m, midPlace p.length m i = i := fun m => by simp [midPlace, hi]
      rw [← low' i (by omega), ← up' i (by omega), h, h]
    have hright : ∀ i < q.length, name ⟨p.length + (pieceDom K x).length + i, d.length⟩ =
        name ⟨p.length + (pieceCod K x).length + i, d.length + 1⟩ := fun i hi => by
      have h : ∀ m, midPlace p.length m (p.length + m + i) = p.length + 1 + i := fun m => by
        unfold midPlace
        split_ifs <;> omega
      have h₁ := low' (p.length + (pieceDom K x).length + i) (by omega)
      have h₂ := up' (p.length + (pieceCod K x).length + i) (by omega)
      rw [h] at h₁ h₂
      exact_mod_cast h₁.symm.trans h₂
    generalize hn : name ⟨p.length, d.length + 1 / 2⟩ = n at hdom hcod
    obtain ⟨t, ht, htx⟩ := exists_pieceHasNames_colour (K := K) (fun _ => n) x
    have hmem : ∀ m : List (L × Bool), ∀ e ∈ m.map fun a => (a, n), e.2 = n := fun m e he => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
      rfl
    have htn : ∀ i ∈ pieceNames t, i = n := fun i hi => ht.eq_of_forall (hmem _) (hmem _) hi
    have hmap : ∀ {h : ℝ} {m : List (L × Bool)}, (∀ i < m.length, name ⟨p.length + i, h⟩ = n) →
        rowWithNames name h p.length m = m.map fun a => (a, n) := fun {h m} H =>
      List.ext_getElem (by simp [rowWithNames]) fun i h₁ _ => by
        simpa [rowWithNames] using H i (by simpa [rowWithNames] using h₁)
    rw [rowWithNames_split name _ ha, hmap hdom] at hT
    have hlen : ((Quiver.Path.cons d ⟨(p, x, q), ha, hb⟩).length : ℝ) = d.length + 1 :=
      Nat.cast_succ _
    have hrow : rowWithNames name (d.length + 1) 0 c = rowWithNames name d.length 0 p ++
        ((pieceCod K x).map (fun a => (a, n)) ++
          rowWithNames name d.length (p.length + (pieceDom K x).length) q) := by
      rw [rowWithNames_split name _ hb, hmap hcod, rowWithNames_congr (k' := 0) (h' := d.length)
        fun i hi => by simpa using (hleft i hi).symm]
      congr 2
      refine rowWithNames_congr fun i hi => ?_
      push_cast
      exact (hright i hi).symm
    have hnew : ∀ i < List.length c, ∃ t' ∈ T ++ [t], name ⟨i, d.length + 1⟩ ∈ pieceNames t' := by
      intro i hi
      rcases lt_or_ge i p.length with h | h
      · obtain ⟨t', h', h''⟩ := h₂ i (by omega)
        exact ⟨t', List.mem_append_left _ h', hleft i h ▸ h''⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rcases lt_or_ge j (pieceCod K x).length with h' | h'
      · refine ⟨t, by simp, ?_⟩
        push_cast
        exact hcod j h' ▸ htx _ (List.getElem_mem h')
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'
      obtain ⟨t', h₄, h₅⟩ := h₂ (p.length + (pieceDom K x).length + j) (by omega)
      refine ⟨t', List.mem_append_left _ h₄, ?_⟩
      push_cast at h₅ ⊢
      rwa [hright j (by omega), add_assoc] at h₅
    refine ⟨T ++ [t], ?_, ?_, ?_, ?_⟩
    · rw [hlen, hrow]
      exact hT.cons (l := ⟨(p, x, q), ha, hb⟩) (map_fst_rowWithNames _ _ _ _) ht
        (map_fst_rowWithNames _ _ _ _)
    · intro t' h' i hi j hj
      obtain h' | h' := List.mem_append.1 h'
      · exact h₁ t' h' i hi j hj
      · obtain rfl := List.mem_singleton.1 h'
        exact (htn i hi).trans (htn j hj).symm
    · rw [hlen]
      exact hnew
    · rintro y (hy | (rfl | hy) | hy)
      · obtain ⟨t', h', h''⟩ := h₃ y hy
        exact ⟨t', List.mem_append_left _ h', h''⟩
      · refine ⟨t, by simp, ?_⟩
        rcases List.eq_nil_or_concat (pieceNames t) with h | ⟨l, i, h⟩
        · exact .inr h
        · have hi : i ∈ pieceNames t := by simp [h]
          exact .inl (hn ▸ htn i hi ▸ hi)
      · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
        obtain ⟨t', h', h''⟩ := h₂ i hi
        exact ⟨t', List.mem_append_left _ h', .inl (low i hi y hy ▸ h'')⟩
      · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
        obtain ⟨t', h', h''⟩ := hnew i hi
        exact ⟨t', h', .inl (up i hi y hy ▸ h'')⟩

/-- A part of a drawing without pieces has an empty figure, and no ends above. -/
theorem HasNames.eq_nil {E : Type*} {b : Drawings K} {d : drawingRow K [] ⟶ b}
    {r s : List ((L × Bool) × E)} (h : HasNames K d r s []) : picture K d = ∅ ∧ b = [] := by
  rcases d with _ | ⟨d, l⟩
  · exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, T, t, -, -, -, -, -, h⟩ := h.exists_of_cons
    exact absurd h.symm (by simp)

/-- **A drawing shows a connected graph exactly when its figure is connected.** -/
theorem isPreconnected_picture_iff {D : drawingRow K [] ⟶ drawingRow K []} :
    _root_.IsPreconnected (picture K D) ↔ IsConnectedDrawing K D := by
  refine ⟨isConnectedDrawing_of_isPreconnected, fun hD =>
    isPreconnected_of_forall_constant fun f hf x hx y hy => ?_⟩
  obtain ⟨T, hT, h₁, -, h₃⟩ := exists_hasNames_of_forall_isPreconnected D
    fun S hS hc x hx y hy => hc.constant (hf.mono hS) hx hy
  obtain ⟨i, hi⟩ := hD T hT h₁
  obtain ⟨t, ht, h | h⟩ := h₃ x hx
  · obtain ⟨t', ht', h' | h'⟩ := h₃ y hy
    · exact ((hi t ht).1 _ h).trans ((hi t' ht').1 _ h').symm
    · obtain rfl := (hi t' ht').2 h'
      obtain rfl := List.mem_singleton.1 ht
      simp [h'] at h
  · -- a single vertex without ends
    obtain rfl := (hi t ht).2 h
    rcases D with _ | ⟨d, l⟩
    · exact absurd hx (notMem_empty x)
    obtain ⟨_, _, _, _, T, t', hd, -, -, -, -, hT'⟩ := hT.exists_of_cons
    obtain rfl : T = [] := by simpa using congrArg List.length hT'
    obtain ⟨hd, rfl⟩ := hd.eq_nil
    have key : picture K (Quiver.Path.cons d l) ⊆ {(⟨l.1.1.length, d.length + 1 / 2⟩ : ℂ)} := by
      refine union_subset (hd.subset.trans (empty_subset _)) ?_
      simp [layerPicture, drawingRow]
    rw [key hx, key hy]

/-- The strands of a drawing that is not empty may all have the name `i`. -/
theorem exists_hasNames_const (i : Bool) {f : drawingRow K [] ⟶ drawingRow K []} (hf : f ≠ 𝟙 _) :
    ∃ T : List (NamedVertex obj Bool ⊕ Bool), HasNames K f [] [] T ∧ T ≠ [] ∧
      ∀ t ∈ T, ∀ j ∈ pieceNames t, j = i := by
  obtain ⟨T, hT, -⟩ := exists_hasNames_colour (K := K) (fun _ => ()) f
  refine ⟨_, hT.rename fun _ => i, fun h => hf ?_, List.forall_mem_map.2 fun t _ => by
    simp [pieceNames_renamePiece]⟩
  obtain rfl := List.map_eq_nil_iff.1 h
  exact eq_id_of_picture_eq_empty hT.eq_nil.1

/-- Of two parts of a connected drawing, one above the other with no strand between them, one is
empty. -/
theorem IsConnectedDrawing.eq_id_or_eq_id {f g : drawingRow K [] ⟶ drawingRow K []}
    (h : IsConnectedDrawing K (f ≫ g)) : f = 𝟙 _ ∨ g = 𝟙 _ := by
  by_contra! hfg
  obtain ⟨T, hT, hT₀, hT₁⟩ := exists_hasNames_const true hfg.1
  obtain ⟨S, hS, hS₀, hS₁⟩ := exists_hasNames_const false hfg.2
  obtain ⟨i, hi⟩ := h (T ++ S) (hT.comp hS) (List.forall_mem_append.2
    ⟨fun t ht i hi j hj => (hT₁ t ht i hi).trans (hT₁ t ht j hj).symm,
      fun t ht i hi j hj => (hS₁ t ht i hi).trans (hS₁ t ht j hj).symm⟩)
  obtain ⟨t, T, rfl⟩ := List.exists_cons_of_ne_nil hT₀
  obtain ⟨s, S, rfl⟩ := List.exists_cons_of_ne_nil hS₀
  have h₁ : ∀ t' ∈ t :: T ++ s :: S, ∃ j, j ∈ pieceNames t' := fun t' ht' =>
    List.exists_mem_of_ne_nil _ fun h => by simpa using congrArg List.length ((hi t' ht').2 h)
  obtain ⟨j, hj⟩ := h₁ t (by simp)
  obtain ⟨k, hk⟩ := h₁ s (by simp)
  exact Bool.noConfusion ((hT₁ t (by simp) j hj).symm.trans (((hi t (by simp)).1 j hj).trans
    (((hi s (by simp)).1 k hk).symm.trans (hS₁ s (by simp) k hk))))

/-- The parts of an empty drawing are empty. -/
theorem eq_id_of_comp_eq_id {f g : drawingRow K [] ⟶ drawingRow K []} (h : f ≫ g = 𝟙 _) :
    f = 𝟙 _ ∧ g = 𝟙 _ := by
  rcases g with _ | ⟨g, l⟩
  · exact ⟨h, rfl⟩
  · exact absurd h.symm (Quiver.Path.nil_ne_cons (V := Rows (pieceDom K) (pieceCod K)) _ l)

/-- Closed parts of a connected drawing may change places. -/
theorem IsConnectedDrawing.comp_comm {f g h k : drawingRow K [] ⟶ drawingRow K []}
    (hc : IsConnectedDrawing K (f ≫ (g ≫ h) ≫ k)) : f ≫ (g ≫ h) ≫ k = f ≫ (h ≫ g) ≫ k := by
  have e : f ≫ (g ≫ h) ≫ k = (f ≫ g) ≫ h ≫ k := by simp
  rw [e] at hc
  obtain h₁ | h₁ := hc.eq_id_or_eq_id
  · obtain ⟨rfl, rfl⟩ := eq_id_of_comp_eq_id h₁
    simp
  · obtain ⟨rfl, rfl⟩ := eq_id_of_comp_eq_id h₁
    simp

end CategoryTheory.PivotalCategoryB
