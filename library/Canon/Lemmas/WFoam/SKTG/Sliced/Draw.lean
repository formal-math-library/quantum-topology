import Canon.Lemmas.WFoam.SKTG.Sliced.Flat
import Canon.Lemmas.WFoam.SKTG.Sliced.Refines
import Canon.Lemmas.WFoam.SKTG.Sliced.Whisker

/-!
# Planar graphs are drawn by sliced diagrams

A planar graph whose vertices can be drawn is drawn by a sliced diagram: its edges are arcs with one
minimum, and its vertices stand above their half-edges.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {W W' N : List (SimpleTangle I ℕ × ℕ)}
  {e : Port → TangleEnd I} {σ : Port → Port} {p q : List (TangleEnd I)} {s : ℕ → Bool}

theorem map_fst_whisk : (whisk p q W).map Prod.fst = (W.map Prod.fst).map (Layer.whisker p q) := by
  simp [whisk]

theorem map_snd_whisk : (whisk p q W).map Prod.snd = W.map Prod.snd := by
  simp [whisk]

/-- Vertical strands beside a sliced diagram stay where they are. -/
theorem Fits.row_whisk {L P Q : List Foot} (h : Fits L W) (hp : P.length = p.length) :
    row (P ++ (L ++ Q)) (whisk p q W) = P ++ (row L W ++ Q) ∧
      pieces (P ++ (L ++ Q)) (whisk p q W) = pieces L W := by
  obtain ⟨h₁, h₂⟩ := Sliced.row_whisk hp (L ++ Q) q W
  rw [h₁, h₂]
  clear h₁ h₂
  suffices h : row (L ++ Q) W = row L W ++ Q ∧ pieces (L ++ Q) W = pieces L W from
    ⟨congrArg _ h.1, h.2⟩
  induction h with
  | nil L => exact ⟨rfl, rfl⟩
  | node h _ ih | cap h _ _ ih | cup h _ ih | cross h _ _ _ ih =>
    rw [row_of_length h, pieces_of_length h, List.append_assoc, row_of_length h, pieces_of_length h]
    simp only [feet, ending, List.append_assoc, List.cons_append] at ih ⊢
    exact ⟨ih.1, by rw [ih.2]⟩

/-- A sliced diagram contains one with the property `Q`, between vertical strands. -/
def Contains (Q : List (SimpleTangle I ℕ × ℕ) → Prop) (W : List (SimpleTangle I ℕ × ℕ)) : Prop :=
  ∃ B N C p q, Q N ∧ W = B ++ whisk p q N ++ C

@[simp] theorem whisk_nil : whisk [] [] W = W := by
  have h : ∀ l : SimpleTangle I ℕ × ℕ, Prod.map (Layer.whisker [] []) id l = l := fun l => by
    simp [Prod.map, Layer.whisker]
  exact (List.map_congr_left fun l _ => h l).trans (List.map_id _)

theorem Contains.append {Q : List (SimpleTangle I ℕ × ℕ) → Prop} (h : Contains Q W)
    (A C : List (SimpleTangle I ℕ × ℕ)) (p q : List (TangleEnd I)) :
    Contains Q (A ++ whisk p q W ++ C) := by
  obtain ⟨B, N, C', p', q', hN, rfl⟩ := h
  exact ⟨A ++ whisk p q B, N, whisk p q C' ++ C, p ++ p', q' ++ q, hN, by
    simp [Sliced.whisk, Layer.whisker]⟩

/-- The numbers of the elementary tangles of a sliced diagram differ. Those in `own` are kept for
its crossings, and the others are at least `k`. -/
structure Numbered (k : ℕ) (own : List ℕ) (W : List (SimpleTangle I ℕ × ℕ)) : Prop where
  nodup : (W.map Prod.snd).Nodup
  le_or_mem : ∀ j ∈ W.map Prod.snd, k ≤ j ∨ j ∈ own
  le : ∀ j ∈ minima W, k ≤ j

/-- The sliced diagram `N` ends the strands that run up to the places `w`. Its pieces are those that
reach these places and the pieces `inner`, cut at the minima. -/
structure Closes (bot : ℕ → List (TangleEnd I)) (e : Port → TangleEnd I)
    (inner : List (Port × Port)) (w : List Port) (N : List (SimpleTangle I ℕ × ℕ)) : Prop where
  path : IsPath TangleEnd.flip bot (fun _ => []) (w.map e) (N.map Prod.fst) []
  refines : ∀ L : List Foot, L.map Prod.snd = (w.map e).map Prod.snd → ∃ ms, ms.Perm (minima N) ∧
    Refines ms (List.zipWith piece L w ++ inner) (pieces L N)

/-- The strand on the left of `N`, with the end `a`, runs around `N` from the right, above a minimum
with the number `i` and below a maximum with the number `j`. The other ends are `q`. -/
def bend (a : TangleEnd I) (q : List (TangleEnd I)) (i j : ℕ) (N : List (SimpleTangle I ℕ × ℕ)) :
    List (SimpleTangle I ℕ × ℕ) :=
  (([], .cup a.flip, q ++ [a]), i) :: (whisk [a.flip] [a] N ++ [(([], .cap a, []), j)])

theorem minima_bend (a : TangleEnd I) (i j : ℕ) : minima (bend a q i j N) = i :: minima N := by
  rw [bend, ← List.singleton_append, minima_append, minima_append, minima_whisk]
  simp [minima, Piece.cup, Piece.cap]

theorem signs_bend (a : TangleEnd I) (i j : ℕ) : signs (bend a q i j N) = signs N := by
  rw [bend, ← List.singleton_append, signs_append, signs_append, signs_whisk]
  simp [signs, Piece.cup, Piece.cap]

theorem refines_bend {i : ℕ} {t : Bool} {f x : Port} {R : List (Port × Port)} :
    Refines [i] (piece (f, t) x :: R)
      (piece (.inl (.over i, t), t) x :: piece (f, t) (.inl (.over i, !t)) :: R) := by
  cases t
  · exact .cut (.perm (.refl _)) (.refl _)
  · exact .cut (.perm (.refl _)) (.swap ..)

variable {own : List ℕ} {inner : List (Port × Port)} {u v : List Port} {x : Port}

/-- The half-edges around a vertex may begin with the next one. -/
theorem Closes.bend (hbot : ∀ v, (bot v).length = 3) (h : Closes bot e inner (x :: u) N) (i j : ℕ) :
    Closes bot e inner (u ++ [x]) (bend (e x) (u.map e) i j N) := by
  refine ⟨⟨by simp [Layer.dom, Piece.dom, Piece.cup], ?_⟩, fun L hL => ?_⟩
  · rw [List.map_append (l₁ := whisk ..), map_fst_whisk]
    refine SlicedTangle.isPath_append (t := [(e x).flip] ++ [] ++ [e x]) ?_ ?_
    · simpa [Layer.cod, Piece.cod, Piece.cup] using
        SlicedTangle.isPath_whisker [(e x).flip] [e x] h.path
    · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap]
  · rw [List.map_append, List.map_append] at hL
    obtain ⟨Lu, F, rfl, hu, hF⟩ := List.map_eq_append_iff.1 hL
    obtain ⟨⟨f, t⟩, rfl, ht⟩ := List.map_eq_singleton_iff.1 hF
    obtain rfl : t = (e x).2 := by simpa using ht
    set t := (e x).2 with ht'
    have h₁ : next (I := I) (Lu ++ [(f, t)]) (([], .cup (e x).flip, u.map e ++ [e x]), i) =
        [(.inl (.over i, !t), !t)] ++ ((.inl (.over i, t), t) :: Lu ++ [(f, t)]) := by
      simp [next, feet, Piece.cup, TangleEnd.flip, ← ht']
    have h₂ : List.map Prod.snd ((.inl (.over i, t), t) :: Lu) =
        ((x :: u).map e).map Prod.snd := by simp [hu, ← ht']
    obtain ⟨h₀, h₅⟩ := fits_of_isPath hbot (fun _ => rfl) h.path h₂
    obtain ⟨h₃, h₄⟩ := h₀.row_whisk (P := [(.inl (.over i, !t), !t)]) (p := [(e x).flip])
      (q := [e x]) (Q := [(f, t)]) rfl
    have h₆ : row ((.inl (.over i, t), t) :: Lu) N = [] := List.map_eq_nil_iff.1 h₅
    obtain ⟨ms, h₇, h₈⟩ := h.refines _ h₂
    refine ⟨ms ++ [i], ?_, ?_⟩
    · rw [minima_bend]
      exact (List.perm_append_singleton i ms).trans (h₇.cons i)
    · have h₉ : pieces (Lu ++ [(f, t)]) (Sliced.bend (e x) (u.map e) i j N) =
          pieces ((.inl (.over i, t), t) :: Lu) N ++ [piece (f, t) (.inl (.over i, !t))] := by
        rw [Sliced.bend, pieces, h₁, pieces_append, h₃, h₄, h₆]
        simp [ending, pieces, Piece.cup, Piece.cap]
      rw [h₉]
      refine Refines.trans ?_ (h₈.append _)
      have hlen : Lu.length = u.length := by simpa using congrArg List.length hu
      rw [List.zipWith_append hlen]
      refine .perm_left ?_ (refines_bend.perm_right ?_) (L' := piece (f, t) x ::
        (List.zipWith piece Lu u ++ inner))
      · rw [List.append_assoc]
        exact List.perm_middle
      · exact (List.perm_append_singleton _ _).symm.cons _

/-- The half-edges `w` around a vertex can be drawn, whatever the numbers used before. -/
def Drawable (bot : ℕ → List (TangleEnd I)) (e : Port → TangleEnd I) (s : ℕ → Bool) (own : List ℕ)
    (inner : List (Port × Port)) (Q : List (SimpleTangle I ℕ × ℕ) → Prop) (w : List Port) : Prop :=
  ∀ k, (∀ j ∈ own, j < k) → ∃ N, Closes bot e inner w N ∧ Numbered k own N ∧
    (∀ a ∈ signs N, s a.1 = a.2) ∧ Contains Q N

variable {Q : List (SimpleTangle I ℕ × ℕ) → Prop}

theorem Drawable.rotate (hbot : ∀ v, (bot v).length = 3)
    (h : Drawable bot e s own inner Q (u ++ v)) : Drawable bot e s own inner Q (v ++ u) := by
  induction u generalizing v with
  | nil => simpa using h
  | cons x u ih =>
    suffices h' : Drawable bot e s own inner Q (u ++ v ++ [x]) by
      simpa using ih (v := v ++ [x]) (by simpa using h')
    intro k hk
    obtain ⟨N, h₁, h₂, h₃, h₄⟩ := h (k + 2) fun j hj => (hk j hj).trans (by omega)
    rw [List.cons_append] at h₁
    have h₅ : ∀ j ∈ N.map Prod.snd, j ≠ k ∧ j ≠ k + 1 := fun j hj => by
      rcases h₂.le_or_mem j hj with h | h
      · omega
      · have := hk j h
        omega
    have h₆ : (bend (e x) ((u ++ v).map e) k (k + 1) N).map Prod.snd =
        k :: (N.map Prod.snd ++ [k + 1]) := by
      simp [bend, whisk]
    refine ⟨_, h₁.bend hbot k (k + 1), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [h₆, List.nodup_cons, List.nodup_append]
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨⟨fun h => (h₅ k h).1 rfl, by omega⟩, h₂.nodup, by simp, ?_⟩
      rintro j hj _ rfl
      exact (h₅ j hj).2
    · rw [h₆]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | hj | rfl)
      · exact Or.inl le_rfl
      · exact (h₂.le_or_mem j hj).imp_left fun h => by omega
      · exact Or.inl (by simp)
    · rw [minima_bend]
      exact List.forall_mem_cons.2 ⟨le_rfl, fun j hj => le_trans (by omega) (h₂.le j hj)⟩
    · rwa [signs_bend]
    · exact h₄.append [_] [_] _ _

/-- The edges with the half-edges `X`, from their start to their end. -/
def edges (σ : Port → Port) (e : Port → TangleEnd I) (X : List Port) : List (Port × Port) :=
  (X.filter fun x => (e x).2).map fun x => (σ x, x)

/-- The sliced diagram `W` draws the graph with the vertices `C` and the open half-edges `r`. -/
structure Shows (bot : ℕ → List (TangleEnd I)) (σ : Port → Port) (e : Port → TangleEnd I)
    (s : ℕ → Bool) (n : ℕ) (own : List Port → List ℕ) (inner : List Port → List (Port × Port))
    (Q : List Port → List (SimpleTangle I ℕ × ℕ) → Prop) (C : List (List Port)) (r : List Port)
    (W : List (SimpleTangle I ℕ × ℕ)) : Prop where
  path : IsPath TangleEnd.flip bot (fun _ => []) [] (W.map Prod.fst) (r.map e)
  numbered : Numbered n (C.flatMap own) W
  signed : ∀ a ∈ signs W, s a.1 = a.2
  contains : ∀ w ∈ C, Contains (Q w) W
  refines : ∃ ms, ms.Perm (minima W) ∧ Refines ms (edges σ e (r ++ C.flatten) ++ C.flatMap inner)
    (pieces [] W ++ List.zipWith piece (row [] W) r)

theorem edges_append (X Y : List Port) : edges σ e (X ++ Y) = edges σ e X ++ edges σ e Y := by
  simp [edges]

theorem edges_perm {X Y : List Port} (h : X.Perm Y) : (edges σ e X).Perm (edges σ e Y) :=
  (h.filter _).map _

/-- An edge is drawn as an arc with a minimum. -/
theorem refines_cup {x y : Port} (hx : σ x = y) (hy : σ y = x) (he : e y = (e x).flip) (j : ℕ)
    (R : List (Port × Port)) : Refines [j] (edges σ e [x, y] ++ R)
      (piece (.inl (.over j, (e x).2), (e x).2) x ::
        piece (.inl (.over j, !(e x).2), !(e x).2) y :: R) := by
  cases h : (e x).2
  · simpa [edges, he, TangleEnd.flip, h, hy, piece] using .cut (.perm (.refl _)) (.refl _)
  · simpa [edges, he, TangleEnd.flip, h, hx, piece] using .cut (.perm (.refl _)) (.swap ..)

theorem exists_lt (n : ℕ) (l : List ℕ) : ∃ k, n ≤ k ∧ ∀ j ∈ l, j < k := by
  induction l with
  | nil => exact ⟨n, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons i l ih =>
    obtain ⟨k, h₁, h₂⟩ := ih
    exact ⟨max k (i + 1), le_max_of_le_left h₁, List.forall_mem_cons.2
      ⟨lt_max_of_lt_right i.lt_succ_self, fun j hj => lt_max_of_lt_left (h₂ j hj)⟩⟩

/-- **A planar graph whose vertices can be drawn is drawn by a sliced diagram.** -/
theorem Flat.exists_shows (hbot : ∀ v, (bot v).length = 3) {n : ℕ} {own : List Port → List ℕ}
    {inner : List Port → List (Port × Port)} {Q : List Port → List (SimpleTangle I ℕ × ℕ) → Prop}
    {C : List (List Port)} {r : List Port} (h : Flat σ (r :: C))
    (hσ : ∀ x ∈ r ++ C.flatten, σ x ∈ r ++ C.flatten ∧ σ (σ x) = x ∧ σ x ≠ x)
    (hd : (r ++ C.flatten).Nodup) (he : ∀ x ∈ r ++ C.flatten, σ (σ x) = x ∧ e (σ x) = (e x).flip)
    (hown : (C.flatMap own).Nodup) (hC : ∀ w ∈ C, (∀ j ∈ own w, j < n) ∧
      Drawable bot e s (own w) (inner w) (Q w) w) : ∃ W, Shows bot σ e s n own inner Q C r W := by
  refine Flat.induction
    (P := fun C r => (∀ x ∈ r ++ C.flatten, σ (σ x) = x ∧ e (σ x) = (e x).flip) →
      (C.flatMap own).Nodup → (∀ w ∈ C, (∀ j ∈ own w, j < n) ∧
        Drawable bot e s (own w) (inner w) (Q w) w) → ∃ W, Shows bot σ e s n own inner Q C r W)
    (fun _ _ _ => ?_) (fun C p q x ih he hown hC => ?_) (fun C p u v q ih he hown hC => ?_)
    (fun C C' r hp ih he hown hC => ?_) hσ hd h he hown hC
  · exact ⟨[], rfl, ⟨List.nodup_nil, by simp, by simp [minima]⟩, by simp [signs], by simp, [],
      .refl _, .perm (.refl _)⟩
  · obtain ⟨W, h⟩ := ih (fun y hy => he y (by simp at hy ⊢; tauto)) hown hC
    obtain ⟨j, hj, hW⟩ := exists_lt n (W.map Prod.snd)
    obtain ⟨-, hr⟩ := fits_of_isPath hbot (fun _ => rfl) h.path (L := []) rfl
    rw [List.map_append, List.map_append] at hr
    obtain ⟨Lp, Lq, hL, hp, hq⟩ := List.map_eq_append_iff.1 hr
    have hp' : Lp.length = (p.map e).length := by simpa using congrArg List.length hp
    have hrow : row [] (W ++ [((p.map e, .cup (e x), q.map e), j)]) =
        Lp ++ (.inl (.over j, (e x).2), (e x).2) :: (.inl (.over j, !(e x).2), !(e x).2) :: Lq := by
      rw [row_append, hL, row_of_length hp']
      rfl
    obtain ⟨hx, hex⟩ := he x (by simp)
    obtain ⟨ms, h₁, h₂⟩ := h.refines
    refine ⟨W ++ [((p.map e, .cup (e x), q.map e), j)], ?_, ⟨?_, ?_, ?_⟩, ?_, fun w hw => ?_,
      ms ++ [j], ?_, ?_⟩
    · rw [List.map_append]
      refine SlicedTangle.isPath_append h.path ?_
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, hex]
    · rw [List.map_append, List.nodup_append]
      refine ⟨h.numbered.nodup, List.nodup_singleton _, fun i hi k hk e => ?_⟩
      obtain rfl := List.mem_singleton.1 hk
      exact (hW i hi).ne e
    · rw [List.map_append]
      exact List.forall_mem_append.2 ⟨h.numbered.le_or_mem, by simp [hj]⟩
    · rw [minima_append]
      exact List.forall_mem_append.2 ⟨h.numbered.le, by simp [hj, minima, Piece.cup]⟩
    · rw [signs_append, List.forall_mem_append]
      exact ⟨h.signed, by simp [signs, Piece.cup]⟩
    · simpa using (h.contains w hw).append [] [_] [] []
    · rw [minima_append]
      exact h₁.append_right _
    · rw [hL, List.zipWith_append (by simpa using hp')] at h₂
      rw [hrow, List.zipWith_append (by simpa using hp'), List.zipWith_cons_cons,
        List.zipWith_cons_cons, pieces_append]
      generalize hA : piece _ x = A
      generalize hB : piece _ (σ x) = B
      have h₃ := refines_cup rfl hx hex j (edges σ e (p ++ q ++ C.flatten) ++ C.flatMap inner)
      rw [hA, hB] at h₃
      refine .trans (.perm_left ?_ h₃) (.perm_left (List.perm_append_comm (l₁ := [A, B]))
        ((h₂.append [A, B]).perm_right ?_))
      · rw [← List.append_assoc, ← edges_append]
        refine (edges_perm (List.perm_iff_count.2 fun y => ?_)).append_right _
        simp only [List.count_append, List.count_cons, List.count_nil]
        omega
      · have h₄ : pieces (row [] W) [((p.map e, .cup (e x), q.map e), j)] = [] := by
          simp [pieces, ending, Piece.cup]
        rw [h₄, List.append_nil, List.append_assoc]
        refine List.Perm.append_left _ (List.perm_iff_count.2 fun y => ?_)
        simp only [List.count_append, List.count_cons, List.count_nil]
        omega
  · rw [List.flatMap_cons, List.nodup_append] at hown
    rw [List.forall_mem_cons] at hC
    obtain ⟨W, h⟩ := ih (fun y hy => he y (by simp at hy ⊢; tauto)) hown.2.1 hC.2
    obtain ⟨k, hk, hW⟩ := exists_lt n (W.map Prod.snd)
    obtain ⟨N, h₁, h₂, h₃, h₄⟩ := hC.1.2.rotate hbot k fun j hj => (hC.1.1 j hj).trans_le hk
    obtain ⟨-, hr⟩ := fits_of_isPath hbot (fun _ => rfl) h.path (L := []) rfl
    rw [List.map_append, ← List.append_assoc, List.map_append, List.map_append,
      List.map_append] at hr
    obtain ⟨Lp, L, hL, hp, hr⟩ := List.map_eq_append_iff.1 hr
    obtain ⟨Lw, Lq, rfl, hw, hq⟩ := List.map_eq_append_iff.1 hr
    have hp' : Lp.length = (p.map e).length := by simpa using congrArg List.length hp
    have hw' : Lw.length = (v ++ u).length := by simpa using congrArg List.length hw
    obtain ⟨h₅, h₆⟩ := fits_of_isPath hbot (fun _ => rfl) h₁.path hw
    obtain ⟨h₇, h₈⟩ := h₅.row_whisk (q := q.map e) (Q := Lq) hp'
    rw [List.map_eq_nil_iff.1 h₆] at h₇
    obtain ⟨ms, h₉, h₁₀⟩ := h.refines
    obtain ⟨ms', h₁₁, h₁₂⟩ := h₁.refines Lw hw
    refine ⟨W ++ whisk (p.map e) (q.map e) N, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ms' ++ ms, ?_, ?_⟩
    · rw [List.map_append, map_fst_whisk]
      refine SlicedTangle.isPath_append h.path ?_
      simpa using SlicedTangle.isPath_whisker (p.map e) (q.map e) h₁.path
    · rw [List.map_append, map_snd_whisk, List.nodup_append]
      refine ⟨h.numbered.nodup, h₂.nodup, ?_⟩
      rintro i hi _ hi' rfl
      rcases h₂.le_or_mem i hi' with hi' | hi'
      · exact absurd (hW i hi) (by omega)
      · rcases h.numbered.le_or_mem i hi with hi | hi
        · exact absurd (hC.1.1 i hi') (by omega)
        · exact hown.2.2 i hi' i hi rfl
    · rw [List.map_append, map_snd_whisk, List.forall_mem_append, List.flatMap_cons]
      exact ⟨fun j hj => (h.numbered.le_or_mem j hj).imp_right (List.mem_append_right _),
        fun j hj => (h₂.le_or_mem j hj).imp hk.trans (List.mem_append_left _)⟩
    · rw [minima_append, minima_whisk, List.forall_mem_append]
      exact ⟨h.numbered.le, fun j hj => hk.trans (h₂.le j hj)⟩
    · rw [signs_append, signs_whisk, List.forall_mem_append]
      exact ⟨h.signed, h₃⟩
    · refine List.forall_mem_cons.2 ⟨?_, fun w hw => ?_⟩
      · simpa using h₄.append W [] _ _
      · simpa using (h.contains w hw).append [] (whisk (p.map e) (q.map e) N) [] []
    · rw [minima_append, minima_whisk]
      exact List.perm_append_comm.trans (h₉.append h₁₁)
    · rw [pieces_append, row_append, hL, h₇, h₈, List.nil_append,
        List.zipWith_append (by simpa using hp')]
      rw [hL, ← List.append_assoc v, List.zipWith_append (by simpa using hp'),
        List.zipWith_append hw'] at h₁₀
      refine (Refines.perm_left ?_ (h₁₀.append (inner (u ++ v)))).trans (.perm_left ?_
        ((h₁₂.append
          (pieces [] W ++ (List.zipWith piece Lp p ++ List.zipWith piece Lq q))).perm_right ?_))
      · rw [List.flatMap_cons]
        refine (List.Perm.append (edges_perm (List.perm_iff_count.2 fun y => ?_))
          List.perm_append_comm).trans (.of_eq (List.append_assoc ..).symm)
        simp only [List.count_append, List.flatten_cons]
        omega
      · refine List.perm_iff_count.2 fun y => ?_
        simp only [List.count_append]
        omega
      · refine List.perm_iff_count.2 fun y => ?_
        simp only [List.count_append]
        omega
  · obtain ⟨W, h⟩ := ih (fun y hy => he y (by simpa [hp.mem_iff] using hy))
      ((hp.flatMap_right own).nodup_iff.2 hown) fun w hw => hC w (hp.subset hw)
    obtain ⟨ms, h₁, h₂⟩ := h.refines
    refine ⟨W, h.path, ⟨h.numbered.nodup, fun j hj => ?_, h.numbered.le⟩, h.signed,
      fun w hw => ?_, ms, h₁, h₂.perm_left ?_⟩
    · exact (h.numbered.le_or_mem j hj).imp_right fun h => (hp.flatMap_right own).subset h
    · exact h.contains w (hp.symm.subset hw)
    · exact ((edges_perm (hp.flatten.append_left r)).append (hp.flatMap_right inner)).symm

end WFoamB.SKTG.Sliced
