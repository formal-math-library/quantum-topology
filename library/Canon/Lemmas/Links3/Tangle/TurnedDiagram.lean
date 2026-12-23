/-
Sliced diagrams turned by half a turn.
-/
import Canon.Lemmas.Links3.Tangle.BundleCrossing
import Canon.Lemmas.Links3.Tangle.NestedArcs

/-!
# Diagrams turned by half a turn

Every sliced diagram of a ribbon graph from `s` to `t` can be turned by half a turn, into a diagram
from the dual row of `t` to the dual row of `s`.  A diagram below nested caps slides through the
caps and is turned, on both sides.

## Main results

* `turnWord`: the turned diagram.
* `wordEquivalent_turn_left`, `wordEquivalent_turn_right`: a diagram slides through nested caps.
-/

universe u v

namespace Published3

open Diagram.Layered Piece SlicedWord SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The dual row of two juxtaposed rows. -/
theorem dualEnds_append (s t : List (TangleEnd I)) :
    dualEnds (s ++ t) = dualEnds t ++ dualEnds s := by
  simp [dualEnds]

/-- The nested caps of two juxtaposed rows. -/
theorem capsWord_append (s t : List (TangleEnd I)) : (capsWord (s ++ t) : List (SimpleTangle I K)) =
    (capsWord s).map (Layer.whisker (dualEnds t) t) ++ capsWord t := by
  induction s with
  | nil => simp [capsWord]
  | cons a s ih => simp [capsWord, ih, Layer.whisker, dualEnds]

/-- An elementary tangle turned by half a turn. -/
def turnPiece (bot top : K → List (TangleEnd I)) : ElementaryTangle I K → List (SimpleTangle I K)
  | .inl k => couponTurnedLeft bot top k
  | .inr (.inl x) => [([], cup x.flip, [])]
  | .inr (.inr (.inl x)) => [([], cap x.flip, [])]
  | .inr (.inr (.inr (x, y, over))) => [([], cross x.flip y.flip over, [])]

/-- The coupon turned by half a turn is a diagram between the dual rows. -/
theorem isPath_couponTurnedLeft (k : K) : IsPath TangleEnd.flip bot top (dualEnds (top k))
    (couponTurnedLeft bot top k) (dualEnds (bot k)) := by
  have h1 := isPath_whisker (dualEnds (top k)) []
    (isPath_cupsWord (bot := bot) (top := top) (bot k))
  have h2 := isPath_whisker [] (dualEnds (bot k))
    (isPath_capsWord (bot := bot) (top := top) (top k))
  simp only [List.append_nil, List.nil_append] at h1 h2
  exact isPath_append h1 ⟨by simp [Layer.dom, Piece.dom, node], by
    simpa [Layer.cod, Piece.cod, node] using h2⟩

/-- The coupon turned by half a turn in the other direction is a diagram between the same rows. -/
theorem isPath_couponTurnedRight (k : K) : IsPath TangleEnd.flip bot top (dualEnds (top k))
    (couponTurnedRight bot top k) (dualEnds (bot k)) := by
  have h1 := isPath_whisker [] (dualEnds (top k))
    (isPath_cupsWord (bot := bot) (top := top) (dualEnds (bot k)))
  have h2 := isPath_whisker (dualEnds (bot k)) []
    (isPath_capsWord (bot := bot) (top := top) (dualEnds (top k)))
  simp only [List.append_nil, List.nil_append, dualEnds_dualEnds] at h1 h2
  exact isPath_append h1 ⟨by simp [Layer.dom, Piece.dom, node], by
    simpa [Layer.cod, Piece.cod, node] using h2⟩

/-- An elementary tangle turned by half a turn is a diagram between the dual rows. -/
theorem isPath_turnPiece (g : ElementaryTangle I K) :
    IsPath TangleEnd.flip bot top (dualEnds (g.top top)) (turnPiece bot top g)
      (dualEnds (g.bottom bot)) := by
  rcases g with k | x | x | ⟨x, y, over⟩
  · exact isPath_couponTurnedLeft k
  all_goals simp [turnPiece, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross,
    dualEnds, ElementaryTangle.top, ElementaryTangle.bottom]

section Piece

attribute [local simp] IsPath Layer.dom Layer.cod Piece.dom Piece.cod Layer.whisker cup cap cross
  node ElementaryTangle.bottom ElementaryTangle.top turnPiece capsWord dualEnds

/-- A crossing slides through nested caps on its left. -/
theorem wordEquivalent_turn_cross (x y : TangleEnd I) (over : Bool) :
    WordEquivalent (FramedMove bot top) bot top [x.flip, y.flip, x, y]
      [([x.flip, y.flip], cross x y over, []), ([x.flip], cap y, [x]), ([], cap x, [])]
      [([], cross x.flip y.flip over, [x, y]), ([y.flip], cap x, [y]), ([], cap y, [])] [] := by
  have h1 : WordEquivalent (FramedMove bot top) bot top [x.flip, y.flip, x, y]
      [([x.flip, y.flip], cross x y over, []), ([x.flip], cap y, [x]), ([], cap x, [])]
      [([x.flip], cross y.flip x (!over), [y]), ([x.flip, x], cap y, []), ([], cap x, [])] [] :=
    .replace (.slide_cap x y over) [] [([], cap x, [])] [x.flip] [] (by simp) (by simp) (by simp)
      (by simp)
  have h2 : WordEquivalent (FramedMove bot top) bot top [x.flip, y.flip, x, y]
      [([x.flip], cross y.flip x (!over), [y]), ([], cap x, [y.flip, y]), ([], cap y, [])]
      [([x.flip], cross y.flip x (!over), [y]), ([x.flip, x], cap y, []), ([], cap x, [])] [] :=
    .replace (.interchange (cap x) (cap y) []) [([x.flip], cross y.flip x (!over), [y])] [] [] []
      (by simp) (by simp) (by simp) (by simp)
  have h3 : WordEquivalent (FramedMove bot top) bot top [x.flip, y.flip, x, y]
      [([x.flip], cross y.flip x (!over), [y]), ([], cap x, [y.flip, y]), ([], cap y, [])]
      [([], cross x.flip y.flip over, [x, y]), ([y.flip], cap x, [y]), ([], cap y, [])] [] :=
    .replace (.slide_cap y.flip x (!over)) [] [([], cap y, [])] [] [y] (by simp) (by simp)
      (by simp) (by simp)
  exact h1.trans (h2.symm.trans h3)

/-- A cup slides through nested caps on its left. -/
theorem wordEquivalent_turn_cup (x : TangleEnd I) :
    WordEquivalent (FramedMove bot top) bot top [x, x.flip]
      [([x, x.flip], cup x, []), ([x], cap x, [x.flip]), ([], cap x.flip, [])]
      [([], cap x.flip, [])] [] :=
  .replace (.zigzag_left x) [] [([], cap x.flip, [])] [x] [] (by simp) (by simp) (by simp)
    (by simp)

/-- A cap slides through nested caps on its left. -/
theorem wordEquivalent_turn_cap (x : TangleEnd I) :
    WordEquivalent (FramedMove bot top) bot top [x.flip, x]
      [([], cup x.flip, [x.flip, x]), ([x.flip], cap x.flip, [x]), ([], cap x, [])]
      [([], cap x, [])] [] :=
  .replace (.zigzag_right x.flip) [] [([], cap x, [])] [] [x] (by simp) (by simp) (by simp)
    (by simp)

end Piece

/-- A coupon slides through nested caps on its left and is turned. -/
theorem wordEquivalent_turn_coupon (k : K) :
    WordEquivalent (FramedMove bot top) bot top (dualEnds (top k) ++ bot k)
      ((dualEnds (top k), node k, []) :: capsWord (top k))
      ((couponTurnedLeft bot top k).map (Layer.whisker [] (bot k)) ++ capsWord (bot k)) [] := by
  have hI : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)), FramedMove bot top
      [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] := FramedMove.interchange
  have hn : IsPath TangleEnd.flip bot top (bot k) [([], node k, [])] (top k) :=
    ⟨by simp [Layer.dom, Piece.dom, node], by simp [Layer.cod, Piece.cod, node, IsPath]⟩
  have hcaps := isPath_capsWord (bot := bot) (top := top)
  have hcups := isPath_cupsWord (bot := bot) (top := top)
  -- the caps above the coupon and the caps of the strands below it, in either order
  have h1 := WordEquivalent.interchange hI (hcaps (top k)) (hcaps (bot k))
  -- the coupon and the caps of the strands below it, in either order
  have h2 := (WordEquivalent.interchange hI hn (hcaps (bot k))).whisker (dualEnds (top k)) []
  have h3 := (wordEquivalent_zigzag_left (bot := bot) (top := top) (bot k)).whisker
    (dualEnds (top k)) []
  have h4 := isPath_whisker (dualEnds (top k)) (bot k) (hcups (bot k))
  have h5 := isPath_whisker (dualEnds (top k)) (dualEnds (bot k) ++ bot k) hn
  have h6 := isPath_whisker (dualEnds (top k)) [] hn
  simp only [List.append_nil, List.map_append, List.append_assoc, map_whisker_map_whisker,
    List.map_cons, List.map_nil] at h1 h2 h3 h4 h5 h6
  have k1 := (WordEquivalent.refl h4).append ((WordEquivalent.refl h5).append h1)
  have k2 := (WordEquivalent.refl h4).append (h2.append (.refl (hcaps (top k))))
  have k3 := h3.append ((WordEquivalent.refl h6).append (.refl (hcaps (top k))))
  rw [couponTurnedLeft]
  simp only [List.append_nil, List.nil_append, List.map_append, List.append_assoc,
    map_whisker_map_whisker, List.map_cons, map_whisker_nil, List.cons_append, Layer.whisker]
    at k1 k2 k3 ⊢
  exact (k1.trans (k2.trans k3)).symm

/-- A coupon slides through nested caps on its right and is turned in the other direction. -/
theorem wordEquivalent_turn_coupon_right (k : K) :
    WordEquivalent (FramedMove bot top) bot top (bot k ++ dualEnds (top k))
      (([], node k, dualEnds (top k)) :: capsWord (dualEnds (top k)))
      ((couponTurnedRight bot top k).map (Layer.whisker (bot k) []) ++
        capsWord (dualEnds (bot k))) [] := by
  have hI : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)), FramedMove bot top
      [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] := FramedMove.interchange
  have hn : IsPath TangleEnd.flip bot top (bot k) [([], node k, [])] (top k) :=
    ⟨by simp [Layer.dom, Piece.dom, node], by simp [Layer.cod, Piece.cod, node, IsPath]⟩
  have hcaps : ∀ s : List (TangleEnd I),
      IsPath TangleEnd.flip bot top (s ++ dualEnds s) (capsWord (dualEnds s)) [] := fun s => by
    simpa using isPath_capsWord (bot := bot) (top := top) (dualEnds s)
  have hcups : IsPath TangleEnd.flip bot top [] (cupsWord (dualEnds (bot k)))
      (dualEnds (bot k) ++ bot k) := by
    simpa using isPath_cupsWord (bot := bot) (top := top) (dualEnds (bot k))
  -- the caps above the coupon and the caps of the strands below it, in either order
  have h1 := (WordEquivalent.interchange hI (hcaps (bot k)) (hcaps (top k))).symm
  -- the coupon and the caps of the strands below it, in either order
  have h2 := (WordEquivalent.interchange hI (hcaps (bot k)) hn).symm.whisker [] (dualEnds (top k))
  have h3 := (wordEquivalent_zigzag_right (bot := bot) (top := top) (dualEnds (bot k))).whisker []
    (dualEnds (top k))
  have h4 := isPath_whisker (bot k) (dualEnds (top k)) hcups
  have h5 := isPath_whisker (bot k ++ dualEnds (bot k)) (dualEnds (top k)) hn
  have h6 := isPath_whisker [] (dualEnds (top k)) hn
  simp only [List.append_nil, List.map_append, List.append_assoc, map_whisker_map_whisker,
    List.map_cons, List.map_nil, dualEnds_dualEnds, List.nil_append] at h1 h2 h3 h4 h5 h6
  have k1 := (WordEquivalent.refl h4).append ((WordEquivalent.refl h5).append h1)
  have k2 := (WordEquivalent.refl h4).append (h2.append (.refl (hcaps (top k))))
  have k3 := h3.append ((WordEquivalent.refl h6).append (.refl (hcaps (top k))))
  rw [couponTurnedRight]
  simp only [List.append_nil, List.nil_append, List.map_append, List.append_assoc,
    map_whisker_map_whisker, List.map_cons, map_whisker_nil, List.cons_append, Layer.whisker]
    at k1 k2 k3 ⊢
  exact (k1.trans (k2.trans k3)).symm

section Piece

attribute [local simp] Piece.dom Piece.cod Layer.whisker cup cap cross ElementaryTangle.bottom
  ElementaryTangle.top turnPiece capsWord dualEnds

/-- An elementary tangle slides through nested caps on its left and is turned. -/
theorem wordEquivalent_turn_piece_left (g : ElementaryTangle I K) :
    WordEquivalent (IsotopyMove bot top) bot top (dualEnds (g.top top) ++ g.bottom bot)
      ((dualEnds (g.top top), g, []) :: capsWord (g.top top))
      ((turnPiece bot top g).map (Layer.whisker [] (g.bottom bot)) ++ capsWord (g.bottom bot))
      [] := by
  refine .mono (R := FramedMove bot top) (fun _ _ h => .inl h) ?_
  rcases g with k | x | x | ⟨x, y, over⟩
  · exact wordEquivalent_turn_coupon k
  · simpa using (wordEquivalent_turn_cap (bot := bot) (top := top) x).symm
  · simpa using wordEquivalent_turn_cup (bot := bot) (top := top) x
  · simpa using wordEquivalent_turn_cross (bot := bot) (top := top) x y over

/-- An elementary tangle slides through nested caps on its right and is turned. -/
theorem wordEquivalent_turn_piece_right (g : ElementaryTangle I K) :
    WordEquivalent (IsotopyMove bot top) bot top (g.bottom bot ++ dualEnds (g.top top))
      (([], g, dualEnds (g.top top)) :: capsWord (dualEnds (g.top top)))
      ((turnPiece bot top g).map (Layer.whisker (g.bottom bot) []) ++
        capsWord (dualEnds (g.bottom bot))) [] := by
  have hmono : ∀ M M', FramedMove bot top M M' → IsotopyMove bot top M M' := fun _ _ h => .inl h
  rcases g with k | x | x | ⟨x, y, over⟩
  · have h1 : WordEquivalent (IsotopyMove bot top) bot top (dualEnds (top k))
        (couponTurnedRight bot top k) (couponTurnedLeft bot top k) (dualEnds (bot k)) :=
      (WordEquivalent.of_rel (.inr (.inr ⟨k, rfl, rfl⟩)) (isPath_couponTurnedLeft k)
        (isPath_couponTurnedRight k)).symm
    have h2 := h1.whisker (bot k) []
    have h3 := isPath_capsWord (bot := bot) (top := top) (dualEnds (bot k))
    rw [List.append_nil, List.append_nil] at h2
    rw [dualEnds_dualEnds] at h3
    exact ((wordEquivalent_turn_coupon_right k).mono hmono).trans (h2.append (.refl h3))
  · simpa using (wordEquivalent_turn_cup (bot := bot) (top := top) x.flip).symm.mono hmono
  · simpa using (wordEquivalent_turn_cap (bot := bot) (top := top) x.flip).mono hmono
  · simpa using (wordEquivalent_turn_cross (bot := bot) (top := top) x.flip y.flip over).symm.mono
      hmono

end Piece

/-- A simple tangle slides through nested caps on its left and is turned. -/
theorem wordEquivalent_turn_layer_left (p : List (TangleEnd I)) (g : ElementaryTangle I K)
    (q : List (TangleEnd I)) :
    WordEquivalent (IsotopyMove bot top) bot top
      (dualEnds (p ++ (g.top top ++ q)) ++ (p ++ (g.bottom bot ++ q)))
      ((dualEnds (p ++ (g.top top ++ q)) ++ p, g, q) :: capsWord (p ++ (g.top top ++ q)))
      ((turnPiece bot top g).map (Layer.whisker (dualEnds q)
        (dualEnds p ++ (p ++ (g.bottom bot ++ q)))) ++ capsWord (p ++ (g.bottom bot ++ q))) [] := by
  have hg : IsPath TangleEnd.flip bot top (g.bottom bot) [([], g, [])] (g.top top) :=
    ⟨by simp [Layer.dom, ElementaryTangle.bottom], by
      simp [Layer.cod, ElementaryTangle.top, IsPath]⟩
  have hcaps := isPath_capsWord (bot := bot) (top := top)
  have h1 := (WordEquivalent.interchange IsotopyMove.interchange (hcaps p) hg).symm.whisker
    (dualEnds q ++ dualEnds (g.top top)) q
  have h2 := (wordEquivalent_turn_piece_left (bot := bot) (top := top) g).whisker (dualEnds q) q
  have h3 := (WordEquivalent.interchange IsotopyMove.interchange
    (isPath_turnPiece (bot := bot) (top := top) g) (hcaps p)).symm.whisker (dualEnds q)
      (g.bottom bot ++ q)
  have h4 := isPath_whisker (dualEnds q) q (hcaps (g.top top))
  have h5 := isPath_whisker (dualEnds q ++ dualEnds (g.top top)) (g.bottom bot ++ q) (hcaps p)
  have h6 := isPath_whisker (dualEnds q) q (hcaps (g.bottom bot))
  simp only [List.append_nil, List.map_append, List.append_assoc, map_whisker_map_whisker,
    List.map_cons, List.map_nil, List.nil_append, Layer.whisker] at h1 h2 h3 h4 h5 h6
  have k1 := h1.append ((WordEquivalent.refl h4).append (.refl (hcaps q)))
  have k2 := (WordEquivalent.refl h5).append (h2.append (.refl (hcaps q)))
  have k3 := h3.append ((WordEquivalent.refl h6).append (.refl (hcaps q)))
  rw [capsWord_append, capsWord_append, capsWord_append, capsWord_append]
  simp only [List.nil_append, List.append_assoc, dualEnds_append, List.cons_append] at k1 k2 k3 ⊢
  exact k1.trans (k2.trans k3)

/-- A simple tangle slides through nested caps on its right and is turned. -/
theorem wordEquivalent_turn_layer_right (p : List (TangleEnd I)) (g : ElementaryTangle I K)
    (q : List (TangleEnd I)) :
    WordEquivalent (IsotopyMove bot top) bot top
      (p ++ (g.bottom bot ++ q) ++ dualEnds (p ++ (g.top top ++ q)))
      ((p, g, q ++ dualEnds (p ++ (g.top top ++ q))) :: capsWord (dualEnds (p ++ (g.top top ++ q))))
      ((turnPiece bot top g).map (Layer.whisker (p ++ (g.bottom bot ++ q) ++ dualEnds q)
        (dualEnds p)) ++ capsWord (dualEnds (p ++ (g.bottom bot ++ q)))) [] := by
  have hg : IsPath TangleEnd.flip bot top (g.bottom bot) [([], g, [])] (g.top top) :=
    ⟨by simp [Layer.dom, ElementaryTangle.bottom], by
      simp [Layer.cod, ElementaryTangle.top, IsPath]⟩
  have hcaps : ∀ s : List (TangleEnd I),
      IsPath TangleEnd.flip bot top (s ++ dualEnds s) (capsWord (dualEnds s)) [] := fun s => by
    simpa using isPath_capsWord (bot := bot) (top := top) (dualEnds s)
  have h1 := (WordEquivalent.interchange IsotopyMove.interchange hg (hcaps q)).whisker p
    (dualEnds (g.top top) ++ dualEnds p)
  have h2 := (wordEquivalent_turn_piece_right (bot := bot) (top := top) g).whisker p (dualEnds p)
  have h3 := (WordEquivalent.interchange IsotopyMove.interchange (hcaps q)
    (isPath_turnPiece (bot := bot) (top := top) g)).whisker (p ++ g.bottom bot) (dualEnds p)
  have h4 := isPath_whisker p (dualEnds p) (hcaps (g.top top))
  have h5 := isPath_whisker (p ++ g.bottom bot) (dualEnds (g.top top) ++ dualEnds p) (hcaps q)
  have h6 := isPath_whisker p (dualEnds p) (hcaps (g.bottom bot))
  simp only [List.append_nil, List.map_append, List.append_assoc, map_whisker_map_whisker,
    List.map_cons, List.map_nil, List.nil_append, Layer.whisker] at h1 h2 h3 h4 h5 h6
  have k1 := h1.append ((WordEquivalent.refl h4).append (.refl (hcaps p)))
  have k2 := (WordEquivalent.refl h5).append (h2.append (.refl (hcaps p)))
  have k3 := h3.append ((WordEquivalent.refl h6).append (.refl (hcaps p)))
  rw [dualEnds_append, dualEnds_append, dualEnds_append, dualEnds_append, capsWord_append,
    capsWord_append, capsWord_append, capsWord_append]
  simp only [List.nil_append, List.append_assoc, List.cons_append, List.map_append,
    map_whisker_map_whisker, dualEnds_dualEnds] at k1 k2 k3 ⊢
  exact k1.trans (k2.trans k3)

/-- A sliced diagram turned by half a turn. -/
def turnWord (bot top : K → List (TangleEnd I)) : List (SimpleTangle I K) → List (SimpleTangle I K)
  | [] => []
  | l :: w => turnWord bot top w ++
      (turnPiece bot top l.2.1).map (Layer.whisker (dualEnds l.2.2) (dualEnds l.1))

/-- A diagram from `s` to `t` turned by half a turn is a diagram between the dual rows. -/
theorem isPath_turnWord {w : List (SimpleTangle I K)} {s t : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s w t) :
    IsPath TangleEnd.flip bot top (dualEnds t) (turnWord bot top w) (dualEnds s) := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    rfl
  | cons l w ih =>
    obtain ⟨p, g, q⟩ := l
    obtain ⟨rfl, h⟩ := h
    have h1 := isPath_whisker (dualEnds q) (dualEnds p)
      (isPath_turnPiece (bot := bot) (top := top) g)
    have hd : ∀ r : List (TangleEnd I), dualEnds q ++ dualEnds r ++ dualEnds p =
        dualEnds (p ++ (r ++ q)) := fun r => by simp [dualEnds]
    rw [hd, hd] at h1
    refine isPath_append (ih h) ?_
    simpa [Layer.cod, Layer.dom, ElementaryTangle.top, ElementaryTangle.bottom] using h1

/-- A diagram slides through nested caps on its left and is turned. -/
theorem wordEquivalent_turn_left {w : List (SimpleTangle I K)} {s t : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s w t) :
    WordEquivalent (IsotopyMove bot top) bot top (dualEnds t ++ s)
      (w.map (Layer.whisker (dualEnds t) []) ++ capsWord t)
      ((turnWord bot top w).map (Layer.whisker [] s) ++ capsWord s) [] := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    simpa [turnWord] using WordEquivalent.refl (R := IsotopyMove bot top)
      (isPath_capsWord (bot := bot) (top := top) s)
  | cons l w ih =>
    obtain ⟨p, (g : ElementaryTangle I K), q⟩ := l
    have hc : Layer.cod TangleEnd.flip top (p, g, q) = p ++ (g.top top ++ q) := by
      simp [Layer.cod, ElementaryTangle.top]
    have hd : Layer.dom TangleEnd.flip bot (p, g, q) = p ++ (g.bottom bot ++ q) := by
      simp [Layer.dom, ElementaryTangle.bottom]
    have hl : IsPath TangleEnd.flip bot top (p ++ (g.bottom bot ++ q)) [(p, g, q)]
      (p ++ (g.top top ++ q)) := ⟨hd.symm, hc⟩
    have hs : s = p ++ (g.bottom bot ++ q) := h.1.trans hd
    have hw := h.2
    rw [hc] at hw
    subst hs
    have h1 := (WordEquivalent.refl (R := IsotopyMove bot top)
      (isPath_whisker (dualEnds t) [] hl)).append (by simpa using ih hw)
    have h2 := (WordEquivalent.interchange IsotopyMove.interchange (isPath_turnWord hw)
      hl).symm.append (WordEquivalent.refl (R := IsotopyMove bot top)
        (isPath_capsWord (bot := bot) (top := top) (p ++ (g.top top ++ q))))
    have h3 := (WordEquivalent.refl (R := IsotopyMove bot top) (isPath_whisker []
      (p ++ (g.bottom bot ++ q)) (isPath_turnWord hw))).append
        (wordEquivalent_turn_layer_left (bot := bot) (top := top) p g q)
    simp only [turnWord, List.append_nil, List.nil_append, List.map_append, List.append_assoc,
      map_whisker_map_whisker, List.map_cons, List.map_nil, List.cons_append, Layer.whisker]
      at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

/-- A diagram slides through nested caps on its right and is turned. -/
theorem wordEquivalent_turn_right {w : List (SimpleTangle I K)} {s t : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s w t) :
    WordEquivalent (IsotopyMove bot top) bot top (s ++ dualEnds t)
      (w.map (Layer.whisker [] (dualEnds t)) ++ capsWord (dualEnds t))
      ((turnWord bot top w).map (Layer.whisker s []) ++ capsWord (dualEnds s)) [] := by
  have hcaps : ∀ s : List (TangleEnd I),
      IsPath TangleEnd.flip bot top (s ++ dualEnds s) (capsWord (dualEnds s)) [] := fun s => by
    simpa using isPath_capsWord (bot := bot) (top := top) (dualEnds s)
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    simpa [turnWord] using WordEquivalent.refl (R := IsotopyMove bot top) (hcaps s)
  | cons l w ih =>
    obtain ⟨p, (g : ElementaryTangle I K), q⟩ := l
    have hc : Layer.cod TangleEnd.flip top (p, g, q) = p ++ (g.top top ++ q) := by
      simp [Layer.cod, ElementaryTangle.top]
    have hd : Layer.dom TangleEnd.flip bot (p, g, q) = p ++ (g.bottom bot ++ q) := by
      simp [Layer.dom, ElementaryTangle.bottom]
    have hl : IsPath TangleEnd.flip bot top (p ++ (g.bottom bot ++ q)) [(p, g, q)]
      (p ++ (g.top top ++ q)) := ⟨hd.symm, hc⟩
    have hs : s = p ++ (g.bottom bot ++ q) := h.1.trans hd
    have hw := h.2
    rw [hc] at hw
    subst hs
    have h1 := (WordEquivalent.refl (R := IsotopyMove bot top)
      (isPath_whisker [] (dualEnds t) hl)).append (by simpa using ih hw)
    have h2 := (WordEquivalent.interchange IsotopyMove.interchange hl (isPath_turnWord hw)).append
      (WordEquivalent.refl (R := IsotopyMove bot top) (hcaps (p ++ (g.top top ++ q))))
    have h3 := (WordEquivalent.refl (R := IsotopyMove bot top) (isPath_whisker
      (p ++ (g.bottom bot ++ q)) [] (isPath_turnWord hw))).append
        (by simpa using wordEquivalent_turn_layer_right (bot := bot) (top := top) p g q)
    simp only [turnWord, List.append_nil, List.nil_append, List.map_append, List.append_assoc,
      map_whisker_map_whisker, List.map_cons, List.map_nil, List.cons_append, Layer.whisker]
      at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

end Published3
