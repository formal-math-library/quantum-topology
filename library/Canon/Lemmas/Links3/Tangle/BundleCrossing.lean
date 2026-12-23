/-
The crossing of two bundles of strands: inverse, decompositions and naturality.
-/
import Canon.Lemmas.Links3.Tangle.CurlPair
import Canon.Published3.Tangle.BundleCrossing
import Canon.Published3.Tangle.CouponIsotopy

/-!
# Crossings of bundles of strands

The crossing of two bundles of strands is, up to isotopy, invertible, natural in both bundles and
compatible with the juxtaposition of bundles.

## Main results

* `wordEquivalent_pass`: a strand slides across every diagram.
* `wordEquivalent_crossingWord_inverse`: the crossing back, with the same bundle over, is the
  inverse.
* `wordEquivalent_crossingWord_right`, `wordEquivalent_crossingWord_left`: naturality.
* `crossingWord_append`, `wordEquivalent_crossingWord_append`: crossings of juxtaposed bundles.
-/

universe u v

namespace Published3

open Diagram.Layered Piece SlicedWord SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- Isotopy contains the exchange of the heights of two elementary tangles. -/
theorem IsotopyMove.interchange (g h : ElementaryTangle I K) (m : List (TangleEnd I)) :
    IsotopyMove bot top
      [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] :=
  .inl (.interchange g h m)

/-- A strand crosses two rows one after the other. -/
theorem pass_append (a : TangleEnd I) (over : Bool) (p s t : List (TangleEnd I)) :
    (Layer.pass a over p (s ++ t) : List (SimpleTangle I K)) =
      (Layer.pass a over p s).map (Layer.whisker [] t) ++ Layer.pass a over (p ++ s) t := by
  induction s generalizing p with
  | nil => simp [Layer.pass]
  | cons b s ih => simp [Layer.pass, ih, Layer.whisker]

/-- The strands that have been crossed already stand on the left. -/
theorem pass_eq_map (a : TangleEnd I) (over : Bool) (p s : List (TangleEnd I)) :
    (Layer.pass a over p s : List (SimpleTangle I K)) =
      (Layer.pass a over [] s).map (Layer.whisker p []) := by
  induction s generalizing p with
  | nil => simp [Layer.pass]
  | cons b s ih =>
    rw [Layer.pass, ih (p ++ [b]), Layer.pass, ih ([] ++ [b])]
    simp [Layer.whisker, Function.comp_def]

section Piece

attribute [local simp] IsPath Layer.dom Layer.cod Piece.dom Piece.cod Layer.whisker cup cap cross
  node ElementaryTangle.bottom ElementaryTangle.top Layer.pass

/-- A strand slides across an elementary tangle. -/
theorem wordEquivalent_pass_piece (a : TangleEnd I) (over : Bool) (g : ElementaryTangle I K) :
    WordEquivalent (IsotopyMove bot top) bot top (a :: g.bottom bot)
      (([a], g, []) :: Layer.pass a over [] (g.top top))
      (Layer.pass a over [] (g.bottom bot) ++ [([], g, [a])]) (g.top top ++ [a]) := by
  rcases g with k | x | x | ⟨x, y, o⟩
  · refine .of_rel (.inr (.inl ⟨a, k, over, rfl, rfl⟩)) ?_ ?_
    · exact ⟨by simp, by simpa using isPath_pass (bot := bot) (top := top) a over [] (top k)⟩
    · exact isPath_append (by simpa using isPath_pass (bot := bot) (top := top) a over [] (bot k))
        (by simp)
  · have h1 : WordEquivalent (FramedMove bot top) bot top [a, x.flip, x]
        [([], cross a x.flip over, [x]), ([x.flip], cross a x over, []), ([], cap x, [a])]
        [([], cross a x.flip over, [x]), ([], cross x.flip a (!over), [x]), ([a], cap x, [])] [a] :=
      .replace (.slide_cap a x over) [([], cross a x.flip over, [x])] [] [] []
        (by simp) (by simp) (by simp) (by simp)
    have h2 : WordEquivalent (FramedMove bot top) bot top [a, x.flip, x]
        [([], cross a x.flip over, [x]), ([], cross x.flip a (!over), [x]), ([a], cap x, [])]
        [([a], cap x, [])] [a] :=
      .replace (.cancel a x.flip over) [] [([a], cap x, [])] [] [x]
        (by simp) (by simp) (by simp) (by simp)
    exact ((h1.trans h2).symm).mono fun _ _ h => .inl h
  · have h1 : WordEquivalent (FramedMove bot top) bot top [a]
        [([a], cup x, []), ([], cross a x over, [x.flip]), ([x], cross a x.flip over, [])]
        [([], cup x, [a]), ([x], cross x.flip a (!over), []), ([x], cross a x.flip over, [])]
        [x, x.flip, a] :=
      .replace (.slide_cup a x over) [] [([x], cross a x.flip over, [])] [] []
        (by simp) (by simp) (by simp) (by simp)
    have h2 : WordEquivalent (FramedMove bot top) bot top [a]
        [([], cup x, [a]), ([x], cross x.flip a (!over), []), ([x], cross a x.flip over, [])]
        [([], cup x, [a])] [x, x.flip, a] :=
      .replace (.cancel x.flip a (!over)) [([], cup x, [a])] [] [x] []
        (by simp) (by simp) (by simp) (by simp)
    exact (h1.trans h2).mono fun _ _ h => .inl h
  · have h : WordEquivalent (FramedMove bot top) bot top [a, x, y]
        [([], cross a x over, [y]), ([x], cross a y over, []), ([], cross x y o, [a])]
        [([a], cross x y o, []), ([], cross a y over, [x]), ([y], cross a x over, [])]
        [y, x, a] := by
      by_cases ho : o = over
      · subst ho
        exact .replace (.triangle a x y o) [] [] [] [] (by simp) (by simp) (by simp) (by simp)
      · obtain rfl : o = !over := by cases o <;> cases over <;> simp_all
        exact wordEquivalent_triangle_first a x y over
    exact h.symm.mono fun _ _ h => .inl h

end Piece

/-- A strand slides across an elementary tangle beside the vertical strands `p` and `q`. -/
theorem wordEquivalent_pass_whisker (a : TangleEnd I) (over : Bool) (p : List (TangleEnd I))
    (g : ElementaryTangle I K) (q : List (TangleEnd I)) :
    WordEquivalent (IsotopyMove bot top) bot top (a :: (p ++ g.bottom bot ++ q))
      ((a :: p, g, q) :: Layer.pass a over [] (p ++ g.top top ++ q))
      (Layer.pass a over [] (p ++ g.bottom bot ++ q) ++ [(p, g, q ++ [a])])
      (p ++ g.top top ++ q ++ [a]) := by
  have hg : IsPath TangleEnd.flip bot top (g.bottom bot) [([], g, [])] (g.top top) :=
    ⟨by simp [Layer.dom, ElementaryTangle.bottom], by
      simp [Layer.cod, ElementaryTangle.top, IsPath]⟩
  have hp := isPath_pass (bot := bot) (top := top) a over
  have hI : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)), IsotopyMove bot top
      [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] := .interchange
  -- the strand crosses the strands on the left of `g`, then `g`, then the strands on its right
  have h1 := ((WordEquivalent.interchange hI (hp [] p) hg).whisker [] q).symm
  have h2 := (wordEquivalent_pass_piece (bot := bot) (top := top) a over g).whisker p q
  have h3 := ((WordEquivalent.interchange hI hg (hp [] q)).whisker p [])
  have hcod := isPath_whisker p q (hp [] (g.top top))
  have hdom := isPath_whisker p q (hp [] (g.bottom bot))
  have hq := isPath_whisker (p ++ g.top top) [] (hp [] q)
  have hpd := isPath_whisker [] (g.bottom bot ++ q) (hp [] p)
  simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil,
    map_whisker_map_whisker, List.append_assoc, List.append_nil, List.cons_append]
    at h1 h2 h3 hcod hdom hq hpd
  have k1 := h1.append ((WordEquivalent.refl hcod).append (.refl hq))
  have k2 := (WordEquivalent.refl hpd).append (h2.append (.refl hq))
  have k3 := (WordEquivalent.refl hpd).append ((WordEquivalent.refl hdom).append h3)
  rw [pass_append, pass_append, pass_append, pass_append]
  simp only [List.nil_append, List.map_append, map_whisker_map_whisker, List.append_assoc,
    List.append_nil, List.cons_append, Layer.whisker, pass_eq_map a over p,
    pass_eq_map a over (p ++ _)] at k1 k2 k3 ⊢
  exact (k1.trans k2).trans k3

/-- A strand slides across every diagram. -/
theorem wordEquivalent_pass (a : TangleEnd I) (over : Bool) {s t : List (TangleEnd I)}
    {w : List (SimpleTangle I K)} (h : IsPath TangleEnd.flip bot top s w t) :
    WordEquivalent (IsotopyMove bot top) bot top (a :: s)
      (w.map (Layer.whisker [a] []) ++ Layer.pass a over [] t)
      (Layer.pass a over [] s ++ w.map (Layer.whisker [] [a])) (t ++ [a]) := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    simpa using WordEquivalent.refl (R := IsotopyMove bot top)
      (isPath_pass (bot := bot) (top := top) a over [] s)
  | cons l w ih =>
    obtain ⟨p, g, q⟩ := l
    obtain ⟨rfl, h⟩ := h
    have hl : IsPath TangleEnd.flip bot top (p ++ ElementaryTangle.bottom bot g ++ q) [(p, g, q)]
        (p ++ ElementaryTangle.top top g ++ q) := ⟨rfl, rfl⟩
    have h : IsPath TangleEnd.flip bot top (p ++ ElementaryTangle.top top g ++ q) w t := h
    have h1 := wordEquivalent_pass_whisker (bot := bot) (top := top) a over p g q
    have k1 := (WordEquivalent.refl (isPath_whisker [a] [] hl)).append
      (by simpa using ih h)
    have k2 := h1.append (.refl (by simpa using isPath_whisker [] [a] h))
    change WordEquivalent _ _ _ (a :: (p ++ ElementaryTangle.bottom bot g ++ q)) _
      (Layer.pass a over [] (p ++ ElementaryTangle.bottom bot g ++ q) ++ _) _
    simp only [Layer.whisker, List.map_cons, List.map_nil, List.append_nil, List.nil_append,
      List.cons_append, List.append_assoc] at k1 k2 ⊢
    exact k1.trans k2

/-! ### Two bundles -/

/-- The crossing of two juxtaposed bundles with a third one. -/
theorem crossingWord_append (over : Bool) (s s' t : List (TangleEnd I)) :
    (crossingWord over (s ++ s') t : List (SimpleTangle I K)) =
      (crossingWord over s' t).map (Layer.whisker s []) ++
        (crossingWord over s t).map (Layer.whisker [] s') := by
  induction s with
  | nil => simp [crossingWord, map_whisker_nil]
  | cons a s ih =>
    simp only [List.cons_append, crossingWord, ih, List.map_append, map_whisker_map_whisker,
      List.append_assoc, List.nil_append, List.append_nil]

/-- The crossing of a bundle with two juxtaposed bundles. -/
theorem wordEquivalent_crossingWord_append (over : Bool) (s t t' : List (TangleEnd I)) :
    WordEquivalent (IsotopyMove bot top) bot top (s ++ (t ++ t'))
      (crossingWord over s (t ++ t'))
      ((crossingWord over s t).map (Layer.whisker [] t') ++
        (crossingWord over s t').map (Layer.whisker t [])) (t ++ t' ++ s) := by
  induction s with
  | nil => exact .refl (by simp [crossingWord, IsPath])
  | cons a s ih =>
    have hI : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)), IsotopyMove bot top
        [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
        [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] := .interchange
    have hp := isPath_pass (bot := bot) (top := top) a over []
    have hX := isPath_crossingWord (bot := bot) (top := top) over s
    have h1 := ih.whisker [a] []
    have h2 := isPath_whisker [] s (hp (t ++ t'))
    have h3 := isPath_whisker [a] t' (hX t)
    have h4 := (WordEquivalent.interchange hI (hp t) (hX t')).symm
    have h5 := isPath_whisker t s (hp t')
    simp only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc,
      List.map_append, map_whisker_map_whisker] at h1 h2 h3 h4 h5
    have k1 := h1.append (.refl h2)
    have k2 := (WordEquivalent.refl h3).append (h4.append (.refl h5))
    rw [crossingWord, crossingWord, crossingWord]
    rw [pass_append, pass_eq_map a over ([] ++ t)] at k1 ⊢
    simp only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc,
      List.map_append, map_whisker_map_whisker] at k1 k2 ⊢
    exact k1.trans k2

/-- The hexagon of a bundle and two juxtaposed bundles, with the empty words of its rebracketings.
-/
theorem wordEquivalent_crossingWord_hexagon (over : Bool) (s t t' : List (TangleEnd I)) :
    WordEquivalent (IsotopyMove bot top) bot top (s ++ t ++ t')
      ([] ++ (crossingWord over s (t ++ t') ++ []))
      ((crossingWord over s t).map (Layer.whisker [] t') ++
        ([] ++ (crossingWord over s t').map (Layer.whisker t []))) (t ++ (t' ++ s)) := by
  simpa only [List.append_assoc, List.nil_append, List.append_nil] using
    wordEquivalent_crossingWord_append over s t t'

/-- A strand that crosses a bundle and crosses back, staying over or under, does not cross it. -/
theorem wordEquivalent_pass_inverse (a : TangleEnd I) (over : Bool) (t : List (TangleEnd I)) :
    WordEquivalent (IsotopyMove bot top) bot top (a :: t)
      (Layer.pass a over [] t ++ crossingWord (!over) t [a]) [] (a :: t) := by
  induction t with
  | nil => exact .refl rfl
  | cons b t ih =>
    have h1 : IsPath TangleEnd.flip bot top (a :: b :: t) [([], cross a b over, t)]
        (b :: a :: t) := ⟨rfl, rfl⟩
    have h2 : IsPath TangleEnd.flip bot top (b :: a :: t) [([], cross b a (!over), t)]
        (a :: b :: t) := ⟨rfl, rfl⟩
    have h3 := ih.whisker [b] []
    have h4 : WordEquivalent (IsotopyMove bot top) bot top (a :: b :: t)
        [([], cross a b over, t), ([], cross b a (!over), t)] [] (a :: b :: t) :=
      .replace (.inl (.cancel a b over)) [] [] [] t (by simp [Layer.whisker]) (by simp)
        ⟨rfl, rfl, rfl⟩ rfl
    simp only [List.append_nil, List.cons_append, List.nil_append, List.map_append,
      List.map_nil] at h3
    have k := (WordEquivalent.refl h1).append (h3.append (.refl h2))
    rw [Layer.pass, pass_eq_map a over ([] ++ [b]), crossingWord]
    simp only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc, Layer.pass,
      List.map_cons, List.map_nil, Layer.whisker] at k ⊢
    exact k.trans h4

/-- A bundle does not cross the empty bundle. -/
theorem crossingWord_nil (over : Bool) (t : List (TangleEnd I)) :
    (crossingWord over t [] : List (SimpleTangle I K)) = [] := by
  induction t with
  | nil => rfl
  | cons b t ih => simp [crossingWord, ih, Layer.pass]

/-- The crossing of two bundles, followed by the crossing back with the same bundle over, is
isotopic to vertical strands. -/
theorem wordEquivalent_crossingWord_inverse (over : Bool) (s t : List (TangleEnd I)) :
    WordEquivalent (IsotopyMove bot top) bot top (s ++ t)
      (crossingWord over s t ++ crossingWord (!over) t s) [] (s ++ t) := by
  induction s with
  | nil =>
    rw [crossingWord, crossingWord_nil]
    exact .refl rfl
  | cons a s ih =>
    have h1 := isPath_whisker [a] [] (isPath_crossingWord (bot := bot) (top := top) over s t)
    have h2 := isPath_whisker [] s (isPath_pass (bot := bot) (top := top) a over [] t)
    have h3 := wordEquivalent_crossingWord_append (bot := bot) (top := top) (!over) t [a] s
    have h4 := (wordEquivalent_pass_inverse (bot := bot) (top := top) a over t).whisker [] s
    have h5 := isPath_whisker [a] [] (isPath_crossingWord (bot := bot) (top := top) (!over) t s)
    have h6 := ih.whisker [a] []
    simp only [List.append_nil, List.cons_append, List.nil_append, List.map_append,
      List.append_assoc, List.map_nil] at h1 h2 h3 h4 h5 h6
    have k1 := (WordEquivalent.refl h1).append ((WordEquivalent.refl h2).append h3)
    have k2 := (WordEquivalent.refl h1).append (h4.append (.refl h5))
    rw [crossingWord]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at k1 k2 ⊢
    exact (k1.trans k2).trans h6

/-- The crossing of two bundles is natural in the second one. -/
theorem wordEquivalent_crossingWord_right (over : Bool) (s : List (TangleEnd I))
    {t t' : List (TangleEnd I)} {w : List (SimpleTangle I K)}
    (h : IsPath TangleEnd.flip bot top t w t') :
    WordEquivalent (IsotopyMove bot top) bot top (s ++ t)
      (w.map (Layer.whisker s []) ++ crossingWord over s t')
      (crossingWord over s t ++ w.map (Layer.whisker [] s)) (t' ++ s) := by
  induction s with
  | nil =>
    simp only [crossingWord, List.append_nil, List.nil_append, map_whisker_nil]
    exact .refl h
  | cons a s ih =>
    have h1 := ih.whisker [a] []
    have h2 := isPath_whisker [] s (isPath_pass (bot := bot) (top := top) a over [] t')
    have h3 := isPath_whisker [a] [] (isPath_crossingWord (bot := bot) (top := top) over s t)
    have h4 := (wordEquivalent_pass a over h).whisker [] s
    simp only [List.append_nil, List.cons_append, List.nil_append, List.map_append,
      List.append_assoc, map_whisker_map_whisker] at h1 h2 h3 h4
    have k1 := h1.append (.refl h2)
    have k2 := (WordEquivalent.refl h3).append h4
    rw [crossingWord, crossingWord]
    simp only [List.append_assoc] at k1 k2 ⊢
    exact k1.trans k2

/-- The crossing of two bundles is natural in the first one. -/
theorem wordEquivalent_crossingWord_left (over : Bool) {s s' : List (TangleEnd I)}
    (t : List (TangleEnd I)) {w : List (SimpleTangle I K)}
    (h : IsPath TangleEnd.flip bot top s w s') :
    WordEquivalent (IsotopyMove bot top) bot top (s ++ t)
      (w.map (Layer.whisker [] t) ++ crossingWord over s' t)
      (crossingWord over s t ++ w.map (Layer.whisker t [])) (t ++ s') := by
  have hX := isPath_crossingWord (bot := bot) (top := top) over
  have h1 := (wordEquivalent_crossingWord_inverse (bot := bot) (top := top) over s t).symm
  have h2 := (wordEquivalent_crossingWord_right (!over) t h).symm
  have h3 := wordEquivalent_crossingWord_inverse (bot := bot) (top := top) (!over) t s'
  have hw := isPath_whisker [] t h
  have hw' := isPath_whisker t [] h
  simp only [List.append_nil, List.nil_append, Bool.not_not] at h3 hw hw'
  have k1 := h1.append ((WordEquivalent.refl hw).append (.refl (hX s' t)))
  have k2 := (WordEquivalent.refl (hX s t)).append (h2.append (.refl (hX s' t)))
  have k3 := (WordEquivalent.refl (hX s t)).append ((WordEquivalent.refl hw').append h3)
  simp only [List.append_assoc, List.nil_append, List.append_nil] at k1 k2 k3
  exact (k1.trans k2).trans k3

end Published3
