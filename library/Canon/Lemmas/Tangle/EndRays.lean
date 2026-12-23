import Canon.Lemmas.Tangle.Gluing
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ElementaryWords

/-!
# Directed ends of tangles, and stacking the elementary tangles

The condition on the ends in `TangleB.IsProduct` compares the directed ends of the upper tangle
on its bottom line with those of the lower tangle on its top line. This file names these sets of
directed ends, computes them for the elementary tangles and for tensor products, and deduces
that the elementary tangles and their tensor products can be stacked whenever their words
match, for all directions of the strands.

## Main definitions

* `TangleB.botRays`, `TangleB.topRays`: the directed ends of a tangle on its bottom line and on
  its top line.
* `TangleB.wordRays d w`: the vertical directed ends of the word `w`, the `k`-th letter standing
  at the abscissa `d + 1/2 + k` and pointing downwards when it is `true`.
* `TangleB.IsWordPiece T d v e w`: `T` has straight ends and its directed ends are those of the word
  `v`, placed from `d` on, on the bottom line and those of `w`, placed from `e` on, on the top
  line.

## Main results

* `TangleB.eq_and_eq_of_carrier_eq`: two tangles in one box with the same image have the same
  numbers of arcs and of closed curves.
* `TangleB.isWordPiece_strands`, `TangleB.isWordPiece_crossing`, `TangleB.isWordPiece_cup`,
  `TangleB.isWordPiece_cap`: the elementary tangles are pieces.
* `TangleB.IsWordPiece.tensor`: two pieces side by side form a piece.
* `TangleB.IsWordPiece.exists_isProduct`: a piece can be put on top of a piece of the same width
  whose top word is its bottom word, and the product is a piece.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c a' c' : ℕ}

/-! ### The numbers of components are determined by the image -/

/-- Two tangles in one box with the same image have the same number of arcs and the same number
of closed curves. -/
theorem eq_and_eq_of_carrier_eq {T : TangleB a c} {T' : TangleB a' c'} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) : a = a' ∧ c = c' := by
  have key : ∀ {a c a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}, T.width = T'.width →
      T.height = T'.height → T.carrier = T'.carrier → a ≤ a' ∧ c ≤ c' := by
    intro a c a' c' T T' hw hh hc
    have hex : ∀ m, ∃ m', T'.component m' = T.component m := fun m => exists_component_eq hc m
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro m m₂ h
      have e : T.component m = T.component m₂ := by rw [← hf m, ← hf m₂, h]
      obtain ⟨x, hx⟩ := T.component_nonempty m
      exact T.eq_of_component_inter_nonempty ⟨x, hx, e ▸ hx⟩
    have harc : ∀ i, ∃ i', f (Sum.inl i) = Sum.inl i' := by
      intro i
      rcases hm : f (Sum.inl i) with i' | j'
      · exact ⟨i', rfl⟩
      · exfalso
        have h0 : T.arc i 0 ∈ T'.component (Sum.inr j') := by
          rw [← hm, hf]
          exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
        obtain ⟨t, ht⟩ := h0
        have hbox := T'.circle_mem_openBox j' t
        rw [ht, ← hw, ← hh] at hbox
        exact notMem_endLines_of_mem_openBox hbox (T.arc_zero_mem i)
    have hcirc : ∀ j, ∃ j', f (Sum.inr j) = Sum.inr j' := by
      intro j
      rcases hm : f (Sum.inr j) with i' | j'
      · exfalso
        have h0 : T'.arc i' 0 ∈ T.component (Sum.inr j) := by
          rw [← hf, hm]
          exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
        obtain ⟨t, ht⟩ := h0
        have hbox := T.circle_mem_openBox j t
        rw [ht, hw, hh] at hbox
        exact notMem_endLines_of_mem_openBox hbox (T'.arc_zero_mem i')
      · exact ⟨j', rfl⟩
    choose g hg using harc
    choose k hk using hcirc
    have gi : Function.Injective g := fun i i₂ h =>
      Sum.inl_injective (hinj (by rw [hg, hg, h]))
    have ki : Function.Injective k := fun j j₂ h =>
      Sum.inr_injective (hinj (by rw [hk, hk, h]))
    exact ⟨by simpa using Fintype.card_le_of_injective g gi,
      by simpa using Fintype.card_le_of_injective k ki⟩
  obtain ⟨h1, h2⟩ := key hw hh hc
  obtain ⟨h3, h4⟩ := key hw.symm hh.symm hc.symm
  exact ⟨le_antisymm h1 h3, le_antisymm h2 h4⟩

/-! ### The directed ends of a tangle on its two lines -/

/-- The directed ends of a tangle on its bottom line: the pairs of the abscissa of a point of
the tangle on the bottom face and a direction of travel there. -/
def botRays (T : TangleB a c) : Set (ℝ × (ℝ × ℝ × ℝ)) :=
  {q | ((q.1, 0, 0), q.2) ∈ T.orientedCarrier}

/-- The directed ends of a tangle on its top line: the pairs of the abscissa of a point of the
tangle on the top face and a direction of travel there. -/
def topRays (T : TangleB a c) : Set (ℝ × (ℝ × ℝ × ℝ)) :=
  {q | ((q.1, 0, T.height), q.2) ∈ T.orientedCarrier}

/-- The vertical directed end at the abscissa `x` with the letter `b`: the directions point
straight downwards for `b = true` and straight upwards for `b = false`. -/
def endRay (x : ℝ) (b : Bool) : Set (ℝ × (ℝ × ℝ × ℝ)) :=
  {q | q.1 = x ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ if b then q.2.2.2 < 0 else 0 < q.2.2.2}

/-- The vertical directed ends of a word placed from the abscissa `d` on: the `k`-th letter
stands at `d + 1/2 + k`. -/
def wordRays : ℝ → List Bool → Set (ℝ × (ℝ × ℝ × ℝ))
  | _, [] => ∅
  | d, b :: w => endRay (d + 1 / 2) b ∪ wordRays (d + 1) w

/-- The directed ends of a word: that of its first letter and those of the others. -/
theorem wordRays_cons (d : ℝ) (b : Bool) (w : List Bool) :
    wordRays d (b :: w) = endRay (d + 1 / 2) b ∪ wordRays (d + 1) w := rfl

/-- The directed ends of a concatenation of two words. -/
theorem wordRays_append (d : ℝ) (v w : List Bool) :
    wordRays d (v ++ w) = wordRays d v ∪ wordRays (d + v.length) w := by
  induction v generalizing d with
  | nil => simp [wordRays]
  | cons b v ih =>
    rw [List.cons_append, wordRays_cons, wordRays_cons, ih, union_assoc]
    congr 3
    push_cast [List.length_cons]
    ring

/-- Moving a vertical directed end sideways. -/
theorem image_endRay (e x : ℝ) (b : Bool) :
    (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + e, q.2)) '' endRay x b = endRay (x + e) b := by
  ext q
  constructor
  · rintro ⟨q', ⟨h1, h2⟩, rfl⟩
    exact ⟨by show q'.1 + e = x + e; rw [h1], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(q.1 - e, q.2), ⟨by show q.1 - e = x; rw [h1]; ring, h2⟩, by simp⟩

/-- Moving the directed ends of a word sideways. -/
theorem image_wordRays (e d : ℝ) (w : List Bool) :
    (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + e, q.2)) '' wordRays d w = wordRays (d + e) w := by
  induction w generalizing d with
  | nil => simp [wordRays]
  | cons b w ih =>
    rw [wordRays_cons, wordRays_cons, image_union, image_endRay, ih]
    congr 2 <;> ring

section Operations

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- The directed ends on the bottom line of a tensor product. -/
theorem IsTensor.botRays_eq (h : IsTensor T₁ T₂ T) :
    T.botRays = T₁.botRays ∪ (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + T₁.width, q.2)) '' T₂.botRays := by
  ext ⟨x, v⟩
  have e : ((x, 0, 0) : ℝ × ℝ × ℝ) - (T₁.width, 0, 0) = (x - T₁.width, 0, 0) := by
    simp only [Prod.mk_sub_mk, sub_zero]
  show ((x, 0, 0), v) ∈ T.orientedCarrier ↔ _
  rw [h.mem_orientedCarrier_iff, e]
  refine or_congr Iff.rfl ⟨fun h' => ⟨(x - T₁.width, v), h', by simp⟩, ?_⟩
  rintro ⟨q, hq, e'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  simpa [botRays] using hq

/-- The directed ends on the top line of a tensor product. -/
theorem IsTensor.topRays_eq (h : IsTensor T₁ T₂ T) :
    T.topRays = T₁.topRays ∪ (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + T₁.width, q.2)) '' T₂.topRays := by
  ext ⟨x, v⟩
  have e : ((x, 0, T.height) : ℝ × ℝ × ℝ) - (T₁.width, 0, 0) = (x - T₁.width, 0, T.height) := by
    simp only [Prod.mk_sub_mk, sub_zero]
  show ((x, 0, T.height), v) ∈ T.orientedCarrier ↔ _
  rw [h.mem_orientedCarrier_iff, e]
  refine or_congr (by rw [h.height_left]; rfl) ⟨fun h' => ⟨(x - T₁.width, v), ?_, by simp⟩, ?_⟩
  · show ((x - T₁.width, 0, T₂.height), v) ∈ T₂.orientedCarrier
    rw [← h.height_right]
    exact h'
  · rintro ⟨q, hq, e'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    have hq' : ((q.1, 0, T₂.height), q.2) ∈ T₂.orientedCarrier := hq
    rw [← h.height_right] at hq'
    simpa using hq'

/-- The directed ends on the bottom line of a product are those of its lower factor. -/
theorem IsProduct.botRays_eq (h : IsProduct T₁ T₂ T) : T.botRays = T₂.botRays :=
  Set.ext fun q => h.bottom_iff q.1 q.2

/-- The directed ends on the top line of a product are those of its upper factor. -/
theorem IsProduct.topRays_eq (h : IsProduct T₁ T₂ T) : T.topRays = T₁.topRays :=
  Set.ext fun q => h.top_iff q.1 q.2

end Operations

/-! ### Curves that are vertical near their ends -/

namespace Curve

/-- The unit vertical vector of a letter: downwards for `true`, upwards for `false`. -/
def letterVec (b : Bool) : ℝ × ℝ × ℝ :=
  (0, 0, if b then -1 else 1)

/-- A curve that runs vertically at unit speed near its two ends, in the direction of the
letter `b₀` near the parameter `0` and in the direction of the letter `b₁` near the parameter
`1`. -/
structure IsUpright (γ : ℝ → ℝ × ℝ × ℝ) (b₀ b₁ : Bool) : Prop where
  /-- near the parameter `0` the curve is a vertical segment run at unit speed -/
  zero : ∀ t : ℝ, |t| < 1 / 3 → γ t = γ 0 + t • letterVec b₀
  /-- near the parameter `1` the curve is a vertical segment run at unit speed -/
  one : ∀ t : ℝ, |t| < 1 / 3 → γ (1 + t) = γ 1 + t • letterVec b₁

variable {γ : ℝ → ℝ × ℝ × ℝ} {b₀ b₁ : Bool}

/-- The initial velocity of an upright curve. -/
theorem IsUpright.deriv_zero (h : IsUpright γ b₀ b₁) : deriv γ 0 = letterVec b₀ := by
  have hd : HasDerivAt (fun t : ℝ => γ 0 + t • letterVec b₀) (letterVec b₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (letterVec b₀)).const_add (γ 0)
  have he : γ =ᶠ[nhds 0] fun t : ℝ => γ 0 + t • letterVec b₀ := by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 3) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    exact h.zero t (abs_lt.2 ht)
  exact he.deriv_eq.trans hd.deriv

/-- The final velocity of an upright curve. -/
theorem IsUpright.deriv_one (h : IsUpright γ b₀ b₁) : deriv γ 1 = letterVec b₁ := by
  have hd : HasDerivAt (fun t : ℝ => γ 1 + (t - 1) • letterVec b₁) (letterVec b₁) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (letterVec b₁)).const_add (γ 1)
  have he : γ =ᶠ[nhds 1] fun t : ℝ => γ 1 + (t - 1) • letterVec b₁ := by
    filter_upwards [Ioo_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 4 / 3 by norm_num)] with t ht
    have h1 := h.one (t - 1) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rwa [add_sub_cancel] at h1
  exact he.deriv_eq.trans hd.deriv

/-- A sideways strand is upright, directed upwards at both ends. -/
theorem isUpright_crossArc (a d e : ℝ) : IsUpright (crossArc a d e) false false := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [crossArc_of_le a d e (abs_lt.1 ht).2.le, crossArc_zero]
    simp [letterVec]
  · rw [crossArc_of_ge a d e (by linarith [(abs_lt.1 ht).1]), crossArc_one]
    simp [letterVec]

/-- An arch is upright: a cap leaves upwards and arrives downwards, a cup leaves downwards and
arrives upwards. -/
theorem isUpright_bendArc (a d : ℝ) (top : Bool) : IsUpright (bendArc a d top) top (!top) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [bendArc_of_le a d top (abs_lt.1 ht).2.le, bendArc_zero]
    cases top <;> simp [letterVec, sub_eq_add_neg]
  · rw [bendArc_of_ge a d top (by linarith [(abs_lt.1 ht).1]), bendArc_one]
    cases top <;> simp [letterVec, sub_eq_add_neg]

/-- A vertical strand of height `1` is upright. -/
theorem isUpright_strand (x : ℝ) (b : Bool) : IsUpright (strand x 1 b) b b := by
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩ <;> cases b <;> simp [strand, letterVec, sub_eq_add_neg]

/-- An upright curve run forwards or backwards is upright. -/
theorem IsUpright.directed (h : IsUpright γ b₀ b₁) (fwd : Bool) :
    IsUpright (directed fwd γ) (if fwd then b₀ else !b₁) (if fwd then b₁ else !b₀) := by
  cases fwd
  · have hv : ∀ b : Bool, letterVec (!b) = -letterVec b := fun b => by
      cases b <;> simp [letterVec]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := h.one (-t) (by rwa [abs_neg])
      show γ (1 - t) = γ (1 - 0) + t • letterVec (!b₁)
      rw [sub_zero, hv, smul_neg, ← neg_smul, ← h1, sub_eq_add_neg]
    · have h0 := h.zero (-t) (by rwa [abs_neg])
      show γ (1 - (1 + t)) = γ (1 - 1) + t • letterVec (!b₀)
      rw [sub_self, hv, smul_neg, ← neg_smul, ← h0]
      congr 1
      ring
  · exact h

end Curve

/-- A tangle whose arcs are upright has straight ends. -/
theorem hasStraightEnds_of_isUpright {T : TangleB a c} {b₀ b₁ : Fin a → Bool}
    (h : ∀ i, Curve.IsUpright (T.arc i) (b₀ i) (b₁ i)) : T.HasStraightEnds := by
  intro i
  have hn : ∀ b : Bool, ‖Curve.letterVec b‖ = 1 := fun b => by
    cases b <;> simp [Curve.letterVec, Prod.norm_def]
  refine ⟨⟨1 / 3, by norm_num, fun t ht => ?_⟩, ?_⟩
  · rw [(h i).deriv_zero, (h i).deriv_one]
    exact ⟨(h i).zero t ht, (h i).one t ht⟩
  · rw [(h i).deriv_zero, (h i).deriv_one, hn, hn]

/-- The positive multiples of the unit vertical vector of a letter. -/
theorem exists_pos_smul_letterVec_iff (b : Bool) (v : ℝ × ℝ × ℝ) :
    (∃ k : ℝ, 0 < k ∧ v = k • Curve.letterVec b) ↔
      v.1 = 0 ∧ v.2.1 = 0 ∧ if b then v.2.2 < 0 else 0 < v.2.2 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases b <;> simp [Curve.letterVec, hk]
  · rintro ⟨h1, h2, h3⟩
    cases b
    · exact ⟨v.2.2, by simpa using h3, Prod.ext (by simp [Curve.letterVec, h1])
        (Prod.ext (by simp [Curve.letterVec, h2]) (by simp [Curve.letterVec]))⟩
    · exact ⟨-v.2.2, by simpa using h3, Prod.ext (by simp [Curve.letterVec, h1])
        (Prod.ext (by simp [Curve.letterVec, h2]) (by simp [Curve.letterVec]))⟩

/-- The directed ends on the bottom line of a tangle with upright arcs. -/
theorem mem_botRays_iff_of_isUpright {T : TangleB a c} {b₀ b₁ : Fin a → Bool}
    (h : ∀ i, Curve.IsUpright (T.arc i) (b₀ i) (b₁ i)) (q : ℝ × (ℝ × ℝ × ℝ)) :
    q ∈ T.botRays ↔ ∃ i, (T.arc i 0 = (q.1, 0, 0) ∧ q ∈ endRay q.1 (b₀ i)) ∨
      (T.arc i 1 = (q.1, 0, 0) ∧ q ∈ endRay q.1 (b₁ i)) := by
  show ((q.1, 0, 0), q.2) ∈ T.orientedCarrier ↔ _
  rw [T.mem_orientedCarrier_face_iff (Or.inl rfl)]
  constructor
  · rintro ⟨i, t, rfl | rfl, hp, hk⟩
    · rw [(h i).deriv_zero, exists_pos_smul_letterVec_iff] at hk
      exact ⟨i, Or.inl ⟨hp, rfl, hk⟩⟩
    · rw [(h i).deriv_one, exists_pos_smul_letterVec_iff] at hk
      exact ⟨i, Or.inr ⟨hp, rfl, hk⟩⟩
  · rintro ⟨i, ⟨hp, -, hk⟩ | ⟨hp, -, hk⟩⟩
    · exact ⟨i, 0, Or.inl rfl, hp, by
        rw [(h i).deriv_zero, exists_pos_smul_letterVec_iff]; exact hk⟩
    · exact ⟨i, 1, Or.inr rfl, hp, by
        rw [(h i).deriv_one, exists_pos_smul_letterVec_iff]; exact hk⟩

/-- The directed ends on the top line of a tangle with upright arcs. -/
theorem mem_topRays_iff_of_isUpright {T : TangleB a c} {b₀ b₁ : Fin a → Bool}
    (h : ∀ i, Curve.IsUpright (T.arc i) (b₀ i) (b₁ i)) (q : ℝ × (ℝ × ℝ × ℝ)) :
    q ∈ T.topRays ↔ ∃ i, (T.arc i 0 = (q.1, 0, T.height) ∧ q ∈ endRay q.1 (b₀ i)) ∨
      (T.arc i 1 = (q.1, 0, T.height) ∧ q ∈ endRay q.1 (b₁ i)) := by
  show ((q.1, 0, T.height), q.2) ∈ T.orientedCarrier ↔ _
  rw [T.mem_orientedCarrier_face_iff (Or.inr rfl)]
  constructor
  · rintro ⟨i, t, rfl | rfl, hp, hk⟩
    · rw [(h i).deriv_zero, exists_pos_smul_letterVec_iff] at hk
      exact ⟨i, Or.inl ⟨hp, rfl, hk⟩⟩
    · rw [(h i).deriv_one, exists_pos_smul_letterVec_iff] at hk
      exact ⟨i, Or.inr ⟨hp, rfl, hk⟩⟩
  · rintro ⟨i, ⟨hp, -, hk⟩ | ⟨hp, -, hk⟩⟩
    · exact ⟨i, 0, Or.inl rfl, hp, by
        rw [(h i).deriv_zero, exists_pos_smul_letterVec_iff]; exact hk⟩
    · exact ⟨i, 1, Or.inr rfl, hp, by
        rw [(h i).deriv_one, exists_pos_smul_letterVec_iff]; exact hk⟩

/-! ### The elementary tangles -/

/-- The arcs of a crossing are upright. -/
theorem isUpright_crossing_arc (pos up₀ up₁ : Bool) (i : Fin 2) :
    Curve.IsUpright ((crossing pos up₀ up₁).arc i) (![!up₀, !up₁] i) (![!up₀, !up₁] i) := by
  fin_cases i
  · have h := (Curve.isUpright_crossArc (1 / 2) 1 (crossSign pos)).directed up₀
    cases up₀ <;> exact h
  · have h := (Curve.isUpright_crossArc (3 / 2) (-1) (-crossSign pos)).directed up₁
    cases up₁ <;> exact h

/-- The arc of a cap is upright: it leaves upwards and arrives downwards. -/
theorem isUpright_cap_arc (r : Bool) (i : Fin 1) :
    Curve.IsUpright ((cap r).arc i) false true := by
  have h := (Curve.isUpright_bendArc (1 / 2) 1 false).directed r
  cases r <;> exact h

/-- The arc of a cup is upright: it leaves downwards and arrives upwards. -/
theorem isUpright_cup_arc (r : Bool) (i : Fin 1) :
    Curve.IsUpright ((cup r).arc i) true false := by
  have h := (Curve.isUpright_bendArc (1 / 2) 1 true).directed r
  cases r <;> exact h

/-- The arcs of vertical strands are upright. -/
theorem isUpright_strands_arc (w : List Bool) (i : Fin w.length) :
    Curve.IsUpright ((strands w).arc i) (w.get i) (w.get i) :=
  Curve.isUpright_strand _ _

/-- A crossing has straight ends. -/
theorem crossing_hasStraightEnds (pos up₀ up₁ : Bool) : (crossing pos up₀ up₁).HasStraightEnds :=
  hasStraightEnds_of_isUpright (isUpright_crossing_arc pos up₀ up₁)

/-- A cap has straight ends. -/
theorem cap_hasStraightEnds (r : Bool) : (cap r).HasStraightEnds :=
  hasStraightEnds_of_isUpright (isUpright_cap_arc r)

/-- A cup has straight ends. -/
theorem cup_hasStraightEnds (r : Bool) : (cup r).HasStraightEnds :=
  hasStraightEnds_of_isUpright (isUpright_cup_arc r)

/-- The directed ends of a crossing on its bottom line are those of its bottom word. -/
theorem botRays_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).botRays = wordRays 0 [!up₀, !up₁] := by
  ext q
  rw [mem_botRays_iff_of_isUpright (isUpright_crossing_arc pos up₀ up₁)]
  have a0 : (crossing pos up₀ up₁).arc 0 =
      Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) := rfl
  have a1 : (crossing pos up₀ up₁).arc 1 =
      Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) := rfl
  cases up₀ <;> cases up₁ <;>
    simp [Fin.exists_fin_two, a0, a1, Curve.directed_zero, Curve.directed_one,
      Curve.crossArc_zero, Curve.crossArc_one, wordRays, endRay] <;> grind

/-- The directed ends of a crossing on its top line are those of its top word. -/
theorem topRays_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).topRays = wordRays 0 [!up₁, !up₀] := by
  ext q
  rw [mem_topRays_iff_of_isUpright (isUpright_crossing_arc pos up₀ up₁)]
  have a0 : (crossing pos up₀ up₁).arc 0 =
      Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) := rfl
  have a1 : (crossing pos up₀ up₁).arc 1 =
      Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) := rfl
  have hh : (crossing pos up₀ up₁).height = 1 := rfl
  cases up₀ <;> cases up₁ <;>
    simp [Fin.exists_fin_two, a0, a1, hh, Curve.directed_zero, Curve.directed_one,
      Curve.crossArc_zero, Curve.crossArc_one, wordRays, endRay] <;> grind

/-- The directed ends of a cap on its bottom line are those of its bottom word. -/
theorem botRays_cap (r : Bool) : (cap r).botRays = wordRays 0 [!r, r] := by
  ext q
  rw [mem_botRays_iff_of_isUpright (isUpright_cap_arc r)]
  have a0 : ∀ i, (cap r).arc i = Curve.directed r (Curve.bendArc (1 / 2) 1 false) := fun _ => rfl
  cases r <;>
    simp [a0, Curve.directed_zero, Curve.directed_one, Curve.bendArc_zero, Curve.bendArc_one,
      wordRays, endRay] <;> grind

/-- A cap has no ends on its top line. -/
theorem topRays_cap (r : Bool) : (cap r).topRays = ∅ := by
  ext q
  rw [mem_topRays_iff_of_isUpright (isUpright_cap_arc r)]
  have a0 : ∀ i, (cap r).arc i = Curve.directed r (Curve.bendArc (1 / 2) 1 false) := fun _ => rfl
  have hh : (cap r).height = 1 := rfl
  cases r <;>
    simp [a0, hh, Curve.directed_zero, Curve.directed_one, Curve.bendArc_zero, Curve.bendArc_one]

/-- A cup has no ends on its bottom line. -/
theorem botRays_cup (r : Bool) : (cup r).botRays = ∅ := by
  ext q
  rw [mem_botRays_iff_of_isUpright (isUpright_cup_arc r)]
  have a0 : ∀ i, (cup r).arc i = Curve.directed r (Curve.bendArc (1 / 2) 1 true) := fun _ => rfl
  cases r <;>
    simp [a0, Curve.directed_zero, Curve.directed_one, Curve.bendArc_zero, Curve.bendArc_one]

/-- The directed ends of a cup on its top line are those of its top word. -/
theorem topRays_cup (r : Bool) : (cup r).topRays = wordRays 0 [r, !r] := by
  ext q
  rw [mem_topRays_iff_of_isUpright (isUpright_cup_arc r)]
  have a0 : ∀ i, (cup r).arc i = Curve.directed r (Curve.bendArc (1 / 2) 1 true) := fun _ => rfl
  have hh : (cup r).height = 1 := rfl
  cases r <;>
    simp [a0, hh, Curve.directed_zero, Curve.directed_one, Curve.bendArc_zero, Curve.bendArc_one,
      wordRays, endRay] <;> grind

/-- The directed ends of a word, letter by letter. -/
theorem mem_wordRays_iff (d : ℝ) (w : List Bool) (q : ℝ × (ℝ × ℝ × ℝ)) :
    q ∈ wordRays d w ↔ ∃ i : Fin w.length, q ∈ endRay (d + 1 / 2 + (i : ℕ)) (w.get i) := by
  induction w generalizing d with
  | nil => simp [wordRays]
  | cons b w ih =>
    rw [wordRays_cons, mem_union, ih]
    show _ ↔ ∃ i : Fin (w.length + 1), q ∈ endRay (d + 1 / 2 + (i : ℕ)) ((b :: w).get i)
    rw [Fin.exists_fin_succ]
    refine or_congr (by simp) (exists_congr fun i => ?_)
    have e : d + 1 + 1 / 2 + ((i : ℕ) : ℝ) = d + 1 / 2 + ((i.succ : ℕ) : ℝ) := by
      push_cast [Fin.val_succ]
      ring
    rw [e]
    rfl

/-- The directed ends of vertical strands on the bottom line are those of their word. -/
theorem botRays_strands (w : List Bool) : (strands w).botRays = wordRays 0 w := by
  ext q
  rw [mem_botRays_iff_of_isUpright (isUpright_strands_arc w), mem_wordRays_iff]
  refine exists_congr fun i => ?_
  rw [strands_arc_zero, strands_arc_one]
  cases w.get i <;> simp [endRay] <;> grind

/-- The directed ends of vertical strands on the top line are those of their word. -/
theorem topRays_strands (w : List Bool) : (strands w).topRays = wordRays 0 w := by
  ext q
  rw [mem_topRays_iff_of_isUpright (isUpright_strands_arc w), mem_wordRays_iff]
  have hh : (strands w).height = 1 := rfl
  refine exists_congr fun i => ?_
  rw [strands_arc_zero, strands_arc_one, hh]
  cases w.get i <;> simp [endRay] <;> grind

/-! ### Pieces: tangles with straight ends and vertical directed ends -/

section Pieces

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- Two tangles with straight ends, side by side, form a tangle with straight ends. -/
theorem tensor_hasStraightEnds {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (h : T₁.height = T₂.height) (h₁ : T₁.HasStraightEnds) (h₂ : T₂.HasStraightEnds) :
    (tensor T₁ T₂ h).HasStraightEnds := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [tensor_arc_castAdd]
    exact h₁ i
  | right i =>
    rw [tensor_arc_natAdd]
    have hd : ∀ t, deriv (fun t => T₂.arc i t + (T₁.width, (0 : ℝ), (0 : ℝ))) t =
        deriv (T₂.arc i) t := fun t => deriv_add_const _
    obtain ⟨⟨ε, hε, hs⟩, hn⟩ := h₂ i
    refine ⟨⟨ε, hε, fun t ht => ?_⟩, by rw [hd, hd]; exact hn⟩
    rw [hd, hd]
    obtain ⟨e0, e1⟩ := hs t ht
    exact ⟨by show T₂.arc i t + _ = T₂.arc i 0 + _ + _; rw [e0]; abel,
      by show T₂.arc i (1 + t) + _ = T₂.arc i 1 + _ + _; rw [e1]; abel⟩

/-- `T.IsWordPiece d v e w`: the tangle `T` has straight ends, its directed ends on the bottom line
are the vertical ends of the word `v` placed from the abscissa `d` on, and those on the top line
are the vertical ends of the word `w` placed from the abscissa `e` on. -/
structure IsWordPiece (T : TangleB a c) (d : ℝ) (v : List Bool) (e : ℝ) (w : List Bool) : Prop where
  /-- the ends are straight -/
  straight : T.HasStraightEnds
  /-- the directed ends on the bottom line -/
  botRays : T.botRays = wordRays d v
  /-- the directed ends on the top line -/
  topRays : T.topRays = wordRays e w

/-- Vertical strands are a piece from their word to itself. -/
theorem isWordPiece_strands (w : List Bool) : (strands w).IsWordPiece 0 w 0 w :=
  ⟨hasStraightEnds_of_isUpright (isUpright_strands_arc w), botRays_strands w, topRays_strands w⟩

/-- A crossing is a piece. -/
theorem isWordPiece_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).IsWordPiece 0 [!up₀, !up₁] 0 [!up₁, !up₀] :=
  ⟨crossing_hasStraightEnds pos up₀ up₁, botRays_crossing pos up₀ up₁,
    topRays_crossing pos up₀ up₁⟩

/-- A cup is a piece from the empty word, placed anywhere. -/
theorem isWordPiece_cup (r : Bool) (d : ℝ) : (cup r).IsWordPiece d [] 0 [r, !r] :=
  ⟨cup_hasStraightEnds r, botRays_cup r, topRays_cup r⟩

/-- A cap is a piece to the empty word, placed anywhere. -/
theorem isWordPiece_cap (r : Bool) (e : ℝ) : (cap r).IsWordPiece 0 [!r, r] e [] :=
  ⟨cap_hasStraightEnds r, botRays_cap r, topRays_cap r⟩

/-- Two pieces side by side form a piece, when the words of the right piece are placed just
after those of the left piece. -/
theorem IsWordPiece.tensor {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {d₁ e₁ d₂ e₂ : ℝ}
    {v₁ w₁ v₂ w₂ : List Bool} (h₁ : T₁.IsWordPiece d₁ v₁ e₁ w₁) (h₂ : T₂.IsWordPiece d₂ v₂ e₂ w₂)
    (h : T₁.height = T₂.height) (hd : d₂ + T₁.width = d₁ + v₁.length)
    (he : e₂ + T₁.width = e₁ + w₁.length) :
    (TangleB.tensor T₁ T₂ h).IsWordPiece d₁ (v₁ ++ v₂) e₁ (w₁ ++ w₂) := by
  have ht := isTensor_tensor T₁ T₂ h
  refine ⟨tensor_hasStraightEnds h h₁.straight h₂.straight, ?_, ?_⟩
  · rw [ht.botRays_eq, h₁.botRays, h₂.botRays, image_wordRays, hd, wordRays_append]
  · rw [ht.topRays_eq, h₁.topRays, h₂.topRays, image_wordRays, he, wordRays_append]

/-- **Stacking pieces.** A piece whose bottom word, with its place, is the top word of a second
piece of the same width can be put on top of it: the two have a product, which is a piece. -/
theorem IsWordPiece.exists_isProduct {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {d e₁ d₂ : ℝ}
    {v w₁ v₂ : List Bool} (h₁ : T₁.IsWordPiece d v e₁ w₁) (h₂ : T₂.IsWordPiece d₂ v₂ d v)
    (hw : T₁.width = T₂.width) :
    ∃ (m n : ℕ) (T : TangleB m n), IsProduct T₁ T₂ T ∧ T.IsWordPiece d₂ v₂ e₁ w₁ := by
  have hends : ∀ x u, ((x, 0, 0), u) ∈ T₁.orientedCarrier ↔
      ((x, 0, T₂.height), u) ∈ T₂.orientedCarrier := fun x u => by
    have e : T₁.botRays = T₂.topRays := h₁.botRays.trans h₂.topRays.symm
    exact Set.ext_iff.1 e (x, u)
  obtain ⟨m, n, T, hs, hT⟩ := exists_isProduct_of_hasStraightEnds hw hends h₁.straight h₂.straight
  exact ⟨m, n, T, hT, hs, hT.botRays_eq.trans h₂.botRays, hT.topRays_eq.trans h₁.topRays⟩

end Pieces

end TangleB
