import Canon.PlanarAlgebra.FlatTangleCategory
import Canon.Lemmas.TemperleyLieb.Rainbow

/-!
# Stacking the slices of a flat tangle

A flat tangle in generic position is a list of slices, each a cup or a cap. Stacking the
crossingless diagrams of the slices one after the other, and counting the loops that each step
closes, gives a crossingless diagram and a number of circles. This file shows that the result
does not change under an isotopy move of the list: a zigzag removed, or two distant slices
exchanging heights.

The proof uses the two-colourings of the boundary points that are constant on arcs
(`Canon.Lemmas.TemperleyLieb.ColourRelation`): a stack of diagrams in which the colouring of the
middle points is determined by the colourings of the outer points closes no loop, and a diagram
is determined by its compatible colourings.

* `sliceRel`: the colourings compatible with a cup or a cap;
* `stackPair`, `IsLoopFree`: diagrams with a number of circles, and those without circles whose
  compatible colourings are known;
* `stack_append`: the stack of a concatenated list;
* `stack_eq_of_step`: invariance under one isotopy move.

The last two are stated for any assignment `s` of diagrams to slices with the colourings
`sliceRel` and any function `f` on lists of slices that satisfies the two equations of the
recursion.
-/

namespace TemperleyLiebB

open PlanarAlgebraB

/-- The colourings compatible with a cup or a cap below a row of `a` points. The slice has `i`
strings on its left, `tp` end points on its upper side and `bt` on its lower side: the strings on
its left keep their places, the strings on its right move from place `t + bt` below to place
`t + tp` above, and the two end points of the arc have one colour. -/
def sliceRel (a i tp bt : ℕ) (X Y : ℕ → Bool) : Prop :=
  (∀ t < i, X t = Y t) ∧ (∀ t, i ≤ t → t + tp < a → X (t + bt) = Y (t + tp)) ∧
    (tp = 2 → Y i = Y (i + 1)) ∧ (bt = 2 → X i = X (i + 1))

/-- A cup with `i + 1` strings on its left under a cap with `i` strings on its left: the colouring
of the middle points is determined, and the compatible colourings of the outer points are the
equal ones. -/
theorem sliceRel_snake_left (i c : ℕ) (hi : i + 1 ≤ c) (X Z : ℕ → Bool) :
    (sliceRel (c + 2) (i + 1) 2 0 X
        (fun s => if s < i + 1 then X s else if s < i + 3 then X i else X (s - 2)) ∧
      sliceRel c i 0 2
        (fun s => if s < i + 1 then X s else if s < i + 3 then X i else X (s - 2)) Z) ↔
      ∀ t < c, X t = Z t := by
  unfold sliceRel
  constructor
  · rintro ⟨-, ⟨h1, h2, -, h4⟩⟩ t ht
    by_cases hti : t < i
    · have := h1 t hti
      simp only [show t < i + 1 by omega, if_true] at this
      exact this
    · have := h2 t (by omega) (by omega)
      by_cases hte : t = i
      · subst hte
        simp only [show ¬ (t + 2 < t + 1) by omega, show t + 2 < t + 3 by omega, if_true,
          if_false, Nat.add_zero] at this
        exact this
      · simp only [show ¬ (t + 2 < i + 1) by omega, show ¬ (t + 2 < i + 3) by omega,
          if_false, Nat.add_zero, Nat.add_sub_cancel] at this
        exact this
  · intro h
    refine ⟨⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun _ => ?_, fun h0 => absurd h0 (by omega)⟩,
      ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun h0 => absurd h0 (by omega), fun _ => ?_⟩⟩
    · simp only [ht, if_true]
    · simp only [show ¬ (t + 2 < i + 1) by omega, show ¬ (t + 2 < i + 3) by omega, if_false,
        Nat.add_zero, Nat.add_sub_cancel]
    · simp only [show ¬ (i + 1 < i + 1) by omega, show i + 1 < i + 3 by omega,
        show ¬ (i + 1 + 1 < i + 1) by omega, show i + 1 + 1 < i + 3 by omega, if_true, if_false]
    · simp only [show t < i + 1 by omega, if_true]
      exact h t (by omega)
    · show (if t + 2 < i + 1 then X (t + 2) else if t + 2 < i + 3 then X i else X (t + 2 - 2)) =
        Z t
      rw [← h t (by omega)]
      by_cases hte : t = i
      · subst hte
        simp only [show ¬ (t + 2 < t + 1) by omega, show t + 2 < t + 3 by omega, if_true,
          if_false]
      · simp only [show ¬ (t + 2 < i + 1) by omega, show ¬ (t + 2 < i + 3) by omega,
          if_false, Nat.add_sub_cancel]
    · simp only [show i < i + 1 by omega, show ¬ (i + 1 < i + 1) by omega,
        show i + 1 < i + 3 by omega, if_true, if_false]

/-- A cup with `i` strings on its left under a cap with `i + 1` strings on its left: the colouring
of the middle points is determined, and the compatible colourings of the outer points are the
equal ones. -/
theorem sliceRel_snake_right (i c : ℕ) (hi : i + 1 ≤ c) (X Z : ℕ → Bool) :
    (sliceRel (c + 2) i 2 0 X
        (fun s => if s < i then X s else if s < i + 3 then X i else X (s - 2)) ∧
      sliceRel c (i + 1) 0 2
        (fun s => if s < i then X s else if s < i + 3 then X i else X (s - 2)) Z) ↔
      ∀ t < c, X t = Z t := by
  unfold sliceRel
  constructor
  · rintro ⟨-, ⟨h1, h2, -, h4⟩⟩ t ht
    by_cases hti : t < i + 1
    · have := h1 t hti
      by_cases hte : t = i
      · subst hte
        simp only [show ¬ (t < t) by omega, show t < t + 3 by omega, if_true, if_false] at this
        exact this
      · simp only [show t < i by omega, if_true] at this
        exact this
    · have := h2 t (by omega) (by omega)
      simp only [show ¬ (t + 2 < i) by omega, show ¬ (t + 2 < i + 3) by omega,
        if_false, Nat.add_zero, Nat.add_sub_cancel] at this
      exact this
  · intro h
    refine ⟨⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun _ => ?_, fun h0 => absurd h0 (by omega)⟩,
      ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun h0 => absurd h0 (by omega), fun _ => ?_⟩⟩
    · simp only [ht, if_true]
    · show X t = (if t + 2 < i then X (t + 2) else if t + 2 < i + 3 then X i else X (t + 2 - 2))
      by_cases hte : t = i
      · subst hte
        simp only [show ¬ (t + 2 < t) by omega, show t + 2 < t + 3 by omega, if_true, if_false]
      · simp only [show ¬ (t + 2 < i) by omega, show ¬ (t + 2 < i + 3) by omega, if_false,
          Nat.add_sub_cancel]
    · simp only [show ¬ (i < i) by omega, show i < i + 3 by omega,
        show ¬ (i + 1 < i) by omega, show i + 1 < i + 3 by omega, if_true, if_false]
    · rw [← h t (by omega)]
      by_cases hte : t = i
      · subst hte
        simp only [show ¬ (t < t) by omega, show t < t + 3 by omega, if_true, if_false]
      · simp only [show t < i by omega, if_true]
    · show (if t + 2 < i then X (t + 2) else if t + 2 < i + 3 then X i else X (t + 2 - 2)) = Z t
      rw [← h t (by omega)]
      simp only [show ¬ (t + 2 < i) by omega, show ¬ (t + 2 < i + 3) by omega, if_false,
        Nat.add_sub_cancel]
    · simp only [show ¬ (i + 1 < i) by omega, show i + 1 < i + 3 by omega,
        show ¬ (i + 1 + 1 < i) by omega, show i + 1 + 1 < i + 3 by omega, if_true, if_false]

/-- The normal form of the colourings compatible with two distant slices. -/
def exchangeRel (i tp bt d tp' bt' c : ℕ) (X Z : ℕ → Bool) : Prop :=
  (∀ t < i, X t = Z t) ∧ (tp = 2 → Z i = Z (i + 1)) ∧ (bt = 2 → X i = X (i + 1)) ∧
    (∀ t, i ≤ t → t < i + d → X (t + bt) = Z (t + tp)) ∧
    (tp' = 2 → Z (i + tp + d) = Z (i + tp + d + 1)) ∧
    (bt' = 2 → X (i + bt + d) = X (i + bt + d + 1)) ∧
    ∀ u, i + d ≤ u → u + tp + tp' < c → X (u + bt + bt') = Z (u + tp + tp')

/-- Two distant slices, the left one above the right one: the compatible colourings of the outer
points, the colouring `F` of the middle points being the one determined by them. -/
theorem sliceRel_exchange_left {i tp bt d tp' bt' c : ℕ} (h1 : i + tp ≤ c)
    (h2 : i + bt + d + tp' ≤ c - tp + bt) {X Z F : ℕ → Bool}
    (hlt : ∀ s, s < i + bt + d → F s = X s) (hge : ∀ s, i + bt + d ≤ s → F s = Z (s - bt + tp)) :
    (sliceRel (c - tp + bt) (i + bt + d) tp' bt' X F ∧ sliceRel c i tp bt F Z) ↔
      exchangeRel i tp bt d tp' bt' c X Z := by
  unfold sliceRel exchangeRel
  constructor
  · rintro ⟨⟨-, A2, A3, A4⟩, ⟨B1, B2, B3, B4⟩⟩
    refine ⟨fun t ht => ?_, B3, fun hb => ?_, fun t ht1 ht2 => ?_, fun ht => ?_, A4,
      fun u hu1 hu2 => ?_⟩
    · rw [← hlt t (by omega)]
      exact B1 t ht
    · rw [← hlt i (by omega), ← hlt (i + 1) (by omega)]
      exact B4 hb
    · rw [← hlt (t + bt) (by omega)]
      exact B2 t ht1 (by omega)
    · have := A3 ht
      rw [hge _ (le_refl _), hge _ (by omega)] at this
      convert this using 2 <;> omega
    · have := A2 (u + bt) (by omega) (by omega)
      rw [hge _ (by omega)] at this
      convert this using 2
      omega
  · rintro ⟨N1, N2, N3, N4, N5, N6, N7⟩
    refine ⟨⟨fun t ht => (hlt t ht).symm, fun t ht1 ht2 => ?_, fun ht => ?_, N6⟩,
      ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, N2, fun hb => ?_⟩⟩
    · rw [hge _ (by omega)]
      have := N7 (t - bt) (by omega) (by omega)
      convert this using 2 <;> omega
    · rw [hge _ (le_refl _), hge _ (by omega)]
      have := N5 ht
      convert this using 2 <;> omega
    · rw [hlt t (by omega)]
      exact N1 t ht
    · by_cases htd : t < i + d
      · rw [hlt _ (by omega)]
        exact N4 t ht1 htd
      · rw [hge _ (by omega)]
        congr 1
        omega
    · rw [hlt i (by omega), hlt (i + 1) (by omega)]
      exact N3 hb

/-- Two distant slices, the right one above the left one: the compatible colourings of the outer
points, the colouring `F` of the middle points being the one determined by them. -/
theorem sliceRel_exchange_right {i tp bt d tp' bt' c : ℕ} (h1 : i + tp ≤ c)
    (h2 : i + bt + d + tp' ≤ c - tp + bt) {X Z F : ℕ → Bool}
    (hlt : ∀ s, s < i + tp + d → F s = Z s) (hge : ∀ s, i + tp + d ≤ s → F s = X (s - tp + bt)) :
    (sliceRel (c - tp' + bt') i tp bt X F ∧ sliceRel c (i + tp + d) tp' bt' F Z) ↔
      exchangeRel i tp bt d tp' bt' c X Z := by
  unfold sliceRel exchangeRel
  constructor
  · rintro ⟨⟨C1, C2, C3, C4⟩, ⟨-, D2, D3, D4⟩⟩
    refine ⟨fun t ht => ?_, fun ha => ?_, C4, fun t ht1 ht2 => ?_, D3, fun hb => ?_,
      fun u hu1 hu2 => ?_⟩
    · rw [← hlt t (by omega)]
      exact C1 t ht
    · rw [← hlt i (by omega), ← hlt (i + 1) (by omega)]
      exact C3 ha
    · rw [← hlt (t + tp) (by omega)]
      exact C2 t ht1 (by omega)
    · have := D4 hb
      rw [hge _ (le_refl _), hge _ (by omega)] at this
      convert this using 2 <;> omega
    · have := D2 (u + tp) (by omega) (by omega)
      rw [hge _ (by omega)] at this
      convert this using 2
      omega
  · rintro ⟨N1, N2, N3, N4, N5, N6, N7⟩
    refine ⟨⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun ha => ?_, N3⟩,
      ⟨fun t ht => hlt t ht, fun t ht1 ht2 => ?_, N5, fun hb => ?_⟩⟩
    · rw [hlt t (by omega)]
      exact N1 t ht
    · by_cases htd : t < i + d
      · rw [hlt _ (by omega)]
        exact N4 t ht1 htd
      · rw [hge _ (by omega)]
        congr 1
        omega
    · rw [hlt i (by omega), hlt (i + 1) (by omega)]
      exact N2 ha
    · rw [hge _ (by omega)]
      have := N7 (t - tp) (by omega) (by omega)
      convert this using 2 <;> omega
    · rw [hge _ (le_refl _), hge _ (by omega)]
      have := N6 hb
      convert this using 2 <;> omega

namespace Diagram

/-- A diagram, with its numbers of points rewritten along equalities. -/
def cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (D : Diagram m n) : Diagram m' n' :=
  hm ▸ hn ▸ D

end Diagram

/-- Rewriting the numbers of points of a diagram does not change its compatible colourings. -/
theorem isRel_single_cast {k : Type*} [CommRing k] {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    {D : Diagram m n} {R : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h : IsRel (Finsupp.single D (1 : k)) R) :
    IsRel (Finsupp.single (D.cast hm hn) (1 : k)) R := by
  subst hm hn
  exact h

/-- The relation of a morphism may be replaced by an equivalent one. -/
theorem IsRel.congr {k : Type*} [CommRing k] {m n : ℕ} {f : Diagram m n →₀ k}
    {R R' : (ℕ → Bool) → (ℕ → Bool) → Prop} (hf : IsRel f R) (h : ∀ X Y, R X Y ↔ R' X Y) :
    IsRel f R' := by
  obtain ⟨D, hD, hR⟩ := hf
  exact ⟨D, hD, fun X Y => (hR X Y).trans (h X Y)⟩

section pairs

variable {a b c d : ℕ}

/-- Stacking two diagrams that carry numbers of circles: the circles of both are kept and the
loops that the stacking closes are added. -/
def stackPair (p : Diagram a b × ℕ) (q : Diagram b c × ℕ) : Diagram a c × ℕ :=
  (p.1.comp q.1, p.2 + q.2 + p.1.loops q.1)

/-- Stacking diagrams with numbers of circles is associative. -/
theorem stackPair_assoc (p : Diagram a b × ℕ) (q : Diagram b c × ℕ) (r : Diagram c d × ℕ) :
    stackPair (stackPair p q) r = stackPair p (stackPair q r) := by
  refine Prod.ext (Diagram.comp_assoc p.1 q.1 r.1) ?_
  show p.2 + q.2 + p.1.loops q.1 + r.2 + (p.1.comp q.1).loops r.1 =
    p.2 + (q.2 + r.2 + q.1.loops r.1) + p.1.loops (q.1.comp r.1)
  have h := Diagram.loops_assoc p.1 q.1 r.1
  omega

/-- Stacking the identity diagram without circles on top changes nothing. -/
theorem stackPair_id (p : Diagram a b × ℕ) : stackPair p (Diagram.id b, 0) = p := by
  refine Prod.ext (Diagram.comp_id p.1) ?_
  show p.2 + 0 + p.1.loops (Diagram.id b) = p.2
  rw [Diagram.loops_id_right]
  rfl

/-- A diagram without circles whose compatible colourings are the pairs related by `R`. -/
def IsLoopFree (p : Diagram a b × ℕ) (R : (ℕ → Bool) → (ℕ → Bool) → Prop) : Prop :=
  p.2 = 0 ∧ IsRel (Finsupp.single p.1 (1 : ℤ)) R

/-- The relation of a diagram without circles may be replaced by an equivalent one. -/
theorem IsLoopFree.congr {p : Diagram a b × ℕ} {R R' : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hp : IsLoopFree p R) (h : ∀ X Y, R X Y ↔ R' X Y) : IsLoopFree p R' := by
  obtain ⟨h0, D, hD, hR⟩ := hp
  exact ⟨h0, D, hD, fun X Y => (hR X Y).trans (h X Y)⟩

/-- Two diagrams without circles that have the same compatible colourings are equal. -/
theorem IsLoopFree.ext {p q : Diagram a b × ℕ} {R R' : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hp : IsLoopFree p R) (hq : IsLoopFree q R') (h : ∀ X Y, R X Y ↔ R' X Y) : p = q :=
  Prod.ext (Finsupp.single_left_injective one_ne_zero (IsRel.ext hp.2 hq.2 h))
    (hp.1.trans hq.1.symm)

/-- If the colouring of the middle points is determined, as `F X Z`, by the colourings `X` and `Z`
of the outer points, then the stack of two diagrams without circles has no circle, and its
compatible colourings are given by the composite relation. -/
theorem IsLoopFree.stackPair {p : Diagram a b × ℕ} {q : Diagram b c × ℕ}
    {R S : (ℕ → Bool) → (ℕ → Bool) → Prop} (hp : IsLoopFree p R) (hq : IsLoopFree q S)
    (F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool)
    (hF : ∀ X Y Z, R X Y → S Y Z → ∀ i < b, Y i = F X Z i) :
    IsLoopFree (TemperleyLiebB.stackPair p q) (fun X Z => R X (F X Z) ∧ S (F X Z) Z) := by
  obtain ⟨D, hD, hR⟩ := IsRel.comp (2 : ℤ) hp.2 hq.2 F hF
  rw [compose_single_single] at hD
  rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hD with ⟨h1, h2⟩ | ⟨h1, -⟩
  · have hl : p.1.loops q.1 = 0 := by
      have h3 : (2 : ℤ) ^ p.1.loops q.1 = 2 ^ 0 := by rw [pow_zero, ← h2, one_mul, one_mul]
      exact Int.pow_right_injective (by norm_num) h3
    refine ⟨?_, D, ?_, hR⟩
    · show p.2 + q.2 + p.1.loops q.1 = 0
      rw [hp.1, hq.1, hl]
    · show Finsupp.single (p.1.comp q.1) (1 : ℤ) = Finsupp.single D 1
      rw [h1]
  · exact absurd h1 (by positivity)

end pairs

section generic

variable (s : ∀ (a : ℕ) (g : Slice NoLabel), g.Fits false a → Diagram (a - g.top + g.bot) a)
  (f : ∀ (a : ℕ) (w : List (Slice NoLabel)) (b : ℕ), Valid false a w b → Diagram b a × ℕ)
  (hs : ∀ (a : ℕ) (g : Slice NoLabel) (h : g.Fits false a),
    IsRel (Finsupp.single (s a g h) (1 : ℤ)) (sliceRel a g.pos g.top g.bot))
  (hnil : ∀ (a b : ℕ) (h : Valid false a ([] : List (Slice NoLabel)) b),
    f a [] b h = ((Diagram.id a).cast (show a = b from h) rfl, 0))
  (hcons : ∀ (a : ℕ) (g : Slice NoLabel) (w : List (Slice NoLabel)) (b : ℕ)
    (h : Valid false a (g :: w) b),
    f a (g :: w) b h = stackPair (f (a - g.top + g.bot) w b h.2) (s a g h.1, 0))

include hnil hcons in
/-- The stack of a concatenated list: the diagram of the lower list under the diagram of the
upper list, with the circles of both and the loops that the stacking closes. -/
theorem stack_append {a c b : ℕ} {u v : List (Slice NoLabel)} (hu : Valid false a u c)
    (hv : Valid false c v b) :
    f a (u ++ v) b (hu.append hv) = stackPair (f c v b hv) (f a u c hu) := by
  induction u generalizing a with
  | nil =>
    have hac : a = c := hu
    subst hac
    rw [hnil a a hu]
    exact (stackPair_id _).symm
  | cons g u ih =>
    have e := ih hu.2
    rw [hcons a g u c hu, ← stackPair_assoc, ← e]
    exact hcons a g (u ++ v) b _

include hnil in
/-- The empty list gives vertical strands: no circle, and the equal colourings. -/
theorem isLoopFree_nil {c b : ℕ} (h : Valid false c ([] : List (Slice NoLabel)) b) :
    IsLoopFree (f c [] b h) (fun X Y => ∀ t < c, X t = Y t) := by
  rw [hnil]
  exact ⟨rfl, isRel_single_cast (show c = b from h) rfl (isRel_id c)⟩

include hs hnil hcons in
/-- A list of two slices, when the colouring of the points between them is determined by the
colourings of the outer points: no circle, and the composite of the relations of the two
slices. -/
theorem isLoopFree_two {c b : ℕ} (g₁ g₂ : Slice NoLabel) (h : Valid false c [g₁, g₂] b)
    (F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool)
    (hF : ∀ X Y Z, sliceRel (c - g₁.top + g₁.bot) g₂.pos g₂.top g₂.bot X Y →
      sliceRel c g₁.pos g₁.top g₁.bot Y Z → ∀ i < c - g₁.top + g₁.bot, Y i = F X Z i) :
    IsLoopFree (f c [g₁, g₂] b h) (fun X Z =>
      sliceRel (c - g₁.top + g₁.bot) g₂.pos g₂.top g₂.bot X (F X Z) ∧
        sliceRel c g₁.pos g₁.top g₁.bot (F X Z) Z) := by
  rw [hcons, hcons]
  have h0 := isLoopFree_nil f hnil h.2.2
  have h2 : IsLoopFree (s _ g₂ h.2.1, 0) (sliceRel _ g₂.pos g₂.top g₂.bot) :=
    ⟨rfl, hs _ g₂ h.2.1⟩
  have h1 : IsLoopFree (s c g₁ h.1, 0) (sliceRel c g₁.pos g₁.top g₁.bot) := ⟨rfl, hs c g₁ h.1⟩
  have h02 := (h0.stackPair h2 (fun X _ => X) (fun X Y Z hXY _ i hi => (hXY i hi).symm)).congr
    (R' := sliceRel _ g₂.pos g₂.top g₂.bot) (fun X Z => ⟨fun h => h.2, fun h => ⟨fun _ _ => rfl,
        h⟩⟩)
  exact h02.stackPair h1 F hF

include hs hnil hcons in
/-- A zigzag, the cup on the right of the cap, stacks to vertical strands. -/
theorem stack_snake_left {i c b : ℕ}
    (h : Valid false c ([Slice.cap i, Slice.cup (i + 1)] : List (Slice NoLabel)) b)
    (h' : Valid false c ([] : List (Slice NoLabel)) b) :
    f c [Slice.cap i, Slice.cup (i + 1)] b h = f c [] b h' := by
  have hfit : i + 1 + 2 ≤ c - 0 + 2 := h.2.1
  refine (isLoopFree_two s f hs hnil hcons _ _ h
    (fun X _ s => if s < i + 1 then X s else if s < i + 3 then X i else X (s - 2)) ?_).ext
    (isLoopFree_nil f hnil h') (fun X Z => sliceRel_snake_left i c (by omega) X Z)
  intro X Y Z hXY hYZ s hs'
  have hXY' : sliceRel (c + 2) (i + 1) 2 0 X Y := hXY
  have hYZ' : sliceRel c i 0 2 Y Z := hYZ
  have hs'' : s < c + 2 := hs'
  obtain ⟨a1, a2, a3, -⟩ := hXY'
  obtain ⟨-, -, -, b4⟩ := hYZ'
  by_cases h1 : s < i + 1
  · rw [if_pos h1]
    exact (a1 s h1).symm
  · rw [if_neg h1]
    by_cases h2 : s < i + 3
    · rw [if_pos h2]
      have e1 : Y (i + 1) = X i := (b4 rfl).symm.trans (a1 i (by omega)).symm
      by_cases h3 : s = i + 1
      · rw [h3]
        exact e1
      · have h4 : s = i + 1 + 1 := by omega
        rw [h4]
        exact (a3 rfl).symm.trans e1
    · rw [if_neg h2]
      have := a2 (s - 2) (by omega) (by omega)
      rw [Nat.add_zero, show s - 2 + 2 = s by omega] at this
      exact this.symm

include hs hnil hcons in
/-- A zigzag, the cup on the left of the cap, stacks to vertical strands. -/
theorem stack_snake_right {i c b : ℕ}
    (h : Valid false c ([Slice.cap (i + 1), Slice.cup i] : List (Slice NoLabel)) b)
    (h' : Valid false c ([] : List (Slice NoLabel)) b) :
    f c [Slice.cap (i + 1), Slice.cup i] b h = f c [] b h' := by
  have hfit : i + 1 ≤ c := h.1
  refine (isLoopFree_two s f hs hnil hcons _ _ h
    (fun X _ s => if s < i then X s else if s < i + 3 then X i else X (s - 2)) ?_).ext
    (isLoopFree_nil f hnil h') (fun X Z => sliceRel_snake_right i c hfit X Z)
  intro X Y Z hXY hYZ s hs'
  have hXY' : sliceRel (c + 2) i 2 0 X Y := hXY
  have hYZ' : sliceRel c (i + 1) 0 2 Y Z := hYZ
  have hs'' : s < c + 2 := hs'
  obtain ⟨a1, a2, a3, -⟩ := hXY'
  obtain ⟨-, -, -, b4⟩ := hYZ'
  by_cases h1 : s < i
  · rw [if_pos h1]
    exact (a1 s h1).symm
  · rw [if_neg h1]
    by_cases h2 : s < i + 3
    · rw [if_pos h2]
      have e2 : Y (i + 2) = X i := by
        have := a2 i (le_refl i) (by omega)
        rw [Nat.add_zero] at this
        exact this.symm
      have e1 : Y (i + 1) = X i := (b4 rfl).trans e2
      by_cases h3 : s = i
      · rw [h3]
        exact (a3 rfl).trans e1
      · by_cases h4 : s = i + 1
        · rw [h4]
          exact e1
        · have h5 : s = i + 2 := by omega
          rw [h5]
          exact e2
    · rw [if_neg h2]
      have := a2 (s - 2) (by omega) (by omega)
      rw [Nat.add_zero, show s - 2 + 2 = s by omega] at this
      exact this.symm

/-- The upper end points of a slice that fits below a row of `a` points are among these points. -/
theorem pos_add_top_le_of_fits {g : Slice NoLabel} {a : ℕ} (h : g.Fits false a) :
    g.pos + g.top ≤ a := by
  rcases g with ⟨i, (_ | _) | x⟩
  · exact h
  · exact h
  · exact x.2.elim

include hs hnil hcons in
/-- Two distant slices stack to the same diagram in either order of heights; the slices `g₁` and
`g₂` are one slice, placed on the right of `g` below it and above it. -/
theorem stack_exchange_aux {c b : ℕ} (g g₁ g₂ : Slice NoLabel) (d : ℕ)
    (hg₁ : g₁.pos = g.pos + g.bot + d) (hg₂ : g₂.pos = g.pos + g.top + d)
    (htop : g₂.top = g₁.top) (hbot : g₂.bot = g₁.bot)
    (h : Valid false c [g, g₁] b) (h' : Valid false c [g₂, g] b) :
    f c [g, g₁] b h = f c [g₂, g] b h' := by
  have h1 : g.pos + g.top ≤ c := pos_add_top_le_of_fits h.1
  have h2 : g.pos + g.bot + d + g₁.top ≤ c - g.top + g.bot := by
    have := pos_add_top_le_of_fits h.2.1
    rwa [hg₁] at this
  refine (isLoopFree_two s f hs hnil hcons g g₁ h
    (fun X Z s => if s < g.pos + g.bot + d then X s else Z (s - g.bot + g.top)) ?_).ext
    (isLoopFree_two s f hs hnil hcons g₂ g h'
      (fun X Z s => if s < g.pos + g.top + d then Z s else X (s - g.top + g.bot)) ?_)
    (fun X Z => ?_)
  · intro X Y Z hXY hYZ s hs'
    rw [hg₁] at hXY
    obtain ⟨a1, -, -, -⟩ := hXY
    obtain ⟨-, b2, -, -⟩ := hYZ
    by_cases hlt : s < g.pos + g.bot + d
    · rw [if_pos hlt]
      exact (a1 s hlt).symm
    · rw [if_neg hlt]
      have := b2 (s - g.bot) (by omega) (by omega)
      rw [show s - g.bot + g.bot = s by omega] at this
      exact this
  · intro X Y Z hXY hYZ s hs'
    rw [hg₂] at hYZ
    rw [htop, hbot] at hs'
    obtain ⟨-, a2, -, -⟩ := hXY
    obtain ⟨b1, -, -, -⟩ := hYZ
    by_cases hlt : s < g.pos + g.top + d
    · rw [if_pos hlt]
      exact b1 s hlt
    · rw [if_neg hlt]
      have := a2 (s - g.top) (by omega) (by rw [htop, hbot]; omega)
      rw [show s - g.top + g.top = s by omega] at this
      exact this.symm
  · rw [hg₁, hg₂, htop, hbot]
    exact (sliceRel_exchange_left h1 h2 (fun s hs' => if_pos hs')
        (fun s hs' => if_neg (by omega))).trans
      (sliceRel_exchange_right h1 h2 (fun s hs' => if_pos hs')
        (fun s hs' => if_neg (by omega))).symm

/-- A height exchange of two distant slices keeps the list of slices valid. -/
theorem valid_exchange {c b : ℕ} (g : Slice NoLabel) (t : Bool ⊕ Sigma NoLabel) (d : ℕ)
    (h : Valid false c [g, (g.pos + g.bot + d, t)] b) :
    Valid false c [(g.pos + g.top + d, t), g] b := by
  rcases g with ⟨i, (_ | _) | x⟩
  · rcases t with (_ | _) | y
    · obtain ⟨h1, h2, h3⟩ := h
      have h1' : i + 2 ≤ c := h1
      have h2' : i + 0 + d + 2 ≤ c - 2 + 0 := h2
      have h3' : c - 2 + 0 - 2 + 0 = b := h3
      refine ⟨?_, ?_, ?_⟩
      · show i + 2 + d + 2 ≤ c
        omega
      · show i + 2 ≤ c - 2 + 0
        omega
      · show c - 2 + 0 - 2 + 0 = b
        omega
    · obtain ⟨h1, h2, h3⟩ := h
      have h1' : i + 2 ≤ c := h1
      have h2' : i + 0 + d ≤ c - 2 + 0 := h2
      have h3' : c - 2 + 0 - 0 + 2 = b := h3
      refine ⟨?_, ?_, ?_⟩
      · show i + 2 + d ≤ c
        omega
      · show i + 2 ≤ c - 0 + 2
        omega
      · show c - 0 + 2 - 2 + 0 = b
        omega
    · exact y.2.elim
  · rcases t with (_ | _) | y
    · obtain ⟨h1, h2, h3⟩ := h
      have h1' : i ≤ c := h1
      have h2' : i + 2 + d + 2 ≤ c - 0 + 2 := h2
      have h3' : c - 0 + 2 - 2 + 0 = b := h3
      refine ⟨?_, ?_, ?_⟩
      · show i + 0 + d + 2 ≤ c
        omega
      · show i ≤ c - 2 + 0
        omega
      · show c - 2 + 0 - 0 + 2 = b
        omega
    · obtain ⟨h1, h2, h3⟩ := h
      have h1' : i ≤ c := h1
      have h2' : i + 2 + d ≤ c - 0 + 2 := h2
      have h3' : c - 0 + 2 - 0 + 2 = b := h3
      refine ⟨?_, ?_, ?_⟩
      · show i + 0 + d ≤ c
        omega
      · show i ≤ c - 0 + 2
        omega
      · show c - 0 + 2 - 0 + 2 = b
        omega
    · exact y.2.elim
  · exact x.2.elim

include hs hnil hcons in
/-- Two lists of slices that differ by one isotopy move stack to the same diagram with the same
number of circles. -/
theorem stack_eq_of_step {a b : ℕ} {w w' : List (Slice NoLabel)}
    (hst : Step (fun _ => True) w w') (hw : Valid false a w b) (hw' : Valid false a w' b) :
    f a w b hw = f a w' b hw' := by
  obtain ⟨u, v, l, l', rfl, rfl, hmove⟩ := hst
  obtain ⟨c', huv, hv⟩ := hw.of_append
  obtain ⟨c, hu, hl⟩ := huv.of_append
  have key : ∀ hl' : Valid false c l' c', f c l c' hl = f c l' c' hl' →
      f a (u ++ l ++ v) b hw = f a (u ++ l' ++ v) b hw' := by
    intro hl' e
    have e1 := stack_append s f hnil hcons (hu.append hl) hv
    have e2 := stack_append s f hnil hcons hu hl
    have e3 := stack_append s f hnil hcons (hu.append hl') hv
    have e4 := stack_append s f hnil hcons hu hl'
    exact e1.trans ((congrArg (stackPair (f c' v b hv)) (e2.trans
      ((congrArg (fun p => stackPair p (f a u c hu)) e).trans e4.symm))).trans e3.symm)
  rcases hmove with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, -, -⟩
  · have hl' : Valid false c ([] : List (Slice NoLabel)) c' := by
      have h3 : c - 0 + 2 - 2 + 0 = c' := hl.2.2
      show c = c'
      omega
    exact key hl' (stack_snake_left s f hs hnil hcons hl hl')
  · have hl' : Valid false c ([] : List (Slice NoLabel)) c' := by
      have h3 : c - 0 + 2 - 2 + 0 = c' := hl.2.2
      show c = c'
      omega
    exact key hl' (stack_snake_right s f hs hnil hcons hl hl')
  · have hl' := valid_exchange g t d hl
    refine key hl' (stack_exchange_aux s f hs hnil hcons g _ _ d rfl rfl ?_ ?_ hl hl')
    · rcases t with (_ | _) | y <;> rfl
    · rcases t with (_ | _) | y <;> rfl
  · exact x.elim

end generic

end TemperleyLiebB
