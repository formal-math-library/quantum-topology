import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockTable

/-!
# Certificates for the steps between waypoints

A step between two waypoints given by tables is certified by integers. Vectors of the plane are
positive on the shadows of two edges at a corner, or on the turns round a vertex, at both times;
vectors of space are positive on the three edges round a piece, separate two pieces at both times
or separate the germs of two tubes at their common node. What is linear in the time then holds at
all times between, and the frames at the ends are tested on the coefficients of Bernstein of their
volumes. Most pieces are separated along a coordinate axis, which the boxes of their corners
show, the others by a listed vector.

## Main definitions

* `Canon.CraneYetter.StepWitness`: the vectors;
* `Canon.CraneYetter.FrameCheck`, `CornerCheck`, `NodeCheck`, `sepArcs`: the four tests.

## Main results

* `Canon.CraneYetter.carried_of_certificate`: a certified step is carried by an isotopy.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The vectors that certify a step. -/
structure StepWitness where
  /-- For each tube and each pair of consecutive edges, positive on their shadows. -/
  shadow : List (List (ℤ × ℤ))
  /-- For each tube and each vertex, positive on the turns of its piece. -/
  turn : List (List (ℤ × ℤ))
  /-- For each tube and each window of three edges, positive on them. -/
  mono : List (List IntVec)
  /-- Vectors that separate the germs of two tubes at a node. -/
  node : List IntVec
  /-- Vectors that separate pieces of a pair of tubes where no coordinate axis does. -/
  sep : List ((ℕ × ℕ) × IntVec)

/-- The product of two integer vectors of space. -/
def intDot (c p : IntVec) : ℤ := c.1 * p.1 + c.2.1 * p.2.1 + c.2.2 * p.2.2

/-- The product of two integer vectors of the plane. -/
def planeDot (c p : ℤ × ℤ) : ℤ := c.1 * p.1 + c.2 * p.2

/-- An integer vector as a linear form on space. -/
def realDot (c : IntVec) (x : E) : ℝ := c.1 * x 0 + c.2.1 * x 1 + c.2.2 * x 2

/-- An edge of a tube. -/
def edgeAt (T : WaypointTable) (j : Fin 10) (k : ℕ) : IntVec :=
  T.vertexAt j (k + 1) - T.vertexAt j k

/-- The three corners of a piece, doubled. -/
def doubledCorners {A : Type} [Add A] (P : ℕ → A) (i : ℕ) : List A :=
  [P (i - 1) + P i, P i + P i, if i < 16 then P i + P (i + 1) else P i + P i]

/-- Every point of the first list is above every one of the second along a vector. -/
def linAbove (c : IntVec) (A B : List IntVec) : Bool :=
  A.all fun p => B.all fun q => decide (intDot c q < intDot c p)

/-- Hands the value of `n` on as a numeral, so that the kernel computes it only once. -/
def evalNat {α : Type} : ℕ → (ℕ → α) → α
  | 0, k => k 0
  | n + 1, k => k (n + 1)

/-- An integer moved among the natural numbers, for fast comparisons. -/
def natShift (x : ℤ) : ℕ := (x + 100000000).toNat

/-- The least and the greatest shifted coordinate of a list of points. -/
def coordSpan (f : IntVec → ℤ) : List IntVec → ℕ × ℕ
  | [] => (1000000000, 0)
  | p :: l => (min (natShift (f p)) (coordSpan f l).1, max (natShift (f p)) (coordSpan f l).2)

/-- The spans of a list of points along the three axes. -/
def boxOf (A : List IntVec) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  (coordSpan Prod.fst A, coordSpan (fun p => p.2.1) A, coordSpan (fun p => p.2.2) A)

/-- Hands the box of a list of points on in numerals. -/
def evalBox {α : Type} (A : List IntVec) (k : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) → α) : α :=
  evalNat (boxOf A).1.1 fun a => evalNat (boxOf A).1.2 fun a' =>
    evalNat (boxOf A).2.1.1 fun b => evalNat (boxOf A).2.1.2 fun b' =>
      evalNat (boxOf A).2.2.1 fun c => evalNat (boxOf A).2.2.2 fun c' =>
        k ((a, a'), (b, b'), (c, c'))

/-- Hands the boxes of a list of lists of points on in numerals. -/
def evalBoxes {α : Type} :
    List (List IntVec) → (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) → α) → α
  | [], k => k []
  | A :: L, k => evalBox A fun u => evalBoxes L fun l => k (u :: l)

/-- Two pairs of spans lie apart in the same order at both times. -/
def spanApart (u u' v v' : ℕ × ℕ) : Bool :=
  (Nat.blt v.2 u.1 && Nat.blt v'.2 u'.1) || (Nat.blt u.2 v.1 && Nat.blt u'.2 v'.1)

/-- Two pairs of boxes lie apart along one axis, in the same order at both times. -/
def boxApart (u u' v v' : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  spanApart u.1 u'.1 v.1 v'.1 || spanApart u.2.1 u'.2.1 v.2.1 v'.2.1 ||
    spanApart u.2.2 u'.2.2 v.2.2 v'.2.2

/-- The pieces of two tubes that need no separation: neighbours on one tube, and the germs of two
tubes at a common node. -/
def skipPair (i j : Fin 10) (a b : ℕ) : Bool :=
  if i = j then decide (b < a + 2)
  else [false, true].any fun e => [false, true].any fun e' =>
    decide (a = endIndex e) && decide (b = endIndex e') &&
      decide ((arcEnd true i e).1 = (arcEnd true j e').1)

/-- All pieces of two tubes that need it are separated, along an axis by their boxes or along a
listed vector. -/
def sepArcs (T T' : WaypointTable) (W : StepWitness) (i j : Fin 10) : Bool :=
  let corners (S : WaypointTable) (h : Fin 10) :=
    (List.range 17).map (doubledCorners (S.vertexAt h))
  evalBoxes (corners T i) fun u => evalBoxes (corners T' i) fun u' =>
  evalBoxes (corners T j) fun v => evalBoxes (corners T' j) fun v' =>
    (List.range 17).all fun a => (List.range 17).all fun b =>
      boxApart (u.getD a default) (u'.getD a default) (v.getD b default) (v'.getD b default) ||
      skipPair i j a b ||
      ((W.sep.filter fun x => decide (x.1 = ((i : ℕ), (j : ℕ)))).map Prod.snd).any fun c =>
        linAbove c (doubledCorners (T.vertexAt i) a) (doubledCorners (T.vertexAt j) b) &&
          linAbove c (doubledCorners (T'.vertexAt i) a) (doubledCorners (T'.vertexAt j) b)

/-- The shadows, the turns and the edges round each piece lie in open half spaces. -/
abbrev CornerCheck (T T' : WaypointTable) (W : StepWitness) (j : Fin 10) : Prop :=
  (∀ k < 15, ∀ S ∈ [T, T'], ∀ d ∈ [edgeAt S j k, edgeAt S j (k + 1)],
    0 < planeDot ((W.shadow.getD j []).getD k 0) (d.1, d.2.1)) ∧
  (∀ i < 17, ∀ S ∈ [T, T'], ∀ g ∈ doubledCorners (S.gaussAt j) i,
    0 < planeDot ((W.turn.getD j []).getD i 0) g) ∧
  ∀ m < 16, ∀ S ∈ [T, T'], ∀ d ∈ [edgeAt S j (m - 1), edgeAt S j m, edgeAt S j (min (m + 1) 15)],
    0 < intDot ((W.mono.getD j []).getD m 0) d

/-- The germs of tubes at a common node are separated. -/
abbrev NodeCheck (T T' : WaypointTable) (W : StepWitness) : Prop :=
  ∀ (i j : Fin 10) (e e' : Bool), i < j → (arcEnd true i e).1 = (arcEnd true j e').1 →
    ∃ c ∈ W.node, ∀ S ∈ [T, T'],
      0 < intDot c (S.vertexAt i (nextIndex e) - S.vertexAt i (endIndex e)) ∧
      intDot c (S.vertexAt j (nextIndex e') - S.vertexAt j (endIndex e')) < 0

/-- The volume of three integer vectors. -/
def intVolume (a b c : IntVec) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- The vector of the eye of a turn, in units of `1/6000`. -/
def intEye (g : ℤ × ℤ) (c : IntVec) : IntVec := (-(g.1 * c.2.1), g.1 * c.1, g.2 * 150)

/-- The coefficients of Bernstein of a form of three mixed vectors. -/
def bernsteinThree (f : IntVec → IntVec → IntVec → ℤ) (a a' b b' c c' : IntVec) :
    ℤ × ℤ × ℤ × ℤ :=
  (f a b c, f a' b c + f a b' c + f a b c', f a' b' c + f a' b c' + f a b' c', f a' b' c')

/-- The coefficients of Bernstein of a form of four mixed arguments. -/
def bernsteinFour {A B C : Type} (f : A → B → C → A → ℤ) (a a' : A) (b b' : B) (c c' : C) :
    ℤ × ℤ × ℤ × ℤ × ℤ :=
  (f a b c a, f a' b c a + f a b' c a + f a b c' a + f a b c a',
    f a' b' c a + f a' b c' a + f a' b c a' + f a b' c' a + f a b' c a' + f a b c' a',
    f a b' c' a' + f a' b c' a' + f a' b' c a' + f a' b' c' a, f a' b' c' a')

/-- `P + 2 √3 Q` is not negative. -/
abbrev NonnegPair (P Q : ℤ) : Prop :=
  (0 ≤ P ∧ 0 ≤ Q) ∨ (0 ≤ P ∧ 12 * (Q * Q) ≤ P * P) ∨ (0 ≤ Q ∧ P * P ≤ 12 * (Q * Q))

/-- The frames at an end mix with those of the eye all along. -/
abbrev FrameCheck (T T' : WaypointTable) (j : Fin 10) (e : Bool) : Prop :=
  let c := T.intVelocity j e
  let c' := T'.intVelocity j e
  let g := T.gaussAt j (endIndex e)
  let g' := T'.gaussAt j (endIndex e)
  let V := bernsteinThree intVolume c c' (T.intFieldOne j e) (T'.intFieldOne j e)
    (T.intFieldI j e) (T'.intFieldI j e)
  let P := bernsteinFour (fun u a h u' => intVolume u a (intEye (-h.2, h.1) u'))
    c c' (T.intFieldOne j e) (T'.intFieldOne j e) g g'
  let Q := bernsteinFour (fun u b h u' => intVolume u (intEye h u') b)
    c c' (T.intFieldI j e) (T'.intFieldI j e) g g'
  (0 < V.1 ∧ 0 ≤ V.2.1 ∧ 0 ≤ V.2.2.1 ∧ 0 < V.2.2.2) ∧
    NonnegPair P.1 Q.1 ∧ NonnegPair P.2.1 Q.2.1 ∧ NonnegPair P.2.2.1 Q.2.2.1 ∧
    NonnegPair P.2.2.2.1 Q.2.2.2.1 ∧ NonnegPair P.2.2.2.2 Q.2.2.2.2

/-! ### What the tests mean -/

/-- A convex combination of two positive numbers. -/
private theorem mix_pos {a b v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - v) * a + v * b := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · simpa using ha
  · linarith [mul_nonneg (sub_nonneg.2 hv.2) ha.le, mul_pos hv0 hb]

/-- Convex combinations keep a strict inequality. -/
private theorem sum_mul_pos {l f : Fin 3 → ℝ} (hl : ∀ a, 0 ≤ l a) (h1 : ∑ a, l a = 1)
    (hf : ∀ a, 0 < f a) : 0 < ∑ a, l a * f a := by
  refine Finset.sum_pos' (fun a _ => mul_nonneg (hl a) (hf a).le) ?_
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  exact ⟨a, Finset.mem_univ a, mul_pos (lt_of_le_of_ne (hl a) (Ne.symm ha)) (hf a)⟩

theorem realDot_add (c : IntVec) (x y : E) : realDot c (x + y) = realDot c x + realDot c y := by
  simp [realDot]; ring

theorem realDot_smul (c : IntVec) (r : ℝ) (x : E) : realDot c (r • x) = r * realDot c x := by
  simp [realDot]; ring

theorem realDot_sum (c : IntVec) (l : Fin 3 → ℝ) (x : Fin 3 → E) :
    realDot c (∑ a, l a • x a) = ∑ a, l a * realDot c (x a) := by
  simp only [Fin.sum_univ_three, realDot_add, realDot_smul]

theorem realDot_intVec (c p : IntVec) : realDot c (intVec p) = (intDot c p : ℝ) / 6000 := by
  simp [realDot, intVec, intDot]; ring

theorem pieceCorner_intVec_mem (P : ℕ → IntVec) (i : ℕ) (a : Fin 3) :
    ∃ p ∈ doubledCorners P i, pieceCorner (fun n => intVec (P n)) i a = (1 / 2 : ℝ) • intVec p := by
  have h : ∀ p : IntVec, intVec p = (1 / 2 : ℝ) • intVec (p + p) := fun p => by
    rw [WaypointTable.intVec_add]; module
  fin_cases a
  · exact ⟨_, List.mem_cons_self, by simp [pieceCorner, WaypointTable.intVec_add]⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simpa [pieceCorner] using h (P i)⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    by_cases hi : i < 16
    · simp [pieceCorner, hi, WaypointTable.intVec_add]
    · simpa [pieceCorner, hi] using h (P i)

theorem pieceCorner_intTurn_mem (P : ℕ → ℤ × ℤ) (i : ℕ) (a : Fin 3) :
    ∃ p ∈ doubledCorners P i,
      pieceCorner (fun n => intTurn (P n)) i a = (1 / 2 : ℝ) • intTurn p := by
  have hadd : ∀ p q : ℤ × ℤ, intTurn (p + q) = intTurn p + intTurn q := fun p q => by
    apply Complex.ext <;> simp [intTurn]
  have h : ∀ p : ℤ × ℤ, intTurn p = (1 / 2 : ℝ) • intTurn (p + p) := fun p => by
    rw [hadd]; module
  fin_cases a
  · exact ⟨_, List.mem_cons_self, by simp [pieceCorner, hadd]⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simpa [pieceCorner] using h (P i)⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    by_cases hi : i < 16
    · simp [pieceCorner, hi, hadd]
    · simpa [pieceCorner, hi] using h (P i)

theorem coordSpan_spec (f : IntVec → ℤ) {A : List IntVec} {p : IntVec} (hp : p ∈ A) :
    (coordSpan f A).1 ≤ natShift (f p) ∧ natShift (f p) ≤ (coordSpan f A).2 := by
  induction A with
  | nil => cases hp
  | cons q l ih =>
    simp only [coordSpan]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (ih hp).1, (ih hp).2.trans (le_max_right _ _)⟩

theorem evalBoxes_eq {α : Type} (L : List (List IntVec))
    (k : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) → α) : evalBoxes L k = k (L.map boxOf) := by
  have h : ∀ {β : Type} (n : ℕ) (k : ℕ → β), evalNat n k = k n := fun n k => by cases n <;> rfl
  induction L generalizing k with
  | nil => rfl
  | cons A L ih => simp [evalBoxes, evalBox, h, ih]

theorem spanApart_spec {f : IntVec → ℤ} {A A' B B' : List IntVec}
    (h : spanApart (coordSpan f A) (coordSpan f A') (coordSpan f B) (coordSpan f B') = true) :
    (∀ p ∈ A, ∀ q ∈ B, f q < f p) ∧ (∀ p ∈ A', ∀ q ∈ B', f q < f p) ∨
      (∀ p ∈ A, ∀ q ∈ B, f p < f q) ∧ (∀ p ∈ A', ∀ q ∈ B', f p < f q) := by
  have key : ∀ A B : List IntVec, (coordSpan f B).2 < (coordSpan f A).1 →
      ∀ p ∈ A, ∀ q ∈ B, f q < f p := fun A B hAB p hp q hq => by
    have := ((coordSpan_spec f hq).2.trans_lt hAB).trans_le (coordSpan_spec f hp).1
    simp only [natShift] at this
    omega
  simp only [spanApart, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  exact h.imp (fun h => ⟨key _ _ h.1, key _ _ h.2⟩)
    fun h => ⟨fun p hp q hq => key _ _ h.1 q hq p hp, fun p hp q hq => key _ _ h.2 q hq p hp⟩

theorem sepArcs_spec {T T' : WaypointTable} {W : StepWitness} {i j : Fin 10}
    (h : sepArcs T T' W i j = true) {a b : ℕ} (ha : a < 17) (hb : b < 17)
    (hskip : skipPair i j a b = false) : ∃ c : IntVec,
      (∀ p ∈ doubledCorners (T.vertexAt i) a, ∀ q ∈ doubledCorners (T.vertexAt j) b,
        intDot c q < intDot c p) ∧
      ∀ p ∈ doubledCorners (T'.vertexAt i) a, ∀ q ∈ doubledCorners (T'.vertexAt j) b,
        intDot c q < intDot c p := by
  simp only [sepArcs, evalBoxes_eq, List.all_eq_true, List.mem_range] at h
  have h' := h a ha b hb
  simp only [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ha, List.getElem?_range hb, Option.map_some, Option.getD_some,
    Function.comp_apply, hskip, Bool.or_false, boxApart, boxOf, linAbove, Bool.or_eq_true,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h'
  rcases h' with ((h | h) | h) | ⟨c, -, h⟩
  · rcases spanApart_spec h with h | h
    · exact ⟨(1, 0, 0), fun p hp q hq => by simpa [intDot] using h.1 p hp q hq,
        fun p hp q hq => by simpa [intDot] using h.2 p hp q hq⟩
    · exact ⟨(-1, 0, 0), fun p hp q hq => by simpa [intDot] using h.1 p hp q hq,
        fun p hp q hq => by simpa [intDot] using h.2 p hp q hq⟩
  · rcases spanApart_spec h with h | h
    · exact ⟨(0, 1, 0), fun p hp q hq => by simpa [intDot] using h.1 p hp q hq,
        fun p hp q hq => by simpa [intDot] using h.2 p hp q hq⟩
    · exact ⟨(0, -1, 0), fun p hp q hq => by simpa [intDot] using h.1 p hp q hq,
        fun p hp q hq => by simpa [intDot] using h.2 p hp q hq⟩
  · rcases spanApart_spec h with h | h
    · exact ⟨(0, 0, 1), fun p hp q hq => by simpa [intDot] using h.1 p hp q hq,
        fun p hp q hq => by simpa [intDot] using h.2 p hp q hq⟩
    · exact ⟨(0, 0, -1), fun p hp q hq => by simpa [intDot] using h.1 p hp q hq,
        fun p hp q hq => by simpa [intDot] using h.2 p hp q hq⟩
  · exact ⟨c, h.1, h.2⟩

theorem tripleVolume_mix (c c' a a' b b' : E) (v : ℝ) :
    tripleVolume ((1 - v) • c + v • c') ((1 - v) • a + v • a') ((1 - v) • b + v • b') =
      (1 - v) ^ 3 * tripleVolume c a b +
      (1 - v) ^ 2 * v * (tripleVolume c' a b + tripleVolume c a' b + tripleVolume c a b') +
      (1 - v) * v ^ 2 * (tripleVolume c' a' b + tripleVolume c' a b' + tripleVolume c a' b') +
      v ^ 3 * tripleVolume c' a' b' := by
  simp [tripleVolume]; ring

/-- The mixed volume of one frame and the eye of another velocity and turn. -/
private def mixedTerm (c a b : E) (g : ℂ) (u : E) : ℝ :=
  tripleVolume c a (eyeFrame (g * Complex.I) u) + tripleVolume c (eyeFrame g u) b

theorem mixedVolume_mix (c c' a a' b b' : E) (g g' : ℂ) (v : ℝ) :
    mixedVolume ((1 - v) • c + v • c') ((1 - v) • a + v • a') ((1 - v) • b + v • b')
        ((1 - v) • g + v • g') =
      (1 - v) ^ 4 * mixedTerm c a b g c +
      (1 - v) ^ 3 * v *
        (mixedTerm c' a b g c + mixedTerm c a' b' g c + mixedTerm c a b g' c +
          mixedTerm c a b g c') +
      (1 - v) ^ 2 * v ^ 2 *
        (mixedTerm c' a' b' g c + mixedTerm c' a b g' c + mixedTerm c' a b g c' +
          mixedTerm c a' b' g' c + mixedTerm c a' b' g c' + mixedTerm c a b g' c') +
      (1 - v) * v ^ 3 *
        (mixedTerm c a' b' g' c' + mixedTerm c' a b g' c' + mixedTerm c' a' b' g c' +
          mixedTerm c' a' b' g' c) +
      v ^ 4 * mixedTerm c' a' b' g' c' := by
  simp [mixedVolume, mixedTerm, tripleVolume, eyeFrame, shadowLeft]
  ring

theorem tripleVolume_intVec (a b c : IntVec) :
    tripleVolume (intVec a) (intVec b) (intVec c) = (intVolume a b c : ℝ) / 6000 ^ 3 := by
  simp [tripleVolume, intVec, intVolume]; ring

theorem tripleVolume_smul_smul (r s : ℝ) (a b c : E) :
    tripleVolume a (r • b) (s • c) = r * s * tripleVolume a b c := by
  simp [tripleVolume]; ring

private theorem mixedTerm_intVec (c a b u : IntVec) (g : ℤ × ℤ) :
    mixedTerm (intVec c) ((1 / 6 : ℝ) • intVec a) ((√3)⁻¹ • intVec b) (intTurn g) (intVec u) =
      ((intVolume c a (intEye (-g.2, g.1) u) : ℝ) +
        2 * √3 * (intVolume c (intEye g u) b : ℝ)) / (6 * 6000 ^ 3) := by
  have he : ∀ h : ℤ × ℤ, eyeFrame (intTurn h) (intVec u) = intVec (intEye h u) := fun h => by
    ext i; fin_cases i <;> simp [eyeFrame, shadowLeft, intTurn, intVec, intEye, eyeHeight] <;> ring
  have hI : intTurn g * Complex.I = intTurn (-g.2, g.1) := by
    apply Complex.ext <;> simp [intTurn]
  have h3 : (√3)⁻¹ = √3 / 3 := by
    rw [eq_div_iff (by norm_num : (3 : ℝ) ≠ 0), inv_mul_eq_iff_eq_mul₀ (by positivity)]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  rw [mixedTerm, hI, he, he, ← one_smul ℝ (intVec (intEye (-g.2, g.1) u)),
    ← one_smul ℝ (intVec (intEye g u)), tripleVolume_smul_smul, tripleVolume_smul_smul,
    tripleVolume_intVec, tripleVolume_intVec, h3]
  ring

private theorem nonneg_of_nonnegPair {P Q : ℤ} (h : NonnegPair P Q) :
    (0 : ℝ) ≤ P + 2 * √3 * Q := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg _
  rcases h with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hQ, hP⟩
  · have : (0 : ℝ) ≤ P := by exact_mod_cast hP
    have : (0 : ℝ) ≤ Q := by exact_mod_cast hQ
    positivity
  · have hP' : (0 : ℝ) ≤ P := by exact_mod_cast hP
    have hQ' : (2 * √3 * Q) * (2 * √3 * Q) ≤ (P : ℝ) * P := by
      have : (12 : ℝ) * (Q * Q) ≤ P * P := by exact_mod_cast hQ
      linear_combination this + 4 * (Q : ℝ) * Q * h3
    linarith [neg_abs_le (2 * √3 * (Q : ℝ)),
      abs_le_of_sq_le_sq (by rw [pow_two, pow_two]; exact hQ' : (2 * √3 * Q) ^ 2 ≤ (P : ℝ) ^ 2) hP']
  · have hQ' : (0 : ℝ) ≤ 2 * √3 * Q := by
      have : (0 : ℝ) ≤ Q := by exact_mod_cast hQ
      positivity
    have hP' : (P : ℝ) * P ≤ (2 * √3 * Q) * (2 * √3 * Q) := by
      have : (P : ℝ) * P ≤ 12 * (Q * Q) := by exact_mod_cast hP
      linear_combination this - 4 * (Q : ℝ) * Q * h3
    linarith [neg_abs_le (P : ℝ),
      abs_le_of_sq_le_sq (by rw [pow_two, pow_two]; exact hP' : (P : ℝ) ^ 2 ≤ (2 * √3 * Q) ^ 2) hQ']

private theorem bernsteinThree_pos {A B C D v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hA : 0 < A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 < D) :
    0 < (1 - v) ^ 3 * A + (1 - v) ^ 2 * v * B + (1 - v) * v ^ 2 * C + v ^ 3 * D := by
  have hw : 0 ≤ 1 - v := by linarith [hv.2]
  have hv0 := hv.1
  rcases eq_or_lt_of_le hv0 with rfl | hv'
  · simpa using hA
  · positivity

private theorem bernsteinFour_nonneg {A B C D F v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    0 ≤ (1 - v) ^ 4 * A + (1 - v) ^ 3 * v * B + (1 - v) ^ 2 * v ^ 2 * C + (1 - v) * v ^ 3 * D +
      v ^ 4 * F := by
  have hw : 0 ≤ 1 - v := by linarith [hv.2]
  have hv0 := hv.1
  positivity

/-! ### Soundness -/

variable {T T' : WaypointTable} (hT : T.Valid) (hT' : T'.Valid)

private theorem frame_pos {j : Fin 10} {e : Bool} (h : FrameCheck T T' j e) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    let U := (T.waypoint hT).mix (T'.waypoint hT') v
    0 < tripleVolume (U.endVelocity j e) (U.endField j e 1) (U.endField j e Complex.I) ∧
      0 ≤ mixedVolume (U.endVelocity j e) (U.endField j e 1) (U.endField j e Complex.I)
        (U.turn j (endIndex e)) := by
  obtain ⟨⟨hV0, hV1, hV2, hV3⟩, h0, h1, h2, h3, h4⟩ := h
  intro U
  have hU : ∀ w, U.endField j e w = (1 - v) • (T.waypoint hT).endField j e w +
      v • (T'.waypoint hT').endField j e w := fun w => by
    simp [U, BlockWaypoint.endField, BlockWaypoint.mix, frameMap]; module
  have hU' : U.endVelocity j e = (1 - v) • (T.waypoint hT).endVelocity j e +
      v • (T'.waypoint hT').endVelocity j e := by
    cases e <;> simp [U, BlockWaypoint.endVelocity, BlockWaypoint.mix, frameMap] <;> module
  have hg : U.turn j (endIndex e) =
      (1 - v) • intTurn (T.gaussAt j (endIndex e)) + v • intTurn (T'.gaussAt j (endIndex e)) := rfl
  simp only [hU, hU', hg, T.endVelocity_eq hT, T'.endVelocity_eq hT', T.endField_one hT,
    T'.endField_one hT', T.endField_I hT, T'.endField_I hT']
  constructor
  · simp only [tripleVolume_mix, tripleVolume_smul_smul, tripleVolume_intVec]
    refine (mul_pos (show (0 : ℝ) < 1 / 6 * (√3)⁻¹ / 6000 ^ 3 by positivity)
      (bernsteinThree_pos hv (Int.cast_pos.2 hV0) (Int.cast_nonneg hV1)
        (Int.cast_nonneg hV2) (Int.cast_pos.2 hV3))).trans_eq ?_
    simp only [bernsteinThree, Int.cast_add]
    ring
  · simp only [mixedVolume_mix, mixedTerm_intVec]
    refine (mul_nonneg (show (0 : ℝ) ≤ 1 / (6 * 6000 ^ 3) by positivity)
      (bernsteinFour_nonneg hv (nonneg_of_nonnegPair h0) (nonneg_of_nonnegPair h1)
        (nonneg_of_nonnegPair h2) (nonneg_of_nonnegPair h3) (nonneg_of_nonnegPair h4))).trans_eq ?_
    simp only [bernsteinFour, Int.cast_add]
    ring

/-- The velocity of an axis near the vertex `m` is between those of two of three edges. -/
private theorem velocity_window (P : ℕ → E) {m : ℕ} (hm : m < 16) {t : ℝ}
    (ht : t ∈ Icc ((m : ℝ) - 1 / 2) (m + 3 / 2)) :
    ∃ k k' : ℕ, ∃ σ ∈ Icc (0 : ℝ) 1,
      (k = m - 1 ∨ k = m ∨ k = min (m + 1) 15) ∧ (k' = m - 1 ∨ k' = m ∨ k' = min (m + 1) 15) ∧
      deriv (roundedPolygon P 16) t = (1 - σ) • (P (k + 1) - P k) + σ • (P (k' + 1) - P k') := by
  rcases lt_or_ge t (1 / 2) with h | h
  · obtain rfl : m = 0 := by
      have : (m : ℝ) < 1 := by linarith [ht.1]
      exact_mod_cast (Nat.lt_one_iff.1 (by exact_mod_cast this))
    exact ⟨0, 0, 0, ⟨le_rfl, zero_le_one⟩, .inl rfl, .inl rfl,
      by simp [deriv_roundedPolygon_first P (show t < 3 / 4 by linarith)]⟩
  rcases lt_or_ge (15 + 1 / 2) t with h' | h'
  · obtain rfl : m = 15 := by
      have : (14 : ℝ) < m := by linarith [ht.2]
      have : 14 < m := by exact_mod_cast this
      omega
    exact ⟨15, 15, 0, ⟨le_rfl, zero_le_one⟩, .inr (.inl rfl), .inr (.inl rfl),
      by simp [deriv_roundedPolygon_last P (show (15 : ℝ) + 1 / 4 < t by linarith)]⟩
  have hdo : ∀ k : ℕ, k < 15 → (k = m - 1 ∨ k = m) → k + 1 = m ∨ k + 1 = min (m + 1) 15 →
      t ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) → ∃ k k' : ℕ, ∃ σ ∈ Icc (0 : ℝ) 1,
      (k = m - 1 ∨ k = m ∨ k = min (m + 1) 15) ∧ (k' = m - 1 ∨ k' = m ∨ k' = min (m + 1) 15) ∧
      deriv (roundedPolygon P 16) t = (1 - σ) • (P (k + 1) - P k) + σ • (P (k' + 1) - P k') := by
    intro k hk hk1 hk2 hkt
    obtain ⟨a, b, σ, -, -, -, hσ, -, he⟩ := exists_roundedPolygon_corner P 16 (by omega) hkt
    exact ⟨k, k + 1, σ, hσ, hk1.imp id Or.inl, .inr hk2, he⟩
  obtain hm0 | hm0 : (m : ℝ) + 1 / 2 < t ∨ t ≤ (m : ℝ) + 1 / 2 := lt_or_ge _ _
  · have : (m : ℝ) < 15 := by linarith
    have : m < 15 := by exact_mod_cast this
    exact hdo m this (.inr rfl) (.inr (by omega)) ⟨hm0.le, ht.2⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact hdo 0 (by norm_num) (.inr rfl) (.inr rfl) ⟨by simpa using h, by simp at ht ⊢; linarith⟩
    · refine hdo (m - 1) (by omega) (.inl rfl) (.inl (by omega)) ?_
      rw [Nat.cast_sub hpos]
      push_cast
      exact ⟨by linarith [ht.1], by linarith⟩

/-- **A certified step is carried by an isotopy.** -/
theorem carried_of_certificate (W : StepWitness) (hframe : ∀ j e, FrameCheck T T' j e)
    (hcorner : ∀ j, CornerCheck T T' W j) (hnode : NodeCheck T T' W)
    (hsep : ∀ i j, i ≤ j → sepArcs T T' W i j = true) :
    (T.waypoint hT).stage.Carried (T'.waypoint hT').stage := by
  refine BlockWaypoint.carried _ _ (fun v hv j e => frame_pos hT hT' (hframe j e) hv) ?_ ?_ ?_
  · intro v hv j x hx
    set U := (T.waypoint hT).mix (T'.waypoint hT') v
    obtain ⟨k, σ, hk, -, hσ, he⟩ := exists_roundedPolygon_velocity (U.vertex j) hx
    obtain ⟨h, hh⟩ : ∃ h, h = (W.shadow.getD j []).getD k 0 := ⟨_, rfl⟩
    have hpos : ∀ n, n = k ∨ n = k + 1 →
        0 < (h.1 : ℝ) * (U.vertex j (n + 1) - U.vertex j n) 0 +
          (h.2 : ℝ) * (U.vertex j (n + 1) - U.vertex j n) 1 := by
      intro n hn
      have hn' : ∀ S ∈ [T, T'], 0 < ((h.1 * (edgeAt S j n).1 + h.2 * (edgeAt S j n).2.1 : ℤ) : ℝ) :=
        fun S hS => by
          have h1 := (hcorner j).1 k hk S hS (edgeAt S j n) (by rcases hn with rfl | rfl <;> simp)
          rw [← hh, planeDot] at h1
          exact_mod_cast h1
      have h1 := hn' T (by simp)
      have h2 := hn' T' (by simp)
      have := mix_pos hv (div_pos h1 (show (0 : ℝ) < 6000 by norm_num))
        (div_pos h2 (show (0 : ℝ) < 6000 by norm_num))
      refine this.trans_eq ?_
      simp [U, BlockWaypoint.mix, WaypointTable.waypoint, intVec, edgeAt]
      ring
    have hp := hpos k (.inl rfl)
    have hp' := hpos (k + 1) (.inr rfl)
    by_contra hc
    push Not at hc
    rw [BlockWaypoint.axis, he] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc
    have : 0 < (1 - σ) * ((h.1 : ℝ) * (U.vertex j (k + 1) - U.vertex j k) 0 +
        (h.2 : ℝ) * (U.vertex j (k + 1) - U.vertex j k) 1) + σ *
        ((h.1 : ℝ) * (U.vertex j (k + 2) - U.vertex j (k + 1)) 0 +
          (h.2 : ℝ) * (U.vertex j (k + 2) - U.vertex j (k + 1)) 1) := mix_pos hσ hp hp'
    refine (ne_of_gt this) ?_
    linear_combination (h.1 : ℝ) * hc.1 + (h.2 : ℝ) * hc.2
  · intro v hv j x hx h0
    set U := (T.waypoint hT).mix (T'.waypoint hT') v
    obtain ⟨i, l, hi, -, hl, hl1, he⟩ := exists_roundedPolygon_piece (V := ℂ) hx
    obtain ⟨h, hh⟩ : ∃ h, h = (W.turn.getD j []).getD i 0 := ⟨_, rfl⟩
    set L : ℂ → ℝ := fun z => (h.1 : ℝ) * z.re + (h.2 : ℝ) * z.im with hL
    have hpos : ∀ a, 0 < L (pieceCorner (U.turn j) i a) := fun a => by
      have hS : ∀ S ∈ [T, T'], 0 < L (pieceCorner (fun n => intTurn (S.gaussAt j n)) i a) :=
        fun S hS => by
          obtain ⟨p, hp, e⟩ := pieceCorner_intTurn_mem (S.gaussAt j) i a
          have h1 := (hcorner j).2.1 i (by omega) S hS p hp
          rw [← hh, planeDot] at h1
          rify at h1
          rw [hL]
          simp only [e]
          simp [intTurn]
          linarith
      refine (mix_pos hv (hS T (by simp)) (hS T' (by simp))).trans_eq ?_
      fin_cases a <;>
        simp [hL, U, BlockWaypoint.mix, WaypointTable.waypoint, pieceCorner] <;>
        (try split_ifs) <;> (try simp) <;> ring
    have := sum_mul_pos hl hl1 hpos
    rw [BlockWaypoint.turnAt, he] at h0
    refine (ne_of_gt this) ?_
    have h0' := congrArg L h0
    simp [hL, Fin.sum_univ_three] at h0' ⊢
    linarith
  intro v hv
  set U := (T.waypoint hT).mix (T'.waypoint hT') v
  -- separated pieces do not meet
  have hdisjoint : ∀ i j a b, i ≤ j → a ≤ 16 → b ≤ 16 → skipPair i j a b = false →
      ∀ (l m : Fin 3 → ℝ), (∀ r, 0 ≤ l r) → ∑ r, l r = 1 → (∀ r, 0 ≤ m r) → ∑ r, m r = 1 →
      ∑ r, l r • pieceCorner (U.vertex i) a r ≠ ∑ r, m r • pieceCorner (U.vertex j) b r := by
    intro i j a b hij ha hb hskip l m hl hl1 hm hm1 he
    obtain ⟨c, hc, hc'⟩ := sepArcs_spec (hsep i j hij) (by omega) (by omega) hskip
    have hrs : ∀ r s,
        realDot c (pieceCorner (U.vertex j) b s) < realDot c (pieceCorner (U.vertex i) a r) := by
      intro r s
      have hmix : ∀ (j : Fin 10) (b : ℕ) (s : Fin 3), pieceCorner (U.vertex j) b s =
          (1 - v) • pieceCorner (fun n => intVec (T.vertexAt j n)) b s +
            v • pieceCorner (fun n => intVec (T'.vertexAt j n)) b s := fun j b s => by
        fin_cases s <;> simp [U, BlockWaypoint.mix, WaypointTable.waypoint, pieceCorner] <;>
          (try split_ifs) <;> module
      obtain ⟨p, hp, ep⟩ := pieceCorner_intVec_mem (T.vertexAt i) a r
      obtain ⟨q, hq, eq⟩ := pieceCorner_intVec_mem (T.vertexAt j) b s
      obtain ⟨p', hp', ep'⟩ := pieceCorner_intVec_mem (T'.vertexAt i) a r
      obtain ⟨q', hq', eq'⟩ := pieceCorner_intVec_mem (T'.vertexAt j) b s
      have h1 : (intDot c q : ℝ) < intDot c p := by exact_mod_cast hc p hp q hq
      have h2 : (intDot c q' : ℝ) < intDot c p' := by exact_mod_cast hc' p' hp' q' hq'
      have := mix_pos hv (sub_pos.2 h1) (sub_pos.2 h2)
      simp only [hmix, ep, eq, ep', eq', realDot_add, realDot_smul, realDot_intVec]
      linarith
    have h2 : 0 < ∑ r, l r * (realDot c (pieceCorner (U.vertex i) a r) -
        ∑ s, m s * realDot c (pieceCorner (U.vertex j) b s)) := by
      refine sum_mul_pos hl hl1 fun r => ?_
      have := sum_mul_pos hm hm1 fun s => sub_pos.2 (hrs r s)
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm1, one_mul] at this
      linarith
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, one_mul, ← realDot_sum,
      he, sub_self, lt_irrefl] at h2
  -- near an end the axis is straight
  have hgerm : ∀ i e x, x ∈ Icc (0 : ℝ) 16 → |x - endIndex e| ≤ 1 / 2 → ∃ t : ℝ, 0 ≤ t ∧
      (t = 0 → x = endIndex e) ∧ U.axis i x =
        U.vertex i (endIndex e) + t • (U.vertex i (nextIndex e) - U.vertex i (endIndex e)) := by
    intro i e x hx hxe
    rw [abs_le] at hxe
    cases e
    · simp [endIndex] at hxe ⊢
      refine ⟨x, hx.1, id, ?_⟩
      simp [BlockWaypoint.axis, nextIndex, roundedPolygon_first (U.vertex i) (show x ≤ 3 / 4 by
        linarith)]
    · simp [endIndex] at hxe ⊢
      refine ⟨16 - x, by linarith [hx.2], fun h => by linarith, ?_⟩
      simp [BlockWaypoint.axis, nextIndex, roundedPolygon_last (U.vertex i)
        (show 15 + 1 / 4 ≤ x by linarith)]
      module
  -- two tubes meet only at their germs' node
  have hpair : ∀ i j x y, i < j → x ∈ Icc (0 : ℝ) 16 → y ∈ Icc (0 : ℝ) 16 →
      U.axis i x = U.axis j y → ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
        x = endIndex e ∧ y = endIndex e' := by
    intro i j x y hij hx hy he
    obtain ⟨a, l, ha, hxa, hl, hl1, hla⟩ := exists_roundedPolygon_piece (V := E) hx
    obtain ⟨b, m, hb, hyb, hm, hm1, hmb⟩ := exists_roundedPolygon_piece (V := E) hy
    have hskip : skipPair i j a b = true := by
      by_contra h
      exact hdisjoint i j a b hij.le ha hb (Bool.not_eq_true _ ▸ h) l m hl hl1 hm hm1
        (by rw [← hla, ← hmb]; exact he)
    simp only [skipPair, hij.ne, if_false, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hskip
    obtain ⟨e, -, e', -, ⟨rfl, rfl⟩, hk⟩ := hskip
    obtain ⟨c, -, hc⟩ := hnode i j e e' hij hk
    obtain ⟨t, ht, ht0, hxt⟩ := hgerm i e x hx hxa
    obtain ⟨s, hs, hs0, hys⟩ := hgerm j e' y hy hyb
    have eo : U.vertex i (endIndex e) = U.vertex j (endIndex e') := by
      rw [U.vertex_end, U.vertex_end, hk]
    rw [hxt, hys, eo, add_right_inj, ← eo] at he
    have hu : ∀ (i : Fin 10) e, realDot c (U.vertex i (nextIndex e) - U.vertex i (endIndex e)) =
        ((1 - v) * intDot c (T.vertexAt i (nextIndex e) - T.vertexAt i (endIndex e)) +
          v * intDot c (T'.vertexAt i (nextIndex e) - T'.vertexAt i (endIndex e))) / 6000 :=
      fun i e => by
        simp [U, BlockWaypoint.mix, WaypointTable.waypoint, realDot, intDot, intVec]
        ring
    have h1 := (hc T (by simp))
    have h2 := (hc T' (by simp))
    have hi1 : (0 : ℝ) < realDot c (U.vertex i (nextIndex e) - U.vertex i (endIndex e)) := by
      rw [hu]
      exact div_pos (mix_pos hv (Int.cast_pos.2 h1.1) (Int.cast_pos.2 h2.1)) (by norm_num)
    have hj1 : realDot c (U.vertex j (nextIndex e') - U.vertex j (endIndex e')) < 0 := by
      have := mix_pos hv (neg_pos.2 (Int.cast_lt_zero.2 h1.2 : ((intDot c _ : ℤ) : ℝ) < 0))
        (neg_pos.2 (Int.cast_lt_zero.2 h2.2 : ((intDot c _ : ℤ) : ℝ) < 0))
      rw [hu]
      exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
    rw [← eo] at hj1
    have he' := congrArg (realDot c) he
    rw [realDot_smul, realDot_smul] at he'
    have : t = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) ht
      nlinarith [mul_pos h hi1, mul_nonpos_of_nonneg_of_nonpos hs hj1.le]
    have : s = 0 := by
      subst this
      rw [zero_mul, eq_comm] at he'
      exact (mul_eq_zero.1 he').resolve_right hj1.ne
    exact ⟨e, e', hk, ht0 ‹_›, hs0 this⟩
  intro i j x hx y hy he
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr (hpair i j x y h hx hy he)
  rotate_left
  · obtain ⟨e, e', hk, h1, h2⟩ := hpair j i y x h hy hx he.symm
    exact .inr ⟨e', e, hk.symm, h2, h1⟩
  refine .inl ⟨rfl, ?_⟩
  obtain ⟨a, l, ha, hxa, hl, hl1, hla⟩ := exists_roundedPolygon_piece (V := E) hx
  obtain ⟨b, m, hb, hyb, hm, hm1, hmb⟩ := exists_roundedPolygon_piece (V := E) hy
  have he2 : ∑ r, l r • pieceCorner (U.vertex i) a r = ∑ r, m r • pieceCorner (U.vertex i) b r := by
    rw [← hla, ← hmb]; exact he
  have hab : a < b + 2 ∧ b < a + 2 := by
    constructor <;> by_contra h <;> push Not at h
    · exact hdisjoint i i b a le_rfl hb ha (by simp [skipPair]; omega) m l hm hm1 hl hl1 he2.symm
    · exact hdisjoint i i a b le_rfl ha hb (by simp [skipPair]; omega) l m hl hl1 hm hm1 he2
  obtain ⟨n, hn, hn1, hn2⟩ : ∃ n : ℕ, n < 16 ∧ ((n : ℝ) ≤ a ∧ (a : ℝ) ≤ n + 1) ∧
      ((n : ℝ) ≤ b ∧ (b : ℝ) ≤ n + 1) := by
    refine ⟨min (min a b) 15, by omega, ⟨?_, ?_⟩, ?_, ?_⟩ <;> exact_mod_cast (by omega)
  rw [abs_le] at hxa hyb
  set c := (W.mono.getD i []).getD n 0 with hcdef
  have hmem : ∀ {t : ℝ}, (∃ z ∈ ({x, y} : Set ℝ), t ≤ z) → (∃ z ∈ ({x, y} : Set ℝ), z ≤ t) →
      t ∈ Icc (0 : ℝ) 16 ∧ t ∈ Icc ((n : ℝ) - 1 / 2) (n + 3 / 2) := by
    rintro t ⟨z, hz, hz'⟩ ⟨w, hw, hw'⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hz hw
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hy
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hder : ∀ t ∈ Icc (0 : ℝ) 16, t ∈ Icc ((n : ℝ) - 1 / 2) (n + 3 / 2) →
      0 < deriv (fun t => realDot c (U.axis i t)) t := by
    intro t ht htn
    obtain ⟨k, k', σ, hσ, hk, hk', he⟩ := velocity_window (U.vertex i) hn htn
    have hd : HasDerivAt (U.axis i) (deriv (U.axis i) t) t :=
      (((U.contDiff_axis i).differentiable (by simp)).differentiableAt).hasDerivAt
    let L : E →L[ℝ] ℝ := (c.1 : ℝ) • EuclideanSpace.proj 0 + (c.2.1 : ℝ) • EuclideanSpace.proj 1 +
      (c.2.2 : ℝ) • EuclideanSpace.proj 2
    have hL : ∀ z, L z = realDot c z := fun z => by simp [L, realDot]
    have hd' : HasDerivAt (fun t => realDot c (U.axis i t)) (L (deriv (U.axis i) t)) t := by
      simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv, hL, BlockWaypoint.axis, he, realDot_add, realDot_smul, realDot_smul]
    have hpos : ∀ q, (q = n - 1 ∨ q = n ∨ q = min (n + 1) 15) →
        0 < realDot c (U.vertex i (q + 1) - U.vertex i q) := fun q hq => by
      have h1 : ∀ S ∈ [T, T'], 0 < ((intDot c (edgeAt S i q) : ℤ) : ℝ) := fun S hS => by
        rw [hcdef]
        exact_mod_cast (hcorner i).2.2 n hn S hS _ (by rcases hq with rfl | rfl | rfl <;> simp)
      refine (div_pos (mix_pos hv (h1 T (by simp)) (h1 T' (by simp)))
        (show (0 : ℝ) < 6000 by norm_num)).trans_eq ?_
      simp [U, BlockWaypoint.mix, WaypointTable.waypoint, realDot, intDot, intVec, edgeAt]
      ring
    exact mix_pos hσ (hpos k hk) (hpos k' hk')
  have hcont : Continuous fun t => realDot c (U.axis i t) := by
    have := (U.contDiff_axis i).continuous
    unfold realDot
    fun_prop
  have key : ∀ p q, p ∈ ({x, y} : Set ℝ) → q ∈ ({x, y} : Set ℝ) → p < q →
      realDot c (U.axis i p) < realDot c (U.axis i q) := fun p q hp hq hpq =>
    strictMonoOn_of_deriv_pos (convex_Icc p q) hcont.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        obtain ⟨h1, h2⟩ := hmem ⟨q, hq, ht.2.le⟩ ⟨p, hp, ht.1.le⟩
        exact hder t h1 h2)
      (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) hpq
  rcases lt_trichotomy x y with h | h | h
  · exact absurd (congrArg (realDot c) he) (key x y (by simp) (by simp) h).ne
  · exact h
  · exact absurd (congrArg (realDot c) he.symm) (key y x (by simp) (by simp) h).ne

end Canon.CraneYetter

end
