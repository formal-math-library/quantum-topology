import Canon.Lemmas.PlaneMap.Drawing
import Canon.Lemmas.Reidemeister.ReadOff
import Mathlib.GroupTheory.OrderOfElement

/-!
# The plane map of a family of closed polygons

Signed Gauss data `(pt, sgn, nxt, loops)` are read off a family of closed curves `γ i` in `ℝ³`
(`Reidemeister.GaussReadOff`).  When the curves are piecewise linear, with finitely many break
points `brk b`, none of them at a passage, the shadows of the curves form a map drawn in the plane
with straight edges: its vertices are the crossings and the shadows of the break points.

The marked points of the curves are the passages and the break points; every marked point
carries two darts, one along the curve and one against it.

* `PlaneMap.exists_nextPerm`, `PlaneMap.exists_isNextPassage_comp`: passing to the next marked
  point is a permutation of finitely many marked points of a family of circles, and the next
  point within a subfamily is the first point of the subfamily met along it.
* `PlaneMap.IsPolygonal`: closed curves that are piecewise linear, with given break points.
* `PlaneMap.markSigma`, `PlaneMap.markAlpha`, `PlaneMap.markPos`: the rotation, the edge
  involution and the positions of the darts of the map.
* `PlaneMap.markShadow_next_ne`, `PlaneMap.eq_markShadow_of_mem_segment`,
  `PlaneMap.exists_smul_passVel`: consecutive marked points have different shadows, different
  edges meet at most in an end point, and the curve runs straight through a passage.
* `PlaneMap.isDrawing_of_marks`, `PlaneMap.isDrawing_mark`: the map is drawn in the plane with
  straight edges (`PlaneMap.IsDrawing`).
-/

open Reidemeister

namespace PlaneMap

/-! ### Finitely many marked points on a family of circles -/

section MarkedPoints

variable {κ Q : Type*} {T : κ → ℝ} {p : Q → κ × ℝ}

/-- Passing to the next marked point is a permutation of finitely many marked points. -/
theorem exists_nextPerm [Finite Q] (hT : ∀ i, 0 < T i)
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q') :
    ∃ s : Equiv.Perm Q, ∀ q, IsNextPassage T p q (s q) := by
  choose f hf using fun q => exists_isNextPassage p q (hT _)
  have hf' : Function.Injective f := by
    intro a b hab
    have h1 := hf a
    have h2 := hf b
    rw [← hab] at h2
    exact IsNextPassage.unique_left hinj h1 h2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf'), hf⟩

/-- Walking from a marked point `q₀` of a set `S` along the next marked points, as long as no
point of `S` has been met again: the point reached lies on the circle of `q₀`, within one turn
after `q₀`, and no point of `S` lies strictly in between. -/
theorem exists_lift_of_chain (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q')
    {s : Equiv.Perm Q} (hs : ∀ q, IsNextPassage T p q (s q)) (S : Set Q) {q₀ : Q} (hq₀ : q₀ ∈ S) :
    ∀ j : ℕ, (∀ j', 1 ≤ j' → j' ≤ j → (s ^ j') q₀ ∉ S) →
      (p ((s ^ (j + 1)) q₀)).1 = (p q₀).1 ∧ ∃ m : ℤ,
        (p q₀).2 < (p ((s ^ (j + 1)) q₀)).2 + m * T (p q₀).1 ∧
        (p ((s ^ (j + 1)) q₀)).2 + m * T (p q₀).1 ≤ (p q₀).2 + T (p q₀).1 ∧
        ∀ (c : Q) (l : ℤ), (p c).1 = (p q₀).1 → (p q₀).2 < (p c).2 + l * T (p q₀).1 →
          (p c).2 + l * T (p q₀).1 < (p ((s ^ (j + 1)) q₀)).2 + m * T (p q₀).1 → c ∉ S := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨h1, k, h2, h3, h4⟩ := hs q₀
    rw [zero_add, pow_one]
    exact ⟨h1, k, h2, h3, fun c l hc hc1 hc2 => absurd ⟨hc1, hc2⟩ (h4 c l hc)⟩
  | succ j ih =>
    intro hS
    obtain ⟨e1, m, a1, a2, a3⟩ := ih fun j' h1 h2 => hS j' h1 (Nat.le_succ_of_le h2)
    have hqj : (s ^ (j + 1)) q₀ ∉ S := hS (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) le_rfl
    have hstep : (s ^ (j + 1 + 1)) q₀ = s ((s ^ (j + 1)) q₀) := by
      rw [pow_succ' s (j + 1), Equiv.Perm.mul_apply]
    obtain ⟨f1, k', f2, f3, f4⟩ := hs ((s ^ (j + 1)) q₀)
    rw [← hstep, e1] at f1 f2 f3 f4
    have hlt : (p ((s ^ (j + 1)) q₀)).2 + m * T (p q₀).1 < (p q₀).2 + T (p q₀).1 := by
      refine lt_of_le_of_ne a2 fun heq => hqj ?_
      have hsame : SamePoint T (p q₀) (p ((s ^ (j + 1)) q₀)) := by
        refine ⟨e1.symm, 1 - m, ?_⟩
        simp only [Int.cast_sub, Int.cast_one]
        linarith
      rw [← hinj _ _ hsame]
      exact hq₀
    refine ⟨f1, k' + m, ?_, ?_, ?_⟩
    · simp only [Int.cast_add]
      linarith
    · have h5 := f4 q₀ (1 - m) rfl
      simp only [Int.cast_sub, Int.cast_one, Int.cast_add] at h5 ⊢
      by_contra hcon
      exact h5 ⟨by linarith, by linarith⟩
    · intro c l hc hc1 hc2
      simp only [Int.cast_add] at hc2
      rcases lt_trichotomy ((p c).2 + l * T (p q₀).1)
        ((p ((s ^ (j + 1)) q₀)).2 + m * T (p q₀).1) with h6 | h6 | h6
      · exact a3 c l hc hc1 h6
      · have hsame : SamePoint T (p ((s ^ (j + 1)) q₀)) (p c) := by
          refine ⟨e1.trans hc.symm, m - l, ?_⟩
          rw [e1]
          simp only [Int.cast_sub]
          linarith
        rw [← hinj _ _ hsame]
        exact hqj
      · exfalso
        refine f4 c (l - m) hc ⟨?_, ?_⟩
        · simp only [Int.cast_sub]
          linarith
        · simp only [Int.cast_sub]
          linarith

/-- **The next point within a subfamily.** Let `e : P → Q` select a subfamily of finitely many
marked points, and let `s` be the passage to the next marked point.  Walking from a point `e a`
of the subfamily along `s`, the first point of the subfamily that is met is `e b`, where `b` is
the next point after `a` within the subfamily. -/
theorem exists_isNextPassage_comp [Finite Q]
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q') {s : Equiv.Perm Q}
    (hs : ∀ q, IsNextPassage T p q (s q)) {P : Type*} (e : P → Q) (a : P) :
    ∃ (m : ℕ) (b : P), (s ^ (m + 1)) (e a) = e b ∧
      (∀ j, 1 ≤ j → j ≤ m → (s ^ j) (e a) ∉ Set.range e) ∧
      IsNextPassage T (fun x => p (e x)) a b := by
  classical
  have hex : ∃ k : ℕ, (s ^ (k + 1)) (e a) ∈ Set.range e := by
    have hpos : 0 < orderOf s := orderOf_pos s
    refine ⟨orderOf s - 1, ?_⟩
    rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    exact Set.mem_range_self a
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j ≤ Nat.find hex → (s ^ j) (e a) ∉ Set.range e := by
    intro j h1 h2
    have h3 := Nat.find_min hex (m := j - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at h3
  obtain ⟨e1, m, a1, a2, a3⟩ :=
    exists_lift_of_chain hinj hs (Set.range e) (Set.mem_range_self a) (Nat.find hex) hmin
  rw [← hb] at e1 a1 a2 a3
  exact ⟨Nat.find hex, b, hb.symm, hmin, e1, m, a1, a2,
    fun c l hc hcon => a3 (e c) l hc hcon.1 hcon.2 (Set.mem_range_self c)⟩

end MarkedPoints

variable {κ B : Type*} {n : ℕ} {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)}
  {pt : Fin n → Bool → κ × ℝ} {brk : B → κ × ℝ}

/-- The shadow of a point of space: its first two coordinates. -/
def shadow (y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (y 0, y 1)

theorem shadow_add (x y : EuclideanSpace ℝ (Fin 3)) : shadow (x + y) = shadow x + shadow y := rfl

theorem shadow_sub (x y : EuclideanSpace ℝ (Fin 3)) : shadow (x - y) = shadow x - shadow y := rfl

theorem shadow_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : shadow (r • x) = r • shadow x := rfl

theorem shadow_neg (x : EuclideanSpace ℝ (Fin 3)) : shadow (-x) = -shadow x := rfl

/-- Two parameter points lie above each other exactly when the curves have the same shadow
there. -/
theorem sameShadowAt_iff {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {x y : κ × ℝ} :
    SameShadowAt γ x y ↔ shadow (γ x.1 x.2) = shadow (γ y.1 y.2) := by
  unfold SameShadowAt shadow
  exact Prod.mk_inj.symm

/-- An integer multiple of a positive number that is smaller than that number in absolute value
is zero. -/
theorem int_eq_zero_of_abs_mul_lt {T : ℝ} (hT : 0 < T) {k : ℤ} (h : |(k : ℝ) * T| < T) : k = 0 := by
  rw [abs_mul, abs_of_pos hT, mul_lt_iff_lt_one_left hT] at h
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

/-- The closed curves `γ i`, of periods `T i`, are piecewise linear with break points `brk b`:
they are affine on every parameter interval that contains no copy of a break point in its
interior; different indices give different break points. -/
structure IsPolygonal (T : κ → ℝ) (γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)) (brk : B → κ × ℝ) :
    Prop where
  /-- The periods are positive. -/
  period_pos : ∀ i, 0 < T i
  /-- The curves are closed. -/
  periodic : ∀ i, Function.Periodic (γ i) (T i)
  /-- Different indices give different break points. -/
  brk_inj : ∀ b b', SamePoint T (brk b) (brk b') → b = b'
  /-- The curves are affine between the break points. -/
  affine : ∀ (i : κ) (s t : ℝ), s < t →
    (∀ (b : B) (k : ℤ), (brk b).1 = i →
      ¬ (s < (brk b).2 + k * T i ∧ (brk b).2 + k * T i < t)) →
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, γ i (s + θ * (t - s)) = γ i s + θ • (γ i t - γ i s)

/-- The marked points: the passages `(c, o)` through the crossings and the break points. -/
abbrev Marked (n : ℕ) (B : Type*) : Type _ := (Fin n × Bool) ⊕ B

/-- The parameter point of a marked point. -/
def markPt (pt : Fin n → Bool → κ × ℝ) (brk : B → κ × ℝ) : Marked n B → κ × ℝ :=
  Sum.elim (fun q => pt q.1 q.2) brk

/-- The shadow of the curves at a marked point. -/
def markShadow (γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)) (pt : Fin n → Bool → κ × ℝ)
    (brk : B → κ × ℝ) (q : Marked n B) : ℝ × ℝ :=
  shadow (γ (markPt pt brk q).1 (markPt pt brk q).2)

/-- The position in the plane of a dart at a marked point. -/
def markPos (γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)) (pt : Fin n → Bool → κ × ℝ)
    (brk : B → κ × ℝ) (x : Marked n B × Bool) : ℝ × ℝ :=
  markShadow γ pt brk x.1

/-- The edge involution of the map of the marked points: the dart along the curve at a marked
point is paired with the dart against the curve at the next marked point. -/
def markAlpha (s : Equiv.Perm (Marked n B)) : Equiv.Perm (Marked n B × Bool) where
  toFun x := if x.2 then (s x.1, false) else (s.symm x.1, true)
  invFun x := if x.2 then (s x.1, false) else (s.symm x.1, true)
  left_inv := by
    rintro ⟨q, _ | _⟩ <;> simp
  right_inv := by
    rintro ⟨q, _ | _⟩ <;> simp

/-- The rotation of the map of the marked points: at a break point the two darts are exchanged,
and at a crossing the four darts are permuted cyclically, the dart along the upper strand being
followed by the dart along the lower strand exactly when the crossing is positive. -/
def markSigma (sgn : Fin n → Bool) : Equiv.Perm (Marked n B × Bool) where
  toFun x :=
    match x with
    | (Sum.inl (c, o), d) => (Sum.inl (c, !o), xor d (xor o (sgn c)))
    | (Sum.inr b, d) => (Sum.inr b, !d)
  invFun x :=
    match x with
    | (Sum.inl (c, o), d) => (Sum.inl (c, !o), xor d (xor (!o) (sgn c)))
    | (Sum.inr b, d) => (Sum.inr b, !d)
  left_inv := by
    rintro ⟨⟨c, o⟩ | b, d⟩
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨c, o⟩ | b, d⟩
    · simp
    · simp

theorem markAlpha_true (s : Equiv.Perm (Marked n B)) (q : Marked n B) :
    markAlpha s (q, true) = (s q, false) := rfl

theorem markAlpha_false (s : Equiv.Perm (Marked n B)) (q : Marked n B) :
    markAlpha s (q, false) = (s.symm q, true) := rfl

theorem markSigma_inl (sgn : Fin n → Bool) (c : Fin n) (o d : Bool) :
    markSigma (B := B) sgn (Sum.inl (c, o), d) = (Sum.inl (c, !o), xor d (xor o (sgn c))) := rfl

theorem markSigma_inr (sgn : Fin n → Bool) (b : B) (d : Bool) :
    markSigma sgn (Sum.inr b, d) = (Sum.inr b, !d) := rfl

/-! ### Gaps between consecutive marked points -/

section Gap

variable {Q : Type*} {p : Q → κ × ℝ} {s : Equiv.Perm Q}

/-- The piece of a circle after a marked point `q`: it ends at a copy `R` of the next marked
point, at most one period later, and contains no copy of a marked point in its interior. -/
theorem exists_gap (hs : ∀ q, IsNextPassage T p q (s q)) (q : Q) :
    ∃ R : ℝ, (p q).2 < R ∧ R ≤ (p q).2 + T (p q).1 ∧ SamePoint T (p (s q)) ((p q).1, R) ∧
      ∀ (c : Q) (l : ℤ), (p c).1 = (p q).1 →
        ¬ ((p q).2 < (p c).2 + l * T (p q).1 ∧ (p c).2 + l * T (p q).1 < R) := by
  obtain ⟨h1, k, h2, h3, h4⟩ := hs q
  refine ⟨(p (s q)).2 + k * T (p q).1, h2, h3, ⟨h1, k, ?_⟩, h4⟩
  show (p (s q)).2 + k * T (p q).1 = (p (s q)).2 + k * T (p (s q)).1
  rw [h1]

/-- The piece of a circle before a marked point `q`: it starts at a copy `L` of the previous
marked point, at most one period earlier, and contains no copy of a marked point in its
interior. -/
theorem exists_gap_symm (hs : ∀ q, IsNextPassage T p q (s q)) (q : Q) :
    ∃ L : ℝ, L < (p q).2 ∧ (p q).2 ≤ L + T (p q).1 ∧ SamePoint T (p (s.symm q)) ((p q).1, L) ∧
      ∀ (c : Q) (l : ℤ), (p c).1 = (p q).1 →
        ¬ (L < (p c).2 + l * T (p q).1 ∧ (p c).2 + l * T (p q).1 < (p q).2) := by
  obtain ⟨R, h1, h2, ⟨h3, j, h4⟩, h5⟩ := exists_gap hs (s.symm q)
  simp only [Equiv.apply_symm_apply] at h3 h4
  have h3' : (p q).1 = (p (s.symm q)).1 := h3
  have h4' : R = (p q).2 + j * T (p q).1 := h4
  refine ⟨(p (s.symm q)).2 - j * T (p q).1, sub_lt_iff_lt_add.2 (h1.trans_le h4.le), ?_,
      ⟨h3'.symm, -j, ?_⟩, ?_⟩
  · rw [h3']
    rw [h3'] at h4'
    linarith
  · show (p (s.symm q)).2 - j * T (p q).1 = (p (s.symm q)).2 + ((-j : ℤ) : ℝ) * T (p (s.symm q)).1
    rw [h3', Int.cast_neg]
    ring
  · intro c l hc hcon
    refine h5 c (l + j) (hc.trans h3') ?_
    rw [← h3', Int.cast_add]
    constructor <;> linarith [hcon.1, hcon.2]

end Gap

/-! ### The curves near the marked points -/

section Geometry

variable {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool} {loops : ℕ}
  {s : Equiv.Perm (Marked n B)}

/-- Different marked points are different points of the circles. -/
theorem markPt_injective (h : GaussReadOff T γ pt sgn nxt loops) (hP : IsPolygonal T γ brk)
    (hno : ∀ c o b, ¬ SamePoint T (pt c o) (brk b)) (q q' : Marked n B)
    (hq : SamePoint T (markPt pt brk q) (markPt pt brk q')) : q = q' := by
  rcases q with ⟨c, o⟩ | b <;> rcases q' with ⟨c', o'⟩ | b'
  · obtain ⟨rfl, rfl⟩ := h.inj c o c' o' hq
    rfl
  · exact absurd hq (hno c o b')
  · exact absurd hq.symm (hno c' o' b)
  · rw [hP.brk_inj b b' hq]

/-- A parameter point that lies above or below another point of the curves is a passage. -/
theorem exists_samePoint_of_shadow_eq (h : GaussReadOff T γ pt sgn nxt loops) {x y : κ × ℝ}
    (hxy : shadow (γ x.1 x.2) = shadow (γ y.1 y.2)) (hS : ¬ SamePoint T x y) :
    ∃ c o, SamePoint T (pt c o) x := by
  obtain ⟨c, b, h1, -⟩ := h.complete x y (sameShadowAt_iff.2 hxy) hS
  exact ⟨c, b, h1⟩

/-- Two marked points with the same shadow are equal or are the two passages of a crossing. -/
theorem eq_or_partner_of_markShadow_eq (h : GaussReadOff T γ pt sgn nxt loops)
    (hP : IsPolygonal T γ brk) (hno : ∀ c o b, ¬ SamePoint T (pt c o) (brk b))
    {q q' : Marked n B} (hq : markShadow γ pt brk q = markShadow γ pt brk q') :
    q = q' ∨ ∃ c o, q = Sum.inl (c, o) ∧ q' = Sum.inl (c, !o) := by
  by_cases hS : SamePoint T (markPt pt brk q) (markPt pt brk q')
  · exact Or.inl (markPt_injective h hP hno q q' hS)
  · obtain ⟨c, b, h1, h2⟩ := h.complete _ _ (sameShadowAt_iff.2 hq) hS
    exact Or.inr ⟨c, b, (markPt_injective h hP hno (Sum.inl (c, b)) q h1).symm,
      (markPt_injective h hP hno (Sum.inl (c, !b)) q' h2).symm⟩

/-- The shadow of the next marked point is the shadow of the curve at the end of the gap. -/
theorem markShadow_eq_of_samePoint (hP : IsPolygonal T γ brk) {q : Marked n B} {i : κ} {R : ℝ}
    (hR : SamePoint T (markPt pt brk q) (i, R)) : markShadow γ pt brk q = shadow (γ i R) :=
  congrArg shadow (hR.apply_eq hP.periodic)

/-- **Consecutive marked points have different shadows.** -/
theorem markShadow_next_ne (h : GaussReadOff T γ pt sgn nxt loops) (hP : IsPolygonal T γ brk)
    (hs : ∀ q, IsNextPassage T (markPt pt brk) q (s q)) (q : Marked n B) :
    markShadow γ pt brk (s q) ≠ markShadow γ pt brk q := by
  obtain ⟨R, h1, h2, h3, h4⟩ := exists_gap hs q
  intro heq
  rw [markShadow_eq_of_samePoint hP h3] at heq
  have hT := hP.period_pos (markPt pt brk q).1
  have haff := hP.affine (markPt pt brk q).1 (markPt pt brk q).2 R h1
    (fun b k hb => h4 (Sum.inr b) k hb) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid : shadow (γ (markPt pt brk q).1
      ((markPt pt brk q).2 + 1 / 2 * (R - (markPt pt brk q).2))) =
      shadow (γ (markPt pt brk q).1 (markPt pt brk q).2) := by
    rw [haff, shadow_add, shadow_smul, shadow_sub, heq]
    show _ + (1 / 2 : ℝ) • (markShadow γ pt brk q - markShadow γ pt brk q) = markShadow γ pt brk q
    rw [sub_self, smul_zero, add_zero]
    rfl
  have hnS : ¬ SamePoint T
      ((markPt pt brk q).1, (markPt pt brk q).2 + 1 / 2 * (R - (markPt pt brk q).2))
      (markPt pt brk q) := by
    rintro ⟨-, k, hk⟩
    have hk' : (markPt pt brk q).2 = (markPt pt brk q).2 + 1 / 2 * (R - (markPt pt brk q).2) +
        k * T (markPt pt brk q).1 := hk
    have hk0 : k = 0 := int_eq_zero_of_abs_mul_lt hT (by rw [abs_lt]; constructor <;> linarith)
    rw [hk0, Int.cast_zero, zero_mul] at hk'
    linarith
  obtain ⟨c, o, e1, k, hk⟩ := exists_samePoint_of_shadow_eq h hmid hnS
  have e1' : (pt c o).1 = (markPt pt brk q).1 := e1
  have hk' : (markPt pt brk q).2 + 1 / 2 * (R - (markPt pt brk q).2) =
      (pt c o).2 + k * T (pt c o).1 := hk
  rw [e1'] at hk'
  exact h4 (Sum.inl (c, o)) k e1' ⟨by show _ < (pt c o).2 + _; linarith,
    by show (pt c o).2 + _ < _; linarith⟩

/-- The points of the straight edge after a marked point are the shadows of the points of the
gap after it. -/
theorem exists_param_of_mem_segment (hP : IsPolygonal T γ brk) {q : Marked n B} {R : ℝ}
    (h1 : (markPt pt brk q).2 < R)
    (h3 : SamePoint T (markPt pt brk (s q)) ((markPt pt brk q).1, R))
    (h4 : ∀ (c : Marked n B) (l : ℤ), (markPt pt brk c).1 = (markPt pt brk q).1 →
      ¬ ((markPt pt brk q).2 < (markPt pt brk c).2 + l * T (markPt pt brk q).1 ∧
        (markPt pt brk c).2 + l * T (markPt pt brk q).1 < R))
    {x : ℝ × ℝ} (hx : x ∈ segment ℝ (markShadow γ pt brk q) (markShadow γ pt brk (s q))) :
    ∃ u, (markPt pt brk q).2 ≤ u ∧ u ≤ R ∧ x = shadow (γ (markPt pt brk q).1 u) := by
  rw [segment_eq_image'] at hx
  obtain ⟨θ, hθ, rfl⟩ := hx
  refine ⟨(markPt pt brk q).2 + θ * (R - (markPt pt brk q).2), ?_, ?_, ?_⟩
  · have := mul_nonneg hθ.1 (sub_nonneg.2 h1.le)
    exact le_add_of_nonneg_right this
  · have := mul_le_of_le_one_left (sub_nonneg.2 h1.le) hθ.2
    exact le_sub_iff_add_le'.1 this
  · show markShadow γ pt brk q + θ • (markShadow γ pt brk (s q) - markShadow γ pt brk q) = _
    rw [hP.affine _ _ R h1 (fun b k hb => h4 (Sum.inr b) k hb) θ hθ, shadow_add, shadow_smul,
      shadow_sub, markShadow_eq_of_samePoint hP h3]
    rfl

/-- **Different edges meet at most in an end point.**  A point on the straight edges after two
different marked points is an end point of the first edge. -/
theorem eq_markShadow_of_mem_segment (h : GaussReadOff T γ pt sgn nxt loops)
    (hP : IsPolygonal T γ brk) (hno : ∀ c o b, ¬ SamePoint T (pt c o) (brk b))
    (hs : ∀ q, IsNextPassage T (markPt pt brk) q (s q)) {q q' : Marked n B} (hne : q ≠ q')
    {x : ℝ × ℝ} (hx : x ∈ segment ℝ (markShadow γ pt brk q) (markShadow γ pt brk (s q)))
    (hx' : x ∈ segment ℝ (markShadow γ pt brk q') (markShadow γ pt brk (s q'))) :
    x = markShadow γ pt brk q ∨ x = markShadow γ pt brk (s q) := by
  obtain ⟨R, h1, h2, h3, h4⟩ := exists_gap hs q
  obtain ⟨R', h1', h2', h3', h4'⟩ := exists_gap hs q'
  obtain ⟨u, hu1, hu2, rfl⟩ := exists_param_of_mem_segment hP h1 h3 h4 hx
  obtain ⟨u', hu1', hu2', hxu'⟩ := exists_param_of_mem_segment hP h1' h3' h4' hx'
  have key : u = (markPt pt brk q).2 ∨ u = R := by
    by_contra hcon
    rw [not_or] at hcon
    have hlt1 : (markPt pt brk q).2 < u := lt_of_le_of_ne hu1 (Ne.symm hcon.1)
    have hlt2 : u < R := lt_of_le_of_ne hu2 hcon.2
    by_cases hS : SamePoint T ((markPt pt brk q).1, u) ((markPt pt brk q').1, u')
    · obtain ⟨e1, k, hk⟩ := hS
      have e1' : (markPt pt brk q).1 = (markPt pt brk q').1 := e1
      have hk' : u' = u + k * T (markPt pt brk q).1 := hk
      rcases lt_trichotomy ((markPt pt brk q').2 - k * T (markPt pt brk q).1)
        (markPt pt brk q).2 with hlt | heq | hgt
      · refine h4' q k e1' ⟨?_, ?_⟩
        · rw [← e1']
          linarith
        · rw [← e1']
          linarith
      · exact hne (markPt_injective h hP hno q q' ⟨e1', k, le_antisymm (sub_le_iff_le_add.1 heq.le)
          (le_sub_iff_add_le.1 heq.ge)⟩)
      · refine h4 q' (-k) e1'.symm ⟨?_, ?_⟩
        · rw [Int.cast_neg]
          linarith
        · rw [Int.cast_neg]
          linarith
    · obtain ⟨c, o, e1, k, hk⟩ := exists_samePoint_of_shadow_eq h hxu' hS
      have e1' : (pt c o).1 = (markPt pt brk q).1 := e1
      have hk' : u = (pt c o).2 + k * T (pt c o).1 := hk
      rw [e1'] at hk'
      exact h4 (Sum.inl (c, o)) k e1' ⟨by show _ < (pt c o).2 + _; exact hlt1.trans_le hk'.le,
        by show (pt c o).2 + _ < _; exact hk'.ge.trans_lt hlt2⟩
  rcases key with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (markShadow_eq_of_samePoint hP h3).symm

/-- The horizontal velocity of the curve at the passage `(c, o)`. -/
noncomputable def passVel (γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)) (pt : Fin n → Bool → κ × ℝ)
    (c : Fin n) (o : Bool) : ℝ × ℝ :=
  shadow (deriv (γ (pt c o).1) (pt c o).2)

/-- **The two edges at a passage.**  At a passage the curve runs straight on: the edge to the
next marked point leaves in the direction of the horizontal velocity, and the edge to the previous
marked point in the opposite direction. -/
theorem exists_smul_passVel (hP : IsPolygonal T γ brk)
    (hno : ∀ c o b, ¬ SamePoint T (pt c o) (brk b))
    (hs : ∀ q, IsNextPassage T (markPt pt brk) q (s q)) (c : Fin n) (o : Bool) :
    (∃ r : ℝ, 0 < r ∧ markShadow γ pt brk (s (Sum.inl (c, o))) -
      markShadow γ pt brk (Sum.inl (c, o)) = r • passVel γ pt c o) ∧
    ∃ r : ℝ, 0 < r ∧ markShadow γ pt brk (s.symm (Sum.inl (c, o))) -
      markShadow γ pt brk (Sum.inl (c, o)) = r • -passVel γ pt c o := by
  obtain ⟨R, h1, h2, h3, h4⟩ := exists_gap hs (Sum.inl (c, o))
  obtain ⟨L, g1, g2, g3, g4⟩ := exists_gap_symm hs (Sum.inl (c, o))
  have h1' : (pt c o).2 < R := h1
  have g1' : L < (pt c o).2 := g1
  have hLR : L < R := g1.le.trans_lt h1
  have haff := hP.affine (pt c o).1 L R hLR (fun b k hb hcon => by
    rcases lt_trichotomy ((brk b).2 + k * T (pt c o).1) (pt c o).2 with hlt | heq | hgt
    · exact g4 (Sum.inr b) k hb ⟨hcon.1, hlt⟩
    · exact hno c o b ⟨hb.symm, -k, by rw [Int.cast_neg]; linarith⟩
    · exact h4 (Sum.inr b) k hb ⟨hgt, hcon.2⟩)
  set D : EuclideanSpace ℝ (Fin 3) := (1 / (R - L)) • (γ (pt c o).1 R - γ (pt c o).1 L) with hD
  have hval : ∀ x ∈ Set.Icc L R, γ (pt c o).1 x = γ (pt c o).1 L + (x - L) • D := by
    intro x hx
    have hRL : R - L ≠ 0 := by linarith
    have hθ : (x - L) / (R - L) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hx.1]) (sub_nonneg.2 (g1.le.trans h1.le)),
        (div_le_one (sub_pos.2 (g1.le.trans_lt h1))).2 (sub_le_sub hx.2 le_rfl)⟩
    have e : L + (x - L) / (R - L) * (R - L) = x := by
      field_simp
      ring
    have := haff _ hθ
    rw [e] at this
    rw [this, hD, smul_smul, mul_one_div]
  have hderiv : HasDerivAt (γ (pt c o).1) D (pt c o).2 := by
    have hg : HasDerivAt (fun x : ℝ => γ (pt c o).1 L + (x - L) • D) D (pt c o).2 := by
      have h3 : HasDerivAt (fun y : ℝ => y - L) 1 (pt c o).2 := (hasDerivAt_id _).sub_const _
      simpa using (h3.smul_const D).const_add (γ (pt c o).1 L)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds g1' h1'] with y hy
    exact hval y ⟨hy.1.le, hy.2.le⟩
  have hvel : passVel γ pt c o = shadow D := congrArg shadow hderiv.deriv
  have hR : markShadow γ pt brk (s (Sum.inl (c, o))) = shadow (γ (pt c o).1 R) :=
    markShadow_eq_of_samePoint hP h3
  have hL : markShadow γ pt brk (s.symm (Sum.inl (c, o))) = shadow (γ (pt c o).1 L) :=
    markShadow_eq_of_samePoint hP g3
  have ht : markShadow γ pt brk (Sum.inl (c, o)) = shadow (γ (pt c o).1 (pt c o).2) := rfl
  have e1 : γ (pt c o).1 R - γ (pt c o).1 (pt c o).2 = (R - (pt c o).2) • D := by
    rw [hval R ⟨hLR.le, le_rfl⟩, hval (pt c o).2 ⟨g1'.le, h1'.le⟩]
    module
  have e2 : γ (pt c o).1 L - γ (pt c o).1 (pt c o).2 = ((pt c o).2 - L) • -D := by
    rw [hval (pt c o).2 ⟨g1'.le, h1'.le⟩]
    module
  refine ⟨⟨R - (pt c o).2, sub_pos.2 h1', ?_⟩, ⟨(pt c o).2 - L, sub_pos.2 g1', ?_⟩⟩
  · rw [hR, ht, ← shadow_sub, e1, shadow_smul, hvel]
  · rw [hL, ht, ← shadow_sub, e2, shadow_smul, shadow_neg, hvel]

/-- The direction of the dart `(o, d)` at a crossing whose upper and lower strands have the
horizontal velocities `a` and `b`: `o` tells whether the dart lies on the upper strand and `d`
whether it points along the strand. -/
def crossDir (a b : ℝ × ℝ) (o d : Bool) : ℝ × ℝ :=
  if d then (if o then a else b) else (if o then -a else -b)

/-- Around a transversal crossing the four directions `PlaneMap.crossDir` follow each other
counterclockwise in the order given by the rotation `PlaneMap.markSigma`: no direction lies
between a direction and its successor. -/
theorem not_ccw3_crossDir {a b : ℝ × ℝ} {sg : Bool} (hne : cross a b ≠ 0)
    (hsg : sg = true ↔ 0 < cross a b) (o d o' d' : Bool) (h1 : (o', d') ≠ (o, d))
    (h2 : (o', d') ≠ (!o, xor d (xor o sg))) :
    ¬ Ccw3 (crossDir a b o d) (crossDir a b o' d') (crossDir a b (!o) (xor d (xor o sg))) := by
  have hba : cross b a = -cross a b := cross_comm b a
  have hsign : (sg = true ∧ 0 < cross a b) ∨ (sg = false ∧ cross a b < 0) := by
    cases sg
    · exact Or.inr ⟨rfl, lt_of_le_of_ne (not_lt.1 fun hp => by simpa using hsg.2 hp) hne⟩
    · exact Or.inl ⟨rfl, hsg.1 rfl⟩
  rcases hsign with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
  · cases o <;> cases d <;> cases o' <;> cases d' <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (unfold Ccw3
         rintro (⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩) <;>
          (simp [crossDir, cross_neg_left, cross_neg_right, cross_self, hba] at p1 p2
           all_goals linarith))
  · cases o <;> cases d <;> cases o' <;> cases d' <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (unfold Ccw3
         rintro (⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩) <;>
          (simp [crossDir, cross_neg_left, cross_neg_right, cross_self, hba] at p1 p2
           all_goals linarith))

theorem markSigma_sq_inl (sgn : Fin n → Bool) (c : Fin n) (o d : Bool) :
    markSigma (B := B) sgn (markSigma sgn (Sum.inl (c, o), d)) = (Sum.inl (c, o), !d) := by
  rw [markSigma_inl, markSigma_inl]
  generalize sgn c = sg
  cases o <;> cases d <;> cases sg <;> rfl

/-- **The plane map of marked points.**  Let the marked points have places `P` in the plane, such
that exactly the two passages of a crossing have one place, the straight edges from one marked
point to the next are not points and meet at most in end points, and the two edges at a passage
run along and against a direction `v`, transversally to the other passage and on the side given by
the sign of the crossing.  Then these edges form a map drawn in the plane with straight edges,
whose rotation is `PlaneMap.markSigma`. -/
theorem isDrawing_of_marks {P : Marked n B → ℝ × ℝ} {v : Fin n → Bool → ℝ × ℝ}
    (hcross : ∀ c, P (Sum.inl (c, true)) = P (Sum.inl (c, false)))
    (hinj : ∀ q q', P q = P q' → q = q' ∨ ∃ c o, q = Sum.inl (c, o) ∧ q' = Sum.inl (c, !o))
    (hnext : ∀ q, P (s q) ≠ P q)
    (hmeet : ∀ q q', q ≠ q' → ∀ x ∈ segment ℝ (P q) (P (s q)), x ∈ segment ℝ (P q') (P (s q')) →
      x = P q ∨ x = P (s q))
    (hdir : ∀ c o,
      (∃ r : ℝ, 0 < r ∧ P (s (Sum.inl (c, o))) - P (Sum.inl (c, o)) = r • v c o) ∧
      ∃ r : ℝ, 0 < r ∧ P (s.symm (Sum.inl (c, o))) - P (Sum.inl (c, o)) = r • -v c o)
    (hturn : ∀ c, cross (v c true) (v c false) ≠ 0)
    (hsgn : ∀ c, sgn c = true ↔ 0 < cross (v c true) (v c false)) :
    IsDrawing (markSigma sgn) (markAlpha s) fun x => P x.1 where
  alpha_alpha := by
    rintro ⟨q, _ | _⟩ <;> simp [markAlpha]
  pos_sigma := by
    rintro ⟨⟨c, o⟩ | b, d⟩
    · cases o
      · exact hcross c
      · exact (hcross c).symm
    · rfl
  sameCycle := by
    rintro ⟨q, d⟩ ⟨q', d'⟩ hpos
    have hstep : ∀ x : Marked n B × Bool, (markSigma sgn).SameCycle x (markSigma sgn x) :=
      fun x => Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have hflip : ∀ (c : Fin n) (o d : Bool),
        (markSigma (B := B) sgn).SameCycle (Sum.inl (c, o), d) (Sum.inl (c, o), !d) := by
      intro c o d
      have h2 := (hstep (Sum.inl (c, o), d)).trans (hstep _)
      rwa [markSigma_sq_inl] at h2
    rcases hinj q q' hpos with rfl | ⟨c, o, rfl, rfl⟩
    · rcases q with ⟨c, o⟩ | b
      · by_cases hd : d' = d
        · rw [hd]
        · rw [Bool.eq_not_iff.2 hd]
          exact hflip c o d
      · by_cases hd : d' = d
        · rw [hd]
        · rw [Bool.eq_not_iff.2 hd]
          exact hstep _
    · have h1 := hstep (Sum.inl (c, o), d)
      rw [markSigma_inl] at h1
      by_cases hd : d' = xor d (xor o (sgn c))
      · rw [hd]
        exact h1
      · rw [Bool.eq_not_iff.2 hd]
        exact h1.trans (hflip c (!o) _)
  pos_alpha := by
    rintro ⟨q, _ | _⟩
    · have h1 := hnext (s.symm q)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    · exact hnext q
  disjoint := by
    rintro ⟨q, d⟩ ⟨q', d'⟩ hne hne' x hx hx'
    cases d <;> cases d'
    · have hq : s.symm q ≠ s.symm q' := fun e => hne (by rw [s.symm.injective e])
      have key := hmeet _ _ hq x
        (by rw [Equiv.apply_symm_apply, segment_symm]; exact hx)
        (by rw [Equiv.apply_symm_apply, segment_symm]; exact hx')
      rw [Equiv.apply_symm_apply] at key
      exact key.symm
    · have hq : s.symm q ≠ q' := fun e => hne' (by rw [markAlpha_false, e])
      have key := hmeet _ _ hq x
        (by rw [Equiv.apply_symm_apply, segment_symm]; exact hx) hx'
      rw [Equiv.apply_symm_apply] at key
      exact key.symm
    · have hq : q ≠ s.symm q' := fun e => hne' (by rw [markAlpha_true, e, Equiv.apply_symm_apply])
      exact hmeet _ _ hq x hx (by rw [Equiv.apply_symm_apply, segment_symm]; exact hx')
    · have hq : q ≠ q' := fun e => hne (by rw [e])
      exact hmeet _ _ hq x hx hx'
  ccw := by
    have hd : ∀ c o d, ∃ r : ℝ, 0 < r ∧ P (markAlpha s (Sum.inl (c, o), d)).1 - P (Sum.inl (c, o)) =
        r • crossDir (v c true) (v c false) o d := by
      intro c o d
      obtain ⟨⟨r, hr, e⟩, ⟨r', hr', e'⟩⟩ := hdir c o
      cases d
      · exact ⟨r', hr', by rw [markAlpha_false, e']; cases o <;> rfl⟩
      · exact ⟨r, hr, by rw [markAlpha_true, e]; cases o <;> rfl⟩
    rintro ⟨q, d⟩ ⟨q', d'⟩ hpos hne hne'
    rcases q with ⟨c, o⟩ | b
    · have hq' : ∃ o', q' = Sum.inl (c, o') := by
        rcases hinj _ _ hpos with rfl | ⟨c', o', rfl, e⟩
        · exact ⟨o, rfl⟩
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inl.inj e)
          exact ⟨o', rfl⟩
      obtain ⟨o', rfl⟩ := hq'
      obtain ⟨r1, hr1, e1⟩ := hd c o d
      obtain ⟨r2, hr2, e2⟩ := hd c o' d'
      obtain ⟨r3, hr3, e3⟩ := hd c (!o) (xor d (xor o (sgn c)))
      rw [markSigma_inl, e1, e2, e3, ccw3_smul_left hr1, ccw3_smul_mid hr2, ccw3_smul_right hr3]
      refine not_ccw3_crossDir (hturn c) (hsgn c) o d o' d' ?_ ?_
      · intro e
        rw [Prod.mk.injEq] at e
        exact hne (by rw [e.1, e.2])
      · intro e
        rw [Prod.mk.injEq] at e
        exact hne' (by rw [markSigma_inl, e.1, e.2])
    · rcases hinj _ _ hpos with rfl | ⟨c', o', rfl, e⟩
      · exfalso
        cases d <;> cases d' <;> first | exact hne rfl | exact hne' rfl
      · exact absurd e (by simp)

/-- **The plane map of a family of closed polygons.**  If signed Gauss data are read off closed
piecewise linear curves, no passage being at a break point, then the shadows of the curves, cut at
the crossings and at the break points, form a map drawn in the plane with straight edges, whose
rotation is `PlaneMap.markSigma` and whose edges join consecutive marked points. -/
theorem isDrawing_mark (h : GaussReadOff T γ pt sgn nxt loops) (hP : IsPolygonal T γ brk)
    (hno : ∀ c o b, ¬ SamePoint T (pt c o) (brk b))
    (hs : ∀ q, IsNextPassage T (markPt pt brk) q (s q)) :
    IsDrawing (markSigma sgn) (markAlpha s) (markPos γ pt brk) :=
  isDrawing_of_marks (P := markShadow γ pt brk) (v := passVel γ pt)
    (fun c => sameShadowAt_iff.1 (h.shadow c))
    (fun _ _ hq => eq_or_partner_of_markShadow_eq h hP hno hq)
    (markShadow_next_ne h hP hs)
    (fun _ _ hne _ hx hx' => eq_markShadow_of_mem_segment h hP hno hs hne hx hx')
    (exists_smul_passVel hP hno hs) h.turn_ne h.sgn_iff

end Geometry

end PlaneMap
