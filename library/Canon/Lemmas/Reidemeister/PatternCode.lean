/-
Signed Gauss codes of crossing patterns on closed polygons with cyclically numbered edges.
-/
import Canon.Lemmas.Reidemeister.Pattern
import Canon.Lemmas.Reidemeister.ReadOffMoves
import Mathlib.Data.ZMod.Basic

/-!
# The signed Gauss code of a crossing pattern

The edges of a family of closed polygons with `m` edges each are indexed by `K × ZMod m`: the
edge `(i, k)` is the `k`-th edge of the polygon `i`.  A crossing pattern `P` on these edges
(`Reidemeister.Pattern`) together with the parameters `θ a b` of the crossings along the edges
places every visit `(a, b)` on the circle of its polygon, at the number of the edge `a` plus
`θ a b` (`Reidemeister.visitPos`).

* `Reidemeister.PatternCode P θ G edge`: the signed Gauss code `G` is the code of the pattern
  `P`: its crossings are the crossing pairs of edges, named by `edge`, with the signs told by the
  pattern, and its successor permutation follows the visits along the circles.
* `Reidemeister.PatternCode.killList_nxt_map_of_lift`,
  `Reidemeister.PatternCode.killList_nxt_map`: if the visits of one pattern correspond to the
  visits of a second pattern outside some crossings, in the same order along the polygons, then
  the code of the first pattern is carried to the code of the second one with those crossings
  removed.
* `Reidemeister.PatternCode.nxt_eq_of_adjacent`, `Reidemeister.PatternCode.nxt_eq_of_last_first`:
  neighbouring visits follow each other in the code.
* `Reidemeister.PatternCode.exists_map_of_agree`: two patterns with the same data have isomorphic
  codes, with the same edges at corresponding crossings.

No geometry enters here: the patterns and the parameters are arbitrary.
-/

open Set

namespace Reidemeister

variable {K : Type*} {m : ℕ} {C C' : Type*}

/-- Two real numbers written as an integer plus a number strictly between `0` and `1` are
compared by their integer parts first. -/
theorem int_add_lt_int_add_iff {X Y : ℤ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : (X : ℝ) + s < Y + t ↔ X < Y ∨ (X = Y ∧ s < t) := by
  rcases lt_trichotomy X Y with h | h | h
  · have h1 : (X : ℝ) + 1 ≤ Y := by exact_mod_cast h
    have := hs.2
    have := ht.1
    constructor
    · intro _
      exact Or.inl h
    · intro _
      linarith
  · subst h
    simp
  · have h1 : (Y : ℝ) + 1 ≤ X := by exact_mod_cast h
    have := hs.1
    have := ht.2
    constructor
    · intro h2
      linarith
    · rintro (h2 | ⟨h2, _⟩) <;> omega

/-- The least representatives of two residues modulo `m` differ by a multiple of `m` only if the
residues are equal. -/
theorem zmod_val_eq_add_mul_iff [NeZero m] (x y : ZMod m) (k : ℤ) :
    (x.val : ℤ) = y.val + k * m ↔ k = 0 ∧ x = y := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  constructor
  · intro h
    have hk : k = 0 := by
      by_contra hk
      rcases lt_or_gt_of_ne hk with h1 | h1
      · have : k * (m : ℤ) ≤ -1 * m := by
          apply mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · have : 1 * (m : ℤ) ≤ k * m := by
          apply mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    subst hk
    refine ⟨rfl, ZMod.val_injective m ?_⟩
    omega
  · rintro ⟨rfl, rfl⟩
    simp

/-- An integer represents the residue `x` modulo `m` exactly when it differs from the least
representative of `x` by a multiple of `m`. -/
theorem zmod_intCast_eq_iff [NeZero m] (N : ℤ) (x : ZMod m) :
    (N : ZMod m) = x ↔ ∃ j : ℤ, N = x.val + j * m := by
  constructor
  · intro h
    have h1 : ((N - x.val : ℤ) : ZMod m) = 0 := by
      push_cast
      rw [h, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
    exact ⟨j, by rw [mul_comm]; omega⟩
  · rintro ⟨j, rfl⟩
    simp

namespace Pattern

variable {ι : Type*} {next : ι → ι} {P Q : Pattern ι}

/-- In a valid pattern the order of the crossings along an edge is asymmetric. -/
theorem IsValid.before_asymm (hv : P.IsValid next) {a b c : ι} (hab : P.cross a b)
    (hac : P.cross a c) (h : P.before a b c) : ¬ P.before a c b :=
  fun h' => hv.before_irrefl a b (hv.before_trans a b c b hab hac hab h h')

/-- In a valid pattern, of two different crossings along an edge exactly one comes first. -/
theorem IsValid.before_iff_not (hv : P.IsValid next) {a b c : ι} (hab : P.cross a b)
    (hac : P.cross a c) (hbc : b ≠ c) : P.before a b c ↔ ¬ P.before a c b :=
  ⟨hv.before_asymm hab hac, fun h => (hv.before_total a b c hab hac hbc).resolve_right h⟩

/-- In a valid pattern two crossing edges are different. -/
theorem IsValid.ne_of_cross (hv : P.IsValid next) {a b : ι} (hab : P.cross a b) : a ≠ b := by
  rintro rfl
  exact hv.cross_irrefl a hab

/-- If every other crossing of the edge `a` lies on the same side of its crossings with `u` and
with `w`, and the crossing with `u` comes first, then no crossing lies between the two. -/
theorem IsValid.not_between_of_adj (hv : P.IsValid next) {a u w : ι} (hu : P.cross a u)
    (hadj : ∀ d, P.cross a d → d ≠ u → d ≠ w → (P.before a d u ↔ P.before a d w)) (d : ι)
    (hd : P.cross a d) (h1 : P.before a u d) : ¬ P.before a d w := by
  intro h2
  by_cases hdu : d = u
  · subst hdu
    exact hv.before_irrefl a d h1
  · by_cases hdw : d = w
    · subst hdw
      exact hv.before_irrefl a d h2
    · exact hv.before_asymm hu hd h1 ((hadj d hd hdu hdw).2 h2)

/-- **Two neighbouring crossings on an edge change places.**  Let the crossings of the edge `a`
with `u` and with `w` be neighbours in the pattern `P` and come in the opposite order in the
pattern `Q`, all other pairs of crossings of `a` being ordered in the same way in both patterns.
Then the order of the crossings of `a` in `P` is their order in `Q` after the exchange of `u`
and `w`. -/
theorem IsValid.before_swap_iff [DecidableEq ι] (hP : P.IsValid next) (hQ : Q.IsValid next)
    {a u w : ι} (huw : u ≠ w) (hu : P.cross a u) (hw : P.cross a w)
    (hcross : ∀ b, P.cross a b → Q.cross a b) (hflip : Q.before a u w ↔ P.before a w u)
    (hadj : ∀ d, P.cross a d → d ≠ u → d ≠ w → (P.before a d u ↔ P.before a d w))
    (hkeep : ∀ b c, P.cross a b → P.cross a c → ¬ ((b = u ∨ b = w) ∧ (c = u ∨ c = w)) →
      (P.before a b c ↔ Q.before a b c))
    {b b' : ι} (hb : P.cross a b) (hb' : P.cross a b') :
    P.before a b b' ↔ Q.before a (Equiv.swap u w b) (Equiv.swap u w b') := by
  have hflip' : Q.before a w u ↔ P.before a u w := by
    rw [hQ.before_iff_not (hcross w hw) (hcross u hu) huw.symm, hflip,
      ← hP.before_iff_not hu hw huw]
  by_cases hbu : b = u
  · subst hbu
    rw [Equiv.swap_apply_left]
    by_cases hbu' : b' = b
    · subst hbu'
      rw [Equiv.swap_apply_left]
      exact iff_of_false (hP.before_irrefl a _) (hQ.before_irrefl a _)
    · by_cases hbw' : b' = w
      · subst hbw'
        rw [Equiv.swap_apply_right]
        exact hflip'.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hbu' hbw',
          hP.before_iff_not hu hb' (Ne.symm hbu'), hadj b' hb' hbu' hbw',
          ← hP.before_iff_not hw hb' (Ne.symm hbw')]
        exact hkeep w b' hw hb' fun h => by tauto
  · by_cases hbw : b = w
    · subst hbw
      rw [Equiv.swap_apply_right]
      by_cases hbu' : b' = u
      · subst hbu'
        rw [Equiv.swap_apply_left]
        exact hflip.symm
      · by_cases hbw' : b' = b
        · subst hbw'
          rw [Equiv.swap_apply_right]
          exact iff_of_false (hP.before_irrefl a _) (hQ.before_irrefl a _)
        · rw [Equiv.swap_apply_of_ne_of_ne hbu' hbw',
            hP.before_iff_not hw hb' (Ne.symm hbw'), ← hadj b' hb' hbu' hbw',
            ← hP.before_iff_not hu hb' (Ne.symm hbu')]
          exact hkeep u b' hu hb' fun h => by tauto
    · rw [Equiv.swap_apply_of_ne_of_ne hbu hbw]
      by_cases hbu' : b' = u
      · subst hbu'
        rw [Equiv.swap_apply_left, hadj b hb hbu hbw]
        exact hkeep b w hb hw fun h => by tauto
      · by_cases hbw' : b' = w
        · subst hbw'
          rw [Equiv.swap_apply_right, ← hadj b hb hbu hbw]
          exact hkeep b u hb hu fun h => by tauto
        · rw [Equiv.swap_apply_of_ne_of_ne hbu' hbw']
          exact hkeep b b' hb hb' fun h => by tauto

end Pattern

/-- The place of the visit `(a, b)` on the circle of its polygon, for closed polygons with `m`
edges each: the number of the edge `a` plus the parameter `θ a b` of the crossing along that
edge. -/
def visitPos (θ : K × ZMod m → K × ZMod m → ℝ) (a b : K × ZMod m) : K × ℝ :=
  (a.1, (a.2.val : ℝ) + θ a b)

/-- The signed Gauss code `G` is the code of the crossing pattern `P` on the edges of closed
polygons with `m` edges each, the crossings along an edge being placed by the parameters `θ`.

The crossing `c` of the code is the crossing of the edges `edge c true` and `edge c false`, the
first being the upper one; every crossing pair of the pattern is named once.  The parameters lie
strictly between `0` and `1` and are ordered as the pattern tells.  The sign of a crossing is
positive when the lower edge crosses the upper edge from right to left.  The passage `(c, b)`
is the visit of the edge `edge c b` to the edge `edge c (!b)`; the successor of a passage is the
visit met next along the circle of its polygon, and the loops of the code are the polygons
without crossings. -/
structure PatternCode (P : Pattern (K × ZMod m)) (θ : K × ZMod m → K × ZMod m → ℝ)
    (G : GaussCode C) (edge : C → Bool → K × ZMod m) : Prop where
  /-- The two edges of a crossing cross in the pattern. -/
  cross : ∀ c, P.cross (edge c true) (edge c false)
  /-- The first edge of a crossing is the upper one. -/
  over : ∀ c, P.over (edge c true) (edge c false)
  /-- Every crossing pair of edges is a crossing of the code. -/
  exists_crossing : ∀ a b, P.cross a b → P.over a b → ∃ c, edge c true = a ∧ edge c false = b
  /-- Different crossings of the code are different pairs of edges. -/
  injective : ∀ c c', edge c true = edge c' true → edge c false = edge c' false → c = c'
  /-- The parameters of the crossings lie in the interior of the edges. -/
  param_mem : ∀ a b, P.cross a b → θ a b ∈ Ioo (0 : ℝ) 1
  /-- The order of the crossings along an edge is the order of their parameters. -/
  before_iff : ∀ a b c, P.cross a b → P.cross a c → (P.before a b c ↔ θ a b < θ a c)
  /-- The sign of a crossing. -/
  sgn_iff : ∀ c, G.sgn c = true ↔ P.left (edge c true) (edge c false)
  /-- The successor of a passage is the next visit along the circle of its polygon. -/
  next : ∀ q : C × Bool, IsNextPassage (fun _ => (m : ℝ))
    (fun q : C × Bool => visitPos θ (edge q.1 q.2) (edge q.1 (!q.2))) q (G.nxt q)
  /-- The loops are the polygons without crossings. -/
  loops_eq : G.loops = Nat.card {i : K // ∀ q : C × Bool, (edge q.1 q.2).1 ≠ i}

namespace PatternCode

variable {P Q : Pattern (K × ZMod m)} {θ θ' : K × ZMod m → K × ZMod m → ℝ} {G : GaussCode C}
  {G' : GaussCode C'} {edge : C → Bool → K × ZMod m} {edge' : C' → Bool → K × ZMod m}
  {next : K × ZMod m → K × ZMod m}

/-- The edge of a passage crosses the other edge of its crossing. -/
theorem cross_passage (h : PatternCode P θ G edge) (hv : P.IsValid next) (q : C × Bool) :
    P.cross (edge q.1 q.2) (edge q.1 (!q.2)) := by
  obtain ⟨c, b⟩ := q
  cases b
  · exact hv.cross_symm _ _ (h.cross c)
  · exact h.cross c

/-- The edge of a passage is the upper one exactly at the passages `(c, true)`. -/
theorem over_passage_iff (h : PatternCode P θ G edge) (hv : P.IsValid next) (q : C × Bool) :
    P.over (edge q.1 q.2) (edge q.1 (!q.2)) ↔ q.2 = true := by
  obtain ⟨c, b⟩ := q
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, iff_false]
    exact (hv.over_iff _ _ (hv.cross_symm _ _ (h.cross c))).1 (h.over c)
  · simp only [Bool.not_true, iff_true]
    exact h.over c

/-- Two passages that visit the same edge from the same edge are equal. -/
theorem passage_ext (h : PatternCode P θ G edge) (hv : P.IsValid next) {q q' : C × Bool}
    (h1 : edge q.1 q.2 = edge q'.1 q'.2) (h2 : edge q.1 (!q.2) = edge q'.1 (!q'.2)) : q = q' := by
  have e1 := h.over_passage_iff hv q
  have e2 := h.over_passage_iff hv q'
  rw [h1, h2] at e1
  have hb : q.2 = q'.2 := Bool.eq_iff_iff.2 (by
    constructor
    · intro h3
      exact e2.1 (e1.2 h3)
    · intro h3
      exact e1.1 (e2.2 h3))
  obtain ⟨c, b⟩ := q
  obtain ⟨c', b'⟩ := q'
  simp only at hb h1 h2
  subst hb
  have : c = c' := by
    cases b
    · exact h.injective c c' h2 h1
    · exact h.injective c c' h1 h2
  rw [this]

/-- Every visit of the pattern is a passage of the code. -/
theorem exists_passage (h : PatternCode P θ G edge) (hv : P.IsValid next) {a b : K × ZMod m}
    (hab : P.cross a b) : ∃ q : C × Bool, edge q.1 q.2 = a ∧ edge q.1 (!q.2) = b := by
  by_cases ho : P.over a b
  · obtain ⟨c, h1, h2⟩ := h.exists_crossing a b hab ho
    exact ⟨(c, true), h1, h2⟩
  · have ho' : P.over b a := (hv.over_iff a b hab).2 ho
    obtain ⟨c, h1, h2⟩ := h.exists_crossing b a (hv.cross_symm a b hab) ho'
    exact ⟨(c, false), h2, h1⟩

/-- The parameters of two different crossings on one edge are different. -/
theorem param_injective (h : PatternCode P θ G edge) (hv : P.IsValid next) {a b c : K × ZMod m}
    (hab : P.cross a b) (hac : P.cross a c) (hθ : θ a b = θ a c) : b = c := by
  by_contra hbc
  rcases hv.before_total a b c hab hac hbc with h1 | h1
  · exact absurd ((h.before_iff a b c hab hac).1 h1) (by rw [hθ]; exact lt_irrefl _)
  · exact absurd ((h.before_iff a c b hac hab).1 h1) (by rw [hθ]; exact lt_irrefl _)

/-- **The order of the visits along the circles.**  The visit of a passage `q` lies before the
copy of the visit of a passage `q'` moved by `k` full turns exactly when its edge comes earlier,
or when the two visits lie on the same edge, `k = 0` and the crossing of `q` comes before that of
`q'` along this edge. -/
theorem pos_lt_iff [NeZero m] (h : PatternCode P θ G edge) (hv : P.IsValid next)
    (q q' : C × Bool) (k : ℤ) :
    (visitPos θ (edge q.1 q.2) (edge q.1 (!q.2))).2 <
        (visitPos θ (edge q'.1 q'.2) (edge q'.1 (!q'.2))).2 + k * m ↔
      ((edge q.1 q.2).2.val : ℤ) < (edge q'.1 q'.2).2.val + k * m ∨
        (((edge q.1 q.2).2.val : ℤ) = (edge q'.1 q'.2).2.val + k * m ∧
          θ (edge q.1 q.2) (edge q.1 (!q.2)) < θ (edge q'.1 q'.2) (edge q'.1 (!q'.2))) := by
  have h1 := h.param_mem _ _ (h.cross_passage hv q)
  have h2 := h.param_mem _ _ (h.cross_passage hv q')
  have key := int_add_lt_int_add_iff (X := ((edge q.1 q.2).2.val : ℤ))
    (Y := ((edge q'.1 q'.2).2.val : ℤ) + k * m) h1 h2
  simp only [visitPos]
  rw [← key]
  push_cast
  constructor <;> intro h3 <;> linarith

/-- Different passages are placed at different points of the circles. -/
theorem pos_injective [NeZero m] (h : PatternCode P θ G edge) (hv : P.IsValid next)
    (q q' : C × Bool)
    (hs : SamePoint (fun _ => (m : ℝ)) (visitPos θ (edge q.1 q.2) (edge q.1 (!q.2)))
      (visitPos θ (edge q'.1 q'.2) (edge q'.1 (!q'.2)))) : q = q' := by
  obtain ⟨h1, k, hk⟩ := hs
  have e1 := h.pos_lt_iff hv q q' (-k)
  have e2 := h.pos_lt_iff hv q' q k
  have n1 : ¬ (visitPos θ (edge q.1 q.2) (edge q.1 (!q.2))).2 <
      (visitPos θ (edge q'.1 q'.2) (edge q'.1 (!q'.2))).2 + ((-k : ℤ) : ℝ) * m := by
    rw [hk]
    push_cast
    linarith
  have n2 : ¬ (visitPos θ (edge q'.1 q'.2) (edge q'.1 (!q'.2))).2 <
      (visitPos θ (edge q.1 q.2) (edge q.1 (!q.2))).2 + (k : ℝ) * m := by
    rw [hk]
    linarith
  rw [e1] at n1
  rw [e2] at n2
  push Not at n1 n2
  have hX : ((edge q.1 q.2).2.val : ℤ) = (edge q'.1 q'.2).2.val + -k * m := by
    have := n1.1
    have := n2.1
    push_cast at *
    linarith
  obtain ⟨hk0, h2⟩ := (zmod_val_eq_add_mul_iff _ _ _).1 hX
  have hedge : edge q.1 q.2 = edge q'.1 q'.2 := Prod.ext h1 h2
  have hθ : θ (edge q.1 q.2) (edge q.1 (!q.2)) = θ (edge q'.1 q'.2) (edge q'.1 (!q'.2)) := by
    have a1 := n1.2 hX
    have a2 := n2.2 (by rw [hX]; ring)
    linarith
  have hc := h.cross_passage hv q
  have hc' := h.cross_passage hv q'
  rw [← hedge] at hc' hθ
  exact h.passage_ext hv hedge (h.param_injective hv hc hc' hθ)

/-- **Codes of two patterns whose visits correspond, with chosen turns.**  Let `G` be the code
of the pattern `P` and `G'` the code of the pattern `Q`.  Let `cs` be a list of different
crossings of `G'`, and let `r` be a map from the passages of `G` onto the passages of `G'`
through crossings outside `cs`, a passage and its image lying on the same polygon.  Let every
passage of `G'` be given an integer `N` that represents the number of its edge modulo `m`.  If
the order of all copies of the visits of `P` along the polygons is the order of their images
placed at `N` plus their parameters, then `r` carries the successor permutation of `G` to that
of `G'` with the crossings of `cs` removed, and the two codes have the same number of loops. -/
theorem killList_nxt_map_of_lift [Finite K] [NeZero m] [DecidableEq C']
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid next)
    (hQv : Q.IsValid next) {cs : List C'} (hcs : cs.Nodup) (r : C × Bool → C' × Bool)
    (hr : ∀ q, (r q).1 ∉ cs) (hsurj : ∀ c : C' × Bool, c.1 ∉ cs → ∃ q, r q = c)
    (N : C' × Bool → ℤ) (hN : ∀ c : C' × Bool, ((N c : ℤ) : ZMod m) = (edge' c.1 c.2).2)
    (hcomp : ∀ q, (edge' (r q).1 (r q).2).1 = (edge q.1 q.2).1)
    (hord : ∀ (q q' : C × Bool) (k : ℤ), (edge q'.1 q'.2).1 = (edge q.1 q.2).1 →
      ((((edge q.1 q.2).2.val : ℤ) < (edge q'.1 q'.2).2.val + k * m ∨
          (((edge q.1 q.2).2.val : ℤ) = (edge q'.1 q'.2).2.val + k * m ∧
            θ (edge q.1 q.2) (edge q.1 (!q.2)) < θ (edge q'.1 q'.2) (edge q'.1 (!q'.2)))) ↔
        (N (r q) < N (r q') + k * m ∨ (N (r q) = N (r q') + k * m ∧
            θ' (edge' (r q).1 (r q).2) (edge' (r q).1 (!(r q).2)) <
              θ' (edge' (r q').1 (r q').2) (edge' (r q').1 (!(r q').2)))))) :
    (∀ q, (G'.killList cs).nxt (r q) = r (G.nxt q)) ∧ G.loops = (G'.killList cs).loops := by
  set p : C' × Bool → K × ℝ := fun c =>
    ((edge' c.1 c.2).1, (N c : ℝ) + θ' (edge' c.1 c.2) (edge' c.1 (!c.2))) with hp
  have hsame : ∀ c : C' × Bool, SamePoint (fun _ => (m : ℝ))
      (visitPos θ' (edge' c.1 c.2) (edge' c.1 (!c.2))) (p c) := by
    intro c
    obtain ⟨j, hj⟩ := (zmod_intCast_eq_iff (N c) _).1 (hN c)
    refine ⟨rfl, j, ?_⟩
    simp only [hp, visitPos, hj]
    push_cast
    ring
  have hinj : ∀ q q', SamePoint (fun _ => (m : ℝ)) (p q) (p q') → q = q' := fun q q' hs =>
    hQ.pos_injective hQv q q' (((hsame q).trans hs).trans (hsame q').symm)
  have hnext : ∀ q, IsNextPassage (fun _ => (m : ℝ)) p q (G'.nxt q) := fun q =>
    IsNextPassage.congr hsame (hQ.next q)
  refine GaussCode.killList_nxt_map_of_pos (T₀ := fun _ => (m : ℝ)) (T := fun _ => (m : ℝ))
    (p₀ := fun q : C × Bool => visitPos θ (edge q.1 q.2) (edge q.1 (!q.2))) (p := p) G' hP.next
    hP.loops_eq hinj hnext hQ.loops_eq hcs r hr hsurj hcomp fun q q' k hq => ?_
  rw [hP.pos_lt_iff hPv q q' k, hord q q' k hq]
  have h1 := hQ.param_mem _ _ (hQ.cross_passage hQv (r q))
  have h2 := hQ.param_mem _ _ (hQ.cross_passage hQv (r q'))
  have key := int_add_lt_int_add_iff (X := N (r q)) (Y := N (r q') + k * m) h1 h2
  rw [← key]
  simp only [hp]
  push_cast
  constructor <;> intro h3 <;> linarith

/-- **Codes of two patterns whose visits correspond.**  Let `G` be the code of the pattern `P`
and `G'` the code of the pattern `Q`.  Let `cs` be a list of different crossings of `G'`, and let
`r` be a map from the passages of `G` onto the passages of `G'` through crossings outside `cs`
such that a passage and its image lie on the same edge, the image of the visit `(a, b)` being the
visit `(a, φ a b)`.  If `φ` respects the order of the visits along every edge, then `r` carries
the successor permutation of `G` to that of `G'` with the crossings of `cs` removed, and the two
codes have the same number of loops. -/
theorem killList_nxt_map [Finite K] [NeZero m] [DecidableEq C']
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid next)
    (hQv : Q.IsValid next) {cs : List C'} (hcs : cs.Nodup) (r : C × Bool → C' × Bool)
    (hr : ∀ q, (r q).1 ∉ cs) (hsurj : ∀ c : C' × Bool, c.1 ∉ cs → ∃ q, r q = c)
    (φ : K × ZMod m → K × ZMod m → K × ZMod m)
    (hedge : ∀ q, edge' (r q).1 (r q).2 = edge q.1 q.2)
    (hother : ∀ q, edge' (r q).1 (!(r q).2) = φ (edge q.1 q.2) (edge q.1 (!q.2)))
    (hbefore : ∀ a b b', P.cross a b → P.cross a b' →
      (P.before a b b' ↔ Q.before a (φ a b) (φ a b'))) :
    (∀ q, (G'.killList cs).nxt (r q) = r (G.nxt q)) ∧ G.loops = (G'.killList cs).loops := by
  refine killList_nxt_map_of_lift hP hQ hPv hQv hcs r hr hsurj
    (fun c => ((edge' c.1 c.2).2.val : ℤ)) (fun c => by simp)
    (fun q => by rw [hedge]) fun q q' k hq => ?_
  simp only [hedge, hother]
  refine or_congr Iff.rfl (and_congr_right fun hX => ?_)
  have h2 := ((zmod_val_eq_add_mul_iff _ _ _).1 hX).2
  have he : edge q'.1 q'.2 = edge q.1 q.2 := Prod.ext hq h2.symm
  have c1 := hP.cross_passage hPv q
  have c2 := hP.cross_passage hPv q'
  have d1 := hQ.cross_passage hQv (r q)
  have d2 := hQ.cross_passage hQv (r q')
  rw [hedge, hother] at d1 d2
  rw [he] at c2 d2 ⊢
  rw [← hP.before_iff _ _ _ c1 c2, ← hQ.before_iff _ _ _ d1 d2]
  exact hbefore _ _ _ c1 c2

/-- A map of the crossings of the code of a pattern into the crossings of the code of a second
pattern in which the same pairs of edges cross, with the same upper edges. -/
theorem exists_map (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge')
    (hcross : ∀ a b, P.cross a b → P.over a b → Q.cross a b ∧ Q.over a b) :
    ∃ f : C → C', ∀ c b, edge' (f c) b = edge c b := by
  choose f hf using fun c => hQ.exists_crossing _ _ (hcross _ _ (hP.cross c) (hP.over c)).1
    (hcross _ _ (hP.cross c) (hP.over c)).2
  refine ⟨f, fun c b => ?_⟩
  cases b
  · exact (hf c).2
  · exact (hf c).1

/-- A map of crossings that respects the edges is injective. -/
theorem map_injective (hP : PatternCode P θ G edge) {f : C → C'}
    (hf : ∀ c b, edge' (f c) b = edge c b) : Function.Injective f := by
  intro c c' hcc
  refine hP.injective c c' ?_ ?_
  · rw [← hf c true, ← hf c' true, hcc]
  · rw [← hf c false, ← hf c' false, hcc]

/-- The codes of two patterns with the same crossing pairs and the same upper edges have the
same crossings. -/
theorem exists_equiv (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge')
    (h1 : ∀ a b, P.cross a b → P.over a b → Q.cross a b ∧ Q.over a b)
    (h2 : ∀ a b, Q.cross a b → Q.over a b → P.cross a b ∧ P.over a b) :
    ∃ ε : C ≃ C', ∀ c b, edge' (ε c) b = edge c b := by
  obtain ⟨f, hf⟩ := hP.exists_map hQ h1
  obtain ⟨g, hg⟩ := hQ.exists_map hP h2
  refine ⟨⟨f, g, fun c => ?_, fun c => ?_⟩, hf⟩
  · exact hP.injective _ _ (by rw [hg, hf]) (by rw [hg, hf])
  · exact hQ.injective _ _ (by rw [hf, hg]) (by rw [hf, hg])

/-- **Neighbouring visits on one edge follow each other.**  If the visits of the passages `q`
and `q'` lie on the same edge, the first before the second, and no crossing of this edge lies
between them, then `q'` is the successor of `q`. -/
theorem nxt_eq_of_adjacent [NeZero m] (h : PatternCode P θ G edge) (hv : P.IsValid next)
    {q q' : C × Bool} (h1 : edge q'.1 q'.2 = edge q.1 q.2)
    (h2 : P.before (edge q.1 q.2) (edge q.1 (!q.2)) (edge q'.1 (!q'.2)))
    (h3 : ∀ d, P.cross (edge q.1 q.2) d → P.before (edge q.1 q.2) (edge q.1 (!q.2)) d →
      ¬ P.before (edge q.1 q.2) d (edge q'.1 (!q'.2))) :
    G.nxt q = q' := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have c1 := h.cross_passage hv q
  have c2 := h.cross_passage hv q'
  rw [h1] at c2
  have hθ := (h.before_iff _ _ _ c1 c2).1 h2
  have m1 := h.param_mem _ _ c1
  have m2 := h.param_mem _ _ c2
  refine IsNextPassage.unique (h.pos_injective hv) (h.next q) ⟨?_, 0, ?_, ?_, ?_⟩
  · simp only [visitPos, h1]
  · simp only [visitPos, h1, Int.cast_zero, zero_mul, add_zero]
    linarith
  · simp only [visitPos, h1, Int.cast_zero, zero_mul, add_zero]
    linarith [m1.1, m2.2]
  · rintro c l hc ⟨hc1, hc2⟩
    have e1 := (h.pos_lt_iff hv q c l).1 hc1
    have e2 : (visitPos θ (edge c.1 c.2) (edge c.1 (!c.2))).2 <
        (visitPos θ (edge q'.1 q'.2) (edge q'.1 (!q'.2))).2 + ((-l : ℤ) : ℝ) * m := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hc2
      push_cast
      linarith
    have e3 := (h.pos_lt_iff hv c q' (-l)).1 e2
    rw [h1, neg_mul] at e3
    have hX : ((edge q.1 q.2).2.val : ℤ) = (edge c.1 c.2).2.val + l * m := by
      rcases e1 with e1 | e1
      · rcases e3 with e3 | e3
        · omega
        · omega
      · exact e1.1
    have hce : edge c.1 c.2 = edge q.1 q.2 :=
      Prod.ext hc ((zmod_val_eq_add_mul_iff _ _ _).1 hX).2.symm
    have c3 := h.cross_passage hv c
    rw [hce] at c3
    have b1 : P.before (edge q.1 q.2) (edge q.1 (!q.2)) (edge c.1 (!c.2)) := by
      rw [h.before_iff _ _ _ c1 c3]
      rcases e1 with e1 | e1
      · omega
      · rw [hce] at e1
        exact e1.2
    have b2 : P.before (edge q.1 q.2) (edge c.1 (!c.2)) (edge q'.1 (!q'.2)) := by
      rw [h.before_iff _ _ _ c3 c2]
      rcases e3 with e3 | e3
      · omega
      · rw [hce] at e3
        exact e3.2
    exact h3 _ c3 b1 b2

/-- If the passages `(c, b)` and `(c', b')` visit the edge `a` from the edges `u` and `w`, every
other crossing of `a` lies on the same side of these two visits, and the visit from `u` comes
first, then `(c', b')` is the successor of `(c, b)`. -/
theorem nxt_eq_of_adj [NeZero m] (h : PatternCode P θ G edge) (hv : P.IsValid next)
    {c c' : C} {b b' : Bool} {a u w : K × ZMod m} (h1 : edge c b = a) (h2 : edge c (!b) = u)
    (h3 : edge c' b' = a) (h4 : edge c' (!b') = w)
    (hadj : ∀ d, P.cross a d → d ≠ u → d ≠ w → (P.before a d u ↔ P.before a d w))
    (hlt : P.before a u w) : G.nxt (c, b) = (c', b') := by
  subst h1 h2 h4
  exact h.nxt_eq_of_adjacent hv (q := (c, b)) (q' := (c', b')) h3 hlt
    (hv.not_between_of_adj (h.cross_passage hv (c, b)) hadj)

/-- **The last visit on an edge is followed by the first visit on the next edge.**  If no
crossing of the edge of the passage `q` comes after `q`, the passage `q'` lies on the next edge
of the polygon, and no crossing of that edge comes before `q'`, then `q'` is the successor of
`q`.  The polygons have at least two edges. -/
theorem nxt_eq_of_last_first [NeZero m] (hm : 2 ≤ m) (h : PatternCode P θ G edge)
    (hv : P.IsValid next) {q q' : C × Bool}
    (h1 : edge q'.1 q'.2 = ((edge q.1 q.2).1, (edge q.1 q.2).2 + 1))
    (hlast : ∀ d, P.cross (edge q.1 q.2) d → ¬ P.before (edge q.1 q.2) (edge q.1 (!q.2)) d)
    (hfirst : ∀ d, P.cross (edge q'.1 q'.2) d →
      ¬ P.before (edge q'.1 q'.2) d (edge q'.1 (!q'.2))) :
    G.nxt q = q' := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have c1 := h.cross_passage hv q
  have c2 := h.cross_passage hv q'
  have m1 := h.param_mem _ _ c1
  have m2 := h.param_mem _ _ c2
  have hcast : (((edge q.1 q.2).2.val + 1 : ℤ) : ZMod m) = (edge q'.1 q'.2).2 := by
    rw [h1]
    simp
  obtain ⟨j, hj⟩ := (zmod_intCast_eq_iff _ _).1 hcast
  have hjR : ((edge q.1 q.2).2.val : ℝ) + 1 = (edge q'.1 q'.2).2.val + j * m := by
    exact_mod_cast hj
  refine IsNextPassage.unique (h.pos_injective hv) (h.next q) ⟨?_, j, ?_, ?_, ?_⟩
  · simp only [visitPos, h1]
  · simp only [visitPos]
    linarith [m1.2, m2.1]
  · simp only [visitPos]
    linarith [m1.1, m2.2]
  · rintro c l hc ⟨hc1, hc2⟩
    have c3 := h.cross_passage hv c
    have m3 := h.param_mem _ _ c3
    have e1 := (h.pos_lt_iff hv q c l).1 hc1
    have e2 : (((edge c.1 c.2).2.val + l * m : ℤ) : ℝ) + θ (edge c.1 c.2) (edge c.1 (!c.2)) <
        (((edge q.1 q.2).2.val + 1 : ℤ) : ℝ) + θ (edge q'.1 q'.2) (edge q'.1 (!q'.2)) := by
      simp only [visitPos] at hc2
      push_cast at hc2 ⊢
      linarith
    rw [int_add_lt_int_add_iff m3 m2] at e2
    rcases e1 with e1 | e1
    · rcases e2 with e2 | e2
      · omega
      · -- the visit of `c` lies on the next edge, before `q'`
        have hc2' : (((edge c.1 c.2).2.val + l * m : ℤ) : ZMod m) = (edge q'.1 q'.2).2 := by
          rw [e2.1]
          exact hcast
        have hce : edge c.1 c.2 = edge q'.1 q'.2 := by
          refine Prod.ext (hc.trans (by rw [h1]; rfl)) ?_
          simpa using hc2'
        rw [hce] at c3 e2
        exact hfirst _ c3 ((h.before_iff _ _ _ c3 c2).2 e2.2)
    · -- the visit of `c` lies on the edge of `q`, after `q`
      have hce : edge c.1 c.2 = edge q.1 q.2 :=
        Prod.ext hc ((zmod_val_eq_add_mul_iff _ _ _).1 e1.1).2.symm
      rw [hce] at c3 e1
      exact hlast _ c3 ((h.before_iff _ _ _ c1 c3).2 e1.2)

end PatternCode

namespace GaussCode

/-- A signed Gauss code whose successor permutation, signs and loops are those of another code
carried along a bijection of the crossings is the renamed code. -/
theorem eq_map_of_forall {G : GaussCode C} {G' : GaussCode C'} (e : C ≃ C')
    (hn : ∀ q : C × Bool, G'.nxt (e q.1, q.2) = (e (G.nxt q).1, (G.nxt q).2))
    (hs : ∀ c, G'.sgn (e c) = G.sgn c) (hl : G'.loops = G.loops) : G' = G.map e := by
  refine GaussCode.ext (Equiv.ext fun p => ?_) (funext fun c => ?_) hl
  · rw [map_nxt]
    have := hn (e.symm p.1, p.2)
    simpa using this
  · rw [map_sgn, ← hs]
    simp

end GaussCode

namespace PatternCode

variable {P Q : Pattern (K × ZMod m)} {θ θ' : K × ZMod m → K × ZMod m → ℝ} {G : GaussCode C}
  {G' : GaussCode C'} {edge : C → Bool → K × ZMod m} {edge' : C' → Bool → K × ZMod m}
  {next : K × ZMod m → K × ZMod m}

/-- The sign of a crossing of the code of a pattern is the sign of the corresponding crossing of
the code of a second pattern in which the lower edge crosses the upper edge from the same
side. -/
theorem sgn_eq_of_left_iff (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge')
    {c : C} {c' : C'} (hc : ∀ b, edge' c' b = edge c b)
    (hleft : P.left (edge c true) (edge c false) ↔ Q.left (edge c true) (edge c false)) :
    G'.sgn c' = G.sgn c := by
  have h1 := hQ.sgn_iff c'
  rw [hc, hc] at h1
  exact Bool.eq_iff_iff.2 (h1.trans (hleft.symm.trans (hP.sgn_iff c).symm))

/-- **Patterns with the same data have isomorphic codes**, corresponding crossings being those of
the same edges. -/
theorem exists_map_of_agree [Finite K] [NeZero m] (hP : PatternCode P θ G edge)
    (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid next) (hQv : Q.IsValid next)
    (hA : P.Agree Q) : ∃ ε : C ≃ C', G' = G.map ε ∧ ∀ c b, edge' (ε c) b = edge c b := by
  classical
  obtain ⟨ε, hε⟩ := hP.exists_equiv hQ
    (fun a b h1 h2 => ⟨(hA.cross a b).1 h1, (hA.over a b h1).1 h2⟩)
    (fun a b h1 h2 => ⟨(hA.cross a b).2 h1, (hA.over a b ((hA.cross a b).2 h1)).2 h2⟩)
  obtain ⟨e1, e2⟩ := killList_nxt_map hP hQ hPv hQv List.nodup_nil
    (fun q => (ε q.1, q.2)) (fun q => by simp)
    (fun c _ => ⟨(ε.symm c.1, c.2), by simp⟩) (fun _ b => b) (fun q => hε _ _)
    (fun q => hε _ _) (fun a b b' h1 h2 => hA.before a b b' h1 h2)
  refine ⟨ε, GaussCode.eq_map_of_forall ε e1 (fun c => ?_) e2.symm, hε⟩
  exact hP.sgn_eq_of_left_iff hQ (fun b => hε c b) (hA.left _ _ (hP.cross c))

end PatternCode

end Reidemeister
