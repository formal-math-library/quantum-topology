/-
The faces of G2 webs.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.FewVertices
import Canon.Lemmas.Skein.Spider.G2.Classification
import Canon.Lemmas.Skein.Spider.Shading

/-!
# The faces of G2 webs

A G2 web of single strands without lower ends is drawn in the lower half plane. It is non-elliptic
exactly when each face of the drawing that does not touch the real line has at least six sides.

The sides are counted by the vertices on the boundary of a face. In a grown web the vertices at a
region that reaches the ends are bounded below by the states of the ends beside it.

## Main results

* `Skein.G2.isNonElliptic_iff_six_vertices`: non-elliptic webs and their internal faces.
-/

namespace Skein.G2Layers

open PlanarWebSignature WebDrawing
open G2 (Label)

/-! ### Forks, joins and H-shaped pieces -/

/-- The shadings of a fork. -/
theorem shaded_fork {i : ℕ} {g h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded Piece.touch (fork i) g h n p) :
    Continues i 1 2 g h ∧ n = (h i || h (i + 1) || h (i + 2)).toNat ∧
      (p ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) := by
  simp only [fork, shaded_cons_iff, shaded_nil_iff, Piece.dom, Piece.cod, List.length_nil,
    List.length_cons] at hs
  obtain ⟨g₁, _, _, h₁, ⟨_, _, _, h₂, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩ := hs
  refine ⟨⟨fun j hj => (h₂.1 j (by omega)).trans (h₁.1 j hj), fun j hj => ?_⟩, ?_, ?_⟩
  · exact (h₂.2 (j + 2) (by omega)).trans (h₁.2 (j + 1) (by omega))
  · have e : g₁ (i + 3) = h i :=
      (h₁.2 i le_rfl).trans ((h₂.1 i (by omega)).trans (h₁.1 i le_rfl)).symm
    simp only [Piece.touch, List.length_cons, List.length_nil, Nat.add_zero]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨r, hr, hg⟩
      obtain rfl | hr' : r = 3 ∨ r ≤ 2 := by omega
      · simp [e.symm.trans hg]
      · have hg := (h₂.1 (i + r) (by omega)).trans hg
        interval_cases r <;> simp_all
    · intro h
      simp only [Bool.or_eq_true] at h
      rcases h with (h | h) | h
      exacts [⟨0, by omega, (h₂.1 _ (by omega)).symm.trans h⟩,
        ⟨1, by omega, (h₂.1 _ (by omega)).symm.trans h⟩,
        ⟨2, by omega, (h₂.1 _ (by omega)).symm.trans h⟩]
  · rw [e₃, e₂, e₁]
    refine ⟨?_, Or.imp_right .inr⟩
    rintro (a | ⟨r, hr⟩ | a)
    · exact .inl a
    · rcases le_or_gt r (i + 2) with hj | hj
      · exact .inr ⟨r, (h₂.1 r hj).trans hr⟩
      · exact .inl ⟨r - 3, (h₁.2 (r - 3) (by omega)).symm.trans
          (by rwa [Nat.sub_add_cancel (by omega)])⟩
    · exact .inr a

/-- The shadings of an arc. -/
theorem shaded_cup {i : ℕ} {g h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded (S := G2.singleSignature) Piece.touch [(i, .cup ())] g h n p) :
    Continues i 0 2 g h ∧ n = 0 ∧ (p ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) := by
  simp only [shaded_cons_iff, shaded_nil_iff] at hs
  obtain ⟨_, _, _, h₁, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩ := hs
  exact ⟨h₁, rfl, by rw [e₂, e₁]⟩

/-- The shadings of an H-shaped piece. -/
theorem shaded_hPiece {i : ℕ} {g h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded Piece.touch (hPiece i) g h n p) :
    Continues i 2 2 g h ∧
      n = (h i || h (i + 1) || g (i + 1)).toNat + (h (i + 1) || h (i + 2) || g (i + 1)).toNat ∧
        (p ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) := by
  simp only [hPiece, join, shaded_append_iff] at hs
  obtain ⟨m, _, _, _, _, s₀, ⟨m', _, _, _, _, s₁, h₂, rfl, e₁⟩, rfl, e₂⟩ := hs
  obtain ⟨h₀, rfl, e₃⟩ := shaded_fork s₀
  obtain ⟨h₁, rfl, e₄⟩ := shaded_fork s₁
  simp only [shaded_cons_iff, shaded_nil_iff, Piece.dom, Piece.cod, List.length_nil,
    List.length_cons] at h₂
  obtain ⟨_, _, _, h₂, ⟨rfl, rfl, e₅⟩, rfl, e₆⟩ := h₂
  have em : ∀ j, i + 1 ≤ j → m (j + 1) = g j := fun j hj => by
    have e := h₀.2 (j - 1) (by omega)
    rwa [show j - 1 + 2 = j + 1 by omega, Nat.sub_add_cancel (by omega)] at e
  have em' : ∀ j, i + 2 ≤ j → m' (j + 1) = m j := fun j hj => by
    have e := h₁.2 (j - 1) (by omega)
    rwa [show j - 1 + 2 = j + 1 by omega, Nat.sub_add_cancel (by omega)] at e
  have eh : ∀ j, i + 2 ≤ j → h j = g j := fun j hj =>
    (h₂.2 j hj).trans ((em' (j + 1) (by omega)).trans (em j (by omega)))
  have e₀ : m i = h i := (h₁.1 i (by omega)).symm.trans (h₂.1 i (by omega)).symm
  have e₁' : m (i + 1) = h (i + 1) := (h₁.1 _ le_rfl).symm.trans (h₂.1 _ (by omega)).symm
  refine ⟨⟨fun j hj => ?_, fun j hj => eh _ (by omega)⟩, ?_, ?_⟩
  · rw [h₂.1 j (by omega), h₁.1 j (by omega), h₀.1 j hj]
  · have e₂' : m' (i + 2) = h (i + 2) := (h₂.1 _ le_rfl).symm
    have e₃' : m' (i + 1) = h (i + 1) := (h₂.1 _ (by omega)).symm
    have e₄' : m' (i + 3) = g (i + 1) := (em' (i + 2) le_rfl).trans (em (i + 1) le_rfl)
    rw [e₀, e₁', em (i + 1) le_rfl, show i + 1 + 1 = i + 2 from rfl,
      show i + 1 + 2 = i + 3 from rfl, e₂', e₃', e₄']
    rfl
  · have e₇ : (∃ j, m' j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
      rcases le_or_gt r (i + 2) with hj | hj
      · exact .inr ⟨r, (h₂.1 r hj).trans hr⟩
      · obtain rfl | hj : r = i + 3 ∨ i + 4 ≤ r := by omega
        · exact .inl ⟨_, ((em' (i + 2) le_rfl).trans (em (i + 1) le_rfl)).symm.trans hr⟩
        · exact .inr ⟨r - 2, (h₂.2 (r - 2) (by omega)).trans
            (by rwa [Nat.sub_add_cancel (by omega)])⟩
    have e₈ : (∃ j, m j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
      rcases le_or_gt r (i + 1) with hj | hj
      · exact e₇ ⟨r, (h₁.1 r hj).trans hr⟩
      · exact .inl ⟨r - 1, (em (r - 1) (by omega)).symm.trans
          (by rwa [Nat.sub_add_cancel (by omega)])⟩
    rw [e₂, e₁, e₃, e₄, e₆, e₅]
    constructor
    · rintro ((a | a) | (a | a) | a | a)
      exacts [.inl a, e₈ a, e₈ a, e₇ a, e₇ a, .inr a]
    · rintro (a | a)
      exacts [.inl (.inl a), .inr (.inr (.inr a))]

/-! ### Grown webs -/

/-- The part of an end with the state `e` in a lower bound for twice the number of vertices, when
the gaps beside the end have the colours `x` and `y`. -/
def share : Bool → Bool → Label → ℤ
  | false, false, _ => 0
  | false, true, e => ![0, 1, 2, 2, 3, 4, 5] e - 5
  | true, false, e => - ![0, 1, 2, 3, 3, 4, 5] e
  | true, true, _ => -3

/-- A lower bound, less ten, for twice the number of vertices at shaded regions below the path `π`,
when the gaps between its ends have the colours `h`. -/
def shares : List Label → (ℕ → Bool) → ℤ
  | [], _ => 0
  | e :: π, h => share (h 0) (h 1) e + shares π fun j => h (j + 1)

/-- An arc. -/
theorem share_cup : ∀ e f : Label, pre e f = some [] → ∀ x y : Bool,
    share x y e + share y x f ≤ 0 ∧ 10 + (share false true e + share true false f) ≤ 0 := by
  decide

/-- A fork. -/
theorem share_fork : ∀ e f b : Label, pre e f = some [b] → ∀ x y z : Bool,
    share x y e + share y z f ≤ share x z b + 2 * ((x || y || z).toNat : ℤ) ∧
      10 + (share false true e + share true false f) ≤ 2 := by
  decide

/-- An H-shaped piece. -/
theorem share_hPiece : ∀ e f b c : Label, pre e f = some [b, c] → ∀ x y z w : Bool,
    share x y e + share y z f ≤ share x w b + share w z c +
      2 * (((x || y || w).toNat + (y || z || w).toNat : ℕ) : ℤ) ∧
      10 + (share false true e + share true false f) ≤ 4 ∧
        -3 ≤ share false true b + share true false c := by
  decide

/-- The parts of two paths side by side. -/
theorem shares_append (a b : List Label) (h : ℕ → Bool) :
    shares (a ++ b) h = shares a h + shares b fun j => h (a.length + j) := by
  induction a generalizing h with
  | nil => simp [shares]
  | cons e a ih =>
    rw [List.cons_append, shares, shares, ih, add_assoc]
    simp [Nat.add_right_comm]

/-- Only the gaps between the ends matter. -/
theorem shares_congr {a : List Label} {h h' : ℕ → Bool} (H : ∀ j ≤ a.length, h j = h' j) :
    shares a h = shares a h' := by
  induction a generalizing h h' with
  | nil => rfl
  | cons e a ih =>
    rw [shares, shares, ih fun j hj => H (j + 1) (by simpa using hj), H 0 (by simp), H 1 (by simp)]

/-- Nothing is shaded. -/
theorem shares_false (a : List Label) : shares a (fun _ => false) = 0 := by
  induction a with
  | nil => rfl
  | cons e a ih => simp [shares, share, ih]

/-- The shadings of a reduction of a pair, read upwards. -/
theorem shaded_piece {e f : Label} {l : List Label} (hl : pre e f = some l) {i : ℕ}
    {g h : ℕ → Bool} {n : ℕ} {q : Prop}
    (hs : Shaded Piece.touch (shift i (piece l.length)) g h n q) :
    Continues i l.length 2 g h ∧ (q ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) ∧
      shares [e, f] (fun j => h (i + j)) ≤ shares l (fun j => g (i + j)) + 2 * n ∧
      ((∀ j, g j = false) → h (i + 1) = true →
        10 + shares [e, f] (fun j => h (i + j)) ≤ 2 * n) ∧
      ((∀ j, h j = false) → g (i + 1) = true → l.length = 2 →
        n = 2 ∧ -3 ≤ shares l fun j => g (i + j)) := by
  match l, length_pre hl with
  | [], _ =>
    obtain ⟨hc, rfl, hq⟩ := shaded_cup hs
    have h₀ := hc.1 i le_rfl
    have h₂ := hc.2 i le_rfl
    have key := share_cup e f hl
    refine ⟨hc, hq, ?_, fun hg hh => ?_, fun _ _ hl => by simp at hl⟩
    · have := (key (g i) (h (i + 1))).1
      simpa [shares, h₀, h₂] using this
    · have := (key false false).2
      simpa [shares, h₀, h₂, hg, hh] using this
  | [b], _ =>
    rw [show shift i (piece [b].length) = fork i from shift_fork i 0] at hs
    obtain ⟨hc, rfl, hq⟩ := shaded_fork hs
    have h₀ := hc.1 i le_rfl
    have h₂ := hc.2 i le_rfl
    have key := share_fork e f b hl
    refine ⟨hc, hq, ?_, fun hg hh => ?_, fun _ _ hl => by simp at hl⟩
    · have := (key (h i) (h (i + 1)) (h (i + 2))).1
      simpa [shares, ← h₀, ← h₂] using this
    · have := (key false false false).2
      simpa [shares, h₀, h₂, hg, hh] using this
  | [b, c], _ =>
    rw [show shift i (piece [b, c].length) = hPiece i from shift_hPiece i 0] at hs
    obtain ⟨hc, rfl, hq⟩ := shaded_hPiece hs
    have h₀ := hc.1 i le_rfl
    have h₂ := hc.2 i le_rfl
    have key := share_hPiece e f b c hl
    refine ⟨hc, hq, ?_, fun hg hh => ?_, fun hh hg _ => ?_⟩
    · have := (key (h i) (h (i + 1)) (h (i + 2)) (g (i + 1))).1
      simpa [shares, ← h₀, ← h₂] using this
    · have := (key false false false false).2.1
      simpa [shares, h₀, h₂, hg, hh] using this
    · have := (key false false false false).2.2
      refine ⟨by simp [hh, hg], ?_⟩
      simpa [shares, ← h₀, ← h₂, hh, hg] using this

/-- The shadings of a grown web: those which reach the ends have many vertices, and all others have
at least six. -/
theorem Grow.shaded {π : List Label} {l : List Layer} (hg : Grow π l) {h : ℕ → Bool} {n : ℕ}
    {p : Prop} (hs : Shaded Piece.touch l (fun _ => false) h n p) :
    h 0 = false ∧ (∀ j, π.length ≤ j → h j = false) ∧
      ((∃ j, h j = true) → 10 + shares π h ≤ 2 * n) ∧ ((∀ j, h j = false) → p → 6 ≤ n) := by
  induction hg generalizing h n p with
  | nil =>
    obtain ⟨rfl, rfl, e⟩ := shaded_nil_iff.1 hs
    simp [e]
  | step hg hst ih =>
    obtain ⟨m, n₁, n₂, p₁, p₂, hs₁, hs₂, rfl, hp⟩ := shaded_append_iff.1 hs
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hs₁
    obtain ⟨u, v, hl⟩ := hst
    rename_i e f l
    obtain ⟨c, hq, hd, hnew, hold⟩ := shaded_piece hl hs₂
    simp only [List.length_append] at i₂ ⊢
    have hu : ∀ j ≤ u.length, h j = m j := c.1
    have hv : (fun j => h ((u ++ [e, f]).length + j)) = fun j => m ((u ++ l).length + j) :=
      funext fun j => by
        have e := c.2 (u.length + j) (by omega)
        simpa [Nat.add_right_comm] using e
    have hdrop : shares (u ++ [e, f] ++ v) h = shares (u ++ l ++ v) m +
        (shares [e, f] (fun j => h (u.length + j)) - shares l fun j => m (u.length + j)) := by
      rw [shares_append, shares_append, shares_append, shares_append, hv, shares_congr hu]
      ring
    have hlen : ∀ j, u.length + [e, f].length + v.length ≤ j → h j = false := fun j hj => by
      simp only [List.length_cons, List.length_nil] at hj
      have e := c.2 (j - 2) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      exact e.trans (i₂ _ (by omega))
    refine ⟨(c.1 0 (by omega)).trans i₁, hlen, fun hh => ?_, fun hh hp' => ?_⟩
    · by_cases hm : ∃ j, m j = true
      · have := i₃ hm
        push_cast
        omega
      · have hm' : ∀ j, m j = false := fun j => by simpa using fun h => hm ⟨j, h⟩
        have h₁ : h (u.length + 1) = true := by
          obtain ⟨j, hj⟩ := hh
          rcases lt_trichotomy j (u.length + 1) with hi | rfl | hi
          · exact absurd (hj.symm.trans ((c.1 j (by omega)).trans (hm' j))) (by simp)
          · exact hj
          · have e := c.2 (j - 2) (by omega)
            rw [Nat.sub_add_cancel (by omega), hj, hm'] at e
            exact absurd e (by simp)
        have := hnew hm' h₁
        obtain rfl : m = fun _ => false := funext hm'
        simp only [shares_false] at hdrop
        push_cast
        omega
    · by_cases hm : ∃ j, m j = true
      · have h₁ := i₃ hm
        have hm₁ : m (u.length + 1) = true ∧ l.length = 2 := by
          obtain ⟨j, hj⟩ := hm
          have hj' : u.length < j := not_le.1 fun hi =>
            absurd (hj.symm.trans ((c.1 j hi).symm.trans (hh j))) (by simp)
          have hj₂ : j < u.length + l.length := not_le.1 fun hi => by
            have e := c.2 (j - l.length) (by omega)
            rw [Nat.sub_add_cancel (by omega), hj, hh] at e
            exact absurd e (by simp)
          have := length_pre hl
          obtain rfl : j = u.length + 1 := by omega
          exact ⟨hj, by omega⟩
        obtain ⟨rfl, h₂⟩ := hold hh hm₁.1 hm₁.2
        obtain rfl : h = fun _ => false := funext hh
        simp only [shares_false] at hdrop
        omega
      · have hm' : ∀ j, m j = false := fun j => by simpa using fun h => hm ⟨j, h⟩
        have := i₄ hm' (by simpa [hq, hm', hh] using hp.1 hp')
        omega

/-! ### Elliptic pictures -/

/-- An elliptic picture has a shaded region with at most five vertices. -/
theorem exists_shaded_of_elliptic {s t : List G2.singleSignature.Colour}
    {w : G2.singleSignature.Web s t} (hw : G2.Elliptic w) :
    ∃ n < 6, Shaded Piece.touch (slicesOf w.1) (fun _ => false) (fun _ => false) n True := by
  cases hw with
  | loop => exact exists_shaded_of_shadedGaps [[], [1]] (by decide)
  | monogon => exact exists_shaded_of_shadedGaps [[], [1]] (by decide)
  | bigon => exact exists_shaded_of_shadedGaps [[], [3], [1], [1, 3], [1]] (by decide)
  | polygon m =>
    refine exists_shaded_of_shadedGaps ([[], [2], [2, 4], [2]] ++
      (List.range (m + 1)).flatMap fun i => [[i + 2, i + 5], [i + 3]]) ?_
    revert m
    decide

end Skein.G2Layers

namespace Skein.G2

open PlanarWebSignature G2Layers

/-- **Non-elliptic G2 webs and their faces.** A web of single strands is non-elliptic exactly when
each internal face of its drawing, which is a component of the half plane without the drawing that
does not touch the real line, has at least six sides, that is, vertices on its boundary. -/
theorem isNonElliptic_iff_six_vertices {s : List singleSignature.Colour}
    (d : singleSignature.Web [] s) : IsNonElliptic (Quot.mk _ d) ↔
      ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing d.1,
        Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) {z | z.im = 0} →
          6 ≤ (nodes d.1 ∩
            closure (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p)).encard := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (forall_shaded_iff d 6)
  · obtain ⟨k, rfl⟩ : ∃ k, s = strands k := ⟨_, eq_strands s⟩
    obtain ⟨π, g, hg, -, hi⟩ := exists_grow_iso_of_isNonElliptic h
    exact fun n p hs => (hg.shaded (hi.shaded_iff.1 hs)).2.2.2 fun _ => rfl
  · by_contra hd
    obtain ⟨s', t', w, hw, hc⟩ := FurtherTheory.G2Spider.exists_elliptic hd
    obtain ⟨n, hn, hs⟩ := exists_shaded_of_elliptic hw
    exact absurd (h n _ (hs.of_contains hc) trivial) (by omega)

end Skein.G2
