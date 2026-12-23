/-
Isotopies of lists of slices lift to planar webs.
-/
import Canon.Lemmas.Planar.Slices.Rotate
import Canon.Lemmas.WebCategory.Slices

/-!
# Webs over lists of slices

Forgetting the colours of a planar web leaves a list of slices: a cup becomes a minimum, a cap a
maximum, and a vertex, or a cup that is marked, a disc with a name. An isotopy of lists of slices
lifts to the webs over them, and when no strand is closed there is only one web with given upper
ends over a list of slices.

## Main definitions

* `Skein.PlanarWebSignature.Piece.turn`: a piece read from its next end.
* `Skein.PlanarWebSignature.IsOver`: a web lies over a list of slices.

## Main results

* `Skein.PlanarWebSignature.exists_isotopic_of_isoIn`: isotopies lift.
* `Skein.PlanarWebSignature.exists_isotopic_rotate`: turned discs are pieces read from other ends.
* `Skein.PlanarWebSignature.eq_of_isOver`: webs without closed strands are determined.
-/

open ShadedPlanar PlanarSlices

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {κ : Type}

/-- The piece read from its next end: the first end is led to the right side. -/
def Piece.turn : S.Piece → S.Piece
  | .cup c => .cup (S.dual c)
  | .cap c => .cap (S.dual c)
  | .vertex v => .vertex (S.turn v)

/-- The ends of a piece that is read from its next end. -/
theorem Piece.cod_turn (y : S.Piece) : y.turn.cod = y.cod.rotate 1 := by
  cases y with
  | cup c => exact congrArg (fun e => [S.dual c, e]) (S.dual_dual c)
  | cap c => rfl
  | vertex v => exact S.legs_turn v

/-- A piece without lower ends has none when it is read from its next end. -/
theorem Piece.dom_turn {y : S.Piece} (hy : y.dom = []) : y.turn.dom = [] := by
  cases y with
  | cap c => exact absurd hy (List.cons_ne_nil _ _)
  | _ => rfl

/-- A vertex read from a later end is a turned vertex. -/
theorem Piece.turn_iterate_vertex (n : ℕ) (v : S.Vertex) :
    turn^[n] (vertex v) = vertex (S.turn^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ih (S.turn v)

/-- A full turn gives back the piece. -/
theorem Piece.turn_iterate {y : S.Piece} (hy : y.dom = []) : turn^[y.cod.length] y = y := by
  cases y with
  | cup c => exact congrArg cup (S.dual_dual c)
  | cap c => exact absurd hy (List.cons_ne_nil _ _)
  | vertex v => exact (turn_iterate_vertex _ v).trans (congrArg vertex (S.turn_iterate v))

/-- The slice `g` stands for the piece `y`: a minimum for a cup, a maximum for a cap, and the disc
`i` for the piece `P i`. -/
def Holds (P : κ → S.Piece) : ShadedPlanar.Slice κ → S.Piece → Prop
  | .min _, y => ∃ c, y = .cup c
  | .max _, y => ∃ c, y = .cap c
  | .disc _ i, y => y = P i

/-- The slices `a` of a web lie over the slices `X`, whose discs stand for the pieces `P`. -/
def IsOver (P : κ → S.Piece) (X : List (ShadedPlanar.Slice κ)) (a : List S.Slice) : Prop :=
  List.Forall₂ (fun g x => x.1 = g.pos ∧ Holds P g x.2) X a

variable {P : κ → S.Piece} {X Y u v l l' : List (ShadedPlanar.Slice κ)} {a b : List S.Slice}
  {w t : List S.Colour} {g : ShadedPlanar.Slice κ} {y : S.Piece}

/-- The position of a slice does not matter for its piece. -/
@[simp]
theorem holds_setPos {q : ℕ} : Holds P (g.setPos q) y ↔ Holds P g y := by
  cases g <;> rfl

/-- The upper ends of a piece are the strands that leave its slice. -/
theorem Holds.length_cod (h : Holds P g y) :
    g.legs (fun i => (P i).cod.length) = y.cod.length := by
  cases g with
  | min p => obtain ⟨c, rfl⟩ := h; rfl
  | max p => obtain ⟨c, rfl⟩ := h; rfl
  | disc p i => exact (h : y = P i) ▸ rfl

/-- The lower ends of a piece are the strands that enter its slice. -/
theorem Holds.length_dom (hP : ∀ i, (P i).dom = []) (h : Holds P g y) :
    g.inp = y.dom.length := by
  cases g with
  | min p => obtain ⟨c, rfl⟩ := h; rfl
  | max p => obtain ⟨c, rfl⟩ := h; rfl
  | disc p i => rw [(h : y = P i), hP]; rfl

/-- Only the empty web lies over the empty list. -/
@[simp]
theorem isOver_nil : IsOver P [] a ↔ a = [] :=
  List.forall₂_nil_left_iff

/-- A web over a list of slices starts with a piece for the first slice. -/
@[simp]
theorem isOver_cons : IsOver P (g :: X) a ↔
    ∃ y b, a = (g.pos, y) :: b ∧ Holds P g y ∧ IsOver P X b := by
  constructor
  · rintro (- | ⟨⟨h₁, h₂⟩, h₃⟩)
    exact ⟨_, _, congrArg₂ _ (Prod.ext h₁ rfl) rfl, h₂, h₃⟩
  · rintro ⟨y, b, rfl, h₁, h₂⟩
    exact .cons ⟨rfl, h₁⟩ h₂

/-- A web over two joined lists consists of a web over each. -/
theorem isOver_append : IsOver P (X ++ Y) a ↔
    ∃ b c, a = b ++ c ∧ IsOver P X b ∧ IsOver P Y c := by
  induction X generalizing a with
  | nil => simp
  | cons g X ih =>
    simp only [List.cons_append, isOver_cons, ih]
    constructor
    · rintro ⟨y, _, rfl, h, b, c, rfl, h₁, h₂⟩
      exact ⟨_ :: b, c, rfl, ⟨y, b, rfl, h, h₁⟩, h₂⟩
    · rintro ⟨_, c, rfl, ⟨y, b, rfl, h, h₁⟩, h₂⟩
      exact ⟨y, b ++ c, rfl, h, b, c, rfl, h₁, h₂⟩

/-- Two words with a common beginning. -/
theorem exists_of_append_eq {p q p' q' : List S.Colour} (h : p ++ q = p' ++ q')
    (hp : p.length ≤ p'.length) : ∃ e, p' = p ++ e ∧ q = e ++ q' := by
  obtain ⟨e, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append p q)
    (h ▸ List.prefix_append p' q') hp
  exact ⟨e, rfl, List.append_cancel_left (h.trans (List.append_assoc ..))⟩

/-- The letters of a word that is cut into three parts. -/
theorem getElem?_parts (p r q : List S.Colour) :
    (∀ k < p.length, (p ++ r ++ q)[k]? = p[k]?) ∧
      (∀ k < r.length, (p ++ r ++ q)[p.length + k]? = r[k]?) ∧
      ∀ k, (p ++ r ++ q)[p.length + k + r.length]? = q[k]? := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k => ?_⟩
  · rw [List.append_assoc, List.getElem?_append_left hk]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hk]
  · rw [List.getElem?_append_right (by simp)]
    congr 1
    simp
    omega

variable [DecidableEq S.Colour]

/-- The word above a slice and further slices. -/
theorem runs_cons_iff {i : ℕ} : run w ((i, y) :: a) = some t ↔
    ∃ p q, p.length = i ∧ w = p ++ y.dom ++ q ∧ run (p ++ y.cod ++ q) a = some t := by
  constructor
  · intro h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, q, hp, rfl, rfl⟩ := exists_of_step hm
    exact ⟨p, q, hp, rfl, h⟩
  · rintro ⟨p, q, rfl, rfl, h⟩
    rw [runs_cons, step_append]
    exact h

/-- The word above two lists of slices. -/
theorem runs_append_iff : run w (a ++ b) = some t ↔ ∃ m, run w a = some m ∧ run m b = some t := by
  rw [runs_append, Option.bind_eq_some_iff]

/-- The slices of a web fit as their shapes do. -/
theorem IsOver.runs (hP : ∀ i, (P i).dom = []) (h : IsOver P X a) (hw : run w a = some t) :
    Runs (fun i => (P i).cod.length) w.length X t.length := by
  induction h generalizing w with
  | nil => obtain rfl := Option.some.inj hw; rfl
  | @cons g x X a h _ ih =>
    obtain ⟨i, y⟩ := x
    obtain ⟨rfl, h⟩ := h
    obtain ⟨p, q, hp, rfl, hw'⟩ := runs_cons_iff.1 hw
    refine ⟨?_, ?_⟩
    · rw [← hp, h.length_dom hP]
      simp
    · convert ih hw' using 1
      rw [h.length_dom hP, h.length_cod]
      simp only [List.length_append]
      omega

/-! ### Moves -/

/-- A cup and a cap in a zigzag. -/
theorem iso_of_zigzag (h : Zigzag l) (ha : IsOver P l a) (hw : run w a = some t) :
    SliceIso w a [] := by
  obtain ⟨n, rfl | rfl⟩ := h
  all_goals
    simp only [isOver_cons, isOver_nil] at ha
    obtain ⟨_, _, rfl, ⟨c, rfl⟩, _, _, rfl, ⟨c', rfl⟩, rfl⟩ := ha
    obtain ⟨p, q, hp, rfl, hw'⟩ := runs_cons_iff.1 hw
    obtain ⟨p', q', hp', e, -⟩ := runs_cons_iff.1 hw'
    simp only [Slice.pos, Piece.dom, Piece.cod] at hp hp' e
  · obtain ⟨rfl, e⟩ := List.append_inj
      (show (p ++ [c]) ++ S.dual c :: q = p' ++ c' :: S.dual c' :: q' by simpa using e)
      (by simp [hp, hp'])
    obtain ⟨rfl, rfl⟩ : S.dual c = c' ∧ q = S.dual c' :: q' := by simpa using e
    simpa [slicesOf, shift, Piece.dom, S.dual_dual, hp, Slice.pos] using
      (SliceMove.mk p q' (.zigzagLeft c)).iso
  · obtain ⟨rfl, e⟩ := List.append_inj
      (show p ++ c :: S.dual c :: q = (p' ++ [c']) ++ S.dual c' :: q' by simpa using e)
      (by simp [hp, hp'])
    obtain ⟨rfl, rfl, rfl⟩ : c = S.dual c' ∧ S.dual c :: q = q' := by simpa using e
    simpa [slicesOf, shift, Piece.dom, S.dual_dual, hp', Slice.pos] using
      (SliceMove.mk p' q (.zigzagRight c')).iso

/-- A strand can be bent into a zigzag. -/
theorem exists_iso_zigzag (P : κ → S.Piece) {ν : κ → ℕ} {n : ℕ} (h : Zigzag l)
    (hl : Runs ν w.length l n) : ∃ a, IsOver P l a ∧ SliceIso w a [] := by
  obtain ⟨n, rfl | rfl⟩ := h
  · have h₁ : n + 1 + 2 ≤ w.length + 2 := hl.2.1
    obtain ⟨p, c, q, rfl, hp⟩ : ∃ p c q, w = p ++ [c] ++ q ∧ p.length = n :=
      ⟨w.take n, w[n], w.drop (n + 1), by simp, by simp; omega⟩
    refine ⟨[(n, .cup c), (n + 1, .cap (S.dual c))], by simp [Slice.pos, Holds], ?_⟩
    simpa [slicesOf, shift, hp] using (SliceMove.mk p q (.zigzagLeft c)).iso
  · have h₁ : n + 1 + 0 ≤ w.length := hl.1
    obtain ⟨p, c, q, rfl, hp⟩ : ∃ p c q, w = p ++ [c] ++ q ∧ p.length = n :=
      ⟨w.take n, w[n], w.drop (n + 1), by simp, by simp; omega⟩
    refine ⟨[(n + 1, .cup (S.dual c)), (n, .cap c)], by simp [Slice.pos, Holds], ?_⟩
    simpa [slicesOf, shift, hp] using (SliceMove.mk p q (.zigzagRight c)).iso

/-- Two slices exchange their heights, the left one being the lower one before. -/
theorem exists_iso_of_exchange (hP : ∀ i, (P i).dom = [])
    (h : Exchange (fun i => (P i).cod.length) l l') (ha : IsOver P l a) (hw : run w a = some t) :
    ∃ b, IsOver P l' b ∧ SliceIso w a b := by
  obtain ⟨g, k, d, rfl, rfl⟩ := h
  simp only [isOver_cons, isOver_nil, holds_setPos, pos_setPos] at ha ⊢
  obtain ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := ha
  refine ⟨_, ⟨y, _, rfl, hy, x, _, rfl, hx, rfl⟩, ?_⟩
  obtain ⟨p, q, hp, rfl, hw'⟩ := runs_cons_iff.1 hw
  obtain ⟨p', q', hp', e, -⟩ := runs_cons_iff.1 hw'
  rw [hx.length_cod] at hp' ⊢
  rw [hx.length_dom hP]
  rw [List.append_assoc p'] at e
  obtain ⟨m, rfl, rfl⟩ := exists_of_append_eq e (by simp; omega)
  obtain rfl : m.length = d := by simp at hp'; omega
  simpa [hp] using SliceIso.exchange p x m y q'

/-- Two slices exchange their heights, the right one being the lower one before. -/
theorem exists_iso_of_exchange' (hP : ∀ i, (P i).dom = [])
    (h : Exchange (fun i => (P i).cod.length) l' l) (ha : IsOver P l a) (hw : run w a = some t) :
    ∃ b, IsOver P l' b ∧ SliceIso w a b := by
  obtain ⟨g, k, d, rfl, rfl⟩ := h
  simp only [isOver_cons, isOver_nil, holds_setPos, pos_setPos] at ha ⊢
  obtain ⟨y, _, rfl, hy, x, _, rfl, hx, rfl⟩ := ha
  refine ⟨_, ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩, ?_⟩
  obtain ⟨p', q', hp', rfl, hw'⟩ := runs_cons_iff.1 hw
  obtain ⟨p, q, hp, e, -⟩ := runs_cons_iff.1 hw'
  rw [hx.length_dom hP] at hp' ⊢
  rw [hx.length_cod]
  rw [List.append_assoc p'] at e
  obtain ⟨m, rfl, -⟩ := exists_of_append_eq e.symm (by simp; omega)
  obtain rfl : m.length = d := by simp at hp'; omega
  simpa [hp] using (SliceIso.exchange p x m y q').symm

/-- A piece whose first end is led around it is the piece read from its next end. -/
theorem iso_turn {p q r : List S.Colour} {c : S.Colour} (hy : y.dom = []) (hc : y.cod = c :: r) :
    SliceIso (p ++ q) [(p.length, .cup (S.dual c)), (p.length + 1, y), (p.length, .cap (S.dual c))]
      [(p.length, y.turn)] := by
  cases y with
  | cup c' =>
    obtain ⟨rfl, rfl⟩ : c' = c ∧ [S.dual c'] = r := by simpa [Piece.cod] using hc
    have h₁ : run (p ++ q) [(p.length, Piece.cup (S.dual c'))] =
        some (p ++ [S.dual c'] ++ c' :: q) :=
      runs_cons_iff.2 ⟨p, q, rfl, by simp [Piece.dom], by simp [Piece.cod, S.dual_dual]⟩
    simpa [slicesOf, shift, S.dual_dual, Piece.turn] using
      SliceIso.move _ [] h₁ (SliceMove.mk p (c' :: q) (.zigzagRight (S.dual c')))
  | cap c' => simp [Piece.dom] at hy
  | vertex v =>
    simpa [slicesOf, shift, Piece.turn] using (SliceMove.mk p q (.turn v c r hc)).iso

/-- The first ends of a piece are led around it by nested cups and caps. -/
theorem iso_turned {n k : ℕ} (hy : y.dom = []) (hk : k ≤ y.cod.length) (ha : IsOver P (mins n k) a)
    (hb : IsOver P (maxes n k) b) (hw : run w (a ++ (n + k, y) :: b) = some t) :
    SliceIso w (a ++ (n + k, y) :: b) [(n, Piece.turn^[k] y)] := by
  induction k generalizing y a b with
  | zero =>
    obtain rfl := isOver_nil.1 ha
    obtain rfl := isOver_nil.1 hb
    exact .refl _ _
  | succ k ih =>
    rw [mins_succ, isOver_append] at ha
    rw [maxes_succ, isOver_cons] at hb
    obtain ⟨a, a', rfl, ha, ha'⟩ := ha
    simp only [isOver_cons, isOver_nil] at ha'
    obtain ⟨_, _, rfl, ⟨e, rfl⟩, rfl⟩ := ha'
    obtain ⟨_, b, rfl, ⟨e', rfl⟩, hb⟩ := hb
    obtain ⟨c, r, hc⟩ := List.exists_cons_of_length_pos (show 0 < y.cod.length by omega)
    simp only [Slice.pos, List.append_assoc, List.cons_append, List.nil_append,
      ← Nat.add_assoc] at hw ⊢
    obtain ⟨m, h₁, h₂⟩ := runs_append_iff.1 hw
    obtain ⟨p, q, hp, rfl, h₃⟩ := runs_cons_iff.1 h₂
    obtain ⟨p', q', hp', h₄, h₅⟩ := runs_cons_iff.1 h₃
    obtain ⟨p'', q'', hp'', h₆, h₇⟩ := runs_cons_iff.1 h₅
    replace h₁ : run w a = some (p ++ q) := by simpa [Piece.dom] using h₁
    rw [hy] at h₄
    rw [hc] at h₆
    obtain ⟨rfl, rfl⟩ := List.append_inj
      (show (p ++ [e]) ++ S.dual e :: q = p' ++ q' by simpa [Piece.cod] using h₄)
      (by simp [hp, hp'])
    obtain ⟨rfl, h₈⟩ := List.append_inj
      (show p ++ e :: c :: (r ++ S.dual e :: q) = p'' ++ e' :: S.dual e' :: q'' by
        simpa [Piece.dom] using h₆) (by simp [hp, hp''])
    obtain ⟨rfl, rfl, -⟩ : e = e' ∧ c = S.dual e' ∧ r ++ S.dual e :: q = q'' := by simpa using h₈
    have h₉ := ((iso_turn (p := p) (q := q) hy hc).append_right b).append_left h₁
    simp only [hp, S.dual_dual, List.cons_append, List.nil_append] at h₉
    exact h₉.trans (ih (Piece.dom_turn hy) (by rw [Piece.cod_turn, List.length_rotate]; omega) ha hb
      (h₉.runs_eq.symm.trans hw))

/-- The first ends of a piece can be led around it by nested cups and caps. -/
theorem exists_iso_turned (P : κ → S.Piece) {n k : ℕ} (hn : n ≤ w.length) (hy : y.dom = [])
    (hk : k ≤ y.cod.length) : ∃ a b, IsOver P (mins n k) a ∧ IsOver P (maxes n k) b ∧
      SliceIso w (a ++ (n + k, y) :: b) [(n, Piece.turn^[k] y)] := by
  induction k generalizing y with
  | zero => exact ⟨[], [], isOver_nil.2 rfl, isOver_nil.2 rfl, .refl _ _⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, h⟩ := ih (Piece.dom_turn hy)
      (by rw [Piece.cod_turn, List.length_rotate]; omega)
    obtain ⟨c, r, hc⟩ := List.exists_cons_of_length_pos (show 0 < y.cod.length by omega)
    refine ⟨a ++ [(n + k, .cup (S.dual c))], (n + k, .cap (S.dual c)) :: b, ?_, ?_, ?_⟩
    · rw [mins_succ, isOver_append]
      exact ⟨_, _, rfl, ha, by simp [Slice.pos, Holds]⟩
    · rw [maxes_succ, isOver_cons]
      exact ⟨_, _, rfl, ⟨_, rfl⟩, hb⟩
    · have h₀ : (Piece.turn^[k] y.turn).dom = [] :=
        Function.Iterate.rec (fun z : S.Piece => z.dom = []) (Piece.dom_turn hy)
          (fun _ => Piece.dom_turn) k
      replace h₀ := runs_cons_iff.2 ⟨w.take n, w.drop n, List.length_take_of_le hn,
        (by rw [h₀]; simp : w = _ ++ (Piece.turn^[k] y.turn).dom ++ _), runs_nil _⟩
      obtain ⟨m, h₁, h₂⟩ := runs_append_iff.1 (h.runs_eq.trans h₀)
      obtain ⟨p, q, hp, rfl, h₃⟩ := runs_cons_iff.1 h₂
      rw [Piece.dom_turn hy, List.append_nil] at h₁
      have h₉ := ((iso_turn (p := p) (q := q) hy hc).append_right b).append_left h₁
      simp only [hp, List.cons_append, List.nil_append] at h₉
      simp only [List.append_assoc, List.cons_append, List.nil_append, ← Nat.add_assoc]
      exact h₉.trans h

/-- A change of some slices lifts to the webs over a longer list. -/
theorem exists_iso_context (hP : ∀ i, (P i).dom = [])
    (key : ∀ {m a t}, Runs (fun i => (P i).cod.length) m.length l' t → IsOver P l a →
      (run m a).isSome → ∃ b, IsOver P l' b ∧ SliceIso m a b) {n : ℕ}
    (hY : Runs (fun i => (P i).cod.length) w.length (u ++ l' ++ v) n)
    (ha : IsOver P (u ++ l ++ v) a) (hw : (run w a).isSome) :
    ∃ b, IsOver P (u ++ l' ++ v) b ∧ SliceIso w a b := by
  obtain ⟨t, hw⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨_, c, rfl, ha, hc⟩ := isOver_append.1 ha
  obtain ⟨a, b, rfl, ha, hb⟩ := isOver_append.1 ha
  obtain ⟨_, hw, -⟩ := runs_append_iff.1 hw
  obtain ⟨m, h₁, h₂⟩ := runs_append_iff.1 hw
  obtain ⟨_, hY, -⟩ := hY.of_append
  obtain ⟨_, h₃, h₄⟩ := hY.of_append
  obtain ⟨b', hb', h₅⟩ := key ((ha.runs hP h₁).eq h₃ ▸ h₄) hb (h₂ ▸ rfl)
  exact ⟨a ++ b' ++ c, isOver_append.2 ⟨_, _, rfl, isOver_append.2 ⟨_, _, rfl, ha, hb'⟩, hc⟩,
    (h₅.append_left h₁).append_right c⟩

/-- A move of the slices lifts to the webs over them. -/
theorem exists_iso_of_step (hP : ∀ i, (P i).dom = [])
    (h : Step (fun i => (P i).cod.length) X Y ∨ Step (fun i => (P i).cod.length) Y X) {n : ℕ}
    (hY : Runs (fun i => (P i).cod.length) w.length Y n) (ha : IsOver P X a)
    (hw : (run w a).isSome) : ∃ b, IsOver P Y b ∧ SliceIso w a b := by
  rcases h with ⟨u, v, l, l', rfl, rfl, h⟩ | ⟨u, v, l', l, rfl, rfl, h⟩
  all_goals
    refine exists_iso_context hP (fun {m a t} hl ha hw => ?_) hY ha hw
    clear hY
    obtain ⟨t, hw⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨h, rfl⟩ | h | ⟨p, i, rfl, rfl⟩ := h
  · exact ⟨[], isOver_nil.2 rfl, iso_of_zigzag h ha hw⟩
  · exact exists_iso_of_exchange hP h ha hw
  · have hp := (ha.runs hP hw).1
    simp only [isOver_cons, isOver_nil] at ha
    obtain ⟨_, _, rfl, rfl, rfl⟩ := ha
    obtain ⟨a, b, ha, hb, h⟩ := exists_iso_turned P hp (hP i) le_rfl
    rw [Piece.turn_iterate (hP i)] at h
    exact ⟨_, isOver_append.2 ⟨_, _, rfl, ha, isOver_cons.2 ⟨_, _, rfl, rfl, hb⟩⟩, h.symm⟩
  · obtain rfl := isOver_nil.1 ha
    obtain ⟨b, hb, h⟩ := exists_iso_zigzag P h hl
    exact ⟨b, hb, h.symm⟩
  · exact exists_iso_of_exchange' hP h ha hw
  · obtain ⟨a, _, rfl, ha', hb⟩ := isOver_append.1 ha
    obtain ⟨_, b, rfl, rfl, hb'⟩ := isOver_cons.1 hb
    have h := iso_turned (hP i) le_rfl ha' hb' hw
    rw [Piece.turn_iterate (hP i)] at h
    exact ⟨_, isOver_cons.2 ⟨_, _, rfl, rfl, isOver_nil.2 rfl⟩, h⟩

/-- An isotopy of the slices lifts to the webs over them. -/
theorem exists_iso_of_isoIn (hP : ∀ i, (P i).dom = []) {n : ℕ}
    (h : IsoIn (fun i => (P i).cod.length) w.length n X Y) :
    (∀ a, IsOver P X a → (run w a).isSome → ∃ b, IsOver P Y b ∧ SliceIso w a b) ∧
      ∀ a, IsOver P Y a → (run w a).isSome → ∃ b, IsOver P X b ∧ SliceIso w a b := by
  induction h with
  | rel X Y h =>
    exact ⟨fun a ha hw => exists_iso_of_step hP (.inl h.2.2) h.2.1 ha hw,
      fun a ha hw => exists_iso_of_step hP (.inr h.2.2) h.1 ha hw⟩
  | refl X => exact ⟨fun a ha _ => ⟨a, ha, .refl _ _⟩, fun a ha _ => ⟨a, ha, .refl _ _⟩⟩
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih₁ ih₂ =>
    constructor
    · intro a ha hw
      obtain ⟨b, hb, h₁⟩ := ih₁.1 a ha hw
      obtain ⟨c, hc, h₂⟩ := ih₂.1 b hb (h₁.runs_eq ▸ hw)
      exact ⟨c, hc, h₁.trans h₂⟩
    · intro a ha hw
      obtain ⟨b, hb, h₁⟩ := ih₂.2 a ha hw
      obtain ⟨c, hc, h₂⟩ := ih₁.2 b hb (h₁.runs_eq ▸ hw)
      exact ⟨c, hc, h₁.trans h₂⟩

/-- The discs of a list of slices are turned, and the pieces are read from other ends. -/
theorem exists_iso_rotate {P' : κ → S.Piece} {ρ : κ → ℕ} (hP' : ∀ i, (P' i).dom = [])
    (hρ : ∀ i, ρ i ≤ (P' i).cod.length) (h : ∀ i, P i = Piece.turn^[ρ i] (P' i))
    (ha : IsOver P X a) (hw : (run w a).isSome) :
    ∃ b, IsOver P' (rotate ρ X) b ∧ SliceIso w a b := by
  induction X generalizing w a with
  | nil => exact ⟨a, isOver_nil.2 (isOver_nil.1 ha), .refl _ _⟩
  | cons g X ih =>
    rw [rotate_cons]
    obtain ⟨y, a, rfl, hy, ha⟩ := isOver_cons.1 ha
    obtain ⟨t, hw⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨p, q, hp, rfl, hw'⟩ := runs_cons_iff.1 hw
    obtain ⟨b, hb, h₁⟩ := ih ha (by rw [hw']; rfl)
    replace h₁ := h₁.append_left (runs_cons_iff.2 ⟨p, q, hp, rfl, runs_nil _⟩)
    suffices key : ∃ c, IsOver P' (rotateSlice ρ g) c ∧
        SliceIso (p ++ y.dom ++ q) [(g.pos, y)] c by
      obtain ⟨c, hc, h₂⟩ := key
      exact ⟨c ++ b, isOver_append.2 ⟨_, _, rfl, hc, hb⟩, h₁.trans (h₂.append_right b)⟩
    cases g with
    | min n => exact ⟨_, isOver_cons.2 ⟨_, _, rfl, hy, isOver_nil.2 rfl⟩, .refl _ _⟩
    | max n => exact ⟨_, isOver_cons.2 ⟨_, _, rfl, hy, isOver_nil.2 rfl⟩, .refl _ _⟩
    | disc n i =>
      obtain rfl : y = Piece.turn^[ρ i] (P' i) := (hy : y = P i).trans (h i)
      change ∃ c, IsOver P' (sh n (turned (ρ i) i)) c ∧ _
      rw [sh_turned]
      obtain ⟨a, b, ha, hb, h⟩ := exists_iso_turned P'
        (w := p ++ (Piece.turn^[ρ i] (P' i)).dom ++ q) (n := n)
        (by rw [List.append_assoc, List.length_append, hp]; exact Nat.le_add_right n _)
        (hP' i) (hρ i)
      exact ⟨_, isOver_append.2 ⟨_, _, rfl, ha, isOver_cons.2 ⟨_, _, rfl, rfl, hb⟩⟩, h.symm⟩

/-! ### Webs without closed strands -/

/-- The strands on which two webs over the same slices differ end at no disc. -/
theorem free_ne {a' : List S.Slice} {w' t' : List S.Colour} (hP : ∀ i, (P i).dom = [])
    (ha : IsOver P X a) (ha' : IsOver P X a') (hw : run w a = some t) (hw' : run w' a' = some t') :
    Free (fun i => (P i).cod.length) X (fun k => w[k]? ≠ w'[k]?) fun k => t[k]? ≠ t'[k]? := by
  induction X generalizing w w' a a' with
  | nil =>
    obtain rfl := isOver_nil.1 ha
    obtain rfl := isOver_nil.1 ha'
    obtain rfl := Option.some.inj hw
    obtain rfl := Option.some.inj hw'
    rfl
  | cons g X ih =>
    obtain ⟨y, a, rfl, hy, ha⟩ := isOver_cons.1 ha
    obtain ⟨y', a', rfl, hy', ha'⟩ := isOver_cons.1 ha'
    obtain ⟨p, q, hp, rfl, h⟩ := runs_cons_iff.1 hw
    obtain ⟨p', q', hp', rfl, h'⟩ := runs_cons_iff.1 hw'
    obtain ⟨l₁, m₁, r₁⟩ := getElem?_parts p y.dom q
    obtain ⟨l₂, m₂, r₂⟩ := getElem?_parts p y.cod q
    obtain ⟨l₃, m₃, r₃⟩ := getElem?_parts p' y'.dom q'
    obtain ⟨l₄, m₄, r₄⟩ := getElem?_parts p' y'.cod q'
    rw [← hy.length_dom hP, hp] at r₁
    rw [← hy.length_cod, hp] at r₂
    rw [← hy'.length_dom hP, hp'] at r₃
    rw [← hy'.length_cod, hp'] at r₄
    refine ⟨_, ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩, ih ha ha' h h'⟩
    · beta_reduce
      rw [l₁ k (by omega), l₂ k (by omega), l₃ k (by omega), l₄ k (by omega)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
      beta_reduce
      rw [r₁, r₂, r₃, r₄]
    · have inj {c c' : S.Colour} : (some c ≠ some c') = (some (S.dual c) ≠ some (S.dual c')) := by
        simp [(show Function.Involutive S.dual from S.dual_dual).injective.eq_iff]
      rw [hp] at m₁ m₂
      rw [hp'] at m₃ m₄
      cases g with
      | min n =>
        obtain ⟨c, rfl⟩ := hy
        obtain ⟨c', rfl⟩ := hy'
        refine (congrArg₂ (· ≠ ·) (m₂ 0 Nat.two_pos) (m₄ 0 Nat.two_pos)).trans (inj.trans
          (congrArg₂ (· ≠ ·) (m₂ 1 Nat.one_lt_two) (m₄ 1 Nat.one_lt_two)).symm)
      | max n =>
        obtain ⟨c, rfl⟩ := hy
        obtain ⟨c', rfl⟩ := hy'
        refine (congrArg₂ (· ≠ ·) (m₁ 0 Nat.two_pos) (m₃ 0 Nat.two_pos)).trans (inj.trans
          (congrArg₂ (· ≠ ·) (m₁ 1 Nat.one_lt_two) (m₃ 1 Nat.one_lt_two)).symm)
      | disc n i =>
        obtain rfl : y = P i := hy
        obtain rfl : y' = P i := hy'
        exact fun k hk => eq_false (not_not.2 ((m₂ k hk).trans (m₄ k hk).symm))

/-- Without closed strands the slices and the upper word determine the web. -/
theorem slices_eq_of_tight {a' : List S.Slice} (hP : ∀ i, (P i).dom = [])
    (hX : Tight (fun i => (P i).cod.length) X) (ha : IsOver P X a) (ha' : IsOver P X a')
    (hw : run w a = some t) (hw' : run w a' = some t) : a = a' := by
  suffices key : ∀ v u e m b b', X = u ++ v → IsOver P u e → run w e = some m → IsOver P v b →
      IsOver P v b' → run m b = some t → run m b' = some t → b = b' from
    key X [] [] w a a' rfl (isOver_nil.2 rfl) (runs_nil w) ha ha' hw hw'
  intro v
  induction v with
  | nil =>
    intro u e m b b' _ _ _ hb hb' _ _
    rw [isOver_nil.1 hb, isOver_nil.1 hb']
  | cons g v ih =>
    intro u e m b b' hu he hm hb hb' h h'
    obtain ⟨y, b, rfl, hy, hv⟩ := isOver_cons.1 hb
    obtain ⟨y', b', rfl, hy', hv'⟩ := isOver_cons.1 hb'
    obtain ⟨p, q, hp, rfl, h₁⟩ := runs_cons_iff.1 h
    obtain ⟨p', q', hp', e₁, h₁'⟩ := runs_cons_iff.1 h'
    have over {z : S.Piece} (hz : Holds P g z) : IsOver P (u ++ [g]) (e ++ [(g.pos, z)]) :=
      isOver_append.2 ⟨_, _, rfl, he, isOver_cons.2 ⟨_, _, rfl, hz, isOver_nil.2 rfl⟩⟩
    have run₁ := runs_append_iff.2 ⟨_, hm, runs_cons_iff.2 ⟨p, q, hp, rfl, runs_nil _⟩⟩
    have run₂ := runs_append_iff.2 ⟨_, hm, runs_cons_iff.2 ⟨p', q', hp', e₁, runs_nil _⟩⟩
    -- the words above the slice agree, since the strands on which they differ are closed
    have e₀ (z : List S.Colour) : (fun k : ℕ => z[k]? ≠ z[k]?) = fun _ => False :=
      funext fun _ => eq_false (not_not.2 rfl)
    have e₂ : p ++ y.cod ++ q = p' ++ y'.cod ++ q' := List.ext_getElem? fun k => not_not.1 <|
      hX (u ++ [g]) v (by simp [hu]) _ (e₀ w ▸ free_ne hP (over hy) (over hy') run₁ run₂)
        (e₀ t ▸ free_ne hP hv hv' h₁ h₁') k
    rw [List.append_assoc, List.append_assoc] at e₁ e₂
    obtain ⟨rfl, e₃⟩ := List.append_inj e₁ (hp.trans hp'.symm)
    replace e₂ := List.append_cancel_left e₂
    obtain rfl : y = y' := by
      cases g with
      | min n =>
        obtain ⟨c, rfl⟩ := hy
        obtain ⟨c', rfl⟩ := hy'
        exact congrArg Piece.cup (List.cons_eq_cons.1 e₂).1
      | max n =>
        obtain ⟨c, rfl⟩ := hy
        obtain ⟨c', rfl⟩ := hy'
        exact congrArg Piece.cap (List.cons_eq_cons.1 e₃).1
      | disc n i => exact (hy : y = P i).trans (hy' : y' = P i).symm
    obtain rfl := List.append_cancel_left e₃
    rw [ih (u ++ [g]) _ _ b b' (by simp [hu]) (over hy) run₁ hv hv' h₁ h₁']

/-! ### Webs -/

/-- Slices that fit are the slices of a web. -/
theorem exists_slicesOf_eq (h : run w a = some t) : ∃ d : S.Web w t, slicesOf d.1 = a := by
  induction a generalizing w with
  | nil => exact ⟨⟨[], Option.some.inj h⟩, rfl⟩
  | cons x a ih =>
    obtain ⟨p, q, hp, rfl, h'⟩ := runs_cons_iff.1 h
    obtain ⟨d, rfl⟩ := ih h'
    exact ⟨⟨(p, x.2, q) :: d.1, rfl, rfl, rfl, d.2⟩, congrArg (· :: _) (Prod.ext hp rfl)⟩

/-- Slices that are isotopic to those of a web are the slices of an isotopic web. -/
theorem exists_isotopic_of_sliceIso {d : S.Web w t} (h : SliceIso w (slicesOf d.1) a) :
    ∃ d' : S.Web w t, slicesOf d'.1 = a ∧ Isotopic d d' := by
  have hd := runs_slicesOf d.2
  have ha := h.runs_eq.symm.trans hd
  obtain ⟨d', rfl⟩ := exists_slicesOf_eq ha
  have e := h.class_eq hd ha
  rw [webOf_slicesOf, webOf_slicesOf] at e
  exact ⟨d', rfl, Quot.eqvGen_exact e⟩

omit [DecidableEq S.Colour]

/-- **Isotopies of lists of slices lift to webs**: a web over the first list is isotopic to one over
the second. -/
theorem exists_isotopic_of_isoIn (hP : ∀ i, (P i).dom = []) {n : ℕ}
    (h : IsoIn (fun i => (P i).cod.length) w.length n X Y) (d : S.Web w t)
    (hd : IsOver P X (slicesOf d.1)) : ∃ d' : S.Web w t,
      IsOver P Y (slicesOf d'.1) ∧ Isotopic d d' := by
  classical
  obtain ⟨a, ha, h⟩ := (exists_iso_of_isoIn hP h).1 _ hd (by rw [runs_slicesOf d.2]; rfl)
  obtain ⟨d', rfl, h'⟩ := exists_isotopic_of_sliceIso h
  exact ⟨d', ha, h'⟩

/-- When the discs of a list of slices are turned, and their pieces are read from other ends, a web
over the list is isotopic to one over the list with turned discs. -/
theorem exists_isotopic_rotate {P' : κ → S.Piece} {ρ : κ → ℕ} (hP' : ∀ i, (P' i).dom = [])
    (hρ : ∀ i, ρ i ≤ (P' i).cod.length) (h : ∀ i, P i = Piece.turn^[ρ i] (P' i)) (d : S.Web w t)
    (hd : IsOver P X (slicesOf d.1)) : ∃ d' : S.Web w t,
      IsOver P' (rotate ρ X) (slicesOf d'.1) ∧ Isotopic d d' := by
  classical
  obtain ⟨a, ha, h⟩ := exists_iso_rotate hP' hρ h hd (by rw [runs_slicesOf d.2]; rfl)
  obtain ⟨d', rfl, h'⟩ := exists_isotopic_of_sliceIso h
  exact ⟨d', ha, h'⟩

/-- Over a list of slices without closed strings there is at most one web with given ends. -/
theorem eq_of_isOver (hP : ∀ i, (P i).dom = []) (hX : Tight (fun i => (P i).cod.length) X)
    {d d' : S.Web w t} (hd : IsOver P X (slicesOf d.1)) (hd' : IsOver P X (slicesOf d'.1)) :
    d = d' := by
  classical
  have h := slices_eq_of_tight hP hX hd hd' (runs_slicesOf d.2) (runs_slicesOf d'.2)
  exact Subtype.ext ((layersOf_slicesOf d.2).symm.trans (h ▸ layersOf_slicesOf d'.2))

end Skein.PlanarWebSignature
