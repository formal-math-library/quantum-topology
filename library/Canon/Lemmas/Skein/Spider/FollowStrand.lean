/-
Following a strand of a planar web.
-/
import Canon.Lemmas.Planar.Slices.Follow
import Canon.Lemmas.Skein.Spider.SliceLift

/-!
# Following a strand of a planar web

A planar web without lower ends is isotopic to one in which a given strand at the top is straight:
the strand belongs to an arc that is drawn at the end, or it is the first leg of a vertex that is
drawn at the end, with all other legs joined to strands on their right.

## Main definitions

* `Skein.PlanarWebSignature.nestedCaps`: the caps that join some strands to those after them.

## Main results

* `Skein.PlanarWebSignature.exists_arc_or_vertex`: the cases.
-/

open ShadedPlanar PlanarSlices

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {κ : Type} {P : κ → S.Piece}
  {X Y : List (ShadedPlanar.Slice κ)} {a b : List S.Slice} {s t u v : List S.Colour}

/-- The caps which join the strands `w` to the strands after them, one inside the other. -/
def nestedCaps : List S.Colour → List S.Slice
  | [] => []
  | c :: w => shift 1 (nestedCaps w) ++ [(0, .cap c)]

/-- A web over slices moved to the right is a web moved to the right. -/
theorem isOver_sh {p : ℕ} : IsOver P (sh p X) a ↔ ∃ b, a = shift p b ∧ IsOver P X b := by
  induction X generalizing a with
  | nil => simp [shift]
  | cons g X ih =>
    simp only [sh_cons, isOver_cons, ih, pos_shift]
    constructor
    · rintro ⟨y, _, rfl, hy, b, rfl, hb⟩
      exact ⟨(g.pos, y) :: b, rfl, y, b, rfl, by cases g <;> exact hy, hb⟩
    · rintro ⟨_, rfl, y, b, rfl, hy, hb⟩
      exact ⟨y, _, rfl, by cases g <;> exact hy, b, rfl, hb⟩

variable [DecidableEq S.Colour]

/-- Slices that fit on some strands of a word stand on these strands alone. -/
theorem exists_run_of_isOver (hP : ∀ i, (P i).dom = []) (ha : IsOver P X a) {n : ℕ}
    (hX : Runs (fun i => (P i).cod.length) s.length X n)
    (h : run (u ++ s ++ v) (shift u.length a) = some t) :
    ∃ s', run s a = some s' ∧ t = u ++ s' ++ v := by
  induction X generalizing a s with
  | nil =>
    obtain rfl := isOver_nil.1 ha
    exact ⟨s, rfl, (Option.some.inj h).symm⟩
  | cons g X ih =>
    obtain ⟨y, a, rfl, hy, ha⟩ := isOver_cons.1 ha
    obtain ⟨p, q, hp, e, h'⟩ : ∃ p q, p.length = u.length + g.pos ∧ u ++ s ++ v = p ++ y.dom ++ q ∧
        run (p ++ y.cod ++ q) (shift u.length a) = some t := runs_cons_iff.1 h
    obtain ⟨h₁, h₂⟩ := hX
    have hd := hy.length_dom hP
    rw [List.append_assoc, List.append_assoc] at e
    obtain ⟨p, rfl, e'⟩ := exists_of_append_eq e (by omega)
    replace hp : p.length = g.pos := by simpa using hp
    obtain ⟨q, rfl, rfl⟩ := exists_of_append_eq ((List.append_assoc ..).trans e'.symm)
      (by rw [List.length_append]; omega)
    have h₃ := ih ha (s := p ++ y.cod ++ q) (by
      convert h₂ using 1
      rw [hy.length_cod]
      simp only [List.length_append]
      omega) (by simpa using h')
    exact h₃.imp fun s' h₃ => ⟨runs_cons_iff.2 ⟨p, q, hp, rfl, h₃.1⟩, h₃.2⟩

/-- The nested caps on a word. -/
theorem exists_nestedCaps_of_isOver {w q : List S.Colour}
    (ha : IsOver P (maxes u.length w.length) a) (h : run (u ++ w ++ q) a = some t) :
    ∃ r, q = (w.map S.dual).reverse ++ r ∧ t = u ++ r ∧ a = shift u.length (nestedCaps w) := by
  induction w generalizing u a t with
  | nil =>
    obtain rfl := isOver_nil.1 ha
    exact ⟨q, rfl, by simpa [eq_comm] using h, rfl⟩
  | cons c w ih =>
    rw [List.length_cons, Nat.add_comm, maxes_add, maxes_one, isOver_append] at ha
    obtain ⟨a, b, rfl, ha, hb⟩ := ha
    simp only [isOver_cons, isOver_nil] at hb
    obtain ⟨_, _, rfl, ⟨d, rfl⟩, rfl⟩ := hb
    obtain ⟨m, h₁, h₂⟩ := runs_append_iff.1 h
    obtain ⟨r, rfl, rfl, rfl⟩ := ih (u := u ++ [c]) (by simpa using ha) (by simpa using h₁)
    obtain ⟨p, q, hp, e, h₃⟩ := runs_cons_iff.1 h₂
    simp only [Slice.pos, Piece.dom, Piece.cod] at hp e h₃
    obtain ⟨rfl, e⟩ := List.append_inj
      (show u ++ c :: r = p ++ d :: S.dual d :: q by simpa using e) hp.symm
    obtain ⟨rfl, rfl⟩ : c = d ∧ r = S.dual d :: q := by simpa using e
    refine ⟨q, by simp, by simpa [eq_comm] using h₃, ?_⟩
    simp [nestedCaps, shift, Slice.pos, Nat.add_assoc]

/-- The slice of a piece. -/
def shapeOf : S.Slice → ShadedPlanar.Slice S.Vertex
  | (i, .cup _) => .min i
  | (i, .cap _) => .max i
  | (i, .vertex v) => .disc i v

omit [DecidableEq S.Colour] in
/-- A web lies over its shape. -/
theorem isOver_shapeOf (a : List S.Slice) : IsOver Piece.vertex (a.map shapeOf) a := by
  induction a with
  | nil => exact isOver_nil.2 rfl
  | cons x a ih =>
    obtain ⟨i, c | c | v⟩ := x
    · exact isOver_cons.2 ⟨_, _, rfl, ⟨c, rfl⟩, ih⟩
    · exact isOver_cons.2 ⟨_, _, rfl, ⟨c, rfl⟩, ih⟩
    · exact isOver_cons.2 ⟨_, _, rfl, rfl, ih⟩

/-- **Following a strand of a web** without lower ends. The strand belongs to an arc that can be
drawn at the end, or it is the first leg of a vertex that can be drawn at the end, all other legs
being joined to strands on their right. -/
theorem exists_arc_or_vertex {l r : List S.Colour} {c : S.Colour}
    (h : run [] a = some (l ++ c :: r)) :
    (∃ w r' x y, r = w ++ S.dual c :: r' ∧ run [] x = some (l ++ r') ∧ run [] y = some w ∧
      x.length + y.length < a.length ∧
        SliceIso [] a (x ++ shift l.length ((0, .cup c) :: shift 1 y))) ∨
    (∃ l' w x y, l = l' ++ S.dual c :: w ∧ run [] x = some (l' ++ r) ∧ run [] y = some w ∧
      x.length + y.length < a.length ∧
        SliceIso [] a (x ++ shift l'.length ((0, .cup (S.dual c)) :: shift 1 y))) ∨
    ∃ v w z, S.legs v = c :: w ∧ run [] z = some (l ++ (w.map S.dual).reverse ++ r) ∧
      SliceIso [] a (z ++ shift l.length ((0, .vertex v) :: shift 1 (nestedCaps w))) := by
  have hP : ∀ v : S.Vertex, (Piece.vertex v : S.Piece).dom = [] := fun _ => rfl
  have ha := isOver_shapeOf a
  have hX := ha.runs hP h
  have lift {Y} (hi : IsoIn (fun v : S.Vertex => (Piece.vertex v : S.Piece).cod.length) 0
      (l ++ c :: r).length (a.map shapeOf) Y) : ∃ b, IsOver Piece.vertex Y b ∧ SliceIso [] a b :=
    (exists_iso_of_isoIn hP (w := []) hi).1 a ha (by rw [h]; rfl)
  rcases hasArc_or_hasDisc hX (q := l.length) (by simp) with
    ⟨x, y, m, n, q, hx, hy, -, -, hq, hlen, hi₀⟩ | hd
  · obtain ⟨b, hb, hi⟩ := lift hi₀
    obtain ⟨x', _, rfl, hx', h₁⟩ := isOver_append.1 hb
    obtain ⟨_, rfl, h₂⟩ := isOver_sh.1 h₁
    obtain ⟨_, _, rfl, ⟨d, rfl⟩, h₃⟩ := isOver_cons.1 h₂
    obtain ⟨y', rfl, hy'⟩ := isOver_sh.1 h₃
    clear hb h₁ h₂ h₃
    obtain ⟨u, h₁, h₂⟩ := runs_append_iff.1 (hi.runs_eq.symm.trans h)
    obtain ⟨p, s, hp, rfl, h₃⟩ : ∃ p s, p.length = q ∧ u = p ++ [] ++ s ∧
        run (p ++ [d, S.dual d] ++ s) (shift q (shift 1 y')) = some (l ++ c :: r) :=
      runs_cons_iff.1 h₂
    obtain ⟨w, hw, e⟩ := exists_run_of_isOver hP hy' (u := p ++ [d]) (s := [])
      (v := S.dual d :: s) hy (by simpa [shift_shift, hp] using h₃)
    obtain rfl := (hy'.runs hP hw).eq hy
    rw [List.length_map] at hlen
    have hl : x'.length + y'.length < a.length := by
      rwa [← hx'.length_eq, ← hy'.length_eq]
    rw [List.append_nil] at h₁
    rcases hq with hq | hq
    · obtain ⟨rfl, e⟩ := List.append_inj (show l ++ c :: r = p ++ d :: (w ++ S.dual d :: s) by
        simpa using e) (hq.trans hp.symm)
      obtain ⟨rfl, rfl⟩ : c = d ∧ r = w ++ S.dual d :: s := by simpa using e
      exact .inl ⟨w, s, x', y', rfl, h₁, hw, hl, hq ▸ hi⟩
    · obtain ⟨rfl, e⟩ := List.append_inj (show l ++ c :: r = (p ++ d :: w) ++ S.dual d :: s by
        simpa using e) (by simp [hq, hp, Nat.add_assoc])
      obtain ⟨rfl, rfl⟩ : c = S.dual d ∧ r = s := by simpa using e
      exact .inr (.inl ⟨p, w, x', y', by rw [S.dual_dual], h₁, hw, hl, by
        rw [S.dual_dual, hp]; exact hi⟩)
  · obtain ⟨v, j, k, z, hk, hj, hi₀⟩ := hd.exists_isoIn hX (by simp)
    obtain ⟨b, hb, hi⟩ := lift hi₀
    rw [show z ++ sh l.length (tied v j k) = z ++ (mins l.length j ++ .disc (l.length + j) v ::
      maxes l.length j) ++ maxes (l.length + 1) k by
        simp [tied, turnBy, sh_mins, sh_maxes]] at hb
    obtain ⟨_, e, rfl, h₁, he⟩ := isOver_append.1 hb
    obtain ⟨z', _, rfl, -, h₂⟩ := isOver_append.1 h₁
    obtain ⟨b₁, _, rfl, hb₁, h₃⟩ := isOver_append.1 h₂
    obtain ⟨_, b₂, rfl, rfl, hb₂⟩ := isOver_cons.1 h₃
    clear hb h₁ h₂ h₃
    obtain ⟨m₂, h₁, h₂⟩ := runs_append_iff.1 (hi.runs_eq.symm.trans h)
    obtain ⟨m₁, hz, h₃⟩ := runs_append_iff.1 h₁
    have hv : (S.legs v).length = k + 1 := hk
    have ht := iso_turned (y := .vertex v) rfl (by simp only [Piece.cod]; omega) hb₁ hb₂ h₃
    rw [Piece.turn_iterate_vertex] at ht
    have hv' : (S.legs (S.turn^[j] v)).length = k + 1 := Function.Iterate.rec
      (fun u => (S.legs u).length = k + 1) hv
      (fun u hu => by rw [S.legs_turn, List.length_rotate, hu]) j
    generalize S.turn^[j] v = v' at ht hv'
    obtain ⟨d, w, hw⟩ := List.exists_cons_of_length_eq_add_one hv'
    obtain ⟨p, q, hp, rfl, h₄⟩ := runs_cons_iff.1 (ht.runs_eq.symm.trans h₃)
    obtain rfl : p ++ S.legs v' ++ q = m₂ := Option.some.inj h₄
    obtain rfl : w.length = k := by simpa [hw] using hv'
    rw [hw] at h₂
    obtain ⟨r', rfl, e₁, rfl⟩ := exists_nestedCaps_of_isOver (u := p ++ [d]) (w := w) (q := q)
      (by simpa [hp] using he) (by simpa using h₂)
    obtain ⟨rfl, e₂⟩ := List.append_inj (show l ++ c :: r = p ++ d :: r' by simpa using e₁) hp.symm
    obtain ⟨rfl, rfl⟩ : c = d ∧ r = r' := by simpa using e₂
    refine .inr (.inr ⟨v', w, z', hw, by simpa [Piece.dom] using hz, ?_⟩)
    have h₅ := ((ht.append_left hz).append_right (shift (l ++ [c]).length (nestedCaps w)))
    exact hi.trans (by simpa [shift, Slice.pos, Nat.add_assoc, Function.comp_def] using h₅)

end Skein.PlanarWebSignature
