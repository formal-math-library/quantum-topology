/-
The induction step for pieces on grown G2 webs.
-/
import Canon.Lemmas.Skein.Spider.G2.Moves

/-!
# The induction step

A cap, a join or an H-shaped piece on a grown web is moved below a reduction of the path that it
does not meet.  The number of vertices or the number of ends then drops; for an H-shaped piece on
`00` or `66` the piece that comes back on top may stand on a moved, hence stuck, pair.

## Main definitions

* `Skein.G2Layers.Good`, `Skein.G2Layers.HGood`: reducible or grown up to isotopy.
* `Skein.G2Layers.LowerPiece`: a cap or a join.
* `Skein.G2Layers.ClosedBelow`: all smaller grown webs with a piece are good.

## Main results

* `Skein.G2Layers.Grow.good_disjoint_left`, `Skein.G2Layers.Grow.good_disjoint_right`: a cap or a
  join away from a reduction.
* `Skein.G2Layers.Grow.hGood_disjoint_left`, `Skein.G2Layers.Grow.hGood_disjoint_right`: an
  H-shaped piece away from a reduction.
-/

namespace Skein.G2Layers

open PlanarWebSignature
open G2 (Label Fits fits_append)

attribute [local simp] shift_shift

/-- A web that is reducible or grown up to isotopy. -/
def Good (l : List Layer) : Prop :=
  Reducible 0 l ∨ ∃ π g, Grow π g ∧ Iso 0 l g

/-- Being good depends only on the isotopy class. -/
theorem Good.of_iso {l l' : List Layer} (h : Good l') (hi : Iso 0 l l') : Good l :=
  h.imp (fun h => h.of_iso hi) fun ⟨π, g, hg, h⟩ => ⟨π, g, hg, hi.trans h⟩

/-- A grown web is good. -/
theorem Grow.good {π : List Label} {g : List Layer} (h : Grow π g) : Good g :=
  .inr ⟨π, g, h, .refl _ _⟩

/-- A good web is continued by continuing its grown form. -/
theorem Good.append {l s : List Layer} {m : ℕ} (h : Good l) (hl : exec 0 l = some m)
    (k : ∀ π g, Grow π g → π.length = m → vertices g = vertices l → Good (g ++ s)) :
    Good (l ++ s) := by
  rcases h with h | ⟨π, g, hg, hi⟩
  · exact .inl (h.append_right s)
  · refine (k π g hg ?_ hi.vertices_eq.symm).of_iso (hi.append_right s)
    exact Option.some.inj (hg.exec_eq.symm.trans (hi.exec_eq.symm.trans hl))

/-- An H-shaped piece on the states `e`, `f` between `u` and `v` gives a reducible web, or a
grown one with the allowed states. -/
def HGood (u : List Label) (e f : Label) (v : List Label) (W : List Layer) : Prop :=
  Reducible 0 W ∨ ∃ u' e' f' v' g', Grow (u' ++ [e', f'] ++ v') g' ∧ Iso 0 W g' ∧
    Target e f e' f' ∧ Moved (leftMoves e f) u u' ∧ Moved (rightMoves e f) v v'

/-- The stronger property gives the weaker one. -/
theorem HGood.good {u v : List Label} {e f : Label} {W : List Layer} (h : HGood u e f v W) :
    Good W :=
  h.imp id fun ⟨_, _, _, _, g, hg, hi, _⟩ => ⟨_, g, hg, hi⟩

/-- A stuck pair has no target. -/
theorem not_target_of_isStuck {e f e' f' : Label} (h : IsStuck e f) : ¬ Target e f e' f' := by
  revert e f e' f'
  unfold Target
  decide +kernel

/-- An H-shaped piece on a stuck pair gives a reducible web. -/
theorem HGood.reducible {u v : List Label} {e f : Label} {W : List Layer}
    (h : HGood u e f v W) (hs : IsStuck e f) : Reducible 0 W :=
  h.resolve_right fun ⟨_, _, _, _, _, _, _, ht, _⟩ => not_target_of_isStuck hs ht

/-- A cap or a join, with its number of upper ends. -/
inductive LowerPiece : ℕ → List Layer → Prop
  | cap : LowerPiece 0 [(0, .cap ())]
  | join : LowerPiece 1 (join 0)

/-- A piece fits. -/
theorem LowerPiece.exec_eq {k : ℕ} {P : List Layer} (h : LowerPiece k P) : exec 2 P = some k := by
  cases h <;> rfl

/-- A piece has fewer upper ends than lower ones. -/
theorem LowerPiece.lt_two {k : ℕ} {P : List Layer} (h : LowerPiece k P) : k < 2 := by
  cases h <;> decide

/-- All grown webs with a piece that are smaller than given bounds are good. -/
def ClosedBelow (V n : ℕ) : Prop :=
  ∀ (a : List Label) (e f : Label) (c : List Label) (g : List Layer),
    Grow (a ++ [e, f] ++ c) g →
      (∀ k P, LowerPiece k P → (vertices g + vertices P < V ∨
          (vertices g + vertices P = V ∧ (a ++ [e, f] ++ c).length < n)) →
        Good (g ++ shift a.length P)) ∧
      ((vertices g + 2 < V ∨ (vertices g + 2 = V ∧ (a ++ [e, f] ++ c).length < n)) →
        HGood a e f c (g ++ shift a.length (hPiece 0)))

/-- Layers on top of a reduction that simplify to other layers. -/
theorem Grow.iso_local {A σ C : List Label} {g g₀ R p P : List Layer} {k : ℕ}
    (hg₀ : Grow (A ++ σ ++ C) g₀) (hi : Iso 0 g (g₀ ++ PlanarWebSignature.shift A.length p))
    (hR : Iso σ.length (p ++ PlanarWebSignature.shift k P) R) :
    Iso 0 (g ++ shift (A.length + k) P) (g₀ ++ shift A.length R) := by
  refine (hi.append_right _).trans ?_
  have := (hR.shift A.length C.length).append_left (n := 0) (p := g₀)
    (by simpa [Nat.add_assoc] using hg₀.exec_eq)
  simpa [shift_append, List.append_assoc] using this

/-- Layers on top of a reduction that have a feature. -/
theorem Grow.reducible_local {A σ C : List Label} {g g₀ p P : List Layer} {k : ℕ}
    (hg₀ : Grow (A ++ σ ++ C) g₀) (hi : Iso 0 g (g₀ ++ PlanarWebSignature.shift A.length p))
    (hR : Reducible σ.length (p ++ PlanarWebSignature.shift k P)) :
    Reducible 0 (g ++ PlanarWebSignature.shift (A.length + k) P) :=
  (hR.inside A.length C.length g₀ (by simpa [Nat.add_assoc] using hg₀.exec_eq)).of_iso
    (hg₀.iso_local hi (.refl _ _))

/-- Two lists side by side on top of a web exchange their heights. -/
theorem Iso.exchange_inside {g A B : List Layer} {a n n' m k k' c : ℕ}
    (hA : exec n A = some n') (hB : exec k B = some k')
    (hg : exec 0 g = some (a + (n + (m + k)) + c)) :
    Iso 0 (g ++ PlanarWebSignature.shift a A ++ PlanarWebSignature.shift (a + n' + m) B)
      (g ++ PlanarWebSignature.shift (a + n + m) B ++ PlanarWebSignature.shift a A) := by
  have hb : exec (m + k) (PlanarWebSignature.shift m B) = some (m + k') := by
    simpa using exec_shift hB m 0
  simpa [shift_append, List.append_assoc, Nat.add_assoc] using
    ((Iso.exchange_list hA hb).shift a c).append_left hg

/-- A reduction or an H-shaped piece on top of a good web. -/
theorem Good.append_piece {V n : ℕ} (H : ClosedBelow V n) {e f : Label} {l : List Label}
    (hl : pre e f = some l) {W : List Layer} {a c : ℕ} (hW : Good W)
    (he : exec 0 W = some (a + l.length + c)) (hV : vertices W + l.length ≤ V)
    (hn : a + l.length + c < n) : Good (W ++ shift a (piece l.length)) := by
  refine hW.append he fun π g hg hπ hg' => ?_
  obtain ⟨u, σ, v, rfl, hu, hσ⟩ : ∃ u σ v, π = u ++ σ ++ v ∧ u.length = a ∧
      σ.length = l.length :=
    ⟨π.take a, (π.drop a).take l.length, (π.drop a).drop l.length,
      by simp [List.append_assoc], by simp; omega, by simp; omega⟩
  subst hu
  match l, length_pre hl, σ, hσ with
  | [], _, [], _ => exact (hg.extend (show pre 0 6 = some [] from rfl)).good
  | [_], _, [b], _ =>
    obtain ⟨x, y, hb⟩ := exists_pre_singleton b
    exact (hg.extend hb).good
  | [_, _], _, [b₁, b₂], _ =>
    refine ((H u b₁ b₂ v g hg).2 ?_).good
    simp only [List.length_append, List.length_cons, List.length_nil] at hπ hV hn ⊢
    omega

/-- A cap or a join to the right of a reduction moves below it. -/
theorem Grow.good_disjoint_left {a m v : List Label} {x y e f : Label} {g P : List Layer}
    {k : ℕ} (hg : Grow (a ++ [x, y] ++ (m ++ [e, f] ++ v)) g) {l : List Label}
    (hp : pre x y = some l) (hP : LowerPiece k P)
    (H : ClosedBelow (vertices g + vertices P) (a ++ [x, y] ++ (m ++ [e, f] ++ v)).length) :
    Good (g ++ PlanarWebSignature.shift (a ++ [x, y] ++ m).length P) := by
  obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hp
  have hlen := length_pre hp
  have hk := hP.lt_two
  have hV : vertices g = vertices g₀ + l.length := by
    simpa [vertices_piece hp] using hi.vertices_eq
  have hx : Iso 0
      (g₀ ++ PlanarWebSignature.shift a.length (piece l.length) ++
        PlanarWebSignature.shift (a.length + 2 + m.length) P)
      (g₀ ++ PlanarWebSignature.shift (a.length + l.length + m.length) P ++
        PlanarWebSignature.shift a.length (piece l.length)) :=
    Iso.exchange_inside (c := v.length) (exec_piece hp) hP.exec_eq
      (by rw [hg₀.exec_eq]; simp; omega)
  have h₀ : Good (g₀ ++ PlanarWebSignature.shift (a ++ l ++ m).length P) := by
    refine (H (a ++ l ++ m) e f v g₀ (by simpa [List.append_assoc] using hg₀)).1 k P hP ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hW : Good (g₀ ++ PlanarWebSignature.shift (a.length + l.length + m.length) P ++
      PlanarWebSignature.shift a.length (piece l.length)) := by
    refine Good.append_piece H hp (c := m.length + k + v.length)
      (by simpa [Nat.add_assoc] using h₀) ?_ ?_ ?_
    · refine exec_append_some hg₀.exec_eq ?_
      have := exec_shift hP.exec_eq (a.length + l.length + m.length) v.length
      simpa [Nat.add_assoc, Nat.add_comm 2] using this
    · simp; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  refine hW.of_iso ?_
  refine (hi.append_right _).trans ?_
  simpa [Nat.add_assoc, Nat.add_comm 2] using hx

/-- A cap or a join to the left of a reduction moves below it. -/
theorem Grow.good_disjoint_right {u m c : List Label} {x y e f : Label} {g P : List Layer}
    {k : ℕ} (hg : Grow (u ++ [e, f] ++ m ++ [x, y] ++ c) g) {l : List Label}
    (hp : pre x y = some l) (hP : LowerPiece k P)
    (H : ClosedBelow (vertices g + vertices P) (u ++ [e, f] ++ m ++ [x, y] ++ c).length) :
    Good (g ++ PlanarWebSignature.shift u.length P) := by
  obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hp
  have hlen := length_pre hp
  have hk := hP.lt_two
  have hV : vertices g = vertices g₀ + l.length := by
    simpa [vertices_piece hp] using hi.vertices_eq
  have hx : Iso 0
      (g₀ ++ PlanarWebSignature.shift u.length P ++
        PlanarWebSignature.shift (u.length + k + m.length) (piece l.length))
      (g₀ ++ PlanarWebSignature.shift (u.length + 2 + m.length) (piece l.length) ++
        PlanarWebSignature.shift u.length P) :=
    Iso.exchange_inside (c := c.length) hP.exec_eq (exec_piece hp)
      (by rw [hg₀.exec_eq]; simp; omega)
  have h₀ : Good (g₀ ++ PlanarWebSignature.shift u.length P) := by
    refine (H u e f (m ++ l ++ c) g₀ (by simpa [List.append_assoc] using hg₀)).1 k P hP ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hW : Good (g₀ ++ PlanarWebSignature.shift u.length P ++
      PlanarWebSignature.shift (u.length + k + m.length) (piece l.length)) := by
    refine Good.append_piece H hp (c := c.length) h₀ ?_ ?_ ?_
    · refine exec_append_some hg₀.exec_eq ?_
      have := exec_shift hP.exec_eq u.length (m.length + (l.length + c.length))
      simpa [Nat.add_assoc, Nat.add_comm 2] using this
    · simp; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  refine hW.of_iso ?_
  refine (hi.append_right _).trans ?_
  simpa [Nat.add_assoc, Nat.add_comm 2] using hx.symm

/-- The moves to one side of a pair are none or those of `00`. -/
theorem rightMoves_cases (e f : Label) :
    rightMoves e f = [] ∨ (e, f) = (0, 0) ∧ rightMoves e f = rightMoves 0 0 := by
  by_cases h : (e, f) = (0, 0)
  · exact .inr ⟨h, by simp [rightMoves, h]⟩
  · exact .inl (if_neg h)

/-- The moves to one side of a pair are none or those of `66`. -/
theorem leftMoves_cases (e f : Label) :
    leftMoves e f = [] ∨ (e, f) = (6, 6) ∧ leftMoves e f = leftMoves 6 6 := by
  by_cases h : (e, f) = (6, 6)
  · exact .inr ⟨h, by simp [leftMoves, h]⟩
  · exact .inl (if_neg h)

/-- An H-shaped piece to the right of a reduction moves below it. -/
theorem Grow.hGood_disjoint_left {a m v : List Label} {x y e f : Label} {g : List Layer}
    (hg : Grow (a ++ [x, y] ++ m ++ [e, f] ++ v) g) {l : List Label} (hp : pre x y = some l)
    (H : ClosedBelow (vertices g + 2) (a ++ [x, y] ++ m ++ [e, f] ++ v).length)
    (Hs : ∀ a' e' f' c' g', Grow (a' ++ [e', f'] ++ c') g' → IsStuck e' f' →
      (e, f) ∈ ([(0, 0), (6, 6)] : List (Label × Label)) → vertices g' + 2 = vertices g + 2 →
        (a' ++ [e', f'] ++ c').length = (a ++ [x, y] ++ m ++ [e, f] ++ v).length →
          Reducible 0 (g' ++ PlanarWebSignature.shift a'.length (hPiece 0))) :
    HGood (a ++ [x, y] ++ m) e f v
      (g ++ PlanarWebSignature.shift (a ++ [x, y] ++ m).length (hPiece 0)) := by
  obtain ⟨g₀, hg₀, hi⟩ :=
    Grow.exists_split (a := a) (c := m ++ [e, f] ++ v) (by simpa [List.append_assoc] using hg) hp
  have hlen := length_pre hp
  have hV : vertices g = vertices g₀ + l.length := by
    simpa [vertices_piece hp] using hi.vertices_eq
  have hx : Iso 0
      (g₀ ++ PlanarWebSignature.shift a.length (piece l.length) ++
        PlanarWebSignature.shift (a.length + 2 + m.length) (hPiece 0))
      (g₀ ++ PlanarWebSignature.shift (a.length + l.length + m.length) (hPiece 0) ++
        PlanarWebSignature.shift a.length (piece l.length)) :=
    Iso.exchange_inside (c := v.length) (exec_piece hp) (show exec 2 (hPiece 0) = some 2 from rfl)
      (by rw [hg₀.exec_eq]; simp; omega)
  have h₀ : HGood (a ++ l ++ m) e f v (g₀ ++ shift (a ++ l ++ m).length (hPiece 0)) := by
    refine (H (a ++ l ++ m) e f v g₀ (by simpa [List.append_assoc] using hg₀)).2 ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hW : Iso 0 (g ++ PlanarWebSignature.shift (a ++ [x, y] ++ m).length (hPiece 0))
      (g₀ ++ PlanarWebSignature.shift (a ++ l ++ m).length (hPiece 0) ++
        PlanarWebSignature.shift a.length (piece l.length)) := by
    refine (hi.append_right _).trans ?_
    simpa [Nat.add_assoc, Nat.add_comm 2] using hx
  rcases h₀ with h₀ | ⟨u', e', f', v', g', hg', hi', ht, hu, hv⟩
  · exact .inl ((h₀.append_right _).of_iso hW)
  have hW' := hW.trans (hi'.append_right _)
  rw [List.append_assoc] at hu
  rcases hu.append_cases with ⟨a', rfl, ha⟩ | ⟨w, rfl, hw⟩
  · have hla := ha.length_eq
    refine .inr ⟨a' ++ [x, y] ++ m, e', f', v', _, ?_, hW', ht, ?_, hv⟩
    · have := Grow.extend (a := a') (c := m ++ [e', f'] ++ v')
        (by simpa [List.append_assoc] using hg') hp
      simpa [List.append_assoc, hla] using this
    · simpa [List.append_assoc] using ha.context [] ([x, y] ++ m)
  rcases hw.append_cases with ⟨l', rfl, hl'⟩ | ⟨m', rfl, hm'⟩
  · rcases leftMoves_cases e f with h | ⟨hef, h⟩ <;> rw [h] at hl'
    · obtain rfl := moved_nil.1 hl'
      refine .inr ⟨a ++ [x, y] ++ m, e', f', v', _, ?_, hW', ht,
        by rw [h, moved_nil], hv⟩
      have := Grow.extend (a := a) (c := m ++ [e', f'] ++ v')
        (by simpa [List.append_assoc] using hg') hp
      simpa [List.append_assoc] using this
    · rcases pre_moved (.inr rfl) hp hl' with ⟨x', y', hp', hxy⟩ | ⟨b₁, b₂, rfl, hs⟩
      · refine .inr ⟨a ++ [x', y'] ++ m, e', f', v', _, ?_, hW', ht, ?_, hv⟩
        · have := Grow.extend (a := a) (c := m ++ [e', f'] ++ v')
            (by simpa [List.append_assoc] using hg') hp'
          simpa [List.append_assoc, hl'.length_eq] using this
        · rw [h]
          exact hxy.context a m
      · have h2 : l.length = 2 := by simpa using hl'.length_eq.symm
        refine .inl (Reducible.of_iso ?_ hW')
        rw [h2]
        refine Hs a b₁ b₂ (m ++ [e', f'] ++ v') g' (by simpa [List.append_assoc] using hg') hs
          (by simp [hef]) ?_ ?_
        · have := hi'.vertices_eq
          simp at this
          omega
        · have := hv.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
  · refine .inr ⟨a ++ [x, y] ++ m', e', f', v', _, ?_, hW', ht, ?_, hv⟩
    · have := Grow.extend (a := a) (c := m' ++ [e', f'] ++ v')
        (by simpa [List.append_assoc] using hg') hp
      simpa [List.append_assoc] using this
    · simpa [List.append_assoc] using hm'.context (a ++ [x, y]) []

/-- An H-shaped piece to the left of a reduction moves below it. -/
theorem Grow.hGood_disjoint_right {u m c : List Label} {x y e f : Label} {g : List Layer}
    (hg : Grow (u ++ [e, f] ++ m ++ [x, y] ++ c) g) {l : List Label} (hp : pre x y = some l)
    (H : ClosedBelow (vertices g + 2) (u ++ [e, f] ++ m ++ [x, y] ++ c).length)
    (Hs : ∀ a' e' f' c' g', Grow (a' ++ [e', f'] ++ c') g' → IsStuck e' f' →
      (e, f) ∈ ([(0, 0), (6, 6)] : List (Label × Label)) → vertices g' + 2 = vertices g + 2 →
        (a' ++ [e', f'] ++ c').length = (u ++ [e, f] ++ m ++ [x, y] ++ c).length →
          Reducible 0 (g' ++ PlanarWebSignature.shift a'.length (hPiece 0))) :
    HGood u e f (m ++ [x, y] ++ c) (g ++ PlanarWebSignature.shift u.length (hPiece 0)) := by
  obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hp
  have hlen := length_pre hp
  have hV : vertices g = vertices g₀ + l.length := by
    simpa [vertices_piece hp] using hi.vertices_eq
  have hx : Iso 0
      (g₀ ++ PlanarWebSignature.shift u.length (hPiece 0) ++
        PlanarWebSignature.shift (u.length + 2 + m.length) (piece l.length))
      (g₀ ++ PlanarWebSignature.shift (u.length + 2 + m.length) (piece l.length) ++
        PlanarWebSignature.shift u.length (hPiece 0)) :=
    Iso.exchange_inside (c := c.length) (show exec 2 (hPiece 0) = some 2 from rfl) (exec_piece hp)
      (by rw [hg₀.exec_eq]; simp; omega)
  have h₀ : HGood u e f (m ++ l ++ c) (g₀ ++ PlanarWebSignature.shift u.length (hPiece 0)) := by
    refine (H u e f (m ++ l ++ c) g₀ (by simpa [List.append_assoc] using hg₀)).2 ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hW : Iso 0 (g ++ PlanarWebSignature.shift u.length (hPiece 0))
      (g₀ ++ PlanarWebSignature.shift u.length (hPiece 0) ++
        PlanarWebSignature.shift (u.length + 2 + m.length) (piece l.length)) := by
    refine (hi.append_right _).trans ?_
    simpa [Nat.add_assoc, Nat.add_comm 2] using hx.symm
  rcases h₀ with h₀ | ⟨u', e', f', v', g', hg', hi', ht, hu, hv⟩
  · exact .inl ((h₀.append_right _).of_iso hW)
  have hW' := hW.trans (hi'.append_right _)
  have hlu := hu.length_eq
  rcases hv.append_cases with ⟨w, rfl, hw⟩ | ⟨c', rfl, hc'⟩
  · rcases hw.append_cases with ⟨m', rfl, hm'⟩ | ⟨l', rfl, hl'⟩
    · refine .inr ⟨u', e', f', m' ++ [x, y] ++ c, _, ?_, hW', ht, hu, ?_⟩
      · have := Grow.extend (a := u' ++ [e', f'] ++ m') (c := c)
          (by simpa [List.append_assoc] using hg') hp
        simpa [List.append_assoc, hlu, hm'.length_eq, Nat.add_assoc, Nat.add_comm 2] using this
      · simpa [List.append_assoc] using hm'.context [] ([x, y] ++ c)
    rcases rightMoves_cases e f with h | ⟨hef, h⟩ <;> rw [h] at hl'
    · obtain rfl := moved_nil.1 hl'
      refine .inr ⟨u', e', f', m ++ [x, y] ++ c, _, ?_, hW', ht, hu, by rw [h, moved_nil]⟩
      have := Grow.extend (a := u' ++ [e', f'] ++ m) (c := c)
        (by simpa [List.append_assoc] using hg') hp
      simpa [List.append_assoc, hlu, Nat.add_assoc, Nat.add_comm 2] using this
    · rcases pre_moved (.inl rfl) hp hl' with ⟨x', y', hp', hxy⟩ | ⟨b₁, b₂, rfl, hs⟩
      · refine .inr ⟨u', e', f', m ++ [x', y'] ++ c, _, ?_, hW', ht, hu, ?_⟩
        · have := Grow.extend (a := u' ++ [e', f'] ++ m) (c := c)
            (by simpa [List.append_assoc] using hg') hp'
          simpa [List.append_assoc, hlu, hl'.length_eq, Nat.add_assoc, Nat.add_comm 2] using this
        · rw [h]
          exact hxy.context m c
      · have h2 : l.length = 2 := by simpa using hl'.length_eq.symm
        refine .inl (Reducible.of_iso ?_ hW')
        rw [h2, show u.length + 2 + m.length = (u' ++ [e', f'] ++ m).length by simp [hlu]; omega]
        refine Hs (u' ++ [e', f'] ++ m) b₁ b₂ c g' (by simpa [List.append_assoc] using hg') hs
          (by simp [hef]) ?_ ?_
        · have := hi'.vertices_eq
          simp at this
          omega
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
  · refine .inr ⟨u', e', f', m ++ [x, y] ++ c', _, ?_, hW', ht, hu, ?_⟩
    · have := Grow.extend (a := u' ++ [e', f'] ++ m) (c := c')
        (by simpa [List.append_assoc] using hg') hp
      simpa [List.append_assoc, hlu, Nat.add_assoc, Nat.add_comm 2] using this
    · simpa [List.append_assoc] using hc'.context (m ++ [x, y]) []

end Skein.G2Layers
