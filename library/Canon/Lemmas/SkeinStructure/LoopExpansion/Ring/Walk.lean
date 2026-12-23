/-
The component that a ring at the left of a bundle forms in a diagram.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.RingBundleLeft
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase

/-!
# The component of a ring

Along a component the pieces of the levels carry points of cuts to points of cuts, so a set of
points that no piece leaves contains every component that it meets.  For levels that contain those
of a ring at the left of a bundle this shows that the component of the ring consists of the points
of two places on the cuts inside the ring: the first place and the place of the side that winds.

* `SkeinStructure.LoopExpansion.mem_walk_cutPoint_exit`: a piece stays on its component.
* `SkeinStructure.LoopExpansion.mem_walk_of_forall_piece`: sets that no piece leaves.
* `SkeinStructure.LoopExpansion.trackPlace`: the place to which levels carry a place.
* `SkeinStructure.LoopExpansion.mem_walk_ringBundleLeft_iff`: the component of the ring.
-/

open Diagram (simpleEnds simpleThrough)
open Diagram.Sliced (IsEnd next exit cross layer)
open Kontsevich (Level)
open Kontsevich.Level.Shape

namespace SkeinStructure.LoopExpansion

variable {k : ℕ} (D : Kontsevich.ParenthesizedDiagram k)

/-- An end that is not outer and its neighbour lie at one point of a cut. -/
theorem cutPoint_cross {w : List (List Diagram.Elementary)} {z : ℕ × Bool × ℕ}
    (ho : Diagram.Sliced.isOuter w z = false) : Level.cutPoint (cross z) = Level.cutPoint z := by
  obtain ⟨j, b, a⟩ := z
  cases b
  · simp [cross, Level.cutPoint]
  · simp only [Diagram.Sliced.isOuter, if_true, decide_eq_false_iff_not] at ho
    simp only [cross, Level.cutPoint, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq,
      and_true]
    omega

/-- Two ends at one point of a cut are equal or neighbours. -/
theorem eq_or_eq_cross_of_cutPoint_eq {g g' : ℕ × Bool × ℕ}
    (h : Level.cutPoint g = Level.cutPoint g') : g = g' ∨ g = cross g' := by
  obtain ⟨j, b, a⟩ := g
  obtain ⟨j', b', a'⟩ := g'
  cases b <;> cases b' <;>
    simp [Level.cutPoint, cross] at h ⊢ <;> omega

/-- **A piece stays on its component.** -/
theorem mem_walk_cutPoint_exit {c : Fin k} {g : ℕ × Bool × ℕ} (hg : IsEnd D.rows g)
    (hc : Level.cutPoint g ∈ D.walk c) : Level.cutPoint (exit D.rows g) ∈ D.walk c := by
  obtain ⟨g₀, m, hg₀, -, hm, hw⟩ := D.exists_entrance c (List.ne_nil_of_mem hc)
  rw [hw] at hc ⊢
  obtain ⟨x, hx, hgx⟩ := List.mem_map.1 hc
  obtain ⟨n, hn, rfl⟩ := List.mem_iterate.1 hx
  have hmem : ∀ i, (next D.rows)^[i] g₀ ∈ List.iterate (next D.rows) g₀ m := fun i =>
    List.mem_iterate.2 ⟨i % m, Nat.mod_lt _ (by omega), by
      conv_lhs => rw [← Nat.mod_add_div i m, Function.iterate_add_apply, Function.iterate_mul]
      rw [Function.iterate_fixed hm]⟩
  have hstep : ∀ i, Level.cutPoint (exit D.rows ((next D.rows)^[i] g₀)) =
      Level.cutPoint ((next D.rows)^[i + 1] g₀) := fun i => by
    rw [Function.iterate_succ_apply']
    exact (cutPoint_cross ((hg₀.iterate_next D.isSliced i).exit.isOuter D.isSliced)).symm
  rcases eq_or_eq_cross_of_cutPoint_eq hgx.symm with rfl | rfl
  · exact List.mem_map.2 ⟨_, hmem (n + 1), (hstep n).symm⟩
  · -- the strand comes from the other end of this piece
    obtain ⟨i, hi⟩ : ∃ i, (next D.rows)^[i + 1] g₀ = (next D.rows)^[n] g₀ :=
      ⟨n + m - 1, by
        rw [show n + m - 1 + 1 = n + m by omega, Function.iterate_add_apply, hm]⟩
    have hprev := hg₀.iterate_next D.isSliced i
    rw [Function.iterate_succ_apply'] at hi
    refine List.mem_map.2 ⟨_, hmem i, ?_⟩
    rw [← hi, next, hprev.exit.cross_cross D.isSliced, hprev.exit_exit]

/-- **Sets that no piece leaves** contain every component that they meet. -/
theorem mem_walk_of_forall_piece (Q : ℕ × ℕ → Prop)
    (hQ : ∀ g, IsEnd D.rows g → Q (Level.cutPoint g) → Q (Level.cutPoint (exit D.rows g)))
    {c : Fin k} {x y : ℕ × ℕ} (hx : x ∈ D.walk c) (hy : y ∈ D.walk c) (h : Q x) : Q y := by
  obtain ⟨g₀, m, hg₀, -, hm, hw⟩ := D.exists_entrance c (List.ne_nil_of_mem hx)
  rw [hw] at hx hy
  obtain ⟨gx, hgx, rfl⟩ := List.mem_map.1 hx
  obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hy
  obtain ⟨n, hn, rfl⟩ := List.mem_iterate.1 hgx
  obtain ⟨p, hp, rfl⟩ := List.mem_iterate.1 hgy
  have hup : ∀ d, Q (Level.cutPoint ((next D.rows)^[n + d] g₀)) := by
    intro d
    induction d with
    | zero => exact h
    | succ d ih =>
      have hd := hg₀.iterate_next D.isSliced (n + d)
      rw [← Nat.add_assoc, Function.iterate_succ_apply', next,
        cutPoint_cross (hd.exit.isOuter D.isSliced)]
      exact hQ _ hd ih
  have := hup (p + m - n)
  rwa [show n + (p + m - n) = p + m by omega, Function.iterate_add_apply, hm] at this

variable {D}

/-- The row of a level. -/
theorem layer_rows {j : ℕ} (hj : j < D.levels.length) : layer D.rows j = D.levels[j].row :=
  Diagram.Sliced.layer_eq_of_getElem?
    (by simp [Kontsevich.ParenthesizedDiagram.rows, List.getElem?_eq_getElem hj])

/-- A strand through a level stays on its component. -/
theorem mem_walk_thru_iff {j : ℕ} (hj : j < D.levels.length) {p : ℕ}
    (hp : p < D.levels[j].above.length) (hne : ¬ D.levels[j].IsCupEnd p) (c : Fin k) :
    (j + 1, D.levels[j].thru p) ∈ D.walk c ↔ (j, p) ∈ D.walk c := by
  obtain ⟨he, hlt, -⟩ := simpleThrough_row hp hne
  have htop : IsEnd D.rows (j, true, p) := by
    show p < simpleEnds (layer D.rows j) true
    rw [layer_rows hj, simpleEnds_row.1]
    exact hp
  have hexit : exit D.rows (j, true, p) = (j, false, D.levels[j].thru p) := by
    show (j, simpleThrough (layer D.rows j) (true, p)) = _
    rw [layer_rows hj, he]
  constructor
  · intro h
    have := mem_walk_cutPoint_exit D (g := exit D.rows (j, true, p)) htop.exit
      (by rwa [hexit])
    rwa [htop.exit_exit] at this
  · intro h
    have := mem_walk_cutPoint_exit D htop (show Level.cutPoint (j, true, p) ∈ _ from h)
    rwa [hexit] at this

/-- The two ends of a maximum lie on one component. -/
theorem mem_walk_cap_iff {j : ℕ} (hj : j < D.levels.length) {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hl : D.levels[j] = .cap t i (hi := hi)) (c : Fin k) :
    (j + 1, i + 1) ∈ D.walk c ↔ (j + 1, i) ∈ D.walk c := by
  have hend : ∀ a, a = i ∨ a = i + 1 → IsEnd D.rows (j, false, a) := fun a ha => by
    show a < simpleEnds (layer D.rows j) false
    rw [layer_rows hj, simpleEnds_row.2, hl, (width_cap t i hi).2]
    omega
  obtain ⟨h₁, h₂⟩ := simpleThrough_row_cap t i (hi := hi)
  have he₁ : exit D.rows (j, false, i) = (j, false, i + 1) := by
    show (j, simpleThrough (layer D.rows j) (false, i)) = _
    rw [layer_rows hj, hl, h₁]
  have he₂ : exit D.rows (j, false, i + 1) = (j, false, i) := by
    show (j, simpleThrough (layer D.rows j) (false, i + 1)) = _
    rw [layer_rows hj, hl, h₂]
  constructor
  · intro h
    have := mem_walk_cutPoint_exit D (hend _ (Or.inr rfl)) (c := c) h
    rwa [he₂] at this
  · intro h
    have := mem_walk_cutPoint_exit D (hend _ (Or.inl rfl)) (c := c) h
    rwa [he₁] at this

/-! ### The places of a ring -/

/-- The place on the cut below some levels to which they carry the place `p` of the cut above. -/
def trackPlace (ls : List Level.Shape) (p : ℕ) : ℕ := ls.foldl (fun q l => l.thru q) p

/-- Places are carried through two runs one after the other. -/
theorem trackPlace_append (ls ls' : List Level.Shape) (p : ℕ) :
    trackPlace (ls ++ ls') p = trackPlace ls' (trackPlace ls p) :=
  List.foldl_append

/-- A place is carried through the first level and then through the others. -/
theorem trackPlace_cons (l : Level.Shape) (ls : List Level.Shape) (p : ℕ) :
    trackPlace (l :: ls) p = trackPlace ls (l.thru p) :=
  rfl

/-- A move of brackets moves no place. -/
theorem thru_move (rev : Bool) (t : FreeMagma Unit) (A B C : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) (p : ℕ) : (Level.Shape.move rev t i A B C (hi := hi)).thru p = p :=
  rfl

/-- A level through which all strands go, the first one staying in its place. -/
def FixesFirst (l : Level.Shape) : Prop :=
  (∀ p q, l.thru p = l.thru q → p = q) ∧ l.thru 0 = 0 ∧ ∀ p, ¬ l.IsCupEnd p ∧ ¬ l.IsCapEnd p

/-- A crossing away from the first strand leaves it in its place. -/
theorem fixesFirst_crossing (pos : Bool) (t : FreeMagma Unit) {i : ℕ} (hi : i < t.length)
    (h0 : 0 < i) : FixesFirst (.crossing pos t i (hi := hi)) := by
  refine ⟨fun p q h => ?_, ?_, fun p => ⟨id, id⟩⟩
  · simp only [thru] at h
    split_ifs at h <;> omega
  · show (if (0 : ℕ) = i then i + 1 else if (0 : ℕ) = i + 1 then i else 0) = 0
    rw [if_neg h0.ne, if_neg (Nat.succ_ne_zero i).symm]

/-- A change of brackets leaves the first strand in its place. -/
theorem fixesFirst_move (rev : Bool) (t : FreeMagma Unit) (A B C : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) : FixesFirst (.move rev t i A B C (hi := hi)) :=
  ⟨fun _ _ h => h, rfl, fun _ => ⟨id, id⟩⟩

/-- Passing a bundle to the left away from the first strand leaves it in its place. -/
theorem fixesFirst_of_mem_passLeft (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length), 0 < i → ∀ l ∈ passLeft pos P t i hi, FixesFirst l
  | .of _, t, i, hi, h0, l, hl => by
    obtain rfl := List.mem_singleton.1 hl
    exact fixesFirst_crossing pos t hi h0
  | .mul A B, t, i, hi, h0, l, hl => by
    simp only [passLeft, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl | hl | rfl
    all_goals first
      | exact fixesFirst_move ..
      | exact fixesFirst_of_mem_passLeft pos _ _ _ _ (by omega) l hl

/-- Passing a bundle to the right away from the first strand leaves it in its place. -/
theorem fixesFirst_of_mem_passRight (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length), 0 < i → ∀ l ∈ passRight pos P t i hi, FixesFirst l
  | .of _, t, i, hi, h0, l, hl => by
    obtain rfl := List.mem_singleton.1 hl
    exact fixesFirst_crossing pos t hi h0
  | .mul A B, t, i, hi, h0, l, hl => by
    simp only [passRight, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl | hl | rfl
    all_goals first
      | exact fixesFirst_move ..
      | exact fixesFirst_of_mem_passRight pos _ _ _ _ (by omega) l hl

/-- The levels of a pass to the right carry the strand past the bundle to the right. -/
theorem trackPlace_passRight (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
    trackPlace (passRight pos P t i hi) i = i + P.length
  | .of _, t, i, hi => by simp [passRight, trackPlace, thru, FreeMagma.length]
  | .mul A B, t, i, hi => by
    simp only [passRight, trackPlace_cons, trackPlace_append, thru_move]
    rw [trackPlace_passRight pos A, trackPlace_passRight pos B]
    show _ = i + (A.length + B.length)
    exact Nat.add_assoc _ _ _

/-- The levels of a pass to the left carry the strand past the bundle to the left. -/
theorem trackPlace_passLeft (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
    trackPlace (passLeft pos P t i hi) (i + P.length) = i
  | .of _, t, i, hi => by simp [passLeft, trackPlace, thru, FreeMagma.length]
  | .mul A B, t, i, hi => by
    simp only [passLeft, trackPlace_cons, trackPlace_append, thru_move,
      show i + (A.mul B).length = i + A.length + B.length from (Nat.add_assoc _ _ _).symm]
    rw [trackPlace_passLeft pos B, trackPlace_passLeft pos A]
    rfl

/-- The middle levels of a ring round a bundle leave the first strand in its place. -/
theorem fixesFirst_of_mem_ringBundleLeftMiddle (pos : Bool) (P t : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) : ∀ l ∈ ringBundleLeftMiddle pos P t i hi, FixesFirst l := by
  intro l hl
  simp only [ringBundleLeftMiddle, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    at hl
  rcases hl with rfl | hl | hl | rfl
  · exact fixesFirst_move ..
  · exact fixesFirst_of_mem_passRight pos _ _ _ _ (Nat.succ_pos i) l hl
  · exact fixesFirst_of_mem_passLeft pos _ _ _ _ (Nat.succ_pos i) l hl
  · exact fixesFirst_move ..

/-- The winding side of a ring returns to its place. -/
theorem trackPlace_ringBundleLeftMiddle (pos : Bool) (P t : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) : trackPlace (ringBundleLeftMiddle pos P t i hi) (i + 1) = i + 1 := by
  simp only [ringBundleLeftMiddle, trackPlace_cons, trackPlace_append, thru_move]
  rw [trackPlace_passRight, trackPlace_passLeft]
  rfl

/-- Levels that leave the first strand in its place carry it to the first place. -/
theorem trackPlace_first {ls : List Level.Shape} (h : ∀ l ∈ ls, FixesFirst l) :
    trackPlace ls 0 = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    show trackPlace ls (l.thru 0) = 0
    rw [(h l List.mem_cons_self).2.1]
    exact ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

/-- The point is one of the two points of a ring on a cut inside it, `u` being the number of the
levels above the ring and `ls` the levels between its maximum and its minimum. -/
def IsRingPlace (u : ℕ) (ls : List Level.Shape) (y : ℕ × ℕ) : Prop :=
  ∃ d ≤ ls.length, y.1 = u + 1 + d ∧ (y.2 = 0 ∨ y.2 = trackPlace (ls.take d) 1)

/-- **The component of a ring.**  In a diagram with the levels of a ring at the left of a bundle,
the component through the first place under the maximum of the ring consists of the points of the
ring. -/
theorem mem_walk_ringBundleLeft_iff {up down : List Level.Shape} {pos : Bool}
    {P t : FreeMagma Unit} {hi : 0 < t.length}
    (hl : D.levels = up ++ (ringBundleLeftShapes pos P t 0 hi ++ down)) {c : Fin k}
    (hc : (up.length + 1, 0) ∈ D.walk c) (y : ℕ × ℕ) :
    y ∈ D.walk c ↔ IsRingPlace up.length (ringBundleLeftMiddle pos P t 0 hi) y := by
  set ls := ringBundleLeftMiddle pos P t 0 hi with hls
  set u := up.length with hu
  rw [ringBundleLeftShapes, ← hls] at hl
  have hfix := fixesFirst_of_mem_ringBundleLeftMiddle pos P t hi
  rw [← hls] at hfix
  have htrack : trackPlace ls 1 = 1 := trackPlace_ringBundleLeftMiddle pos P t hi
  have hlen : u + ls.length + 1 < D.levels.length := by
    rw [hl]
    simp only [List.length_append, List.length_cons]
    omega
  have hget : ∀ (j : ℕ) (hj : j < D.levels.length),
      (j = u → D.levels[j] = .cap (graftLeaf (.of () * P) t 0) 0
          (hi := leaf_lt_leftRingTree P t hi)) ∧
      (∀ d (hd : d < ls.length), j = u + 1 + d → D.levels[j] = ls[d]) ∧
      (j = u + 1 + ls.length → D.levels[j] = .cup (graftLeaf (.of () * P) t 0) 0
          (hi := leaf_lt_leftRingTree P t hi)) := by
    intro j hj
    refine ⟨fun e => ?_, fun d hd e => ?_, fun e => ?_⟩ <;> subst e <;>
      simp only [hl, hu]
    · rw [List.getElem_append_right le_rfl]
      simp
    · rw [List.getElem_append_right (by omega)]
      simp only [show up.length + 1 + d - up.length = d + 1 by omega, List.cons_append,
        List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hd]
    · rw [List.getElem_append_right (by omega)]
      simp only [show up.length + 1 + ls.length - up.length = ls.length + 1 by omega,
        List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
      simp
  have htake : ∀ d (hd : d < ls.length) p,
      trackPlace (ls.take (d + 1)) p = ls[d].thru (trackPlace (ls.take d) p) := fun d hd p => by
    rw [List.take_succ_eq_append_getElem hd, trackPlace_append]
    rfl
  constructor
  · -- no piece leaves the places of the ring
    intro hy
    refine mem_walk_of_forall_piece D (IsRingPlace u ls) (fun g hg hQ => ?_) hc hy
      ⟨0, Nat.zero_le _, rfl, Or.inl rfl⟩
    obtain ⟨j, b, a⟩ := g
    obtain ⟨d, hd, h1, h2⟩ := hQ
    have hj : j < D.levels.length := by
      have := Diagram.Sliced.lt_length_of_lt_simpleEnds hg
      simpa [Kontsevich.ParenthesizedDiagram.rows] using this
    have ha : a < simpleEnds D.levels[j].row b := by rw [← layer_rows hj]; exact hg
    show IsRingPlace u ls (Level.cutPoint (j, simpleThrough (layer D.rows j) (b, a)))
    rw [layer_rows hj]
    obtain ⟨hcap, hmid, hcup⟩ := hget j hj
    cases b
    · -- from below
      simp only [Level.cutPoint, Bool.false_eq_true, if_false] at h1 h2
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [hcap (by omega)]
        obtain ⟨e₁, e₂⟩ := simpleThrough_row_cap (graftLeaf (.of () * P) t 0) 0
          (hi := leaf_lt_leftRingTree P t hi)
        rcases h2 with rfl | rfl
        · rw [e₁]
          exact ⟨0, hd, by simp [Level.cutPoint]; omega, Or.inr rfl⟩
        · rw [show trackPlace (ls.take 0) 1 = 0 + 1 from rfl, e₂]
          exact ⟨0, hd, by simp [Level.cutPoint]; omega, Or.inl rfl⟩
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hl' := hmid d (by omega) (by omega)
        obtain ⟨hinj, hzero, hne⟩ := hfix _ (List.getElem_mem (by omega : d < ls.length))
        rw [hl'] at ha ⊢
        rw [simpleEnds_row.2] at ha
        obtain ⟨p, hp, hpne, hpa⟩ := exists_thru_eq ha (hne a).2
        obtain ⟨e, -, -⟩ := simpleThrough_row hp hpne
        have hexit := Diagram.simpleThrough_simpleThrough_of_lt (s := ls[d].row) (x := (true, p))
          (by rw [simpleEnds_row.1]; exact hp)
        rw [e, hpa] at hexit
        rw [hexit]
        refine ⟨d, by omega, by simp [Level.cutPoint]; omega, ?_⟩
        simp only [Level.cutPoint]
        rcases h2 with rfl | h2
        · exact Or.inl (hinj p 0 (hpa.trans hzero.symm))
        · exact Or.inr (hinj _ _ (hpa.trans (h2.trans (htake d (by omega) 1))))
    · -- from above
      simp only [Level.cutPoint, if_true] at h1 h2
      rcases eq_or_ne d ls.length with rfl | hdn
      · rw [hcup (by omega)]
        obtain ⟨e₁, e₂⟩ := simpleThrough_row_cup (graftLeaf (.of () * P) t 0) 0
          (hi := leaf_lt_leftRingTree P t hi)
        rw [List.take_length, htrack] at h2
        rcases h2 with rfl | rfl
        · rw [e₁]
          exact ⟨_, le_rfl, by simp [Level.cutPoint]; omega,
            Or.inr (by rw [List.take_length, htrack]; rfl)⟩
        · rw [show (1 : ℕ) = 0 + 1 from rfl, e₂]
          exact ⟨_, le_rfl, by simp [Level.cutPoint]; omega, Or.inl rfl⟩
      · have hd' : d < ls.length := lt_of_le_of_ne hd hdn
        have hl' := hmid d hd' h1
        obtain ⟨-, hzero, hne⟩ := hfix _ (List.getElem_mem hd')
        rw [hl'] at ha ⊢
        rw [simpleEnds_row.1] at ha
        obtain ⟨e, -, -⟩ := simpleThrough_row ha (hne a).1
        rw [e]
        refine ⟨d + 1, hd', by simp [Level.cutPoint]; omega, ?_⟩
        simp only [Level.cutPoint]
        rcases h2 with rfl | rfl
        · exact Or.inl hzero
        · exact Or.inr (htake d hd' 1).symm
  · -- the strands of the ring reach all its places
    rintro ⟨d, hd, h1, h2⟩
    have hstart : ∀ p, (p = 0 ∨ p = 1) → (u + 1, p) ∈ D.walk c := by
      rintro p (rfl | rfl)
      · exact hc
      · exact (mem_walk_cap_iff (by omega) ((hget u (by omega)).1 rfl) c).2 hc
    have hgo : ∀ d (hd : d ≤ ls.length) p, (p = 0 ∨ p = 1) →
        (u + 1 + d, trackPlace (ls.take d) p) ∈ D.walk c := by
      intro d hd
      induction d with
      | zero => exact hstart
      | succ d ih =>
        intro p hp
        have hd' : d < ls.length := hd
        have hmem := ih hd'.le p hp
        have hj : u + 1 + d < D.levels.length := by omega
        have hl' := (hget _ hj).2.1 d hd' rfl
        rw [htake d hd', ← Nat.add_assoc]
        obtain ⟨-, hw⟩ := D.mem_cutPoints_iff.1 (D.mem_cutPoints_of_mem_walk hmem)
        rw [cutWidth_eq hj] at hw
        have h := mem_walk_thru_iff hj hw (by
            rw [hl']; exact ((hfix _ (List.getElem_mem hd')).2.2 _).1) c
        rw [hl'] at h
        exact h.2 hmem
    obtain ⟨a, b⟩ := y
    simp only at h1 h2
    subst h1
    rcases h2 with rfl | rfl
    · simpa [trackPlace_first fun l hl => hfix l (List.mem_of_mem_take hl)] using
        hgo d hd 0 (Or.inl rfl)
    · exact hgo d hd 1 (Or.inr rfl)

end SkeinStructure.LoopExpansion
