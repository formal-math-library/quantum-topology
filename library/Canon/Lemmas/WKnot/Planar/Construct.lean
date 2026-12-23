/-
Planar diagrams with given Gauss diagrams.
-/
import Canon.Lemmas.WKnot.Planar.Connect
import Canon.Lemmas.WKnot.Planar.RealMoves

/-!
# Drawing Gauss diagrams

Every Gauss diagram is drawn in the plane, and every move of Gauss diagrams is a move of planar
diagrams.

## Main results

* `WKnot.PlanarDiagram.exists_diagram`: planar diagrams with a given Gauss diagram.
* `WKnot.PlanarDiagram.exists_step_of_vMove`, `WKnot.PlanarDiagram.exists_step_of_ocMove`: planar
  diagrams that differ by a given move.
-/

namespace WKnot

open PlanarSlice

variable {α ι : Type*}

/-! ### Cutting a word into blocks -/

/-- A valid word consists of the two letters of each of its arrows. -/
theorem Valid.perm_flatMap {g : List (ι ⊕ ι)} (h : Valid g) :
    g.Perm ((tails g).flatMap fun a => [.inl a, .inr a]) := by
  refine (perm_tails_heads g).trans (((h.2.map _).append_left _).trans ?_)
  rw [List.map_eq_flatMap, List.map_eq_flatMap]
  exact List.flatMap_append_perm _ _ _

/-- A valid word is cut into its letters. -/
theorem Valid.exists_blocks {g : List (ι ⊕ ι)} (hv : Valid g) {ts as : List ι}
    (h : (tails g).Perm (ts ++ as)) : ∃ bs : List (List (ι ⊕ ι)), bs.flatten = g ∧
      bs.Perm ((ts.flatMap fun a => [[.inl a], [.inr a]]) ++
        as.flatMap fun a => [[.inl a], [.inr a]]) := by
  refine ⟨g.map fun x => [x], by rw [← List.flatMap_def, List.flatMap_singleton'], ?_⟩
  refine (hv.perm_flatMap.map _).trans ?_
  rw [← List.flatMap_append, List.map_flatMap]
  exact h.flatMap_right _

/-- Blocks without common letters are different. -/
theorem nodup_of_nodup_flatten {bs : List (List α)} (h : bs.flatten.Nodup) (h0 : [] ∉ bs) :
    bs.Nodup := by
  rw [List.nodup_flatten] at h
  refine h.2.imp_of_mem fun {b c} hb _ hbc => ?_
  rintro rfl
  have h1 : b = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => hbc hx hx
  exact h0 (h1 ▸ hb)

/-- The letters `x` and `y` that a strand meets from below, in their order along the arc. -/
def pair (u : Bool) (x y : α) : List α := if u then [x, y] else [y, x]

@[simp] theorem pair_ne_nil {u : Bool} {x y : α} : pair u x y ≠ [] := by
  cases u <;> simp [pair]

@[simp] theorem length_pair {u : Bool} {x y : α} : (pair u x y).length = 2 := by
  cases u <;> rfl

theorem map_pair {β : Type*} (f : α → β) (u : Bool) (x y : α) :
    (pair u x y).map f = pair u (f x) (f y) := by
  cases u <;> rfl

theorem pair_comm {u v : Bool} (h : u ≠ v) (x y : α) : pair u y x = pair v x y := by
  cases u <;> cases v <;> simp_all [pair]

/-- The letter of the left strand at a crossing, which is the upper one if `o` holds. -/
def letter (o : Bool) (a : ι) : ι ⊕ ι := if o then .inl a else .inr a

/-- Two letters that stand next to each other are joined to one block. -/
theorem exists_merge {bs Z : List (List α)} {x y : α} (h : bs.Perm ([x] :: [y] :: Z))
    (hn : bs.flatten.Nodup) (hZ : [] ∉ Z) (hxy : [x, y] <:+: bs.flatten) :
    ∃ bs' : List (List α), bs'.flatten = bs.flatten ∧ bs'.Perm ([x, y] :: Z) := by
  obtain ⟨U, W, rfl⟩ := List.append_of_mem (h.mem_iff.2 List.mem_cons_self)
  have h1 : (U ++ W).Perm ([y] :: Z) := (List.perm_middle.symm.trans h).cons_inv
  obtain ⟨P, R, hPR⟩ := hxy
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc, List.cons_append,
    List.nil_append] at hPR hn
  have hn' := hPR ▸ hn
  rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hn hn'
  obtain ⟨rfl, -, h2⟩ := (List.append_cons_inj_of_notMem hn'.1.1 hn'.1.2).1 hPR
  obtain _ | ⟨_ | ⟨z, B⟩, W⟩ := W
  · simp at h2
  · have h3 := h1.mem_iff (a := [])
    simp [hZ] at h3
  · obtain ⟨rfl, rfl⟩ : y = z ∧ R = B ++ W.flatten := by simpa using h2
    have h3 := hn'.2
    rw [List.nodup_middle, List.nodup_cons] at h3
    obtain rfl : B = [] := by
      have h4 : [y] ∈ U ++ (y :: B) :: W := h1.mem_iff.2 List.mem_cons_self
      rw [List.mem_append, List.mem_cons] at h4
      simp only [List.mem_append, List.mem_flatten, not_or, not_exists, not_and] at h3
      obtain h4 | h4 | h4 := h4
      · exact absurd (List.mem_singleton_self y) (h3.1.1 _ h4)
      · exact (List.cons.inj h4).2.symm
      · exact absurd (List.mem_singleton_self y) (h3.1.2.2 _ h4)
    exact ⟨U ++ [x, y] :: W, by simp, List.perm_middle.trans
      (.cons _ (List.perm_middle.symm.trans h1).cons_inv)⟩

/-- The same for letters in any order. -/
theorem exists_merge_pair {bs Z : List (List α)} {x y : α} {u : Bool}
    (h : bs.Perm ([x] :: [y] :: Z)) (hn : bs.flatten.Nodup) (hZ : [] ∉ Z)
    (hxy : pair u x y <:+: bs.flatten) :
    ∃ bs' : List (List α), bs'.flatten = bs.flatten ∧ bs'.Perm (pair u x y :: Z) := by
  cases u
  exacts [exists_merge (h.trans (.swap _ _ _)) hn hZ hxy, exists_merge h hn hZ hxy]

namespace PlanarDiagram

/-- **Every Gauss diagram is the Gauss diagram of a planar diagram.** -/
theorem exists_diagram (G : LongGaussDiagram) : ∃ D : PlanarDiagram, D.HasGaussDiagram G := by
  have hv := G.valid_word
  obtain ⟨bs, hbs, h⟩ := hv.exists_blocks (ts := []) (as := tails G.word) (.refl _)
  obtain ⟨v, hf, hr, hc⟩ := exists_crossings (tails G.word) [] bs
    (nodup_of_nodup_flatten (hbs ▸ hv.nodup) fun h0 => by simpa using h.mem_iff.1 h0) h [] (.refl _)
  rw [hbs] at hr
  exact ⟨⟨v, hf, by simpa using hc false fun _ => false⟩, _, hr, .refl _⟩

/-! ### The moves -/

variable [DecidableEq ι] {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}

/-- A diagram that is read in three parts. -/
theorem hasGaussDiagram_of_parts {D : PlanarDiagram} {u l v : List PlanarSlice}
    {R S : List (ℕ × Bool)} {c₁ c₂ c₃ : List (ι × ℤˣ)} (hv : Valid g) (hD : D.slices = u ++ l ++ v)
    (h1 : Reads g u [(0, true)] R c₁) (h2 : Reads g l R S c₂)
    (h3 : Reads g v S [(g.length, true)] c₃) (hp : (c₁ ++ c₂ ++ c₃).Perm (tails g)) :
    D.HasGaussDiagram (.ofWord g) :=
  hasGaussDiagram_ofWord hv (hD ▸ reads_append.2 ⟨S, c₁ ++ c₂, c₃, rfl,
    reads_append.2 ⟨R, c₁, c₂, rfl, h1, h2⟩, h3⟩) hp

/-- Two diagrams that differ by a move. -/
theorem exists_step {M : List PlanarSlice → List PlanarSlice → Prop} {u l l' v : List PlanarSlice}
    (hM : M l l') (h : IsotopyMove l l' ∨ VirtualMove l l' ∨ RealMove l l' ∨ OverMove l l')
    (hf : Fits 1 (u ++ l ++ v) 1) (hf' : Fits 1 (u ++ l' ++ v) 1)
    (hc : colourings (u ++ l ++ v) [false] = 1) : ∃ D D' : PlanarDiagram,
      D.slices = u ++ l ++ v ∧ D'.slices = u ++ l' ++ v ∧ D.Step M D' :=
  ⟨⟨_, hf, hc⟩, ⟨_, hf', (colourings_congr (R := [false]) h hf hf').symm.trans hc⟩, rfl, rfl,
    u, v, l, l', hM, rfl, rfl⟩

/-- A curl that is first passed from the left. -/
theorem exists_spin (hv : Valid g) {a : ι × ℤˣ} (ha : a ∈ tails g) {b : Bool}
    (hb : a.2 = if b then 1 else -1) (h : pair b (.inl a) (.inr a) <:+: g) :
    ∃ D D' : PlanarDiagram, D.HasGaussDiagram (.ofWord g) ∧
      D'.HasGaussDiagram (.ofWord (swapLetters (.inl a) (.inr a) g)) ∧ D.Step RealMove D' := by
  set as := (tails g).erase a
  set Z : List (List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) := as.flatMap fun a => [[.inl a], [.inr a]]
  set P : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)) := pair b (.inl a) (.inr a) with hP
  have h1 : (tails g).Perm (a :: as) := List.perm_cons_erase ha
  obtain ⟨bs, hbs, h2⟩ := hv.exists_blocks (ts := [a]) h1
  obtain ⟨bs, hbs', h2⟩ := exists_merge_pair (Z := Z) h2 (hbs ▸ hv.nodup) (by simp [Z]) (hbs ▸ h)
  replace hbs := hbs'.trans hbs
  obtain ⟨v, hf, hr, hc⟩ := exists_crossings as [P] bs (nodup_of_nodup_flatten (hbs ▸ hv.nodup)
    fun h => by simpa [Z] using h2.mem_iff.1 h) h2 _ (perm_ends [(P, true)])
  have h3 := fun i hi => getElem?_flatten_start (h2.mem_iff.2 List.mem_cons_self) (i := i) hi
  rw [hbs] at hr h3
  set s := start bs P
  replace hr : Reads g v [(0, true), (s + 2, true), (s, false)] [(g.length, true)] as := by
    simpa [blockLabel, hP] using hr
  have hu : Reads g [.min 1] [(0, true)] [(0, true), (s, true), (s, false)] [] :=
    (reads_min_succ (A := []) (p := 0) rfl).2 ⟨(s, true), rfl, rfl⟩
  have hl : Reads g [.min 2, cross 1 (some b), .max 2] [(0, true), (s, true), (s, false)]
      [(0, true), (s + 2, true), (s, false)] [a] :=
    (reads_min_succ (A := [(0, true)]) (p := 1) rfl).2 ⟨(s + 1, true),
        (reads_real_succ (A := []) (p := 0) rfl).2 ⟨s, s + 1, a, [], rfl, rfl, rfl,
          (h3 0 (by simp)).trans (by cases b <;> rfl), (h3 1 (by simp)).trans (by cases b <;> rfl),
          by rw [hb]; cases b <;> rfl,
          (reads_max_succ (A := [(0, true)]) (p := 1) rfl).2 ⟨rfl, rfl, rfl⟩⟩⟩
  have hM := RealMove.spin 1 b
  obtain ⟨D, D', hD, hD', h⟩ := exists_step (u := [.min 1]) (v := v) hM (.inr (.inr (.inl hM)))
    (by simpa [Fits, pos, inp, out] using hf) (by simpa [Fits, pos, inp, out] using hf) (by
      have h4 := fun y => hc false fun _ => y
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h4
      simp [colourings, h4])
  obtain ⟨a', ha', -, h4⟩ := hasGaussDiagram_spin hv hD' hu hl hr h1.symm
  obtain rfl : a = a' := by simpa using ha'
  exact ⟨D, D', hasGaussDiagram_of_parts hv hD hu hl hr h1.symm, h4, h⟩

/-- Two strands one of which, the left one if `o` holds, crosses the other twice from above. They
run upwards if `u` and `v` hold. -/
theorem exists_cancel (hv : Valid g) {a b : ι × ℤˣ} (ha : a ∈ tails g) (hb : b ∈ tails g)
    (hab : b.2 = -a.2) {o u v : Bool} (ho : a.2 = if o = (u == v) then 1 else -1)
    (h : pair u (letter o a) (letter o b) <:+: g)
    (h' : pair v (letter (!o) a) (letter (!o) b) <:+: g) :
    ∃ D D' : PlanarDiagram, D.HasGaussDiagram (.ofWord g) ∧
      D'.HasGaussDiagram (.ofWord (deleteArrow b (deleteArrow a g))) ∧ D.Step RealMove D' := by
  have hne : b ≠ a := fun h => by
    rw [h] at hab
    obtain h | h := Int.units_eq_one_or a.2 <;> simp [h] at hab
  set as := ((tails g).erase a).erase b
  set Z : List (List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) := as.flatMap fun a => [[.inl a], [.inr a]]
  set L := pair u (letter o a) (letter o b) with hL
  set R := pair v (letter (!o) a) (letter (!o) b) with hR
  have h1 : (tails g).Perm (a :: b :: as) := (List.perm_cons_erase ha).trans
    (.cons _ (List.perm_cons_erase ((List.mem_erase_of_ne hne).2 hb)))
  obtain ⟨bs, hbs, h2⟩ := hv.exists_blocks (ts := [a, b]) h1
  replace h2 : bs.Perm
      ([letter (!o) a] :: [letter (!o) b] :: [letter o a] :: [letter o b] :: Z) := by
    refine h2.trans ?_
    cases o
    · exact .cons _ (.swap _ _ _)
    · exact (List.Perm.swap _ _ _).trans
        (.cons _ ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))
  obtain ⟨bs, hbs', h2⟩ := exists_merge_pair h2 (hbs ▸ hv.nodup) (by simp [Z]) (hbs ▸ h')
  replace hbs := hbs'.trans hbs
  obtain ⟨bs, hbs', h2⟩ := exists_merge_pair (h2.trans (List.perm_append_comm_assoc [R]
    [[letter o a], [letter o b]] Z)) (hbs ▸ hv.nodup) (by simp [Z, hR]) (hbs ▸ h)
  replace hbs := hbs'.trans hbs
  replace h2 : bs.Perm ([L, R] ++ Z) := h2
  have hn := nodup_of_nodup_flatten (hbs ▸ hv.nodup) fun h => by
    simpa [Z, hL, hR] using h2.mem_iff.1 h
  obtain ⟨w, hf, hr, hc⟩ := exists_crossings as [L, R] bs hn h2 [(L, u), (R, v), (R, !v), (L, !u)]
    ((List.Perm.append_left [(L, u), (R, v)] (List.reverse_perm [(L, !u), (R, !v)])).trans
      (perm_ends [(L, u), (R, v)]))
  have h3 := fun i hi => getElem?_flatten_start (h2.mem_iff.2 (by simp : L ∈ _)) (i := i) hi
  have h4 := fun i hi => getElem?_flatten_start (h2.mem_iff.2 (by simp : R ∈ _)) (i := i) hi
  rw [hbs] at hr h3 h4
  set s := start bs L
  set t := start bs R
  set x := (s + if u then 0 else 2, u)
  set y := (t + if v then 0 else 2, v)
  replace hr : Reads g w [(0, true), (s + if u then 2 else 0, u), (t + if v then 2 else 0, v),
      (y.1, !v), (x.1, !u)] [(g.length, true)] as := by
    have hL2 : L.length = 2 := length_pair
    have hR2 : R.length = 2 := length_pair
    cases u <;> cases v <;> simpa [blockLabel, hL2, hR2, x, y, s, t] using hr
  have hu : Reads g [.min 1, .min 2] [(0, true)] [(0, true), x, y, (y.1, !v), (x.1, !u)] [] :=
    (reads_min_succ (A := []) (p := 0) rfl).2 ⟨x, (reads_min_succ (A := [(0, true)]) (p := 1) rfl).2
      ⟨y, rfl, rfl⟩⟩
  have hl : Reads g [cross 1 (some o), cross 1 (some !o)] [(0, true), x, y, (y.1, !v), (x.1, !u)]
      [(0, true), (s + if u then 2 else 0, u), (t + if v then 2 else 0, v), (y.1, !v), (x.1, !u)]
        [a, b] := by
    refine (reads_real_succ (A := []) (p := 0) rfl).2 ⟨s + if u then 0 else 1,
      t + if v then 0 else 1, a, [b], ?_, ?_, rfl, ?_, ?_, ho,
        (reads_real_succ (A := []) (p := 0) rfl).2 ⟨t + if v then 1 else 0,
          s + if u then 1 else 0, b, [], ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl⟩⟩
    · cases u <;> rfl
    · cases v <;> rfl
    · refine (h3 (if u then 0 else 1) (by cases u <;> simp [hL])).trans ?_
      cases u <;> cases o <;> rfl
    · refine (h4 (if v then 0 else 1) (by cases v <;> simp [hR])).trans ?_
      cases v <;> cases o <;> rfl
    · cases v <;> rfl
    · cases u <;> rfl
    · refine (h4 (if v then 1 else 0) (by cases v <;> simp [hR])).trans ?_
      cases v <;> cases o <;> rfl
    · refine (h3 (if u then 1 else 0) (by cases u <;> simp [hL])).trans ?_
      cases u <;> cases o <;> rfl
    · rw [hab, ho]
      cases u <;> cases v <;> cases o <;> rfl
    · cases u <;> cases v <;> rfl
  have hM := RealMove.cancel 1 o
  obtain ⟨D, D', hD, hD', h⟩ := exists_step (u := [.min 1, .min 2]) (v := w) hM
    (.inr (.inr (.inl hM))) (by simpa [Fits, pos, inp, out] using hf)
    (by simpa [Fits, pos, inp, out] using hf) (by
      have hRL : R ≠ L := by
        rintro h
        rw [h] at h2
        simpa using h2.nodup_iff.1 hn
      have h5 : ∀ x y, colourings w [false, x, y, y, x] = if x = false ∧ y = false then 1 else 0 :=
        fun x y => by simpa [hRL] using hc false fun p => if p = L then x else y
      simp [colourings, h5])
  obtain ⟨a', b', hab', -, -, -, h5⟩ := hasGaussDiagram_cancel hv hD' hu hl hr h1.symm
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using hab'
  exact ⟨D, D', hasGaussDiagram_of_parts hv hD hu hl hr h1.symm, h5, h⟩

omit [DecidableEq ι] in
/-- Three minima one inside the other. -/
theorem reads_minima (o x y z : ℕ × Bool) : Reads g [.min 1, .min 2, .min 3] [o]
    [o, x, y, z, (z.1, !z.2), (y.1, !y.2), (x.1, !x.2)] [] :=
  (reads_min_succ (A := []) (p := 0) rfl).2 ⟨x, (reads_min_succ (A := [o]) (p := 1) rfl).2
    ⟨y, (reads_min_succ (A := [o, x]) (p := 2) rfl).2 ⟨z, rfl, rfl⟩⟩⟩

/-- Three blocks that are passed side by side, the first one upwards, the others upwards if `v` and
`w` hold, where the order of the strands is reversed, are connected by further slices. -/
theorem exists_three (hv : Valid g) (as : List (ι × ℤˣ)) {bs : List (List ((ι × ℤˣ) ⊕ (ι × ℤˣ)))}
    (hbs : bs.flatten = g) {P P' P'' : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}
    (h0 : P'' ≠ [] ∧ P' ≠ [] ∧ P ≠ [])
    (hp : bs.Perm ([P'', P', P] ++ as.flatMap fun a => [[.inl a], [.inr a]])) (v w : Bool) :
    ∃ k, Fits 7 k 1 ∧ Reads g k ((0, true) :: [(P'', w), (P', v), (P, true), (P'', !w), (P', !v),
      (P, false)].map (blockLabel bs)) [(g.length, true)] as ∧
        ∀ x y z, colourings k [false, z, y, x, z, y, x] =
          if z = false ∧ y = false ∧ x = false then 1 else 0 := by
  have hn := nodup_of_nodup_flatten (hbs ▸ hv.nodup) fun h => by
    simpa [h0] using hp.mem_iff.1 h
  obtain ⟨k, hf, hr, hc⟩ := exists_crossings as [P'', P', P] bs hn hp _
    (perm_ends [(P'', w), (P', v), (P, true)])
  replace hn := (hp.nodup_iff.1 hn).of_append_left
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  exact ⟨k, hf, hbs ▸ hr, fun x y z => by
    simpa [hn.1.1, hn.1.2, hn.2.1] using
      hc false fun p => if p = P then x else if p = P' then y else z⟩

/-- Three strands that cross each other, the left one above both others: `a` is its crossing with
the second strand, `b` with the third one, and `c` is the crossing of the latter two, where the
second strand is the upper one if `d` holds. -/
theorem exists_pass (hv : Valid g) {a b c : ι × ℤˣ} (ha : a ∈ tails g) (hb : b ∈ tails g)
    (hc : c ∈ tails g) (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) {d v w : Bool}
    (ha2 : a.2 = if v then 1 else -1) (hb2 : b.2 = if w then 1 else -1)
    (hc2 : c.2 = if d = (v == w) then 1 else -1) (h1 : [.inl a, .inl b] <:+: g)
    (h2 : pair v (.inr a) (letter d c) <:+: g) (h3 : pair w (.inr b) (letter (!d) c) <:+: g) :
    ∃ D D' : PlanarDiagram, D.HasGaussDiagram (.ofWord g) ∧ D'.HasGaussDiagram (.ofWord
      (if d then triangleSwap a b c g else triangleSwap b a c g)) ∧ D.Step RealMove D' := by
  set as := (((tails g).erase a).erase b).erase c
  set Z : List (List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) := as.flatMap fun a => [[.inl a], [.inr a]]
  set P : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)) := [.inl a, .inl b] with hP
  set P' := pair v (.inr a) (letter d c) with hP'
  set P'' := pair w (.inr b) (letter (!d) c) with hP''
  have k1 : (tails g).Perm (a :: b :: c :: as) := (List.perm_cons_erase ha).trans
    (.cons _ ((List.perm_cons_erase ((List.mem_erase_of_ne hab).2 hb)).trans (.cons _
      (List.perm_cons_erase ((List.mem_erase_of_ne hbc).2 ((List.mem_erase_of_ne hac).2 hc))))))
  obtain ⟨bs, hbs, k2⟩ := hv.exists_blocks (ts := [a, b, c]) k1
  replace k2 : bs.Perm ([.inl a] :: [.inl b] :: [.inr a] :: [letter d c] :: [.inr b] ::
      [letter (!d) c] :: Z) := by
    refine k2.trans (.cons _ ((List.Perm.swap _ _ _).trans (.cons _ (.cons _ ?_))))
    cases d
    exacts [List.perm_append_comm_assoc [[.inr b], [.inl c]] [[.inr c]] Z, .swap _ _ _]
  obtain ⟨bs, hbs', k2⟩ := exists_merge k2 (hbs ▸ hv.nodup) (by simp [Z]) (hbs ▸ h1)
  replace hbs := hbs'.trans hbs
  obtain ⟨bs, hbs', k2⟩ := exists_merge_pair (k2.trans (List.perm_append_comm_assoc [P]
    [[.inr a], [letter d c]] _)) (hbs ▸ hv.nodup) (by simp [Z, hP]) (hbs ▸ h2)
  replace hbs := hbs'.trans hbs
  obtain ⟨bs, hbs', k2⟩ := exists_merge_pair (k2.trans (List.perm_append_comm_assoc [P', P]
    [[.inr b], [letter (!d) c]] _)) (hbs ▸ hv.nodup) (by simp [hP, hP']) (hbs ▸ h3)
  replace hbs := hbs'.trans hbs
  replace k2 : bs.Perm ([P'', P', P] ++ Z) := k2
  obtain ⟨k, hf, hr, hcol⟩ := exists_three hv as hbs ⟨pair_ne_nil, pair_ne_nil, by simp [hP]⟩ k2 v w
  have p1 := fun i hi => getElem?_flatten_start (k2.mem_iff.2 (by simp : P ∈ _)) (i := i) hi
  have p2 := fun i hi => getElem?_flatten_start (k2.mem_iff.2 (by simp : P' ∈ _)) (i := i) hi
  have p3 := fun i hi => getElem?_flatten_start (k2.mem_iff.2 (by simp : P'' ∈ _)) (i := i) hi
  rw [hbs] at p1 p2 p3
  set s := start bs P
  set s' := start bs P'
  set s'' := start bs P''
  set y := (s' + if v then 0 else 2, v)
  set z := (s'' + if w then 0 else 2, w)
  set T := [(z.1, !w), (y.1, !v), (s, false)] with hT
  replace hr : Reads g k ((0, true) :: (s'' + if w then 2 else 0, w) ::
      (s' + if v then 2 else 0, v) :: (s + 2, true) :: T) [(g.length, true)] as := by
    have h4 : P'.length = 2 := length_pair
    have h5 : P''.length = 2 := length_pair
    have h6 : P.length = 2 := rfl
    cases v <;> cases w <;> simpa [blockLabel, h4, h5, h6, y, z, s, s', s'', T] using hr
  have hu := reads_minima (g := g) (0, true) (s, true) y z
  have hl : Reads g [cross 1 (some true), cross 2 (some true), cross 1 (some d)]
      ((0, true) :: (s, true) :: y :: z :: T) ((0, true) :: (s'' + if w then 2 else 0, w) ::
        (s' + if v then 2 else 0, v) :: (s + 2, true) :: T) [a, b, c] := by
    refine (reads_real_succ (A := []) (p := 0) rfl).2 ⟨s, s' + if v then 0 else 1, a, [b, c],
      rfl, ?_, rfl, ?_, ?_, ?_, (reads_real_succ (A := [(0, true)]) (p := 1) rfl).2 ⟨s + 1,
        s'' + if w then 0 else 1, b, [c], rfl, ?_, rfl, ?_, ?_, ?_,
          (reads_real_succ (A := []) (p := 0) rfl).2 ⟨s' + if v then 1 else 0,
            s'' + if w then 1 else 0, c, [], ?_, ?_, rfl, ?_, ?_, hc2, ?_, rfl⟩⟩⟩
    · cases v <;> rfl
    · exact p1 0 (by simp [hP])
    · refine (p2 (if v then 0 else 1) (by cases v <;> simp [hP'])).trans ?_
      cases v <;> rfl
    · rw [ha2]
      cases v <;> rfl
    · cases w <;> rfl
    · exact p1 1 (by simp [hP])
    · refine (p3 (if w then 0 else 1) (by cases w <;> simp [hP''])).trans ?_
      cases w <;> rfl
    · rw [hb2]
      cases w <;> rfl
    · cases v <;> rfl
    · cases w <;> rfl
    · refine (p2 (if v then 1 else 0) (by cases v <;> simp [hP'])).trans ?_
      cases v <;> rfl
    · refine (p3 (if w then 1 else 0) (by cases w <;> simp [hP''])).trans ?_
      cases w <;> cases d <;> rfl
    · cases v <;> cases w <;> rfl
  have hM := RealMove.pass 1 true true d (.inl rfl)
  obtain ⟨D, D', hD, hD', h⟩ := exists_step (u := [.min 1, .min 2, .min 3]) (v := k) hM
    (.inr (.inr (.inl hM))) (by simpa [Fits, pos, inp, out] using hf)
    (by simpa [Fits, pos, inp, out] using hf) (by simp [colourings, hcol])
  refine ⟨D, D', hasGaussDiagram_of_parts hv hD hu hl hr k1.symm, ?_, h⟩
  obtain ⟨r, r', t, t', q, q', a', b', c', hc', -, -, -, q1, q2, q3, q4, q5, q6, -, -, -, key⟩ :=
    reads_pass_real (A := [(0, true)]) rfl hl
  obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ c = c' := by simpa using hc'
  have hc'' : [c, b, a].Perm [a, b, c] := List.reverse_perm [a, b, c]
  cases d
  · exact hasGaussDiagram_triangleSwap hv k1.symm (.swap _ _ _) hD' hu hr hc''
      fun σ s1 s2 s3 s4 s5 s6 => key _ (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
        (by simp [*]) (by simp [*])
  · exact hasGaussDiagram_triangleSwap hv k1.symm (.refl _) hD' hu hr hc''
      fun σ s1 s2 s3 s4 s5 s6 => key _ (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
        (by simp [*]) (by simp [*])

/-- A strand above two others: `a` and `b` are its crossings with the second and the third strand.
-/
theorem exists_over (hv : Valid g) {a b : ι × ℤˣ} (ha : a ∈ tails g) (hb : b ∈ tails g)
    (hab : b ≠ a) (h : [.inl a, .inl b] <:+: g) :
    ∃ D D' : PlanarDiagram, D.HasGaussDiagram (.ofWord g) ∧
      D'.HasGaussDiagram (.ofWord (swapLetters (.inl a) (.inl b) g)) ∧ D.Step OverMove D' := by
  have key : ∀ e : ℤˣ, ∃ u : Bool, e = if u then 1 else -1 := fun e => by
    obtain rfl | rfl := Int.units_eq_one_or e
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  obtain ⟨v, ha2⟩ := key a.2
  obtain ⟨w, hb2⟩ := key b.2
  set as := ((tails g).erase a).erase b
  set Z : List (List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) := as.flatMap fun a => [[.inl a], [.inr a]]
  set P : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)) := [.inl a, .inl b] with hP
  have k1 : (tails g).Perm (a :: b :: as) := (List.perm_cons_erase ha).trans
    (.cons _ (List.perm_cons_erase ((List.mem_erase_of_ne hab).2 hb)))
  obtain ⟨bs, hbs, k2⟩ := hv.exists_blocks (ts := [a, b]) k1
  replace k2 : bs.Perm ([.inl a] :: [.inr a] :: [.inl b] :: [.inr b] :: Z) := k2
  replace k2 := k2.trans (.cons _ (.swap _ _ _))
  obtain ⟨bs, hbs', k2⟩ := exists_merge k2 (hbs ▸ hv.nodup) (by simp [Z]) (hbs ▸ h)
  replace hbs := hbs'.trans hbs
  replace k2 : bs.Perm ([[.inr b], [.inr a], P] ++ Z) := by
    refine k2.trans (List.Perm.append_right Z (l₁ := [P, [.inr a], [.inr b]]) ?_)
    exact (List.reverse_perm _).symm
  obtain ⟨k, hf, hr, hcol⟩ := exists_three hv as hbs (by simp [hP]) k2 v w
  have p1 := fun i hi => getElem?_flatten_start (k2.mem_iff.2 (by simp : P ∈ _)) (i := i) hi
  have p2 := getElem?_flatten_start (k2.mem_iff.2 (by simp : [.inr a] ∈ _)) (i := 0) Nat.one_pos
  have p3 := getElem?_flatten_start (k2.mem_iff.2 (by simp : [.inr b] ∈ _)) (i := 0) Nat.one_pos
  rw [hbs] at p1 p2 p3
  set s := start bs P
  set s' := start bs [.inr a]
  set s'' := start bs [.inr b]
  set T := [((below s'' w).1, !w), ((below s' v).1, !v), (s, false)] with hT
  replace hr : Reads g k ((0, true) :: above s'' w :: above s' v :: (s + 2, true) :: T)
      [(g.length, true)] as := by
    cases v <;> cases w <;> exact hr
  have hu := reads_minima (g := g) (0, true) (s, true) (below s' v) (below s'' w)
  have hl : Reads g [cross 1 (some true), cross 2 (some true), cross 1 none]
      ((0, true) :: (s, true) :: below s' v :: below s'' w :: T)
        ((0, true) :: above s'' w :: above s' v :: (s + 2, true) :: T) [a, b] :=
    (reads_real_succ (A := []) (p := 0) rfl).2 ⟨s, s', a, [b], rfl, rfl, rfl, p1 0 (by simp [hP]),
      p2, by rw [ha2]; cases v <;> rfl, (reads_real_succ (A := [(0, true)]) (p := 1) rfl).2
        ⟨s + 1, s'', b, [], rfl, rfl, rfl, p1 1 (by simp [hP]), p3, by rw [hb2]; cases w <;> rfl,
          (reads_virtual_succ (A := []) (p := 0) rfl).2 ⟨rfl, rfl⟩⟩⟩
  have hM := OverMove.over 1
  obtain ⟨D, D', hD, hD', h⟩ := exists_step (u := [.min 1, .min 2, .min 3]) (v := k) hM
    (.inr (.inr (.inr hM))) (by simpa [Fits, pos, inp, out] using hf)
    (by simpa [Fits, pos, inp, out] using hf) (by simp [colourings, hcol])
  obtain ⟨a', b', hab', -, h4⟩ := hasGaussDiagram_over hv hD' hu hl hr k1.symm
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using hab'
  exact ⟨D, D', hasGaussDiagram_of_parts hv hD hu hl hr k1.symm, h4, h⟩

/-- The triangle move for strands in their order along the arc. -/
theorem exists_triangle (hv : Valid g) {a b c : ι × ℤˣ} (ha : a ∈ tails g) (hb : b ∈ tails g)
    (hc : c ∈ tails g) (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) {t v w : Bool}
    (ha2 : a.2 = if v then 1 else -1) (hb2 : b.2 = if w then 1 else -1)
    (hc2 : c.2 = if t = (v == w) then 1 else -1) (h1 : pair t (.inl a) (.inl b) <:+: g)
    (h2 : pair v (.inr a) (.inl c) <:+: g) (h3 : pair w (.inr b) (.inr c) <:+: g) :
    ∃ D D' : PlanarDiagram, D.HasGaussDiagram (.ofWord g) ∧
      D'.HasGaussDiagram (.ofWord (triangleSwap a b c g)) ∧ D.Step RealMove D' := by
  cases t
  · exact exists_pass hv hb ha hc hab.symm hbc hac (d := false) hb2 ha2
      (by rw [hc2, Bool.beq_comm]) h1 h3 h2
  · exact exists_pass hv ha hb hc hab hac hbc (d := true) ha2 hb2 hc2 h1 h2 h3

variable {G G' : LongGaussDiagram}

/-- **Overcrossings commute**: the move of Gauss diagrams is a move of planar diagrams. -/
theorem exists_step_of_ocMove (h : OCMove G G') : ∃ D D' : PlanarDiagram, D.HasGaussDiagram G ∧
    D'.HasGaussDiagram G' ∧ D.Step OverMove D' := by
  obtain ⟨a, ha, b, hb, h, rfl⟩ := h
  have hab : b ≠ a := fun e => by
    have := G.valid_word.nodup.sublist h.sublist
    simp [e] at this
  simpa only [LongGaussDiagram.ofWord_word] using exists_over G.valid_word ha hb hab h

/-- A sign is positive or negative. -/
theorem exists_sign (e : ℤˣ) : ∃ u : Bool, e = if u then 1 else -1 := by
  obtain rfl | rfl := Int.units_eq_one_or e
  exacts [⟨true, rfl⟩, ⟨false, rfl⟩]

omit [DecidableEq ι] in
/-- The order of two letters next to each other. -/
theorem exists_pair [DecidableEq ι] {g : List (ι ⊕ ι)} {x y : ι ⊕ ι} (hg : g.Nodup)
    (h : Adjacent g x y) : ∃ u, pair u x y <:+: g ∧ orderSign g x y = if u then 1 else -1 := by
  obtain h | h := h
  exacts [⟨true, h, if_pos h⟩, ⟨false, h, if_neg (not_pair_infix_symm hg h)⟩]

/-- The triangle move is its own inverse. -/
theorem triangleSwap_triangleSwap {a b c : ι × ℤˣ} (hn : [a, b, c].Nodup) :
    triangleSwap a b c (triangleSwap a b c g) = g := by
  obtain ⟨σ, hσ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_perm_triangleSwap hn
  rw [hσ, hσ, List.map_map]
  refine (List.map_congr_left fun l _ => ?_).trans (List.map_id g)
  by_cases hl : arrowOf l ∈ [a, b, c]
  · obtain ⟨d, h8, h9⟩ : ∃ d, (d = a ∨ d = b ∨ d = c) ∧ (l = .inl d ∨ l = .inr d) := by
      rcases l with d | d <;> exact ⟨d, by simpa using hl, by simp⟩
    rcases h8 with rfl | rfl | rfl <;> rcases h9 with rfl | rfl <;> simp [*]
  · simp [h1 l hl]

/-- **The real moves** R1ˢ, R2 and R3 of Gauss diagrams are moves of planar diagrams. -/
theorem exists_step_of_vMove (h : VMove G G') : ∃ D D' : PlanarDiagram, D.HasGaussDiagram G ∧
    D'.HasGaussDiagram G' ∧ (D.Step RealMove D' ∨ D'.Step RealMove D) := by
  have hv := G.valid_word
  have hn := hv.nodup
  rcases h with ⟨a, ha, h, rfl⟩ | ⟨a, ha, b, hb, hab, h1, h2, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩
  · obtain ⟨b, hb⟩ := exists_sign a.2
    obtain ⟨u, hu, -⟩ := exists_pair hn h
    have ha' := mem_tails.1 ha
    have h1 := swapLetters_perm ha' (hv.inr_mem_iff.2 ha') hn
    by_cases hub : u = b
    · obtain ⟨D, D', h2, h3, h4⟩ := exists_spin hv ha hb (hub ▸ hu)
      rw [LongGaussDiagram.ofWord_word] at h2
      exact ⟨D, D', h2, h3, .inl h4⟩
    · obtain ⟨D, D', h2, h3, h4⟩ := exists_spin (hv.perm h1.symm) ((Perm.tails h1).mem_iff.2 ha) hb
        (by
          have h2 := hu.map (Equiv.swap (.inl a) (.inr a))
          rwa [map_pair, Equiv.swap_apply_left, Equiv.swap_apply_right, pair_comm hub] at h2)
      rw [show swapLetters (.inl a) (.inr a) (swapLetters (.inl a) (.inr a) G.word) = G.word by
        simp [swapLetters, Function.comp_def], LongGaussDiagram.ofWord_word] at h3
      exact ⟨D', D, h3, h2, .inr h4⟩
  · obtain ⟨e, he⟩ := exists_sign a.2
    obtain ⟨t, ht, -⟩ := exists_pair hn h1
    obtain ⟨n, hn, -⟩ := exists_pair hn h2
    obtain ⟨D, D', h3, h4, h5⟩ : ∃ D D' : PlanarDiagram, D.HasGaussDiagram (.ofWord G.word) ∧
        D'.HasGaussDiagram (.ofWord (deleteArrow b (deleteArrow a G.word))) ∧
          D.Step RealMove D' := by
      by_cases h : e = (t == n)
      · exact exists_cancel hv ha hb hab (o := true)
          (by rw [he]; revert h; cases e <;> cases t <;> cases n <;> simp) ht hn
      · exact exists_cancel hv ha hb hab (o := false)
          (by rw [he]; revert h; cases e <;> cases t <;> cases n <;> simp) hn ht
    rw [LongGaussDiagram.ofWord_word] at h3
    exact ⟨D, D', h3, h4, .inl h5⟩
  · obtain ⟨v, hv2⟩ := exists_sign a.2
    obtain ⟨w, hw2⟩ := exists_sign b.2
    obtain ⟨z, hz2⟩ := exists_sign c.2
    obtain ⟨t, ht, ot⟩ := exists_pair hn h1
    obtain ⟨m, hm, om⟩ := exists_pair hn h2
    obtain ⟨n, hn', on⟩ := exists_pair hn h3
    rw [hv2, hw2, om, on] at h4
    rw [hw2, hz2, ot, om] at h5
    have hab : b ≠ a := by
      rintro rfl
      have h6 := hn.sublist ht.sublist
      cases t <;> simp [pair] at h6
    have hbc : c ≠ b := by
      rintro rfl
      have h6 := hn.sublist hn'.sublist
      cases n <;> simp [pair] at h6
    by_cases hmv : m = v
    · obtain ⟨hnw, hz⟩ : n = w ∧ (z = (t == (v == w))) := by
        revert h4 h5 hmv
        cases v <;> cases w <;> cases m <;> cases n <;> cases t <;> cases z <;> simp
      subst hmv hnw
      obtain ⟨D, D', h6, h7, h8⟩ := exists_triangle hv ha hb hc hab hac.symm hbc hv2 hw2 (t := t)
        (by rw [hz2, hz]; cases t <;> cases m <;> cases n <;> simp) ht hm hn'
      rw [LongGaussDiagram.ofWord_word] at h6
      exact ⟨D, D', h6, h7, .inl h8⟩
    · obtain ⟨hnw, hz⟩ : n ≠ w ∧ (z = (!t == (v == w))) := by
        revert h4 h5 hmv
        cases v <;> cases w <;> cases m <;> cases n <;> cases t <;> cases z <;> simp
      have hd : [a, b, c].Nodup := by simp [hab.symm, hac, hbc.symm]
      obtain ⟨σ, hσ, -, s1, s2, s3, s4, s5, s6⟩ := exists_perm_triangleSwap hd
      have hp := triangleSwap_perm hv ha hb hc
      have q1 := ht.map σ
      have q2 := hm.map σ
      have q3 := hn'.map σ
      rw [map_pair, ← hσ] at q1 q2 q3
      rw [s1, s2, pair_comm (v := !t) (by simp)] at q1
      rw [s3, s4, pair_comm hmv] at q2
      rw [s5, s6, pair_comm hnw] at q3
      have q4 : ∀ d, d ∈ tails G.word → d ∈ tails (triangleSwap a b c G.word) := fun d =>
        (Perm.tails hp).mem_iff.2
      obtain ⟨D, D', h6, h7, h8⟩ := exists_triangle (hv.perm hp.symm) (q4 a ha) (q4 b hb) (q4 c hc)
        hab hac.symm hbc hv2 hw2 (t := !t) (by
          rw [hz2, hz]
          cases t <;> cases v <;> cases w <;> simp) q1 q2 q3
      rw [triangleSwap_triangleSwap hd, LongGaussDiagram.ofWord_word] at h7
      exact ⟨D', D, h7, h6, .inr h8⟩

end PlanarDiagram

end WKnot
