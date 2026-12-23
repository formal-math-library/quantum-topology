/-
The diagram with a ring above every changed crossing.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.LevelCuts
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingPair
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.CrossingKinds

/-!
# A ring above every changed crossing

When the crossings of a diagram are given other kinds, a ring round the pair of every crossing
that changes its kind is put just above it.  A closed tangle has these levels, and on the cuts of
the old diagram it has the old directions.

## Main definitions

* `SkeinStructure.LoopExpansion.ringedShapes`: the levels in place of one level.
* `SkeinStructure.LoopExpansion.changedPlace`: the place of the pair of a changed crossing.
* `SkeinStructure.LoopExpansion.ringedLevels`: the levels of the diagram with the rings.
* `SkeinStructure.LoopExpansion.ringOffset`: the cut that an old cut becomes.

## Main results

* `SkeinStructure.LoopExpansion.exists_draws_ringedLevels`: the tangle with the rings.
-/

open Autonomous.WordCat TangleB
open Kontsevich (Level ParenthesizedDiagram)

namespace SkeinStructure.LoopExpansion

/-- The levels in place of a level whose crossing, if it has one, is given the kind `b`: a
crossing that changes has a ring round its pair above it. -/
def ringedShapes (b : Bool) : Level.Shape → List Level.Shape
  | .inl (pos, ⟨t, i, hi⟩) =>
    if b = pos then [.crossing pos t i (hi := hi)]
    else ringPairShapes t i hi ++ [.crossing b t i (hi := hi)]
  | l => [l]

/-- The place of the pair of a crossing that gets another kind. -/
def changedPlace (b : Bool) : Level.Shape → Option ℕ
  | .inl (pos, ⟨_, i, _⟩) => if b = pos then none else some i
  | _ => none

/-- A level with other kinds of crossings ends the levels in its place. -/
theorem exists_ringedShapes_eq (b : Bool) (l : Level.Shape) :
    ∃ pre, ringedShapes b l = pre ++ [shapeWithPos b l] := by
  cases l with
  | crossing pos t i =>
    simp only [ringedShapes]
    split_ifs with h
    · exact ⟨[], by subst h; rfl⟩
    · exact ⟨_, rfl⟩
  | cap t i => exact ⟨[], rfl⟩
  | cup t i => exact ⟨[], rfl⟩
  | move rev t i A B C => exact ⟨[], rfl⟩

/-- A level that does not change stays alone. -/
theorem eq_of_changedPlace_eq_none {b : Bool} {l : Level.Shape}
    (h : changedPlace b l = none) : ringedShapes b l = [l] ∧ shapeWithPos b l = l := by
  cases l with
  | @crossing pos t i hi =>
    simp only [changedPlace, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h
    subst h
    exact ⟨by simp [ringedShapes], rfl⟩
  | cap t i => exact ⟨rfl, rfl⟩
  | cup t i => exact ⟨rfl, rfl⟩
  | move rev t i A B C => exact ⟨rfl, rfl⟩

/-- A level that changes is a crossing, with a ring above it. -/
theorem exists_of_changedPlace_eq_some {b : Bool} {l : Level.Shape} {i : ℕ}
    (h : changedPlace b l = some i) :
    ∃ (pos : Bool) (t : FreeMagma Unit) (hi : i < t.length),
      l = .crossing pos t i (hi := hi) ∧ b ≠ pos ∧
      shapeWithPos b l = .crossing b t i (hi := hi) ∧
      ringedShapes b l = ringPairShapes t i hi ++ [.crossing b t i (hi := hi)] := by
  cases l with
  | @crossing pos t i' hi =>
    simp only [changedPlace] at h
    split_ifs at h with hb
    obtain rfl := Option.some_injective _ h
    exact ⟨pos, t, hi, rfl, hb, rfl, by simp [ringedShapes, hb]⟩
  | cap t i => exact absurd h (by rintro ⟨⟩)
  | cup t i => exact absurd h (by rintro ⟨⟩)
  | move rev t i A B C => exact absurd h (by rintro ⟨⟩)

/-- The levels in place of a level join the same cuts. -/
theorem chain_ringedShapes (b : Bool) (l : Level.Shape) :
    IsChain l.above (ringedShapes b l) l.below := by
  cases l with
  | @crossing pos t i hi =>
    simp only [ringedShapes]
    split_ifs with h
    · exact IsChain.cons rfl (IsChain.nil _)
    · exact IsChain.append
        (chain_ringBundleShapes true (FreeMagma.of () * FreeMagma.of () : FreeMagma Unit) t i hi)
        (IsChain.cons rfl (IsChain.nil _))
  | cap t i => exact IsChain.cons rfl (IsChain.nil _)
  | cup t i => exact IsChain.cons rfl (IsChain.nil _)
  | move rev t i A B C => exact IsChain.cons rfl (IsChain.nil _)

variable {k : ℕ} (D : ParenthesizedDiagram k) (b : ℕ → Bool)

/-- The levels of the diagram with a ring above every changed crossing. -/
def ringedLevels : List Level.Shape :=
  (D.levels.mapIdx fun j l => ringedShapes (b j) l).flatten

/-- The cut that the cut `j` becomes. -/
def ringOffset (j : ℕ) : ℕ :=
  ((D.levels.mapIdx fun j l => ringedShapes (b j) l).take j).flatten.length

/-- The first cut stays first. -/
@[simp]
theorem ringOffset_zero : ringOffset D b 0 = 0 := rfl

/-- The next cut. -/
theorem ringOffset_succ {j : ℕ} (hj : j < D.levels.length) :
    ringOffset D b (j + 1) = ringOffset D b j + (ringedShapes (b j) D.levels[j]).length := by
  rw [ringOffset, List.take_succ_eq_append_getElem (by simpa using hj)]
  simp [ringOffset]

/-- The last cut stays last. -/
theorem ringOffset_length : ringOffset D b D.levels.length = (ringedLevels D b).length := by
  rw [ringOffset, List.take_of_length_le (by simp), ringedLevels]

/-- Every level is one of those in place of some old level. -/
theorem exists_ringOffset {c : ℕ} (hc : c < (ringedLevels D b).length) :
    ∃ (j : ℕ) (hj : j < D.levels.length) (m : ℕ),
      m < (ringedShapes (b j) D.levels[j]).length ∧ c = ringOffset D b j + m := by
  suffices ∀ n ≤ D.levels.length, c < ringOffset D b n →
      ∃ (j : ℕ) (hj : j < D.levels.length) (m : ℕ),
        m < (ringedShapes (b j) D.levels[j]).length ∧ c = ringOffset D b j + m from
    this _ le_rfl (by rwa [ringOffset_length])
  intro n hn h
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases h' : c < ringOffset D b n
    · exact ih (by omega) h'
    · rw [ringOffset_succ D b hn] at h
      exact ⟨n, hn, c - ringOffset D b n, by omega, by omega⟩

/-- The levels split at those in place of one level. -/
theorem exists_ringedLevels_eq {j : ℕ} (hj : j < D.levels.length) :
    ∃ pre post, pre.length = ringOffset D b j ∧
      ringedLevels D b = pre ++ (ringedShapes (b j) D.levels[j] ++ post) := by
  refine ⟨((D.levels.mapIdx fun j l => ringedShapes (b j) l).take j).flatten,
    ((D.levels.mapIdx fun j l => ringedShapes (b j) l).drop (j + 1)).flatten, rfl, ?_⟩
  conv_lhs =>
    rw [ringedLevels, ← List.take_append_drop j (D.levels.mapIdx fun j l => ringedShapes (b j) l),
      List.flatten_append, List.drop_eq_getElem_cons (by simpa using hj), List.flatten_cons]
  simp

/-- The brackets of the levels join up. -/
theorem chain_ringedLevels : IsChain 1 (ringedLevels D b) 1 := by
  suffices ∀ (ls : List Level.Shape) (f : ℕ → Bool) (x y : NonAssocWord Unit), IsChain x ls y →
      IsChain x (ls.mapIdx fun j l => ringedShapes (f j) l).flatten y from
    this _ _ _ _ D.brackets
  intro ls
  induction ls with
  | nil => intro f x y h; simpa using h
  | cons l ls ih =>
    intro f x y h
    obtain ⟨rfl, h'⟩ := h.uncons
    rw [List.mapIdx_cons, List.flatten_cons]
    exact (chain_ringedShapes _ l).append (ih (fun j => f (j + 1)) _ _ h')

/-- The levels in place of a level draw between the old signs; a ring begins with a maximum whose
left side is directed downwards. -/
theorem exists_drawsLevels_ringedShapes {j : ℕ} (hj : j < D.levels.length) :
    ∃ ss, DrawsLevels (ringedShapes (b j) D.levels[j]) ss (D.signs j) (D.signs (j + 1)) ∧
      ∀ pos t i hi, D.levels[j] = .crossing pos t i (hi := hi) → b j ≠ pos →
        ∃ L R, ss.head? = some ⟨L, .cap false, R⟩ := by
  have hj' : j < (withPos D b).levels.length := by simpa [levels_withPos D b] using hj
  have hlast := draws₁_level (withPos D b) hj'
  simp only [signs_withPos D b] at hlast
  rw [show (withPos D b).levels[j] = shapeWithPos (b j) D.levels[j] by simp [levels_withPos D b]]
    at hlast
  generalize hl : D.levels[j] = l at hlast ⊢
  cases l with
  | @crossing pos t i hi =>
    simp only [ringedShapes]
    split_ifs with h
    · subst h
      refine ⟨_, DrawsLevels.single hlast, fun pos' t' i' hi' e hne => absurd ?_ hne⟩
      exact (Prod.mk.inj (Sum.inl_injective e)).1
    · have hlen : (D.signs j).length = t.length + 1 := by
        rw [Kontsevich.ParenthesizedDiagram.signs, List.length_map, D.length_dirs hj,
          Level.Shape.cutWidth_eq hj, hl]
        exact (Level.Shape.width_crossing pos t i hi).1
      have e : D.signs j = (D.signs j).take i ++
          (D.signs j)[i] :: (D.signs j)[i + 1] :: (D.signs j).drop (i + 2) := by
        rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]
      have hring := drawsLevels_ringPairShapes (D.signs j)[i] (D.signs j)[i + 1] t hi
        ((D.signs j).take i) ((D.signs j).drop (i + 2))
        (by simp; omega) (by simp; omega)
      rw [← e] at hring
      exact ⟨_, hring.append (DrawsLevels.single hlast),
        fun _ _ _ _ _ _ => ⟨_, _, rfl⟩⟩
  | cap t i => exact ⟨_, DrawsLevels.single hlast, fun _ _ _ _ e => absurd e (by simp)⟩
  | cup t i => exact ⟨_, DrawsLevels.single hlast, fun _ _ _ _ e => absurd e (by simp)⟩
  | move rev t i A B C => exact ⟨_, DrawsLevels.single hlast, fun _ _ _ _ e => absurd e (by simp)⟩

/-- **The tangle with the rings.**  Some closed tangle is drawn by a diagram with the levels with
rings and, on the cuts of the old diagram, the old directions; the left sides of the rings are
directed downwards. -/
theorem exists_draws_ringedLevels (hne : D.levels ≠ []) :
    ∃ (k' : ℕ) (D' : ParenthesizedDiagram k') (T : TangleB 0 k'),
      D'.levels = ringedLevels D b ∧
      (∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j) ∧ D'.Draws T ∧
      ∀ j (hj : j < D.levels.length) pos t i hi, D.levels[j] = .crossing pos t i (hi := hi) →
        b j ≠ pos → D'.isUp (ringOffset D b j + 1, i + 2) = false := by
  choose ss hss hcap using fun j : Fin D.levels.length => exists_drawsLevels_ringedShapes D b j.2
  set cs := List.ofFn fun j : Fin D.levels.length =>
    (ringedShapes (b j) D.levels[(j : ℕ)], ss j, D.signs j) with hcs
  have hX : D.signs D.levels.length = [] := D.signs_length hne
  have hW : ∀ i ≤ D.levels.length, ((cs.map fun c => c.2.2) ++ [([] : List Bool)]).getD i [] =
      D.signs i := fun i hi => by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · simp [hcs, List.getD_eq_getElem?_getD, List.getElem?_append, hi]
    · simp [hcs, List.getD_eq_getElem?_getD, hX]
  obtain ⟨st, h1, h2, h3, h4, h5⟩ := exists_cuts_flatten cs [] fun i hi => by
    have hi' : i < D.levels.length := by simpa [hcs] using hi
    rw [hW _ (by omega)]
    simpa [hcs] using hss ⟨i, hi'⟩
  have hflat : (cs.map fun c => c.1).flatten = ringedLevels D b := by
    rw [ringedLevels]
    congr 1
    apply List.ext_getElem <;> simp [hcs]
  have hfirst : ((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD 0 [] = [] := by
    have := h4 0 (Nat.zero_le _)
    rw [hW 0 (Nat.zero_le _), D.signs_zero hne] at this
    simpa using this
  have hpath := (DrawsLevels.of_forall st [] h3).isPath
  rw [hfirst] at hpath
  set w := (st.filterMap fun x => x.2.1).reverse with hw
  obtain ⟨a, k', S, -, -, hends, hS⟩ := TangleB.exists_isMorseWord_of_isPath w hpath
  obtain rfl : a = 0 := by
    obtain ⟨hbot, htop⟩ := hends
    have h : S.toTangleB.topWord.length + S.toTangleB.botWord.length = 2 * a :=
      S.toTangleB.length_topWord_add_length_botWord
    rw [show S.toTangleB.botWord = [] from hbot, show S.toTangleB.topWord = [] from htop] at h
    simp at h
    omega
  obtain ⟨D', hl, hsigns, hT⟩ := exists_draws_of_cuts hS (st := st)
    (by rw [hw, List.reverse_reverse]) hfirst h3 (by
      rw [h1, hflat]
      exact chain_ringedLevels D b)
  have hoff : ∀ j, ((cs.take j).map fun c => c.1).flatten.length = ringOffset D b j := fun j => by
    rw [ringOffset]
    congr 2
    apply List.ext_getElem <;> simp [hcs]
  refine ⟨k', D', S.toTangleB, hl.trans (h1.trans hflat), fun j hj => ?_, hT,
    fun j hj pos t i hi he hb => ?_⟩
  · rw [hsigns, ← hW j hj.le, ← h4 j (by simpa [hcs] using hj.le), hoff]
  obtain ⟨L, R, hhead⟩ := hcap ⟨j, hj⟩ pos t i hi he hb
  have hj' : j < cs.length := by simpa [hcs] using hj
  have h5' := h5 j hj'
  rw [hoff] at h5'
  simp only [hcs, List.getElem_ofFn] at h5'
  set o := ringOffset D b j with ho
  obtain ⟨h0, hlev⟩ : ∃ h : o < st.length, st[o].1 =
      .cap (graftLeaf ((FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()) t i) (i + 2)
        (hi := leaf_lt_ringTree (FreeMagma.of () * FreeMagma.of ()) t hi) := by
    obtain ⟨pre, post, hpre, heq⟩ := exists_ringedLevels_eq D b hj
    rw [he] at heq
    simp only [ringedShapes, if_neg hb, ringPairShapes, ringBundleShapes] at heq
    have hlt : o < (ringedLevels D b).length := by rw [heq]; simp [← hpre, ho]
    have hst : st.length = (ringedLevels D b).length := by rw [← hflat, ← h1, List.length_map]
    refine ⟨hst ▸ hlt, ?_⟩
    have e : (st.map Prod.fst)[o]'(by simpa using hst ▸ hlt) = (ringedLevels D b)[o] := by
      simp only [h1, hflat]
    rw [List.getElem_map] at e
    rw [e]
    simp [heq, ← hpre, ho]
  have hd := h3 o h0
  have hs := hd.slab_eq D' o ((hsigns o).trans
    (by simp [List.getD_eq_getElem?_getD, List.getElem?_append, h0])) (hsigns (o + 1))
  rw [hlev] at hs
  simp only [Kontsevich.ParenthesizedDiagram.slab] at hs
  rw [List.drop_eq_getElem_cons h0, List.take_cons (by simp [ringedShapes, he, hb]),
    List.filterMap_cons, ← hs] at h5'
  rw [← h5'] at hhead
  simp only [List.head?_cons, Option.some.injEq, Slab.mk.injEq] at hhead
  simpa using hhead.2.1

end SkeinStructure.LoopExpansion
