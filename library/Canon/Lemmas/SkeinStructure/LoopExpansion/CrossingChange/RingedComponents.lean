/-
The components of a diagram with rings above its changed crossings.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.DiagramComponents
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingLevels

/-!
# The components of the diagram with rings

The diagram of a knot with a ring above every changed crossing has one component for every ring
and one more: the component `0` consists of the points on no ring, and the component `a.succ` of
the points of the ring number `a`.  The left sides of the rings are directed downwards.

## Main definitions

* `SkeinStructure.LoopExpansion.switchedPlace`: the place of the changed crossing of a level.
* `SkeinStructure.LoopExpansion.switchedLevels`: the levels with changed crossings.
* `SkeinStructure.LoopExpansion.IsRingPoint`: the points of a ring round a pair.

## Main results

* `SkeinStructure.LoopExpansion.exists_ringedDiagram`: the diagram with its components numbered.
-/

open Kontsevich (Level ParenthesizedDiagram)

namespace SkeinStructure.LoopExpansion

section Shape

open Kontsevich.Level Kontsevich.Level.Shape

/-- The kind of a crossing does not matter for the strands through a level. -/
theorem thru_shapeWithPos (b : Bool) (l : Level.Shape) :
    (shapeWithPos b l).thru = l.thru ∧ (shapeWithPos b l).IsCupEnd = l.IsCupEnd ∧
      (shapeWithPos b l).IsCapEnd = l.IsCapEnd := by
  cases l <;> exact ⟨rfl, rfl, rfl⟩

end Shape

section Ringed

variable {k : ℕ}

/-- The place of the crossing of the level `j`, when it changes its kind. -/
def switchedPlace (D : ParenthesizedDiagram k) (b : ℕ → Bool) (j : ℕ) : Option ℕ :=
  D.levels[j]?.bind (changedPlace (b j))

/-- The levels whose crossings change their kind, from the top down. -/
def switchedLevels (D : ParenthesizedDiagram k) (b : ℕ → Bool) : List ℕ :=
  (List.range D.levels.length).filter fun j => (switchedPlace D b j).isSome

/-- The points of the ring round the pair at the place `i` with its maximum at the level `o`. -/
def IsRingPoint (o i : ℕ) (x : ℕ × ℕ) : Prop :=
  o < x.1 ∧ x.1 ≤ o + 13 ∧ (x.2 = i + ringPairLeft (x.1 - o) ∨ x.2 = i + 3)

/-- The place on the cut `m` of a ring round the pair at the place `i` of the strand that has the
place `p` above the ring. -/
def keptPlace (i m p : ℕ) : ℕ :=
  if m = 0 ∨ 14 ≤ m then p
  else if p < i then p
  else if i + 2 ≤ p then p + 2
  else if p = i then (if ringPairLeft m = 0 then i + 1 else i)
  else if ringPairLeft m ≤ 1 then i + 2 else i + 1

/-- The strands outside a ring go through its levels. -/
theorem thru_keptPlace (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (p : ℕ) :
    ∀ m (hm : m < (ringPairShapes t i hi).length),
      ¬ (ringPairShapes t i hi)[m].IsCupEnd (keptPlace i m p) ∧
        (ringPairShapes t i hi)[m].thru (keptPlace i m p) = keptPlace i (m + 1) p := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, hM, e⟩ := ringPairShapes_eq t i hi
  have mv : ∀ n q, (¬ (M n).IsCupEnd q) ∧ (M n).thru q = q := by
    intro n q
    obtain ⟨rev, u, k, A, B, C, hk, em, -⟩ := hM n
    rw [em]
    exact ⟨id, rfl⟩
  simp only [e]
  intro m hm
  simp only [List.length_cons, List.length_nil] at hm
  interval_cases m
  all_goals first
    | (simp [keptPlace, ringPairLeft, mv]; done)
    | (simp [keptPlace, ringPairLeft, Level.Shape.IsCupEnd, Level.Shape.thru]; split_ifs <;>
        omega)

/-- A place on a cut of a ring is a place of the ring or that of a strand outside it. -/
theorem exists_eq_keptPlace {i w m q : ℕ} (h0 : 0 < m) (hm : m ≤ 13) (hw : i + 2 ≤ w)
    (hq : q < w + 2) (h1 : q ≠ i + ringPairLeft m) (h2 : q ≠ i + 3) :
    ∃ p < w, q = keptPlace i m p := by
  by_cases hlt : q < i
  · exact ⟨q, by omega, by simp only [keptPlace]; split_ifs <;> omega⟩
  by_cases hge : i + 4 ≤ q
  · exact ⟨q - 2, by omega, by simp only [keptPlace]; split_ifs <;> omega⟩
  by_cases hp : q = keptPlace i m i
  · exact ⟨i, by omega, hp⟩
  refine ⟨i + 1, by omega, ?_⟩
  interval_cases m <;> simp [keptPlace, ringPairLeft] at h1 hp ⊢ <;> omega

/-- The cuts of a ring carry two points more than the cut above it. -/
theorem length_above_ringPairShapes (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    ∀ m (hm : m < (ringPairShapes t i hi).length), 0 < m →
      (ringPairShapes t i hi)[m].above.length = t.length + 3 := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, hT', hS₁, hS₂, hM, e⟩ := ringPairShapes_eq t i hi
  have mv : ∀ n, (M n).above.length = t.length + 3 := by
    intro n
    obtain ⟨rev, u, k, A, B, C, hk, em, hlen⟩ := hM n
    rw [em]
    have := (Level.Shape.width_move rev u k A B C hk).1
    omega
  simp only [e]
  intro m hm h0
  simp only [List.length_cons, List.length_nil] at hm
  interval_cases m
  all_goals simp [mv]
  all_goals first
    | (have := (Level.Shape.width_crossing true S₁ (i + 1) h₁).1; omega)
    | (have := (Level.Shape.width_crossing true S₂ i h₂).1; omega)
    | (have := (Level.Shape.width_cup T (i + 2) hT).1; omega)

variable (D : ParenthesizedDiagram k) (b : ℕ → Bool)

/-- What stands in place of a level. -/
theorem ringedShapes_cases {j : ℕ} (hj : j < D.levels.length) :
    (∃ (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (pos : Bool),
      D.levels[j] = .crossing pos t i (hi := hi) ∧ switchedPlace D b j = some i ∧
      ringedShapes (b j) D.levels[j] =
        ringPairShapes t i hi ++ [.crossing (b j) t i (hi := hi)]) ∨
    (switchedPlace D b j = none ∧
      ringedShapes (b j) D.levels[j] = [shapeWithPos (b j) D.levels[j]]) := by
  unfold switchedPlace
  rw [List.getElem?_eq_getElem hj, Option.bind_some]
  generalize D.levels[j] = l
  cases l with
  | @crossing pos t i hi =>
    by_cases h : b j = pos
    · right
      subst h
      simp [ringedShapes, changedPlace, shapeWithPos]
    · exact Or.inl ⟨t, i, hi, pos, rfl, by simp [changedPlace, h], by simp [ringedShapes, h]⟩
  | cap t i => exact Or.inr ⟨rfl, rfl⟩
  | cup t i => exact Or.inr ⟨rfl, rfl⟩
  | move rev t i A B C => exact Or.inr ⟨rfl, rfl⟩

/-- Old cuts stay apart. -/
theorem ringOffset_lt {j : ℕ} (hj : j < D.levels.length) :
    ringOffset D b j < ringOffset D b (j + 1) := by
  obtain ⟨pre, hpre⟩ := exists_ringedShapes_eq (b j) D.levels[j]
  rw [ringOffset_succ D b hj, hpre, List.length_append, List.length_singleton]
  omega

/-- The old cuts keep their order. -/
theorem ringOffset_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.levels.length) :
    ringOffset D b i ≤ ringOffset D b j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (ringOffset_lt D b hj).le

/-- An old level becomes the levels in its place. -/
theorem getElem_ringedLevels {j m : ℕ} (hj : j < D.levels.length)
    (hm : m < (ringedShapes (b j) D.levels[j]).length) :
    ∃ h : ringOffset D b j + m < (ringedLevels D b).length,
      (ringedLevels D b)[ringOffset D b j + m] = (ringedShapes (b j) D.levels[j])[m] := by
  obtain ⟨pre, post, hlen, he⟩ := exists_ringedLevels_eq D b hj
  refine ⟨by rw [he, List.length_append, List.length_append]; omega, ?_⟩
  simp only [he]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  simp [hlen]

section components

variable {D : ParenthesizedDiagram 1} {b : ℕ → Bool} {k' : ℕ} {D' : ParenthesizedDiagram k'}
  (hl : D'.levels = ringedLevels D b)
  (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)

include hl

include hsigns in
/-- A point of an old cut is a point of the cut that it becomes. -/
theorem exists_image (s : D.Strand) :
    ∃ u : D'.Strand, u.1 = (ringOffset D b s.1.1, s.1.2) := by
  obtain ⟨hj, hp⟩ := D.mem_cutPoints_iff.1 s.2
  have h := (ringOffset_lt D b hj).trans_le (ringOffset_mono D b hj le_rfl)
  rw [ringOffset_length, ← hl] at h
  refine ⟨⟨_, D'.mem_cutPoints_iff.2 ⟨h, ?_⟩⟩, rfl⟩
  have e := congrArg List.length (hsigns _ hj)
  simp only [ParenthesizedDiagram.signs, List.length_map, D'.length_dirs h, D.length_dirs hj] at e
  exact e ▸ hp

/-- A strand outside a ring keeps its component and its direction through it, and a strand
through an old level keeps its component. -/
theorem exists_componentOf_eq_keptPlace (s : D.Strand) (u : D'.Strand)
    (hu : u.1 = (ringOffset D b s.1.1, s.1.2)) :
    (∀ i, switchedPlace D b s.1.1 = some i → ∀ m ≤ 14, ∃ v : D'.Strand,
      v.1 = (ringOffset D b s.1.1 + m, keptPlace i m s.1.2) ∧
        D'.componentOf v = D'.componentOf u ∧ D'.isUp v.1 = D'.isUp u.1) ∧
    ∀ (hj : s.1.1 < D.levels.length), ¬ D.levels[s.1.1].IsCupEnd s.1.2 →
      ∀ w : D'.Strand, w.1 = (ringOffset D b (s.1.1 + 1), D.levels[s.1.1].thru s.1.2) →
        D'.componentOf w = D'.componentOf u := by
  have hj := (D.mem_cutPoints_iff.1 s.2).1
  have ring : ∀ i, switchedPlace D b s.1.1 = some i → ∀ m ≤ 14, ∃ v : D'.Strand,
      v.1 = (ringOffset D b s.1.1 + m, keptPlace i m s.1.2) ∧
        D'.edge v = D'.edge u := by
    intro i hi m hm
    obtain ⟨t, i', hi', pos, hlev, hsw, he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b hj
    swap
    · simp [hnone] at hi
    obtain rfl : i' = i := Option.some.inj (hsw.symm.trans hi)
    have h14 : (ringPairShapes t i' hi').length = 14 := rfl
    have hb : ringOffset D b s.1.1 + m < D'.levels.length := by
      have := ringOffset_succ D b hj
      have := ringOffset_mono D b (i := s.1.1 + 1) hj le_rfl
      rw [ringOffset_length] at this
      rw [he, List.length_append, h14, List.length_singleton] at *
      rw [hl]
      omega
    obtain ⟨v, hv, hev⟩ := exists_edge_eq_of_thru D'
      (fun c => keptPlace i' (c - ringOffset D b s.1.1) s.1.2) (Nat.le_add_right _ m) hb
      (fun c hc hac => by
        obtain ⟨n, rfl⟩ : ∃ n, c = ringOffset D b s.1.1 + n :=
          ⟨c - ringOffset D b s.1.1, by omega⟩
        have hn : n < (ringedShapes (b s.1.1) D.levels[s.1.1]).length := by
          rw [he, List.length_append, h14, List.length_singleton]; omega
        obtain ⟨_, hget⟩ := getElem_ringedLevels D b hj hn
        have hget' : D'.levels[ringOffset D b s.1.1 + n]'(hc.trans hb) =
            (ringPairShapes t i' hi')[n] := by
          simp only [hl, hget, he]
          rw [List.getElem_append_left]
        rw [hget', Nat.add_sub_cancel_left,
          show ringOffset D b s.1.1 + n + 1 - ringOffset D b s.1.1 = n + 1 by omega]
        exact thru_keptPlace t i' hi' s.1.2 n (by omega))
      (s := u) (by simp [hu, keptPlace])
    exact ⟨v, by simpa using hv, hev⟩
  refine ⟨fun i hi m hm => ?_, fun _ hne w hw => ?_⟩
  · obtain ⟨v, hv, hev⟩ := ring i hi m hm
    exact ⟨v, hv, D'.componentOf_eq_of_edge_eq hev,
      by rw [D'.isUp_eq_isUp_edge, D'.isUp_eq_isUp_edge, hev]⟩
  · obtain ⟨hn', -⟩ := D'.mem_cutPoints_iff.1 w.2
    obtain ⟨t, i, hi, pos, hlev, hsw, he⟩ | ⟨-, he⟩ := ringedShapes_cases D b hj
    · obtain ⟨v, hv, hev⟩ := ring i hsw 14 le_rfl
      have h14 : (ringPairShapes t i hi).length = 14 := rfl
      have h15 := ringOffset_succ D b hj
      rw [he, List.length_append, List.length_singleton, h14] at h15
      obtain ⟨_, hget⟩ := getElem_ringedLevels D b hj (m := 14)
        (by rw [he, List.length_append, h14]; simp)
      have hv1 : v.1.1 < D'.levels.length := (D'.mem_cutPoints_iff.1 v.2).1
      have hget' : D'.levels[v.1.1] = .crossing (b s.1.1) t i (hi := hi) := by
        simp only [hv, hl, hget, he]
        rw [List.getElem_append_right (by omega)]
        simp [h14]
      refine D'.componentOf_eq_of_edge_eq ((D'.edge_thru hv1 ?_ ?_ ?_).trans hev)
      · rw [hget']
        exact id
      · rw [hw, hv]
        omega
      · rw [hget', hw, hv]
        simp only [hlev]
        simp [keptPlace, Level.Shape.thru]
    · have h1 := ringOffset_succ D b hj
      rw [he, List.length_singleton] at h1
      obtain ⟨hlt, hget⟩ := getElem_ringedLevels D b hj (m := 0) (by simp [he])
      obtain ⟨hth, hcup, -⟩ := thru_shapeWithPos (b s.1.1) D.levels[s.1.1]
      have hget' : D'.levels[u.1.1]'(by rw [hu, hl]; simpa using hlt) =
          shapeWithPos (b s.1.1) D.levels[s.1.1] := by
        simp only [hu, hl]
        simpa [he] using hget
      refine D'.componentOf_eq_of_edge_eq (D'.edge_thru (by rw [hu, hl]; simpa using hlt) ?_
        (by rw [hw, hu, h1]) ?_)
      · rw [hget', hu, hcup]
        exact hne
      · rw [hget', hw, hu, hth]

include hsigns in
/-- All points of the old cuts lie on one component. -/
theorem componentOf_image_eq {s t : D.Strand} {u v : D'.Strand}
    (hu : u.1 = (ringOffset D b s.1.1, s.1.2)) (hv : v.1 = (ringOffset D b t.1.1, t.1.2)) :
    D'.componentOf u = D'.componentOf v := by
  choose f hf using exists_image hl hsigns
  have hf' : ∀ (s : D.Strand) (u : D'.Strand), u.1 = (ringOffset D b s.1.1, s.1.2) → f s = u :=
    fun s u hu => Subtype.ext ((hf s).trans hu.symm)
  rw [← hf' s u hu, ← hf' t v hv]
  refine eq_of_componentOf_eq D (fun s => D'.componentOf (f s)) ?_ ?_ ?_ (Subsingleton.elim _ _)
  · intro a c hj hne h1 h2
    exact (exists_componentOf_eq_keptPlace hl a _ (hf a)).2 hj hne _
      (by rw [hf c, h1, h2])
  · intro j hj a c ha hc hca hcc
    obtain ⟨t, i, hi, pos, hlev, -, -⟩ | ⟨-, he⟩ := ringedShapes_cases D b hj
    · rw [hlev] at hca
      exact hca.elim
    obtain ⟨hlt, hget⟩ := getElem_ringedLevels D b hj (m := 0) (by simp [he])
    have h1 := ringOffset_succ D b hj
    rw [he, List.length_singleton] at h1
    have hget' : D'.levels[ringOffset D b j]'(by rw [hl]; simpa using hlt) =
        shapeWithPos (b j) D.levels[j] := by
      simp only [hl]
      simpa [he] using hget
    have hcap := (thru_shapeWithPos (b j) D.levels[j]).2.2
    refine componentOf_eq_of_isCapEnd D' (j := ringOffset D b j) (by rw [hl]; simpa using hlt)
      (by rw [hf a]; simp [ha, h1]) (by rw [hf c]; simp [hc, h1]) ?_ ?_
    · rw [hget', hf a, hcap]
      exact hca
    · rw [hget', hf c, hcap]
      exact hcc
  · intro j hj a c ha hc hca hcc
    obtain ⟨t, i, hi, pos, hlev, -, -⟩ | ⟨-, he⟩ := ringedShapes_cases D b hj
    · rw [hlev] at hca
      exact hca.elim
    obtain ⟨hlt, hget⟩ := getElem_ringedLevels D b hj (m := 0) (by simp [he])
    have hget' : D'.levels[ringOffset D b j]'(by rw [hl]; simpa using hlt) =
        shapeWithPos (b j) D.levels[j] := by
      simp only [hl]
      simpa [he] using hget
    have hcup := (thru_shapeWithPos (b j) D.levels[j]).2.1
    refine componentOf_eq_of_isCupEnd D' (j := ringOffset D b j) (by rw [hl]; simpa using hlt)
      (by rw [hf a]; simp [ha]) (by rw [hf c]; simp [hc]) ?_ ?_
    · rw [hget', hf a, hcup]
      exact hca
    · rw [hget', hf c, hcup]
      exact hcc

include hsigns in
/-- Every point is a point of a ring or lies on the component of the old points. -/
theorem isRingPoint_or_componentOf_eq (z : D'.Strand) :
    (∃ j < D.levels.length, ∃ i, switchedPlace D b j = some i ∧
      IsRingPoint (ringOffset D b j) i z.1) ∨
    ∃ (s : D.Strand) (u : D'.Strand), u.1 = (ringOffset D b s.1.1, s.1.2) ∧
      D'.componentOf z = D'.componentOf u := by
  obtain ⟨hz, hzw⟩ := D'.mem_cutPoints_iff.1 z.2
  obtain ⟨j, hj, m, hm, hc⟩ := exists_ringOffset D b (c := z.1.1) (by rw [← hl]; exact hz)
  have hw : Level.Shape.cutWidth D'.levels (ringOffset D b j) =
      Level.Shape.cutWidth D.levels j := by
    have h : ringOffset D b j < D'.levels.length := by omega
    have e := congrArg List.length (hsigns j hj)
    simp only [ParenthesizedDiagram.signs, List.length_map, D'.length_dirs h, D.length_dirs hj] at e
    exact e
  by_cases hm0 : m = 0
  · subst hm0
    right
    rw [Nat.add_zero] at hc
    exact ⟨⟨(j, z.1.2), D.mem_cutPoints_iff.2 ⟨hj, by rw [← hw, ← hc]; exact hzw⟩⟩, z,
      Prod.ext hc rfl, rfl⟩
  obtain ⟨t, i, hi, pos, hlev, hsw, he⟩ | ⟨-, he⟩ := ringedShapes_cases D b hj
  swap
  · simp [he] at hm
    exact absurd hm hm0
  have hwj : Level.Shape.cutWidth D.levels j = t.length + 1 := by
    rw [Level.Shape.cutWidth_eq hj, hlev]
    exact (Level.Shape.width_crossing pos t i hi).1
  have h14 : (ringPairShapes t i hi).length = 14 := rfl
  rw [he, List.length_append, h14, List.length_singleton] at hm
  obtain ⟨hlt, hget⟩ := getElem_ringedLevels D b hj (m := m)
    (by rw [he, List.length_append, h14, List.length_singleton]; omega)
  have hget' : D'.levels[z.1.1] =
      (ringedShapes (b j) D.levels[j])[m]'(by
        rw [he, List.length_append, h14, List.length_singleton]; omega) := by
    simp only [hl, hc, hget]
  have hwz := Level.Shape.cutWidth_eq hz
  rw [hget'] at hwz
  simp only [he] at hwz
  obtain ⟨p, hp, hq⟩ | hring : (∃ p < t.length + 1, z.1.2 = keptPlace i m p) ∨
      IsRingPoint (ringOffset D b j) i z.1 := by
    by_cases h14m : m = 14
    · subst h14m
      rw [List.getElem_append_right (by omega)] at hwz
      simp only [h14, Nat.sub_self, List.getElem_cons_zero] at hwz
      rw [(Level.Shape.width_crossing (b j) t i hi).1] at hwz
      exact Or.inl ⟨z.1.2, hwz ▸ hzw, by simp [keptPlace]⟩
    · rw [List.getElem_append_left (by omega)] at hwz
      rw [length_above_ringPairShapes t i hi m (by omega) (by omega)] at hwz
      by_cases hr : z.1.2 = i + ringPairLeft m ∨ z.1.2 = i + 3
      · exact Or.inr ⟨by omega, by omega, by rwa [hc, Nat.add_sub_cancel_left]⟩
      · rw [not_or] at hr
        exact Or.inl (exists_eq_keptPlace (by omega) (by omega) (by omega) (by omega) hr.1 hr.2)
  · right
    obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (j, p) :=
      ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hj, by rw [hwj]; exact hp⟩⟩, rfl⟩
    obtain ⟨u, hu⟩ := exists_image hl hsigns s
    obtain ⟨v, hv, hcv, -⟩ := (exists_componentOf_eq_keptPlace hl s u hu).1 i
      (by rw [hs]; exact hsw) m (by omega)
    refine ⟨s, u, hu, ?_⟩
    rw [← hcv]
    congr 1
    exact Subtype.ext (Prod.ext (by rw [hv, hs]; exact hc) (by rw [hv, hs]; exact hq))
  · exact Or.inl ⟨j, hj, i, hsw, hring⟩

/-- A ring is a component of its own. -/
theorem exists_ring {j i : ℕ} (hj : j < D.levels.length) (hsw : switchedPlace D b j = some i) :
    ∃ s : D'.Strand, IsRingPoint (ringOffset D b j) i s.1 ∧
      ∀ z, D'.componentOf z = D'.componentOf s ↔ IsRingPoint (ringOffset D b j) i z.1 := by
  obtain ⟨t, i', hi, pos, hlev, hsw', he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b hj
  swap
  · simp [hnone] at hsw
  obtain rfl : i' = i := Option.some.inj (hsw'.symm.trans hsw)
  obtain ⟨pre, post, hpre, hdec⟩ := exists_ringedLevels_eq D b hj
  rw [he, List.append_assoc, ← hl] at hdec
  have h14 : (ringPairShapes t i' hi).length = 14 := rfl
  have hlen : pre.length + 15 ≤ D'.levels.length := by
    rw [hdec]; simp [h14]; omega
  have hget : D'.levels[pre.length + 1]'(by omega) =
      (ringPairShapes t i' hi)[1]'(by omega) := by
    simp only [hdec]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp
  have hw := Level.Shape.cutWidth_eq (ls := D'.levels) (j := pre.length + 1) (by omega)
  rw [hget, length_above_ringPairShapes t i' hi 1 (by omega) Nat.one_pos] at hw
  obtain ⟨s, hs⟩ : ∃ s : D'.Strand, s.1 = (pre.length + 1, i' + 2) :=
    ⟨⟨_, D'.mem_cutPoints_iff.2 ⟨by show _ < _; omega, by show _ < _; rw [hw]; omega⟩⟩, rfl⟩
  refine ⟨s, ?_, fun z => ?_⟩
  · rw [hs, ← hpre]
    exact ⟨by simp, by simp, Or.inl (by simp [ringPairLeft])⟩
  · rw [componentOf_eq_iff_ringPair D' hdec hs z, IsRingPoint, hpre]

end components

variable {D : ParenthesizedDiagram 1} {b : ℕ → Bool}

/-- Points of rings of different levels differ, and are no points of the old cuts. -/
theorem IsRingPoint.unique {j j' i i' : ℕ} {x : ℕ × ℕ} (hj : j < D.levels.length)
    (hj' : j' < D.levels.length) (hi : switchedPlace D b j = some i)
    (hi' : switchedPlace D b j' = some i') (h : IsRingPoint (ringOffset D b j) i x)
    (h' : IsRingPoint (ringOffset D b j') i' x) : j = j' := by
  have key : ∀ {a c e : ℕ}, a < D.levels.length → c < D.levels.length → a < c →
      switchedPlace D b a = some e → ringOffset D b a + 15 ≤ ringOffset D b c := by
    intro a c e ha hc hac hsw
    obtain ⟨t, u, hu, pos, -, -, he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b ha
    · have h1 := ringOffset_succ D b ha
      rw [he, List.length_append, List.length_singleton,
        show (ringPairShapes t u hu).length = 14 from rfl] at h1
      have := ringOffset_mono D b (i := a + 1) hac hc.le
      omega
    · simp [hnone] at hsw
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨h1', h2', -⟩ := h'
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · have := key hj hj' hlt hi; omega
  · exact heq
  · have := key hj' hj hgt hi'; omega

/-- A point of an old cut is no point of a ring. -/
theorem not_isRingPoint_ringOffset {j j' i p : ℕ} (hj : j < D.levels.length)
    (hj' : j' ≤ D.levels.length) (hi : switchedPlace D b j = some i) :
    ¬ IsRingPoint (ringOffset D b j) i (ringOffset D b j', p) := by
  rintro ⟨h1, h2, -⟩
  obtain ⟨t, u, hu, pos, -, -, he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b hj
  swap
  · simp [hnone] at hi
  have h := ringOffset_succ D b hj
  rw [he, List.length_append, List.length_singleton,
    show (ringPairShapes t u hu).length = 14 from rfl] at h
  simp only at h1 h2
  rcases Nat.lt_or_ge j j' with hlt | hge
  · have := ringOffset_mono D b (i := j + 1) hlt hj'
    omega
  · have := ringOffset_mono D b hge hj.le
    omega

/-- **The diagram with rings.**  A closed tangle is drawn by a diagram with a ring above every
changed crossing, in which the component `0` has all old points and the component `succ c` is the
ring of the changed crossing number `c` from the top. -/
theorem exists_ringedDiagram (D : ParenthesizedDiagram 1) (b : ℕ → Bool) :
    ∃ (D' : ParenthesizedDiagram ((switchedLevels D b).length + 1))
      (T : TangleB 0 ((switchedLevels D b).length + 1)),
      D'.Draws T ∧ D'.levels = ringedLevels D b ∧
      (∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j) ∧
      (∀ (a : Fin (switchedLevels D b).length) (i : ℕ),
        switchedPlace D b (switchedLevels D b)[(a : ℕ)] = some i → ∀ z : D'.Strand,
          D'.componentOf z = a.succ ↔
            IsRingPoint (ringOffset D b (switchedLevels D b)[(a : ℕ)]) i z.1) ∧
      (∀ z : D'.Strand, D'.componentOf z = 0 ↔
        ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
          ¬ IsRingPoint (ringOffset D b j) i z.1) ∧
      ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
        D'.isUp (ringOffset D b j + 1, i + 2) = false := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (D.walk_ne_nil 0)
  obtain ⟨s₀, -⟩ : ∃ s : D.Strand, s.1 = x := ⟨⟨x, D.mem_cutPoints_of_mem_walk hx⟩, rfl⟩
  have hne : D.levels ≠ [] := List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (D.mem_cutPoints_iff.1 s₀.2).1)
  obtain ⟨k', D', T, hl, hsigns, hT, hside⟩ := exists_draws_ringedLevels D b hne
  obtain ⟨u₀, hu₀⟩ := exists_image hl hsigns s₀
  have hmem : ∀ a : Fin (switchedLevels D b).length,
      (switchedLevels D b)[(a : ℕ)] < D.levels.length ∧
        ∃ i, switchedPlace D b (switchedLevels D b)[(a : ℕ)] = some i := fun a => by
    obtain ⟨h1, h2⟩ : (switchedLevels D b)[(a : ℕ)] ∈ List.range D.levels.length ∧
        (switchedPlace D b (switchedLevels D b)[(a : ℕ)]).isSome = true := by
      exact List.mem_filter.1 (List.getElem_mem (l := switchedLevels D b) a.2)
    exact ⟨List.mem_range.1 h1, Option.isSome_iff_exists.1 h2⟩
  choose hlt pl hpl using hmem
  choose r hr hr' using fun a => exists_ring hl (hlt a) (hpl a)
  have hold : ∀ z, D'.componentOf z = D'.componentOf u₀ → ∀ j < D.levels.length, ∀ i,
      switchedPlace D b j = some i → ¬ IsRingPoint (ringOffset D b j) i z.1 := by
    intro z hz j hj i hi hring
    obtain ⟨s, -, hiff⟩ := exists_ring hl hj hi
    have h := (hiff u₀).1 (hz.symm.trans ((hiff z).2 hring))
    rw [hu₀] at h
    exact not_isRingPoint_ringOffset hj (D.mem_cutPoints_iff.1 s₀.2).1.le hi h
  let e : Fin ((switchedLevels D b).length + 1) → Fin k' :=
    Fin.cases (D'.componentOf u₀) fun a => D'.componentOf (r a)
  have hnodup : (switchedLevels D b).Nodup := List.nodup_range.filter _
  have hinj : Function.Injective e := by
    intro a c h
    induction a using Fin.cases with
    | zero =>
      induction c using Fin.cases with
      | zero => rfl
      | succ c => exact absurd (hr c) (hold _ h.symm _ (hlt c) _ (hpl c))
    | succ a =>
      induction c using Fin.cases with
      | zero => exact absurd (hr a) (hold _ h _ (hlt a) _ (hpl a))
      | succ c =>
        have h' := (hr' a (r c)).1 h.symm
        have := IsRingPoint.unique (hlt c) (hlt a) (hpl c) (hpl a) (hr c) h'
        exact congrArg Fin.succ (Fin.ext ((hnodup.getElem_inj_iff).1 this.symm))
  have hcases : ∀ z : D'.Strand,
      D'.componentOf z = D'.componentOf u₀ ∨ ∃ a, D'.componentOf z = D'.componentOf (r a) := by
    intro z
    rcases isRingPoint_or_componentOf_eq hl hsigns z with ⟨j, hj, i, hi, hring⟩ | ⟨s, u, hu, hc⟩
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (l := switchedLevels D b) (a := j)
        (by simp [switchedLevels, hj, hi])
      obtain rfl : pl ⟨a, ha⟩ = i := Option.some.inj ((hpl ⟨a, ha⟩).symm.trans hi)
      exact Or.inr ⟨⟨a, ha⟩, (hr' ⟨a, ha⟩ z).2 hring⟩
    · exact Or.inl (hc.trans (componentOf_image_eq hl hsigns hu hu₀))
  have hsurj : Function.Surjective e := by
    intro c
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (D'.walk_ne_nil c)
    obtain ⟨z, rfl⟩ : ∃ z : D'.Strand, z.1 = y := ⟨⟨y, D'.mem_cutPoints_of_mem_walk hy⟩, rfl⟩
    rw [← (D'.componentOf_eq_iff z c).2 hy]
    rcases hcases z with h | ⟨a, h⟩
    · exact ⟨0, h.symm⟩
    · exact ⟨a.succ, h.symm⟩
  obtain ⟨D'', hl'', hd'', hw'', hT''⟩ :=
    exists_renumber D' (Equiv.ofBijective e ⟨hinj, hsurj⟩) hT
  have hsig : ∀ j, D''.signs j = D'.signs j := fun j => by
    simp [ParenthesizedDiagram.signs, hd'']
  have hcomp : ∀ (z : D''.Strand) (c), D''.componentOf z = c ↔
      ∃ z' : D'.Strand, z'.1 = z.1 ∧ D'.componentOf z' = e c := by
    intro z c
    rw [D''.componentOf_eq_iff, hw'']
    refine ⟨fun h => ⟨⟨z.1, D'.mem_cutPoints_of_mem_walk h⟩, rfl,
      (D'.componentOf_eq_iff _ _).2 h⟩, ?_⟩
    rintro ⟨z', hz', hc⟩
    exact hz' ▸ (D'.componentOf_eq_iff _ _).1 hc
  refine ⟨D'', _, hT'', hl''.trans hl, fun j hj => (hsig _).trans (hsigns j hj),
    fun a i hi z => ?_, fun z => ?_, fun j hj i hi => ?_⟩
  · obtain rfl : pl a = i := Option.some.inj ((hpl a).symm.trans hi)
    rw [hcomp]
    constructor
    · rintro ⟨z', hz', hc⟩
      exact hz' ▸ (hr' a z').1 hc
    · intro h
      have hz : z.1 ∈ Level.cutPoints D'.dirs D'.levels.length := by
        rw [← hl'', ← hd'']
        exact z.2
      exact ⟨⟨z.1, hz⟩, rfl, (hr' a ⟨z.1, hz⟩).2 h⟩
  · rw [hcomp]
    constructor
    · rintro ⟨z', hz', hc⟩
      exact hz' ▸ hold z' hc
    · intro h
      have hz : z.1 ∈ Level.cutPoints D'.dirs D'.levels.length := by
        rw [← hl'', ← hd'']
        exact z.2
      refine ⟨⟨z.1, hz⟩, rfl, ?_⟩
      rcases hcases ⟨z.1, hz⟩ with h' | ⟨a, h'⟩
      · exact h'
      · exact absurd ((hr' a _).1 h') (h _ (hlt a) _ (hpl a))
  · obtain ⟨t, i', hi', pos, hlev, hsw, -⟩ | ⟨hn, -⟩ := ringedShapes_cases D b hj
    swap
    · simp [hn] at hi
    obtain rfl : i' = i := Option.some.inj (hsw.symm.trans hi)
    have hb : b j ≠ pos := fun e => by
      simp [switchedPlace, changedPlace, List.getElem?_eq_getElem hj, hlev, e] at hsw
    have := hside j hj pos t i' hi' hlev hb
    simpa [ParenthesizedDiagram.isUp, hd''] using this

end Ringed

end SkeinStructure.LoopExpansion
