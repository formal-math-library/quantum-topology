/-
The writhes and the maxima of a diagram with rings above its changed crossings.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedComponents
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingWrithe
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Writhe

/-!
# The counts of the diagram with rings

Let the diagram `D'` have a ring above every changed crossing of a knot diagram `D`, the component
`0` being the knot and the component `succ a` the ring of the change number `a`.  The knot has
the self-writhe of the changed diagram and the maxima of `D`.  If the crossings of `D` join
opposite directions, every ring has no writhe, with itself or another component; it has one
maximum.

## Main statements

* `SkeinStructure.LoopExpansion.selfWrithe_ringedDiagram_zero`: the writhe of the knot.
* `SkeinStructure.LoopExpansion.writhe_ringedDiagram_succ`: the writhes of a ring.
* `SkeinStructure.LoopExpansion.numMaxima_ringedDiagram_zero`,
  `SkeinStructure.LoopExpansion.numMaxima_ringedDiagram_succ`: the maxima.
-/

open Kontsevich (Level ParenthesizedDiagram)

namespace SkeinStructure.LoopExpansion

/-- Every crossing of a ring round a pair has a point of the ring at its upper side, and only
the first of its levels is a maximum. -/
theorem crossing_cap_ringPairShapes (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    ∀ m (hm : m < (ringPairShapes t i hi).length),
      (∀ pos t' q (hq : q < t'.length),
        (ringPairShapes t i hi)[m] = .crossing pos t' q (hi := hq) →
          0 < m ∧ m ≤ 13 ∧ (q = i + ringPairLeft m ∨ q + 1 = i + ringPairLeft m)) ∧
      ∀ t' q (hq : q < t'.length),
        (ringPairShapes t i hi)[m] = .cap t' q (hi := hq) → m = 0 ∧ q = i + 2 := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, hM, e⟩ := ringPairShapes_eq t i hi
  have mv : ∀ n, (∀ pos t' q (hq : q < t'.length), M n ≠ .crossing pos t' q (hi := hq)) ∧
      ∀ t' q (hq : q < t'.length), M n ≠ .cap t' q (hi := hq) := by
    intro n
    obtain ⟨rev, u, k, A, B, C, hk, em, -⟩ := hM n
    rw [em]
    exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  simp only [e]
  intro m hm
  simp only [List.length_cons, List.length_nil] at hm
  interval_cases m <;>
    refine ⟨fun pos t' q hq h => ?_, fun t' q hq h => ?_⟩ <;>
    first
      | exact absurd h ((mv _).1 _ _ _ hq)
      | exact absurd h ((mv _).2 _ _ hq)
      | (cases h; simp [ringPairLeft])
      | exact nomatch h

/-- A count over a list as a sum. -/
theorem countP_finRange_eq_sum {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = ∑ j : Fin n, if p j then 1 else 0 := by
  rw [← List.ofFn_id n, List.countP_eq_length_filter]
  suffices ∀ l : List (Fin n),
      (l.filter p).length = (l.map fun j => if p j then (1 : ℕ) else 0).sum by
    rw [this, List.map_ofFn, List.sum_ofFn]
    rfl
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

/-- A sum over the levels with rings is a sum over the old levels of sums over those in place of
each. -/
theorem sum_ringedLevels {k : ℕ} (D : ParenthesizedDiagram k) (b : ℕ → Bool) {M : Type*}
    [AddCommMonoid M] (f : ℕ → M) :
    ∑ c ∈ Finset.range (ringedLevels D b).length, f c =
      ∑ j : Fin D.levels.length,
        ∑ m ∈ Finset.range (ringedShapes (b j) D.levels[(j : ℕ)]).length,
          f (ringOffset D b j + m) := by
  suffices ∀ n (hn : n ≤ D.levels.length), ∑ c ∈ Finset.range (ringOffset D b n), f c =
      ∑ j : Fin n,
        ∑ m ∈ Finset.range (ringedShapes (b j) (D.levels[(j : ℕ)]'(by omega))).length,
          f (ringOffset D b j + m) by
    rw [← ringOffset_length]
    exact this _ le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ringOffset_succ D b hn, Finset.sum_range_add, ih (by omega), Fin.sum_univ_castSucc]
    simp

section

variable {D : ParenthesizedDiagram 1} {b : ℕ → Bool}
  {D' : ParenthesizedDiagram ((switchedLevels D b).length + 1)}
  (hl : D'.levels = ringedLevels D b)
  (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)
  (hring : ∀ (a : Fin (switchedLevels D b).length) (i : ℕ),
    switchedPlace D b (switchedLevels D b)[(a : ℕ)] = some i → ∀ z : D'.Strand,
      D'.componentOf z = a.succ ↔
        IsRingPoint (ringOffset D b (switchedLevels D b)[(a : ℕ)]) i z.1)
  (hzero : ∀ z : D'.Strand, D'.componentOf z = 0 ↔
    ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
      ¬ IsRingPoint (ringOffset D b j) i z.1)

/-- Every point of a knot diagram lies on its only walk. -/
theorem mem_walk_zero_iff {x : ℕ × ℕ} :
    x ∈ D.walk 0 ↔ x ∈ Level.cutPoints D.dirs D.levels.length :=
  ⟨D.mem_cutPoints_of_mem_walk, fun h => by
    simpa [List.ofFn_succ] using D.covers.mem_iff.2 h⟩

include hsigns in
/-- The directions on the old cuts are the old ones. -/
theorem isUp_ringOffset {j : ℕ} (hj : j < D.levels.length) (p : ℕ) :
    D'.isUp (ringOffset D b j, p) = D.isUp (j, p) := by
  have h := congrArg (List.map not) (hsigns j hj)
  simp only [ParenthesizedDiagram.signs, List.map_map, Function.comp_def, Bool.not_not,
    List.map_id'] at h
  simp only [ParenthesizedDiagram.isUp, h]

include hl hsigns hzero in
/-- The knot passes through the points of the old cuts and through no other point of them. -/
theorem mem_walk_ringOffset_iff {j : ℕ} (hj : j ≤ D.levels.length) (p : ℕ) :
    (ringOffset D b j, p) ∈ D'.walk 0 ↔ (j, p) ∈ D.walk 0 := by
  rw [mem_walk_zero_iff, D.mem_cutPoints_iff]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := D'.mem_cutPoints_iff.1 (D'.mem_cutPoints_of_mem_walk h)
    simp only [hl] at h1
    have hj' : j < D.levels.length := lt_of_le_of_ne hj fun e => by
      rw [e, ringOffset_length] at h1
      exact lt_irrefl _ h1
    refine ⟨hj', ?_⟩
    have e := congrArg List.length (hsigns j hj')
    simp only [ParenthesizedDiagram.signs, List.length_map,
      D'.length_dirs (show ringOffset D b j < D'.levels.length by rw [hl]; exact h1),
      D.length_dirs hj'] at e
    exact e ▸ h2
  · rintro ⟨hj', hp⟩
    obtain ⟨u, hu⟩ := exists_image hl hsigns ⟨(j, p), D.mem_cutPoints_iff.2 ⟨hj', hp⟩⟩
    rw [show (ringOffset D b j, p) = u.1 from hu.symm, ← D'.componentOf_eq_iff, hzero]
    intro j₀ hj₀ i hi
    rw [hu]
    exact not_isRingPoint_ringOffset hj₀ hj hi

include hl in
/-- A strand outside a ring keeps component and direction through it. -/
theorem exists_below_ring {j i p : ℕ} (hp : (j, p) ∈ D.walk 0)
    (hsw : switchedPlace D b j = some i) (u : D'.Strand) (hu : u.1 = (ringOffset D b j, p)) :
    ∃ v : D'.Strand, v.1 = (ringOffset D b j + 14, p) ∧ D'.isUp v.1 = D'.isUp u.1 ∧
      D'.componentOf v = D'.componentOf u := by
  obtain ⟨v, hv, hc, hd⟩ := (exists_componentOf_eq_keptPlace hl
    ⟨(j, p), D.mem_cutPoints_of_mem_walk hp⟩ u hu).1 i hsw 14 le_rfl
  exact ⟨v, by simpa [keptPlace] using hv, hd, hc⟩

include hl hsigns hzero in
/-- **The knot of the diagram with rings has the self-writhe of the changed diagram.** -/
theorem selfWrithe_ringedDiagram_zero : D'.selfWrithe 0 = (withPos D b).selfWrithe 0 := by
  set f : ℕ → ℤ := fun c => match D'.levels[c]? with
    | some l => D'.selfSign 0 c l
    | none => 0 with hf
  have hlen : (withPos D b).levels.length = D.levels.length := by
    rw [levels_withPos D, List.length_mapIdx]
  have hsum : D'.selfWrithe 0 = ∑ c ∈ Finset.range (ringedLevels D b).length, f c := by
    rw [ParenthesizedDiagram.selfWrithe, List.sum_ofFn, ← hl, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun c _ => by simp [hf]
  rw [hsum, sum_ringedLevels, ParenthesizedDiagram.selfWrithe, List.sum_ofFn,
    ← Equiv.sum_comp (finCongr hlen.symm)
      (fun j : Fin (withPos D b).levels.length => (withPos D b).selfSign 0 j
        (withPos D b).levels[j])]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hR : (withPos D b).levels[(finCongr hlen.symm j : ℕ)] =
      shapeWithPos (b j) D.levels[(j : ℕ)] := by
    simp [levels_withPos D]
  rw [Fin.getElem_fin, hR]
  simp only [finCongr_apply, Fin.val_cast]
  have hlast : ∀ m (hm : m < (ringedShapes (b j) D.levels[(j : ℕ)]).length),
      f (ringOffset D b j + m) =
        D'.selfSign 0 (ringOffset D b j + m) (ringedShapes (b j) D.levels[(j : ℕ)])[m] := by
    intro m hm
    obtain ⟨h, hget⟩ := getElem_ringedLevels D b j.2 hm
    simp [hf, hl, List.getElem?_eq_getElem h, hget]
  obtain ⟨t, i, hi, pos, hlev, hsw, he⟩ | ⟨-, he⟩ := ringedShapes_cases D b j.2
  · have h14 : (ringPairShapes t i hi).length = 14 := rfl
    have h15 : (ringedShapes (b j) D.levels[(j : ℕ)]).length = 15 := by
      rw [he, List.length_append, h14, List.length_singleton]
    have hring0 : ∀ m (hm : m < 14), f (ringOffset D b j + m) = 0 := by
      intro m hm
      rw [hlast m (by omega)]
      simp only [he, List.getElem_append_left (show m < (ringPairShapes t i hi).length by omega)]
      cases hl' : (ringPairShapes t i hi)[m]'(by omega) with
      | @crossing pos' t' q hq =>
        simp only [ParenthesizedDiagram.selfSign, ite_eq_right_iff]
        intro hx
        exfalso
        obtain ⟨h0, h13, hq'⟩ :=
          (crossing_cap_ringPairShapes t i hi m (by omega)).1 pos' t' q hq hl'
        have hno : ∀ y, (ringOffset D b j + m, y) ∈ D'.walk 0 → y ≠ i + ringPairLeft m := by
          intro y hy hyl
          refine (hzero ⟨_, D'.mem_cutPoints_of_mem_walk hy⟩).1
            ((D'.componentOf_eq_iff _ _).2 hy) j j.2 i hsw ⟨?_, ?_, Or.inl ?_⟩ <;>
            simp [hyl] <;> omega
        rcases hq' with h | h
        · exact hno _ hx.1 h
        · exact hno _ hx.2 h
      | cap => simp [ParenthesizedDiagram.selfSign]
      | cup => simp [ParenthesizedDiagram.selfSign]
      | move => simp [ParenthesizedDiagram.selfSign]
    rw [h15, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => hring0 m (Finset.mem_range.1 hm),
      zero_add, hlast 14 (by omega)]
    have hget14 : (ringedShapes (b j) D.levels[(j : ℕ)])[14]'(by omega) =
        .crossing (b j) t i (hi := hi) := by
      simp [he, List.getElem_append_right, h14]
    rw [hget14]
    simp only [hlev, shapeWithPos]
    obtain ⟨h1, h2⟩ := mem_cutPoints_crossing D j.2 hlev
    rw [← mem_walk_zero_iff] at h1 h2
    obtain ⟨u₁, hu₁⟩ := exists_image hl hsigns ⟨_, D.mem_cutPoints_of_mem_walk h1⟩
    obtain ⟨u₂, hu₂⟩ := exists_image hl hsigns ⟨_, D.mem_cutPoints_of_mem_walk h2⟩
    simp only at hu₁ hu₂
    obtain ⟨v₁, hv₁, hd₁, hc₁⟩ := exists_below_ring hl h1 hsw u₁ hu₁
    obtain ⟨v₂, hv₂, hd₂, hc₂⟩ := exists_below_ring hl h2 hsw u₂ hu₂
    have hm₁ : (ringOffset D b j + 14, i) ∈ D'.walk 0 := by
      rw [← hv₁, ← D'.componentOf_eq_iff, hc₁, D'.componentOf_eq_iff, hu₁]
      exact (mem_walk_ringOffset_iff hl hsigns hzero j.2.le i).2 h1
    have hm₂ : (ringOffset D b j + 14, i + 1) ∈ D'.walk 0 := by
      rw [← hv₂, ← D'.componentOf_eq_iff, hc₂, D'.componentOf_eq_iff, hu₂]
      exact (mem_walk_ringOffset_iff hl hsigns hzero j.2.le (i + 1)).2 h2
    rw [hu₁] at hd₁
    rw [hu₂] at hd₂
    rw [hv₁, isUp_ringOffset hsigns j.2] at hd₁
    rw [hv₂, isUp_ringOffset hsigns j.2] at hd₂
    simp [ParenthesizedDiagram.selfSign, hm₁, hm₂, hd₁, hd₂, h1, h2]
  · have h1 : (ringedShapes (b j) D.levels[(j : ℕ)]).length = 1 := by rw [he]; rfl
    rw [h1, Finset.sum_range_one, hlast 0 (by omega)]
    simp only [he, List.getElem_cons_zero, Nat.add_zero]
    cases hl' : D.levels[(j : ℕ)] with
    | crossing pos t i =>
      simp [ParenthesizedDiagram.selfSign, shapeWithPos,
        mem_walk_ringOffset_iff hl hsigns hzero j.2.le, isUp_ringOffset hsigns j.2]
    | cap t i => simp [ParenthesizedDiagram.selfSign, shapeWithPos]
    | cup t i => simp [ParenthesizedDiagram.selfSign, shapeWithPos]
    | move rev t i A B C => simp [ParenthesizedDiagram.selfSign, shapeWithPos]

include hl hring in
/-- The ring of a change stands on a changed crossing, and the right end of its maximum is one of
its points. -/
theorem exists_ringPairShapes_split (a : Fin (switchedLevels D b).length) :
    ∃ (j i : ℕ) (hj : j < D.levels.length) (pos : Bool) (t : FreeMagma Unit) (hi : i < t.length)
      (pre post : List Level.Shape) (s : D'.Strand),
      (switchedLevels D b)[(a : ℕ)] = j ∧ switchedPlace D b j = some i ∧
      D.levels[j] = .crossing pos t i (hi := hi) ∧ pre.length = ringOffset D b j ∧
      D'.levels = pre ++ (ringPairShapes t i hi ++ post) ∧ s.1 = (pre.length + 1, i + 2) ∧
      D'.componentOf s = a.succ := by
  obtain ⟨hj, hsome⟩ : (switchedLevels D b)[(a : ℕ)] ∈ List.range D.levels.length ∧
      (switchedPlace D b (switchedLevels D b)[(a : ℕ)]).isSome = true :=
    List.mem_filter.1 (List.getElem_mem (l := switchedLevels D b) a.2)
  rw [List.mem_range] at hj
  obtain ⟨i, hsw⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨t, i', hi, pos, hlev, hsw', he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b hj
  swap
  · simp [hnone] at hsw
  obtain rfl : i' = i := Option.some.inj (hsw'.symm.trans hsw)
  obtain ⟨pre, post, hpre, hdec⟩ := exists_ringedLevels_eq D b hj
  rw [he, List.append_assoc, ← hl] at hdec
  obtain ⟨hlt, hmem1, hget⟩ := getElem_ringPair D' hdec (m := 1) (by omega)
  have hw := Level.Shape.cutWidth_eq hlt
  rw [hget, length_above_ringPairShapes t i' hi 1 hmem1 Nat.one_pos] at hw
  obtain ⟨s, hs⟩ : ∃ s : D'.Strand, s.1 = (pre.length + 1, i' + 2) :=
    ⟨⟨_, D'.mem_cutPoints_iff.2 ⟨hlt, by show _ < _; rw [hw]; omega⟩⟩, rfl⟩
  refine ⟨_, i', hj, pos, t, hi, pre, _, s, rfl, hsw, hlev, hpre, hdec, hs, ?_⟩
  rw [hring a i' hsw s, hs, ← hpre]
  exact ⟨by simp, by simp, Or.inl (by simp [ringPairLeft])⟩

include hl hsigns hring in
/-- **A ring has no writhe**, with itself or with any component. -/
theorem writhe_ringedDiagram_succ
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1))
    (a : Fin (switchedLevels D b).length) :
    D'.selfWrithe a.succ = 0 ∧ ∀ c, D'.mixedWrithe a.succ c = 0 := by
  obtain ⟨j, i, hj, pos, t, hi, pre, post, s, -, -, hlev, hpre, hdec, hs, hsa⟩ :=
    exists_ringPairShapes_split hl hring a
  obtain ⟨h1, h2⟩ := mem_cutPoints_crossing D hj hlev
  obtain ⟨u₁, hu₁⟩ := exists_image hl hsigns ⟨_, h1⟩
  obtain ⟨u₂, hu₂⟩ := exists_image hl hsigns ⟨_, h2⟩
  have hu : D'.componentOf u₁ = D'.componentOf u₂ := componentOf_image_eq hl hsigns hu₁ hu₂
  have hne : D'.isUp u₁.1 ≠ D'.isUp u₂.1 := by
    rw [hu₁, hu₂, isUp_ringOffset hsigns hj, isUp_ringOffset hsigns hj]
    exact hopp j pos t i hi ((List.getElem?_eq_getElem hj).trans (congrArg some hlev))
  have ha : u₁.1 = (pre.length, i) := by rw [hu₁, hpre]
  have hb : u₂.1 = (pre.length, i + 1) := by rw [hu₂, hpre]
  rw [← hsa]
  exact ⟨selfWrithe_ringPair D' hdec hs ha hb hu hne,
    mixedWrithe_ringPair D' hdec hs ha hb hu hne⟩

include hl hsigns hzero in
/-- **The knot keeps its maxima.** -/
theorem numMaxima_ringedDiagram_zero : D'.numMaxima 0 = D.numMaxima 0 := by
  set f : ℕ → ℕ := fun c => match D'.levels[c]? with
    | some (.cap _ i) => if (c + 1, i) ∈ D'.walk 0 then 1 else 0
    | _ => 0 with hf
  have hsum : D'.numMaxima 0 = ∑ c ∈ Finset.range (ringedLevels D b).length, f c := by
    rw [ParenthesizedDiagram.numMaxima, countP_finRange_eq_sum, ← hl,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hf, List.getElem?_eq_getElem c.2, Fin.getElem_fin]
    cases D'.levels[(c : ℕ)] <;> simp
  rw [hsum, sum_ringedLevels, ParenthesizedDiagram.numMaxima, countP_finRange_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlast : ∀ m (hm : m < (ringedShapes (b j) D.levels[(j : ℕ)]).length),
      D'.levels[ringOffset D b j + m]? = some (ringedShapes (b j) D.levels[(j : ℕ)])[m] := by
    intro m hm
    obtain ⟨h, hget⟩ := getElem_ringedLevels D b j.2 hm
    simp [hl, List.getElem?_eq_getElem h, hget]
  obtain ⟨t, i, hi, pos, hlev, hsw, he⟩ | ⟨-, he⟩ := ringedShapes_cases D b j.2
  · refine (Finset.sum_eq_zero fun m hm => ?_).trans (by simp [hlev])
    rw [Finset.mem_range] at hm
    have h14 : (ringPairShapes t i hi).length = 14 := rfl
    have hm' : m < 15 := by
      rw [he, List.length_append, h14, List.length_singleton] at hm
      omega
    simp only [hf, hlast m hm]
    simp only [he]
    rcases Nat.lt_or_ge m 14 with h | h
    · simp only [List.getElem_append_left (show m < (ringPairShapes t i hi).length by omega)]
      cases hl' : (ringPairShapes t i hi)[m]'(by omega) with
      | @cap t' q hq =>
        obtain ⟨rfl, rfl⟩ := (crossing_cap_ringPairShapes t i hi m (by omega)).2 t' q hq hl'
        simp only [Nat.add_zero, ite_eq_right_iff]
        intro hy
        exfalso
        refine (hzero ⟨_, D'.mem_cutPoints_of_mem_walk hy⟩).1
          ((D'.componentOf_eq_iff _ _).2 hy) j j.2 i hsw ⟨?_, ?_, Or.inl ?_⟩ <;>
          simp [ringPairLeft]
      | crossing => rfl
      | cup => rfl
      | move => rfl
    · obtain rfl : m = 14 := by omega
      simp [List.getElem_append_right, h14]
  · have h1 : (ringedShapes (b j) D.levels[(j : ℕ)]).length = 1 := by rw [he]; rfl
    have hoff : ringOffset D b j + 1 = ringOffset D b (j + 1) := by
      rw [ringOffset_succ D b j.2, h1]
    rw [h1, Finset.sum_range_one, Fin.getElem_fin]
    simp only [hf, hlast 0 (by omega)]
    simp only [he, List.getElem_cons_zero, Nat.add_zero]
    cases hl' : D.levels[(j : ℕ)] <;>
      simp [shapeWithPos, hoff,
        mem_walk_ringOffset_iff hl hsigns hzero (Nat.succ_le_of_lt j.2)]

include hl hring in
/-- **A ring has one maximum.** -/
theorem numMaxima_ringedDiagram_succ (a : Fin (switchedLevels D b).length) :
    D'.numMaxima a.succ = 1 := by
  obtain ⟨j, i, hj, pos, t, hi, pre, post, s, hja, hsw, -, hpre, hdec, hs, hsa⟩ :=
    exists_ringPairShapes_split hl hring a
  set f : ℕ → ℕ := fun c => match D'.levels[c]? with
    | some (.cap _ q) => if (c + 1, q) ∈ D'.walk a.succ then 1 else 0
    | _ => 0 with hf
  have hsum : D'.numMaxima a.succ = ∑ c ∈ Finset.range D'.levels.length, f c := by
    rw [ParenthesizedDiagram.numMaxima, countP_finRange_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hf, List.getElem?_eq_getElem c.2, Fin.getElem_fin]
    cases D'.levels[(c : ℕ)] <;> simp
  obtain ⟨hlt, hm0, hget⟩ := getElem_ringPair D' hdec (m := 0) (by omega)
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, -, e⟩ := ringPairShapes_eq t i hi
  have hlev0 : D'.levels[pre.length]? = some (.cap T (i + 2) (hi := hT)) := by
    simp only [Nat.add_zero] at hlt hget
    rw [List.getElem?_eq_getElem hlt, hget]
    simp [e]
  have hmem : (pre.length + 1, i + 2) ∈ D'.walk a.succ := by
    rw [← hs, ← D'.componentOf_eq_iff, hsa]
  rw [hsum, Finset.sum_eq_single pre.length]
  · simp only [hf, hlev0, hmem, if_true]
  · intro c hc hne
    rw [Finset.mem_range] at hc
    simp only [hf, List.getElem?_eq_getElem hc]
    cases hl' : D'.levels[c] with
    | @cap t' q' hq' =>
      simp only [ite_eq_right_iff]
      intro hy
      exfalso
      obtain ⟨hc1, hc13, -⟩ := (hring a i (by rw [hja, hsw])
        ⟨_, D'.mem_cutPoints_of_mem_walk hy⟩).1 ((D'.componentOf_eq_iff _ _).2 hy)
      simp only [hja, ← hpre] at hc1 hc13
      obtain ⟨_, hmc, hgetc⟩ := getElem_ringPair D' hdec (m := c - pre.length) (by omega)
      simp only [show pre.length + (c - pre.length) = c by omega] at hgetc
      have := (crossing_cap_ringPairShapes t i hi _ hmc).2 t' q' hq' (hgetc.symm.trans hl')
      omega
    | crossing => rfl
    | cup => rfl
    | move => rfl
  · exact fun h => absurd (Finset.mem_range.2 hlt) h

end

end SkeinStructure.LoopExpansion
