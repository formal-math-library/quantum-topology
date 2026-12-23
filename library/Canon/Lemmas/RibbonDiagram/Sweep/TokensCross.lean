import Canon.Lemmas.RibbonDiagram.Sweep.Tokens

/-!
# The label model at a cross

A cross keeps the list of histories of the label model exact.
-/

universe u

namespace RibbonDiagramB

open SweepEvent

variable {C : Type u}

/-- The regions after a crossing that fits: a new region above the crossing, and the corners of
the new crossing. -/
theorem Reach.regionStep_cross {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (o : Bool) (hfit : p + 1 < x.1.length) :
    ∃ rpre y m z rpost, rpre.length = p ∧ r.row = rpre ++ y :: m :: z :: rpost ∧
      y < r.fresh ∧ m < r.fresh ∧ z < r.fresh ∧
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).row =
        rpre ++ y :: r.fresh :: z :: rpost ∧
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).name = r.name ∧
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).fresh = r.fresh + 1 ∧
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).corners =
        r.corners ++ [(y, m, z, r.fresh)] := by
  have hlen := h.length_row
  have hwf := h.wf
  obtain ⟨rpre, y, m, z, rpost, hrpre, hrow, htake, hdrop⟩ :=
    exists_eq_append_cons_cons_cons (l := r.row) (q := p) (by omega)
  obtain ⟨-, a, b, rest, -, -, -, hx⟩ :=
    exists_eq_append_cons_cons (l := x.1) (q := p) (by omega)
  refine ⟨rpre, y, m, z, rpost, hrpre, hrow, hwf.row_lt y (by rw [hrow]; simp),
    hwf.row_lt m (by rw [hrow]; simp), hwf.row_lt z (by rw [hrow]; simp), ?_⟩
  simp only [SweepEvent.regionStep, hdrop, htake, hx, and_self]

/-- The histories after a crossing, by the corner used: the bottom corner keeps the labels,
the middle one being `true`; the top corner keeps them, the middle one being `false`; a side
corner takes the label `true` of its side to the middle. -/
theorem mem_labelStep_cross {p : ℕ} {o : Bool} {st : List LabelHist} {h' : LabelHist} :
    h' ∈ (SweepEvent.cross p o : SweepEvent C).labelStep st ↔
      ∃ pre x M y post s i, pre.length = p ∧ h' = (pre ++ x :: M :: y :: post, s ++ [i]) ∧
        ((i = 1 ∧ M = true ∧ (pre ++ x :: true :: y :: post, s) ∈ st) ∨
          (i = 3 ∧ M = false ∧ (pre ++ x :: false :: y :: post, s) ∈ st) ∨
          (i = 0 ∧ M = true ∧ x = false ∧ (pre ++ true :: false :: y :: post, s) ∈ st) ∨
          (i = 2 ∧ M = true ∧ y = false ∧ (pre ++ x :: false :: true :: post, s) ∈ st)) := by
  unfold SweepEvent.labelStep
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨l, s⟩, hx, hm⟩
    rw [List.mem_map] at hm
    obtain ⟨⟨l₂, o₂⟩, hy, rfl⟩ := hm
    simp only [SweepEvent.labelSucc] at hy
    split at hy
    · rename_i x y post hd
      have hlen : p + 3 ≤ l.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this
        omega
      have hl : l = l.take p ++ x :: true :: y :: post := by rw [← hd, List.take_append_drop]
      have hpre : (l.take p).length = p := by
        rw [List.length_take]
        omega
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp (List.mem_singleton.mp hy)
      exact ⟨l.take p, x, true, y, post, s, 1, hpre, rfl,
        Or.inl ⟨rfl, rfl, by rw [← hl]; exact hx⟩⟩
    · rename_i x y post hd
      have hlen : p + 3 ≤ l.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this
        omega
      have hl : l = l.take p ++ x :: false :: y :: post := by rw [← hd, List.take_append_drop]
      have hpre : (l.take p).length = p := by
        rw [List.length_take]
        omega
      rw [List.mem_cons, List.mem_append] at hy
      rcases hy with hy | hy | hy
      · obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp hy
        exact ⟨l.take p, x, false, y, post, s, 3, hpre, rfl,
          Or.inr (Or.inl ⟨rfl, rfl, by rw [← hl]; exact hx⟩)⟩
      · cases x
        · exact absurd hy List.not_mem_nil
        · obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp (List.mem_singleton.mp hy)
          exact ⟨l.take p, false, true, y, post, s, 0, hpre, rfl,
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by rw [← hl]; exact hx⟩))⟩
      · cases y
        · exact absurd hy List.not_mem_nil
        · obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp (List.mem_singleton.mp hy)
          exact ⟨l.take p, x, true, false, post, s, 2, hpre, rfl,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by rw [← hl]; exact hx⟩))⟩
    · exact absurd hy List.not_mem_nil
  · rintro ⟨pre, x, M, y, post, s, i, hpre, rfl, hcase⟩
    have hd : ∀ t : List Bool, (pre ++ t).drop p = t := fun t => List.drop_left' hpre
    have ht : ∀ t : List Bool, (pre ++ t).take p = pre := fun t => List.take_left' hpre
    rcases hcase with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, rfl, hx⟩ | ⟨rfl, rfl, rfl, hx⟩
    · refine ⟨_, hx, List.mem_map.mpr ⟨(pre ++ x :: true :: y :: post, some 1), ?_, rfl⟩⟩
      simp only [SweepEvent.labelSucc, hd, ht]
      exact List.mem_singleton.mpr rfl
    · refine ⟨_, hx, List.mem_map.mpr ⟨(pre ++ x :: false :: y :: post, some 3), ?_, rfl⟩⟩
      simp only [SweepEvent.labelSucc, hd, ht]
      exact List.mem_cons_self
    · refine ⟨_, hx, List.mem_map.mpr ⟨(pre ++ false :: true :: y :: post, some 0), ?_, rfl⟩⟩
      simp only [SweepEvent.labelSucc, hd, ht]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
    · refine ⟨_, hx, List.mem_map.mpr ⟨(pre ++ x :: true :: false :: post, some 2), ?_, rfl⟩⟩
      simp only [SweepEvent.labelSucc, hd, ht]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-- The histories that follow one history at a crossing are different. -/
theorem nodup_labelSucc_cross (p : ℕ) (o : Bool) (l : List Bool) (s : List (ZMod 4)) :
    (((SweepEvent.cross p o : SweepEvent C).labelSucc l).map fun y : List Bool × Option (ZMod 4) =>
      ((y.1, match y.2 with
        | some i => s ++ [i]
        | none => s) : LabelHist)).Nodup := by
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  simp only [SweepEvent.labelSucc]
  split
  · exact List.nodup_singleton _
  · rename_i x y post hd
    cases x <;> cases y <;>
      simp [h30, h32, h02]
  · exact List.nodup_nil

/-- A crossing keeps the list of histories exact. -/
theorem Reach.exact_labelStep_cross {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (o : Bool)
    (hfit : (SweepEvent.cross p o : SweepEvent C).Fits x.1)
    (cuts : List ℕ)
    (hcuts : ∀ c ∈ cuts, c < r.fresh)
    {st : List LabelHist} (hst : r.Exact cuts st) :
    ((SweepEvent.cross p o : SweepEvent C).regionStep x r).Exact cuts
      ((SweepEvent.cross p o : SweepEvent C).labelStep st) := by
  have hwf := h.wf
  obtain ⟨rpre, yR, mR, zR, rpost, hrpre, hrow, hy, hm, hz, hrow', hname, hfresh, hcorners⟩ :=
    h.regionStep_cross p o hfit
  have hold : ∀ b < r.fresh, r.name b ≠ r.name r.fresh := fun b hb => hwf.name_ne_fresh hb
  rw [RegionState.exact_iff] at hst ⊢
  obtain ⟨hnd, hmem⟩ := hst
  -- the counts of the new regions in terms of the old ones
  have htok : ∀ (pre post : List Bool) (c m d : Bool) (a : ℕ), pre.length = p →
      r.tokens (pre ++ c :: m :: d :: post) a =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name a)) +
          ((if c && decide (r.name yR = r.name a) then 1 else 0) +
            ((if m && decide (r.name mR = r.name a) then 1 else 0) +
              ((if d && decide (r.name zR = r.name a) then 1 else 0) +
                (rpost.zip post).countP
                  (fun x => x.2 && decide (r.name x.1 = r.name a))))) := by
    intro pre post c m d a hpre
    unfold RegionState.tokens
    rw [hrow, countP_zip_append _ (hrpre.trans hpre.symm)]
    simp only [List.zip_cons_cons, List.countP_cons]
    ring
  have htok' : ∀ (pre post : List Bool) (c m d : Bool) (a : ℕ), pre.length = p →
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).tokens
          (pre ++ c :: m :: d :: post) a =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name a)) +
          ((if c && decide (r.name yR = r.name a) then 1 else 0) +
            ((if m && decide (r.name r.fresh = r.name a) then 1 else 0) +
              ((if d && decide (r.name zR = r.name a) then 1 else 0) +
                (rpost.zip post).countP
                  (fun x => x.2 && decide (r.name x.1 = r.name a))))) := by
    intro pre post c m d a hpre
    unfold RegionState.tokens
    rw [hrow', hname, countP_zip_append _ (hrpre.trans hpre.symm)]
    simp only [List.zip_cons_cons, List.countP_cons]
    ring
  have hmark : ∀ (s : List (ZMod 4)) (i : ZMod 4) (a : ℕ), s.length = r.corners.length →
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).marks (s ++ [i]) a =
        r.marks s a + if r.name (quad (yR, mR, zR, r.fresh) i) = r.name a then 1 else 0 := by
    intro s i a hs
    simp only [RegionState.marks, hcorners, hname]
    rw [List.zip_append hs.symm, List.countP_append]
    simp [List.countP_cons]
  have hcut : ∀ a : ℕ,
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).cutMarks cuts a =
        r.cutMarks cuts a := by
    intro a
    simp only [RegionState.cutMarks, hname]
  have hzipF : ∀ (rl : List ℕ) (l : List Bool), (∀ b ∈ rl, b < r.fresh) →
      (rl.zip l).countP (fun x => x.2 && decide (r.name x.1 = r.name r.fresh)) = 0 := by
    intro rl l hrl
    simp only [List.countP_eq_zero]
    rintro ⟨b, c⟩ hbc
    simp [hold b (hrl b (List.of_mem_zip hbc).1)]
  have hpreF : ∀ b ∈ rpre, b < r.fresh := fun b hb => hwf.row_lt b (by rw [hrow]; simp [hb])
  have hpostF : ∀ b ∈ rpost, b < r.fresh := fun b hb => hwf.row_lt b (by rw [hrow]; simp [hb])
  have hmarkF : ∀ s : List (ZMod 4), r.marks s r.fresh = 0 := by
    intro s
    simp only [RegionState.marks, List.countP_eq_zero]
    rintro ⟨k, i⟩ hki
    have hk : k ∈ r.corners := (List.of_mem_zip hki).1
    simp [hold _ (hwf.corners_lt k hk i)]
  have hcutF : r.cutMarks cuts r.fresh = 0 := by
    simp only [RegionState.cutMarks, List.countP_eq_zero]
    intro c hc
    simp [hold c (hcuts c hc)]
  have q0 : quad (yR, mR, zR, r.fresh) 0 = yR := rfl
  have q1 : quad (yR, mR, zR, r.fresh) 1 = mR := rfl
  have q2 : quad (yR, mR, zR, r.fresh) 2 = zR := rfl
  have q3 : quad (yR, mR, zR, r.fresh) 3 = r.fresh := rfl
  have hi4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  -- the balance of the new region
  have keyF : ∀ (pre post : List Bool) (a M b : Bool) (s : List (ZMod 4)) (i : ZMod 4),
      pre.length = p → s.length = r.corners.length →
      (((SweepEvent.cross p o : SweepEvent C).regionStep x r).tokens
            (pre ++ a :: M :: b :: post) r.fresh +
          ((SweepEvent.cross p o : SweepEvent C).regionStep x r).marks (s ++ [i]) r.fresh +
          ((SweepEvent.cross p o : SweepEvent C).regionStep x r).cutMarks cuts r.fresh = 1 ↔
        (M = true ∧ i ≠ 3) ∨ (M = false ∧ i = 3)) := by
    intro pre post a M b s i hpre hs
    rw [htok' _ _ _ _ _ _ hpre, hmark _ _ _ hs, hcut, hzipF _ _ hpreF, hzipF _ _ hpostF,
      hmarkF, hcutF]
    have h03 : (0 : ZMod 4) ≠ 3 := by decide
    have h13 : (1 : ZMod 4) ≠ 3 := by decide
    have h23 : (2 : ZMod 4) ≠ 3 := by decide
    rcases hi4 i with rfl | rfl | rfl | rfl
    · rw [q0]
      cases M <;> simp [hold yR hy, hold zR hz, h03]
    · rw [q1]
      cases M <;> simp [hold yR hy, hold zR hz, hold mR hm, h13]
    · rw [q2]
      cases M <;> simp [hold yR hy, hold zR hz, h23]
    · rw [q3]
      cases M <;> simp [hold yR hy, hold zR hz]
  -- the balance of an old region
  have keyO : ∀ (pre post : List Bool) (a M b : Bool) (s : List (ZMod 4)) (i : ZMod 4) (c : ℕ),
      pre.length = p → s.length = r.corners.length → c < r.fresh →
      ((SweepEvent.cross p o : SweepEvent C).regionStep x r).tokens
            (pre ++ a :: M :: b :: post) c +
          ((SweepEvent.cross p o : SweepEvent C).regionStep x r).marks (s ++ [i]) c +
          ((SweepEvent.cross p o : SweepEvent C).regionStep x r).cutMarks cuts c =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name c)) +
          (rpost.zip post).countP (fun x => x.2 && decide (r.name x.1 = r.name c)) +
          r.marks s c + r.cutMarks cuts c +
          ((if a && decide (r.name yR = r.name c) then 1 else 0) +
            (if b && decide (r.name zR = r.name c) then 1 else 0) +
            if r.name (quad (yR, mR, zR, r.fresh) i) = r.name c then 1 else 0) := by
    intro pre post a M b s i c hpre hs hc
    rw [htok' _ _ _ _ _ _ hpre, hmark _ _ _ hs, hcut]
    have hFc : ¬ r.name r.fresh = r.name c := fun hq => hold c hc hq.symm
    simp only [hFc, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
    ring
  have keyO' : ∀ (pre post : List Bool) (a M b : Bool) (s : List (ZMod 4)) (c : ℕ),
      pre.length = p →
      r.tokens (pre ++ a :: M :: b :: post) c + r.marks s c + r.cutMarks cuts c =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name c)) +
          (rpost.zip post).countP (fun x => x.2 && decide (r.name x.1 = r.name c)) +
          r.marks s c + r.cutMarks cuts c +
          ((if a && decide (r.name yR = r.name c) then 1 else 0) +
            (if b && decide (r.name zR = r.name c) then 1 else 0) +
            if M && decide (r.name mR = r.name c) then 1 else 0) := by
    intro pre post a M b s c hpre
    rw [htok _ _ _ _ _ _ hpre]
    ring
  -- a history is balanced after the crossing exactly when it comes from a balanced history
  have key : ∀ (pre post : List Bool) (a M b : Bool) (s : List (ZMod 4)) (i : ZMod 4),
      pre.length = p → s.length = r.corners.length →
      (((SweepEvent.cross p o : SweepEvent C).regionStep x r).Balanced cuts
          (pre ++ a :: M :: b :: post, s ++ [i]) ↔
        ((i = 1 ∧ M = true ∧ r.Balanced cuts (pre ++ a :: true :: b :: post, s)) ∨
          (i = 3 ∧ M = false ∧ r.Balanced cuts (pre ++ a :: false :: b :: post, s)) ∨
          (i = 0 ∧ M = true ∧ a = false ∧
            r.Balanced cuts (pre ++ true :: false :: b :: post, s)) ∨
          (i = 2 ∧ M = true ∧ b = false ∧
            r.Balanced cuts (pre ++ a :: false :: true :: post, s)))) := by
    intro pre post a M b s i hpre hs
    have hlen1 : (pre ++ a :: M :: b :: post).length =
        ((SweepEvent.cross p o : SweepEvent C).regionStep x r).row.length ↔
        pre.length + (post.length + 3) = r.row.length := by
      rw [hrow', hrow]
      simp only [List.length_append, List.length_cons]
    have hlen2 : ∀ a' M' b' : Bool, (pre ++ a' :: M' :: b' :: post).length = r.row.length ↔
        pre.length + (post.length + 3) = r.row.length := by
      intro a' M' b'
      simp only [List.length_append, List.length_cons]
    have hlen3 : (s ++ [i]).length =
        ((SweepEvent.cross p o : SweepEvent C).regionStep x r).corners.length := by
      rw [hcorners]
      simp [hs]
    unfold RegionState.Balanced
    simp only [hlen1, hlen2, hlen3, hs, true_and, hfresh]
    constructor
    · rintro ⟨h1, h3⟩
      have hF := (keyF pre post a M b s i hpre hs).mp (h3 r.fresh (Nat.lt_succ_self _))
      have h3' : ∀ c < r.fresh, _ := fun c hc => (keyO pre post a M b s i c hpre hs hc).symm.trans
        (h3 c (Nat.lt_succ_of_lt hc))
      rcases hi4 i with rfl | rfl | rfl | rfl
      · -- the left corner
        obtain ⟨rfl, -⟩ | ⟨-, hi⟩ := hF
        swap
        · exact absurd hi (by decide)
        have ha : a = false := by
          by_contra ha
          have ha' : a = true := by simpa using ha
          have := h3' yR hy
          rw [q0, ha'] at this
          simp at this
          omega
        subst ha
        refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h1, fun c hc => ?_⟩))
        rw [keyO' _ _ _ _ _ _ _ hpre]
        have := h3' c hc
        rw [q0] at this
        by_cases hyc : r.name yR = r.name c <;> simp [hyc] at this ⊢ <;> omega
      · -- the bottom corner
        obtain ⟨rfl, -⟩ | ⟨-, hi⟩ := hF
        swap
        · exact absurd hi (by decide)
        refine Or.inl ⟨rfl, rfl, h1, fun c hc => ?_⟩
        rw [keyO' _ _ _ _ _ _ _ hpre]
        have := h3' c hc
        rw [q1] at this
        by_cases hmc : r.name mR = r.name c <;> simp [hmc] at this ⊢ <;> omega
      · -- the right corner
        obtain ⟨rfl, -⟩ | ⟨-, hi⟩ := hF
        swap
        · exact absurd hi (by decide)
        have hb : b = false := by
          by_contra hb
          have hb' : b = true := by simpa using hb
          have := h3' zR hz
          rw [q2, hb'] at this
          simp at this
          omega
        subst hb
        refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h1, fun c hc => ?_⟩))
        rw [keyO' _ _ _ _ _ _ _ hpre]
        have := h3' c hc
        rw [q2] at this
        by_cases hzc : r.name zR = r.name c <;> simp [hzc] at this ⊢ <;> omega
      · -- the top corner
        obtain ⟨-, hi⟩ | ⟨rfl, -⟩ := hF
        · exact absurd rfl hi
        refine Or.inr (Or.inl ⟨rfl, rfl, h1, fun c hc => ?_⟩)
        rw [keyO' _ _ _ _ _ _ _ hpre]
        have := h3' c hc
        rw [q3] at this
        have hFc : ¬ r.name r.fresh = r.name c := fun hq => hold c hc hq.symm
        simp [hFc] at this ⊢
        omega
    · rintro (⟨rfl, rfl, h1, h3⟩ | ⟨rfl, rfl, h1, h3⟩ | ⟨rfl, rfl, rfl, h1, h3⟩ |
        ⟨rfl, rfl, rfl, h1, h3⟩)
      · refine ⟨h1, fun c hc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
        · rw [keyO _ _ _ _ _ _ _ _ hpre hs hc, q1]
          have := h3 c hc
          rw [keyO' _ _ _ _ _ _ _ hpre] at this
          by_cases hmc : r.name mR = r.name c <;> simp [hmc] at this ⊢ <;> omega
        · exact (keyF pre post a true b s 1 hpre hs).mpr (Or.inl ⟨rfl, by decide⟩)
      · refine ⟨h1, fun c hc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
        · rw [keyO _ _ _ _ _ _ _ _ hpre hs hc, q3]
          have := h3 c hc
          rw [keyO' _ _ _ _ _ _ _ hpre] at this
          have hFc : ¬ r.name r.fresh = r.name c := fun hq => hold c hc hq.symm
          simp [hFc] at this ⊢
          omega
        · exact (keyF pre post a false b s 3 hpre hs).mpr (Or.inr ⟨rfl, rfl⟩)
      · refine ⟨h1, fun c hc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
        · rw [keyO _ _ _ _ _ _ _ _ hpre hs hc, q0]
          have := h3 c hc
          rw [keyO' _ _ _ _ _ _ _ hpre] at this
          by_cases hyc : r.name yR = r.name c <;> simp [hyc] at this ⊢ <;> omega
        · exact (keyF pre post false true b s 0 hpre hs).mpr (Or.inl ⟨rfl, by decide⟩)
      · refine ⟨h1, fun c hc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
        · rw [keyO _ _ _ _ _ _ _ _ hpre hs hc, q2]
          have := h3 c hc
          rw [keyO' _ _ _ _ _ _ _ hpre] at this
          by_cases hzc : r.name zR = r.name c <;> simp [hzc] at this ⊢ <;> omega
        · exact (keyF pre post a true false s 2 hpre hs).mpr (Or.inl ⟨rfl, by decide⟩)
  refine ⟨nodup_flatMap_of_mem_inj hnd (fun x _ => nodup_labelSucc_cross p o x.1 x.2) ?_, ?_⟩
  · intro x₁ _ x₂ _ b hb hb'
    have hb1 : b ∈ (SweepEvent.cross p o : SweepEvent C).labelStep [x₁] := by
      simpa [SweepEvent.labelStep] using hb
    have hb2 : b ∈ (SweepEvent.cross p o : SweepEvent C).labelStep [x₂] := by
      simpa [SweepEvent.labelStep] using hb'
    obtain ⟨pre, a, M, b₁, post, s, i, hpre, rfl, hA⟩ := mem_labelStep_cross.mp hb1
    obtain ⟨pre', a', M', b₁', post', s', i', hpre', heq, hB⟩ := mem_labelStep_cross.mp hb2
    obtain ⟨h1a, h1b⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    obtain ⟨rfl, hp⟩ := List.append_inj h1a (hpre.trans hpre'.symm)
    simp only [List.cons.injEq] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    obtain ⟨rfl, hi⟩ := List.append_inj' h1b rfl
    obtain rfl : i = i' := by simpa using hi
    rcases hA with ⟨rfl, -, h1⟩ | ⟨rfl, -, h1⟩ | ⟨rfl, -, -, h1⟩ | ⟨rfl, -, -, h1⟩ <;>
      rcases hB with ⟨hi, -, h2⟩ | ⟨hi, -, h2⟩ | ⟨hi, -, -, h2⟩ | ⟨hi, -, -, h2⟩ <;>
      first
        | exact absurd hi (by decide)
        | exact (List.mem_singleton.mp h1).symm.trans (List.mem_singleton.mp h2)
  · rintro ⟨l', s'⟩
    rw [mem_labelStep_cross]
    constructor
    · rintro ⟨pre, a, M, b, post, s, i, hpre, heq, hcase⟩
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq
      have hs : s.length = r.corners.length := by
        rcases hcase with ⟨-, -, hx⟩ | ⟨-, -, hx⟩ | ⟨-, -, -, hx⟩ | ⟨-, -, -, hx⟩ <;>
          exact ((hmem _).mp hx).2.1
      refine (key pre post a M b s i hpre hs).mpr ?_
      simpa only [hmem] using hcase
    · intro hbal
      have hl' : p + 3 ≤ l'.length := by
        have := hbal.1
        rw [hrow'] at this
        simp only [List.length_append, List.length_cons] at this
        omega
      obtain ⟨pre, a, M, b, post, hpre, rfl, -, -⟩ :=
        exists_eq_append_cons_cons_cons (l := l') (q := p) hl'
      have hne : s' ≠ [] := by
        rintro rfl
        have := hbal.2.1
        rw [hcorners] at this
        simp at this
      obtain ⟨s, i, rfl⟩ : ∃ s i, s' = s ++ [i] :=
        ⟨s'.dropLast, s'.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have hs : s.length = r.corners.length := by
        have := hbal.2.1
        rw [hcorners] at this
        simpa using this
      refine ⟨pre, a, M, b, post, s, i, hpre, rfl, ?_⟩
      simpa only [hmem] using (key pre post a M b s i hpre hs).mp hbal

end RibbonDiagramB
