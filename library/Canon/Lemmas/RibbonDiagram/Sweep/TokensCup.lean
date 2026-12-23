import Canon.Lemmas.RibbonDiagram.Sweep.Tokens

/-!
# The label model at a cup

A cup keeps the list of histories of the label model exact.
-/

universe u

namespace RibbonDiagramB

open SweepEvent

variable {C : Type u}

/-- The regions after a cup that fits: a new region between the two new strands. -/
theorem Reach.regionStep_cup {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (V : C) (hfit : p ≤ x.1.length) :
    ∃ rpre y rpost, rpre.length = p ∧ r.row = rpre ++ y :: rpost ∧ y < r.fresh ∧
      ((SweepEvent.cup p V).regionStep x r).row = rpre ++ y :: r.fresh :: y :: rpost ∧
      ((SweepEvent.cup p V).regionStep x r).name = r.name ∧
      ((SweepEvent.cup p V).regionStep x r).fresh = r.fresh + 1 ∧
      ((SweepEvent.cup p V).regionStep x r).corners = r.corners := by
  have hlen := h.length_row
  have hwf := h.wf
  obtain ⟨rpre, y, rpost, hrpre, hrow, htake, hdrop⟩ :=
    exists_eq_append_cons (l := r.row) (q := p) (by omega)
  refine ⟨rpre, y, rpost, hrpre, hrow, hwf.row_lt y (by rw [hrow]; simp), ?_⟩
  simp only [SweepEvent.regionStep, hdrop, htake, and_self]

/-- The histories after a cup: the label of the split interval goes to one of its two parts,
and the new interval is labelled `true`. -/
theorem mem_labelStep_cup {p : ℕ} {V : C} {st : List LabelHist} {h' : LabelHist} :
    h' ∈ (SweepEvent.cup p V).labelStep st ↔
      ∃ pre c post s, pre.length = p ∧ (pre ++ c :: post, s) ∈ st ∧
        ∃ a b, c = (a || b) ∧ ¬(a = true ∧ b = true) ∧
          h' = (pre ++ a :: true :: b :: post, s) := by
  unfold SweepEvent.labelStep
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨l, s⟩, hx, hm⟩
    rw [List.mem_map] at hm
    obtain ⟨⟨l₂, o⟩, hy, rfl⟩ := hm
    simp only [SweepEvent.labelSucc] at hy
    split at hy
    · rename_i post hd
      have hlen : p + 1 ≤ l.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this
        omega
      have hl : l = l.take p ++ true :: post := by rw [← hd, List.take_append_drop]
      have hpre : (l.take p).length = p := by
        rw [List.length_take]
        omega
      refine ⟨l.take p, true, post, s, hpre, by rw [← hl]; exact hx, ?_⟩
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨true, false, rfl, by simp, rfl⟩
      · exact ⟨false, true, rfl, by simp, rfl⟩
    · rename_i post hd
      have hlen : p + 1 ≤ l.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this
        omega
      have hl : l = l.take p ++ false :: post := by rw [← hd, List.take_append_drop]
      have hpre : (l.take p).length = p := by
        rw [List.length_take]
        omega
      refine ⟨l.take p, false, post, s, hpre, by rw [← hl]; exact hx, ?_⟩
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact ⟨false, false, rfl, by simp, rfl⟩
    · exact absurd hy List.not_mem_nil
  · rintro ⟨pre, c, post, s, hpre, hx, a, b, hc, hab, rfl⟩
    refine ⟨_, hx, ?_⟩
    rw [List.mem_map]
    have hd : (pre ++ c :: post).drop p = c :: post := List.drop_left' hpre
    have ht : (pre ++ c :: post).take p = pre := List.take_left' hpre
    simp only [SweepEvent.labelSucc, hd, ht]
    cases a <;> cases b
    · have hc' : c = false := hc
      subst hc'
      exact ⟨(pre ++ false :: true :: false :: post, none), List.mem_singleton.mpr rfl, rfl⟩
    · have hc' : c = true := hc
      subst hc'
      exact ⟨(pre ++ false :: true :: true :: post, none),
        List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), rfl⟩
    · have hc' : c = true := hc
      subst hc'
      exact ⟨(pre ++ true :: true :: false :: post, none), List.mem_cons_self, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hab

/-- A cup keeps the list of histories exact. -/
theorem Reach.exact_labelStep_cup {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (V : C) (hfit : (SweepEvent.cup p V).Fits x.1)
    (cuts : List ℕ)
    (hcuts : ∀ c ∈ cuts, c < r.fresh)
    {st : List LabelHist} (hst : r.Exact cuts st) :
    ((SweepEvent.cup p V).regionStep x r).Exact cuts
      ((SweepEvent.cup p V).labelStep st) := by
  have hwf := h.wf
  obtain ⟨rpre, y, rpost, hrpre, hrow, hy, hrow', hname, hfresh, hcorners⟩ :=
    h.regionStep_cup p V hfit
  have hold : ∀ b < r.fresh, r.name b ≠ r.name r.fresh := fun b hb => hwf.name_ne_fresh hb
  rw [RegionState.exact_iff] at hst ⊢
  obtain ⟨hnd, hmem⟩ := hst
  -- the counts of the new regions in terms of the old ones
  have htok : ∀ (pre post : List Bool) (c : Bool) (a : ℕ), pre.length = p →
      r.tokens (pre ++ c :: post) a =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name a)) +
          ((if c && decide (r.name y = r.name a) then 1 else 0) +
            (rpost.zip post).countP (fun x => x.2 && decide (r.name x.1 = r.name a))) := by
    intro pre post c a hpre
    unfold RegionState.tokens
    rw [hrow, countP_zip_append _ (hrpre.trans hpre.symm)]
    simp only [List.zip_cons_cons, List.countP_cons]
    ring
  have htok' : ∀ (pre post : List Bool) (c m d : Bool) (a : ℕ), pre.length = p →
      ((SweepEvent.cup p V).regionStep x r).tokens (pre ++ c :: m :: d :: post) a =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name a)) +
          ((if c && decide (r.name y = r.name a) then 1 else 0) +
            ((if m && decide (r.name r.fresh = r.name a) then 1 else 0) +
              ((if d && decide (r.name y = r.name a) then 1 else 0) +
                (rpost.zip post).countP
                  (fun x => x.2 && decide (r.name x.1 = r.name a))))) := by
    intro pre post c m d a hpre
    unfold RegionState.tokens
    rw [hrow', hname, countP_zip_append _ (hrpre.trans hpre.symm)]
    simp only [List.zip_cons_cons, List.countP_cons]
    ring
  have hmark : ∀ (s : List (ZMod 4)) (a : ℕ),
      ((SweepEvent.cup p V).regionStep x r).marks s a = r.marks s a := by
    intro s a
    simp only [RegionState.marks, hcorners, hname]
  have hcut : ∀ a : ℕ,
      ((SweepEvent.cup p V).regionStep x r).cutMarks cuts a = r.cutMarks cuts a := by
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
  -- a history is balanced after the cup exactly when it comes from a balanced history
  have key : ∀ (pre post : List Bool) (a m b : Bool) (s : List (ZMod 4)), pre.length = p →
      (((SweepEvent.cup p V).regionStep x r).Balanced cuts (pre ++ a :: m :: b :: post, s) ↔
        m = true ∧ ¬(a = true ∧ b = true) ∧ r.Balanced cuts (pre ++ (a || b) :: post, s)) := by
    intro pre post a m b s hpre
    unfold RegionState.Balanced
    simp only [hrow', hcorners, hfresh, hmark, hcut, htok' _ _ _ _ _ _ hpre,
      htok _ _ _ _ hpre, hrow, List.length_append, List.length_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hm : m = true := by
        have hF := h3 r.fresh (Nat.lt_succ_self _)
        rw [hzipF _ _ hpreF, hzipF _ _ hpostF, hmarkF, hcutF] at hF
        by_contra hm
        simp [hm, hold y hy] at hF
      have hab : ¬(a = true ∧ b = true) := by
        rintro ⟨rfl, rfl⟩
        have hY := h3 y (Nat.lt_succ_of_lt hy)
        simp at hY
        omega
      refine ⟨hm, hab, by omega, h2, fun c hc => ?_⟩
      have h3c := h3 c (Nat.lt_succ_of_lt hc)
      have hFc : ¬ r.name r.fresh = r.name c := fun hq => hold c hc hq.symm
      cases a <;> cases b <;> simp_all
    · rintro ⟨rfl, hab, h1, h2, h3⟩
      refine ⟨by omega, h2, fun c hc => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · have h3c := h3 c hc
        have hFc : ¬ r.name r.fresh = r.name c := fun hq => hold c hc hq.symm
        cases a <;> cases b <;> simp_all
      · rw [hzipF _ _ hpreF, hzipF _ _ hpostF, hmarkF, hcutF]
        simp [hold y hy]
  refine ⟨nodup_flatMap_of_mem_inj hnd ?_ ?_, ?_⟩
  · rintro ⟨l, s⟩ _
    simp only [SweepEvent.labelSucc]
    split
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        Prod.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, Bool.true_eq_false,
        false_and, not_false_eq_true, List.not_mem_nil, List.nodup_nil, and_self]
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  · intro x₁ _ x₂ _ b hb hb'
    have hb1 : b ∈ (SweepEvent.cup p V).labelStep [x₁] := by
      simpa [SweepEvent.labelStep] using hb
    have hb2 : b ∈ (SweepEvent.cup p V).labelStep [x₂] := by
      simpa [SweepEvent.labelStep] using hb'
    obtain ⟨pre, c, post, s, hpre, hx, a, b₁, rfl, -, rfl⟩ := mem_labelStep_cup.mp hb1
    obtain ⟨pre', c', post', s', hpre', hx', a', b₁', rfl, -, heq⟩ := mem_labelStep_cup.mp hb2
    obtain rfl := List.mem_singleton.mp hx
    obtain rfl := List.mem_singleton.mp hx'
    obtain ⟨h1a, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    obtain ⟨rfl, hp⟩ := List.append_inj h1a (hpre.trans hpre'.symm)
    simp only [List.cons.injEq] at hp
    obtain ⟨rfl, -, rfl, rfl⟩ := hp
    rfl
  · rintro ⟨l', s⟩
    rw [mem_labelStep_cup]
    constructor
    · rintro ⟨pre, c, post, s₀, hpre, hx, a, b, rfl, hab, heq⟩
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq
      exact (key pre post a true b _ hpre).mpr ⟨rfl, hab, (hmem _).mp hx⟩
    · intro hbal
      have hl' : p + 3 ≤ l'.length := by
        have := hbal.1
        rw [hrow'] at this
        simp only [List.length_append, List.length_cons] at this
        omega
      obtain ⟨pre, a, m, b, post, hpre, rfl, -, -⟩ :=
        exists_eq_append_cons_cons_cons (l := l') (q := p) hl'
      obtain ⟨rfl, hab, hb⟩ := (key pre post a m b s hpre).mp hbal
      exact ⟨pre, a || b, post, s, hpre, (hmem _).mpr hb, a, b, rfl, hab, rfl⟩

end RibbonDiagramB
