import Canon.Lemmas.RibbonDiagram.Sweep.Tokens

/-!
# The label model at a cap

A cap that does not join a region to itself keeps the list of histories of the label model exact.
-/

universe u

namespace RibbonDiagramB

open SweepEvent

variable {C : Type u}

/-- Counting with the names after two regions are joined, for a region outside the two. -/
theorem countP_merge_of_not {α : Type*} (nm : ℕ → ℕ) (y z c : ℕ) (hcy : nm c ≠ nm y)
    (hcz : nm c ≠ nm z) (L : List α) (f : α → ℕ) (g : α → Bool) :
    L.countP (fun x => g x && decide ((if nm (f x) = nm z then nm y else nm (f x)) =
        (if nm c = nm z then nm y else nm c))) =
      L.countP (fun x => g x && decide (nm (f x) = nm c)) := by
  congr 1
  funext x
  congr 1
  rw [if_neg hcz]
  by_cases h : nm (f x) = nm z
  · rw [if_pos h]
    have h1 : ¬ nm y = nm c := fun h' => hcy h'.symm
    have h2 : ¬ nm (f x) = nm c := fun h' => hcz (h'.symm.trans h)
    simp [h1, h2]
  · rw [if_neg h]

/-- Counting with the names after two regions are joined, for a region that is one of the
two. -/
theorem countP_merge_of_mem {α : Type*} (nm : ℕ → ℕ) (y z c : ℕ) (hyz : nm y ≠ nm z)
    (hc : nm c = nm y ∨ nm c = nm z) (L : List α) (f : α → ℕ) (g : α → Bool) :
    L.countP (fun x => g x && decide ((if nm (f x) = nm z then nm y else nm (f x)) =
        (if nm c = nm z then nm y else nm c))) =
      L.countP (fun x => g x && decide (nm (f x) = nm y)) +
        L.countP (fun x => g x && decide (nm (f x) = nm z)) := by
  have hcv : (if nm c = nm z then nm y else nm c) = nm y := by
    rcases hc with hc | hc
    · rw [if_neg (hc ▸ hyz), hc]
    · rw [if_pos hc]
  rw [hcv]
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    have hzy : ¬ nm z = nm y := fun h' => hyz h'.symm
    by_cases h1 : nm (f a) = nm z
    · have h2 : ¬ nm (f a) = nm y := fun h' => hyz (h'.symm.trans h1)
      rw [if_pos h1]
      cases g a
      · simp only [Bool.false_and, Bool.false_eq_true, if_false, add_zero]
      · simp only [h1, hzy, decide_true, decide_false, Bool.true_and, Bool.false_eq_true,
          if_false, if_true, add_zero]
        omega
    · rw [if_neg h1]
      by_cases h2 : nm (f a) = nm y
      · cases g a
        · simp only [Bool.false_and, Bool.false_eq_true, if_false, add_zero]
        · simp only [h2, hyz, decide_true, decide_false, Bool.true_and, Bool.false_eq_true,
            if_false, if_true, add_zero]
          omega
      · cases g a
        · simp only [Bool.false_and, Bool.false_eq_true, if_false, add_zero]
        · simp only [h1, h2, decide_false, Bool.and_false, Bool.false_eq_true, if_false,
            add_zero]

/-- The regions after a cap that fits and joins two different regions. -/
theorem Reach.regionStep_cap {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (hfit : (SweepEvent.cap p : SweepEvent C).Fits x.1)
    (hself : ((SweepEvent.cap p : SweepEvent C).regionStep x r).selfMerges = r.selfMerges) :
    ∃ rpre y m z rpost, rpre.length = p ∧ r.row = rpre ++ y :: m :: z :: rpost ∧
      y < r.fresh ∧ z < r.fresh ∧ r.name y ≠ r.name z ∧
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).row = rpre ++ y :: rpost ∧
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).name =
        (fun a => if r.name a = r.name z then r.name y else r.name a) ∧
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).fresh = r.fresh ∧
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).corners = r.corners := by
  have hlen := h.length_row
  have hwf := h.wf
  have hp : p + 1 < x.1.length := by
    obtain ⟨a, b, -, hb, -, -⟩ := hfit
    exact (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨rpre, y, m, z, rpost, hrpre, hrow, htake, hdrop⟩ :=
    exists_eq_append_cons_cons_cons (l := r.row) (q := p) (by omega)
  have hyz : r.name y ≠ r.name z := by
    intro hyz
    simp only [SweepEvent.regionStep, hdrop, if_pos hyz] at hself
    omega
  refine ⟨rpre, y, m, z, rpost, hrpre, hrow, hwf.row_lt y (by rw [hrow]; simp),
    hwf.row_lt z (by rw [hrow]; simp), hyz, ?_⟩
  simp only [SweepEvent.regionStep, hdrop, htake, if_neg hyz, and_self]

/-- The histories after a cap: the middle label is `false`, one of the two side labels is
`true`, and the joined interval is labelled `true` when both are. -/
theorem mem_labelStep_cap {p : ℕ} {st : List LabelHist} {h' : LabelHist} :
    h' ∈ (SweepEvent.cap p : SweepEvent C).labelStep st ↔
      ∃ pre a b post s, pre.length = p ∧ (pre ++ a :: false :: b :: post, s) ∈ st ∧
        (a || b) = true ∧ h' = (pre ++ (a && b) :: post, s) := by
  unfold SweepEvent.labelStep
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨l, s⟩, hx, hm⟩
    rw [List.mem_map] at hm
    obtain ⟨⟨l₂, o₂⟩, hy, rfl⟩ := hm
    simp only [SweepEvent.labelSucc] at hy
    split at hy
    · rename_i a b post hd
      have hlen : p + 3 ≤ l.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this
        omega
      have hl : l = l.take p ++ a :: false :: b :: post := by
        rw [← hd, List.take_append_drop]
      have hpre : (l.take p).length = p := by
        rw [List.length_take]
        omega
      split at hy
      · rename_i hab
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp (List.mem_singleton.mp hy)
        exact ⟨l.take p, a, b, post, s, hpre, by rw [← hl]; exact hx, hab, rfl⟩
      · exact absurd hy List.not_mem_nil
    · exact absurd hy List.not_mem_nil
  · rintro ⟨pre, a, b, post, s, hpre, hx, hab, rfl⟩
    refine ⟨_, hx, List.mem_map.mpr ⟨(pre ++ (a && b) :: post, none), ?_, rfl⟩⟩
    have hd : (pre ++ a :: false :: b :: post).drop p = a :: false :: b :: post :=
      List.drop_left' hpre
    have ht : (pre ++ a :: false :: b :: post).take p = pre := List.take_left' hpre
    simp only [SweepEvent.labelSucc, hd, ht, if_pos hab]
    exact List.mem_singleton.mpr rfl

/-- A cap that does not join a region to itself keeps the list of histories exact. -/
theorem Reach.exact_labelStep_cap {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (hfit : (SweepEvent.cap p : SweepEvent C).Fits x.1)
    (cuts : List ℕ)
    (hself : ((SweepEvent.cap p : SweepEvent C).regionStep x r).selfMerges = r.selfMerges)
    {st : List LabelHist} (hst : r.Exact cuts st) :
    ((SweepEvent.cap p : SweepEvent C).regionStep x r).Exact cuts
      ((SweepEvent.cap p : SweepEvent C).labelStep st) := by
  have hwf := h.wf
  obtain ⟨rpre, yR, mR, zR, rpost, hrpre, hrow, hy, hz, hyz, hrow', hname, hfresh,
    hcorners⟩ := h.regionStep_cap p hfit hself
  rw [RegionState.exact_iff] at hst ⊢
  obtain ⟨hnd, hmem⟩ := hst
  -- the part of the balance of a region that the cap does not see
  obtain ⟨α, hα⟩ : ∃ α : List Bool → List Bool → List (ZMod 4) → ℕ → ℕ, ∀ pre post s c,
      α pre post s c =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name c)) +
          (rpost.zip post).countP (fun x => x.2 && decide (r.name x.1 = r.name c)) +
          r.marks s c + r.cutMarks cuts c := ⟨_, fun _ _ _ _ => rfl⟩
  -- the balance of a region before the cap, the middle label being `false`
  have hbal : ∀ (pre post : List Bool) (a b : Bool) (s : List (ZMod 4)) (c : ℕ),
      pre.length = p →
      r.tokens (pre ++ a :: false :: b :: post) c + r.marks s c + r.cutMarks cuts c =
        α pre post s c +
          ((if a && decide (r.name yR = r.name c) then 1 else 0) +
            if b && decide (r.name zR = r.name c) then 1 else 0) := by
    intro pre post a b s c hpre
    rw [hα]
    unfold RegionState.tokens
    rw [hrow, countP_zip_append _ (hrpre.trans hpre.symm)]
    simp only [List.zip_cons_cons, List.countP_cons, Bool.false_and, Bool.false_eq_true,
      if_false]
    ring
  -- the balance after the cap of a region that is not one of the two joined regions
  have hbalO : ∀ (pre post : List Bool) (w : Bool) (s : List (ZMod 4)) (c : ℕ),
      pre.length = p → r.name c ≠ r.name yR → r.name c ≠ r.name zR →
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).tokens (pre ++ w :: post) c +
          ((SweepEvent.cap p : SweepEvent C).regionStep x r).marks s c +
          ((SweepEvent.cap p : SweepEvent C).regionStep x r).cutMarks cuts c =
        α pre post s c := by
    intro pre post w s c hpre hcy hcz
    have e1 : ((SweepEvent.cap p : SweepEvent C).regionStep x r).tokens (pre ++ w :: post) c =
        ((rpre ++ yR :: rpost).zip (pre ++ w :: post)).countP
          (fun x => x.2 && decide (r.name x.1 = r.name c)) := by
      unfold RegionState.tokens
      rw [hrow', hname]
      exact countP_merge_of_not r.name yR zR c hcy hcz _ Prod.fst Prod.snd
    have e2 : ((SweepEvent.cap p : SweepEvent C).regionStep x r).marks s c = r.marks s c := by
      unfold RegionState.marks
      rw [hcorners, hname]
      exact countP_merge_of_not r.name yR zR c hcy hcz _
        (fun x : (ℕ × ℕ × ℕ × ℕ) × ZMod 4 => quad x.1 x.2) (fun _ => true)
    have e3 : ((SweepEvent.cap p : SweepEvent C).regionStep x r).cutMarks cuts c =
        r.cutMarks cuts c := by
      unfold RegionState.cutMarks
      rw [hname]
      exact countP_merge_of_not r.name yR zR c hcy hcz _ (fun c : ℕ => c) (fun _ => true)
    rw [e1, e2, e3, countP_zip_append _ (hrpre.trans hpre.symm), hα]
    have hyc : ¬ r.name yR = r.name c := fun hq => hcy hq.symm
    simp only [List.zip_cons_cons, List.countP_cons, hyc, decide_false, Bool.and_false,
      Bool.false_eq_true, if_false]
    ring
  -- the balance after the cap of the joined region
  have hbalM : ∀ (pre post : List Bool) (w : Bool) (s : List (ZMod 4)) (c : ℕ),
      pre.length = p → (r.name c = r.name yR ∨ r.name c = r.name zR) →
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).tokens (pre ++ w :: post) c +
          ((SweepEvent.cap p : SweepEvent C).regionStep x r).marks s c +
          ((SweepEvent.cap p : SweepEvent C).regionStep x r).cutMarks cuts c =
        α pre post s yR + α pre post s zR + if w then 1 else 0 := by
    intro pre post w s c hpre hc
    have e1 : ((SweepEvent.cap p : SweepEvent C).regionStep x r).tokens (pre ++ w :: post) c =
        ((rpre ++ yR :: rpost).zip (pre ++ w :: post)).countP
            (fun x => x.2 && decide (r.name x.1 = r.name yR)) +
          ((rpre ++ yR :: rpost).zip (pre ++ w :: post)).countP
            (fun x => x.2 && decide (r.name x.1 = r.name zR)) := by
      unfold RegionState.tokens
      rw [hrow', hname]
      exact countP_merge_of_mem r.name yR zR c hyz hc _ Prod.fst Prod.snd
    have e2 : ((SweepEvent.cap p : SweepEvent C).regionStep x r).marks s c =
        r.marks s yR + r.marks s zR := by
      unfold RegionState.marks
      rw [hcorners, hname]
      exact countP_merge_of_mem r.name yR zR c hyz hc _
        (fun x : (ℕ × ℕ × ℕ × ℕ) × ZMod 4 => quad x.1 x.2) (fun _ => true)
    have e3 : ((SweepEvent.cap p : SweepEvent C).regionStep x r).cutMarks cuts c =
        r.cutMarks cuts yR + r.cutMarks cuts zR := by
      unfold RegionState.cutMarks
      rw [hname]
      exact countP_merge_of_mem r.name yR zR c hyz hc _ (fun c : ℕ => c) (fun _ => true)
    rw [e1, e2, e3, countP_zip_append _ (hrpre.trans hpre.symm),
      countP_zip_append _ (hrpre.trans hpre.symm), hα, hα]
    simp only [List.zip_cons_cons, List.countP_cons, hyz, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.false_eq_true, if_false]
    ring
  -- the balance before the cap of the two regions
  have hbalY : ∀ (pre post : List Bool) (a b : Bool) (s : List (ZMod 4)), pre.length = p →
      r.tokens (pre ++ a :: false :: b :: post) yR + r.marks s yR + r.cutMarks cuts yR =
        α pre post s yR + if a then 1 else 0 := by
    intro pre post a b s hpre
    rw [hbal _ _ _ _ _ _ hpre]
    have hzy : ¬ r.name zR = r.name yR := fun hq => hyz hq.symm
    simp only [hzy, decide_true, decide_false, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, if_false, add_zero]
  have hbalZ : ∀ (pre post : List Bool) (a b : Bool) (s : List (ZMod 4)), pre.length = p →
      r.tokens (pre ++ a :: false :: b :: post) zR + r.marks s zR + r.cutMarks cuts zR =
        α pre post s zR + if b then 1 else 0 := by
    intro pre post a b s hpre
    rw [hbal _ _ _ _ _ _ hpre]
    simp only [hyz, decide_true, decide_false, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, if_false, zero_add]
  -- the balance of a region depends on its name only
  have hcongr : ∀ (l : List Bool) (s : List (ZMod 4)) (c c' : ℕ), r.name c = r.name c' →
      r.tokens l c + r.marks s c + r.cutMarks cuts c =
        r.tokens l c' + r.marks s c' + r.cutMarks cuts c' := by
    intro l s c c' hcc
    simp only [RegionState.tokens, RegionState.marks, RegionState.cutMarks, hcc]
  -- a history is balanced after the cap exactly when it comes from a balanced history
  have key : ∀ (pre post : List Bool) (w : Bool) (s : List (ZMod 4)), pre.length = p →
      (((SweepEvent.cap p : SweepEvent C).regionStep x r).Balanced cuts (pre ++ w :: post, s) ↔
        ∃ a b, (a || b) = true ∧ (a && b) = w ∧
          r.Balanced cuts (pre ++ a :: false :: b :: post, s)) := by
    intro pre post w s hpre
    have hlen1 : (pre ++ w :: post).length =
        ((SweepEvent.cap p : SweepEvent C).regionStep x r).row.length ↔
        pre.length + (post.length + 3) = r.row.length := by
      rw [hrow', hrow]
      simp only [List.length_append, List.length_cons]
      omega
    have hlen2 : ∀ a b : Bool, (pre ++ a :: false :: b :: post).length = r.row.length ↔
        pre.length + (post.length + 3) = r.row.length := by
      intro a b
      simp only [List.length_append, List.length_cons]
    unfold RegionState.Balanced
    simp only [hlen1, hlen2, hcorners, hfresh]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hM := h3 yR hy
      rw [hbalM _ _ _ _ _ hpre (Or.inl rfl)] at hM
      have hO : ∀ (a b : Bool) (c : ℕ), c < r.fresh → r.name c ≠ r.name yR →
          r.name c ≠ r.name zR →
          r.tokens (pre ++ a :: false :: b :: post) c + r.marks s c + r.cutMarks cuts c =
            1 := by
        intro a b c hc hcy hcz
        have := h3 c hc
        rw [hbalO _ _ _ _ _ hpre hcy hcz] at this
        rw [hbal _ _ _ _ _ _ hpre]
        have hyc : ¬ r.name yR = r.name c := fun hq => hcy hq.symm
        have hzc : ¬ r.name zR = r.name c := fun hq => hcz hq.symm
        simp only [hyc, hzc, decide_false, Bool.and_false, Bool.false_eq_true, if_false,
          add_zero]
        exact this
      have hfin : ∀ a b : Bool,
          r.tokens (pre ++ a :: false :: b :: post) yR + r.marks s yR + r.cutMarks cuts yR =
            1 →
          r.tokens (pre ++ a :: false :: b :: post) zR + r.marks s zR + r.cutMarks cuts zR =
            1 →
          ∀ c < r.fresh,
            r.tokens (pre ++ a :: false :: b :: post) c + r.marks s c + r.cutMarks cuts c =
              1 := by
        intro a b hY hZ c hc
        by_cases hcy : r.name c = r.name yR
        · rw [hcongr _ _ c yR hcy]
          exact hY
        · by_cases hcz : r.name c = r.name zR
          · rw [hcongr _ _ c zR hcz]
            exact hZ
          · exact hO a b c hc hcy hcz
      cases w
      · -- exactly one of the two regions has a token or a marker
        simp only [Bool.false_eq_true, if_false, add_zero] at hM
        by_cases h0 : α pre post s yR = 0
        · refine ⟨true, false, rfl, rfl, h1, h2, hfin true false ?_ ?_⟩
          · rw [hbalY _ _ _ _ _ hpre, h0]
            rfl
          · rw [hbalZ _ _ _ _ _ hpre]
            simp only [Bool.false_eq_true, if_false, add_zero]
            omega
        · refine ⟨false, true, rfl, rfl, h1, h2, hfin false true ?_ ?_⟩
          · rw [hbalY _ _ _ _ _ hpre]
            simp only [Bool.false_eq_true, if_false, add_zero]
            omega
          · rw [hbalZ _ _ _ _ _ hpre]
            simp only [if_true]
            omega
      · simp only [if_true] at hM
        refine ⟨true, true, rfl, rfl, h1, h2, hfin true true ?_ ?_⟩
        · rw [hbalY _ _ _ _ _ hpre]
          simp only [if_true]
          omega
        · rw [hbalZ _ _ _ _ _ hpre]
          simp only [if_true]
          omega
    · rintro ⟨a, b, hab, rfl, h1, h2, h3⟩
      refine ⟨h1, h2, fun c hc => ?_⟩
      have hY := h3 yR hy
      have hZ := h3 zR hz
      rw [hbalY _ _ _ _ _ hpre] at hY
      rw [hbalZ _ _ _ _ _ hpre] at hZ
      have hM : α pre post s yR + α pre post s zR + (if (a && b) = true then 1 else 0) = 1 := by
        cases a <;> cases b
        · exact absurd hab (by decide)
        · simp only [Bool.false_eq_true, if_false, if_true, Bool.false_and, add_zero] at hY hZ ⊢
          omega
        · simp only [Bool.false_eq_true, if_false, if_true, Bool.and_false, add_zero] at hY hZ ⊢
          omega
        · simp only [if_true, Bool.and_self] at hY hZ ⊢
          omega
      by_cases hcy : r.name c = r.name yR
      · rw [hbalM _ _ _ _ _ hpre (Or.inl hcy)]
        exact hM
      · by_cases hcz : r.name c = r.name zR
        · rw [hbalM _ _ _ _ _ hpre (Or.inr hcz)]
          exact hM
        · rw [hbalO _ _ _ _ _ hpre hcy hcz]
          have := h3 c hc
          rw [hbal _ _ _ _ _ _ hpre] at this
          have hyc : ¬ r.name yR = r.name c := fun hq => hcy hq.symm
          have hzc : ¬ r.name zR = r.name c := fun hq => hcz hq.symm
          simp only [hyc, hzc, decide_false, Bool.and_false, Bool.false_eq_true, if_false,
            add_zero] at this
          exact this
  refine ⟨nodup_flatMap_of_mem_inj hnd ?_ ?_, ?_⟩
  · rintro ⟨l, s⟩ _
    simp only [SweepEvent.labelSucc]
    split
    · split
      · exact List.nodup_singleton _
      · exact List.nodup_nil
    · exact List.nodup_nil
  · intro x₁ hx₁ x₂ hx₂ b hb hb'
    have hb1 : b ∈ (SweepEvent.cap p : SweepEvent C).labelStep [x₁] := by
      simpa [SweepEvent.labelStep] using hb
    have hb2 : b ∈ (SweepEvent.cap p : SweepEvent C).labelStep [x₂] := by
      simpa [SweepEvent.labelStep] using hb'
    obtain ⟨pre, a, b₁, post, s, hpre, hm1, -, rfl⟩ := mem_labelStep_cap.mp hb1
    obtain ⟨pre', a', b₁', post', s', hpre', hm2, -, heq⟩ := mem_labelStep_cap.mp hb2
    obtain rfl := List.mem_singleton.mp hm1
    obtain rfl := List.mem_singleton.mp hm2
    obtain ⟨h1a, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    obtain ⟨rfl, hp⟩ := List.append_inj h1a (hpre.trans hpre'.symm)
    simp only [List.cons.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    have hB1 := ((hmem _).mp hx₁).2.2
    have hB2 := ((hmem _).mp hx₂).2.2
    have hY1 := hB1 yR hy
    have hY2 := hB2 yR hy
    have hZ1 := hB1 zR hz
    have hZ2 := hB2 zR hz
    dsimp only at hY1 hY2 hZ1 hZ2
    rw [hbalY _ _ _ _ _ hpre] at hY1 hY2
    rw [hbalZ _ _ _ _ _ hpre] at hZ1 hZ2
    have ha : a = a' := by
      cases a <;> cases a' <;>
        first
          | rfl
          | (simp only [Bool.false_eq_true, if_false, if_true, add_zero] at hY1 hY2
             omega)
    have hb : b₁ = b₁' := by
      cases b₁ <;> cases b₁' <;>
        first
          | rfl
          | (simp only [Bool.false_eq_true, if_false, if_true, add_zero] at hZ1 hZ2
             omega)
    rw [ha, hb]
  · rintro ⟨l', s⟩
    rw [mem_labelStep_cap]
    constructor
    · rintro ⟨pre, a, b, post, s₀, hpre, hx, hab, heq⟩
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq
      exact (key pre post (a && b) _ hpre).mpr ⟨a, b, hab, rfl, (hmem _).mp hx⟩
    · intro hbal'
      have hl' : p + 1 ≤ l'.length := by
        have := hbal'.1
        rw [hrow'] at this
        simp only [List.length_append, List.length_cons] at this
        omega
      obtain ⟨pre, w, post, hpre, rfl, -, -⟩ := exists_eq_append_cons (l := l') (q := p) hl'
      obtain ⟨a, b, hab, rfl, hb⟩ := (key pre post w s hpre).mp hbal'
      exact ⟨pre, a, b, post, s, hpre, (hmem _).mpr hb, hab, rfl⟩

end RibbonDiagramB
