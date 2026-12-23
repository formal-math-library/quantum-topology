import Canon.Lemmas.RibbonDiagram.Sweep.Tokens

/-!
# The label model at a cut

Cutting a strand keeps the list of histories of the label model exact, the two regions next to
the strand becoming cut regions.
-/

universe u

namespace RibbonDiagramB

open SweepEvent

variable {C : Type u}

/-- The histories after a cut: the histories with the two labels next to the strand `true`,
these two labels set to `false`. -/
theorem mem_labelCut {q : ℕ} {st : List LabelHist} {h' : LabelHist} :
    h' ∈ labelCut q st ↔ ∃ x ∈ st, ∃ post, x.1.drop q = true :: true :: post ∧
      h' = (x.1.take q ++ false :: false :: post, x.2) := by
  unfold labelCut
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hm⟩
    refine ⟨x, hx, ?_⟩
    split at hm
    · rename_i post hd
      exact ⟨post, hd, List.mem_singleton.mp hm⟩
    · exact absurd hm List.not_mem_nil
  · rintro ⟨x, hx, post, hd, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [hd]
    exact List.mem_singleton.mpr rfl

/-- Cutting a strand keeps the list of histories exact, with the two regions next to the strand
as cut regions. -/
theorem Reach.exact_labelCut {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {q : ℕ} (hq : q < x.1.length) {st : List LabelHist} (hst : r.Exact [] st) :
    r.Exact [r.row.getD q 0, r.row.getD (q + 1) 0] (labelCut q st) := by
  have hlen := h.length_row
  have hwf := h.wf
  obtain ⟨rpre, y, z, rpost, hrpre, hrow, -, hdrop⟩ :=
    exists_eq_append_cons_cons (l := r.row) (q := q) (by omega)
  have hy : r.row.getD q 0 = y := by
    rw [List.getD_eq_getElem?_getD, ← Nat.add_zero q, ← List.getElem?_drop, hdrop]
    rfl
  have hz : r.row.getD (q + 1) 0 = z := by
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, hdrop]
    rfl
  rw [hy, hz]
  have hyf : y < r.fresh := hwf.row_lt y (by rw [hrow]; simp)
  have hzf : z < r.fresh := hwf.row_lt z (by rw [hrow]; simp)
  rw [RegionState.exact_iff] at hst ⊢
  obtain ⟨hnd, hmem⟩ := hst
  -- the tokens of a labelling cut after its first `q` labels
  have htok : ∀ (pre post : List Bool) (a b : Bool) (c : ℕ), pre.length = q →
      r.tokens (pre ++ a :: b :: post) c =
        (rpre.zip pre).countP (fun x => x.2 && decide (r.name x.1 = r.name c)) +
          ((if a && decide (r.name y = r.name c) then 1 else 0) +
            ((if b && decide (r.name z = r.name c) then 1 else 0) +
              (rpost.zip post).countP (fun x => x.2 && decide (r.name x.1 = r.name c)))) := by
    intro pre post a b c hpre
    unfold RegionState.tokens
    rw [hrow, countP_zip_append _ (hrpre.trans hpre.symm)]
    simp only [List.zip_cons_cons, List.countP_cons]
    ring
  have hcut : ∀ c : ℕ, r.cutMarks [y, z] c =
      (if r.name y = r.name c then 1 else 0) + (if r.name z = r.name c then 1 else 0) := by
    intro c
    simp [RegionState.cutMarks, List.countP_cons]
    ring
  have hcut0 : ∀ c : ℕ, r.cutMarks [] c = 0 := fun c => rfl
  refine ⟨nodup_flatMap_of_mem_inj hnd ?_ ?_, ?_⟩
  · intro x _
    split
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  · intro x hx x' hx' b hb hb'
    have hb1 : b ∈ labelCut q [x] := by simpa [labelCut] using hb
    have hb2 : b ∈ labelCut q [x'] := by simpa [labelCut] using hb'
    obtain ⟨x₁, hx₁, post, hd, rfl⟩ := mem_labelCut.mp hb1
    obtain ⟨x₂, hx₂, post', hd', heq⟩ := mem_labelCut.mp hb2
    obtain rfl := List.mem_singleton.mp hx₁
    obtain rfl := List.mem_singleton.mp hx₂
    have hl1 : (x₁.1.take q).length = q := by
      have := congrArg List.length hd
      rw [List.length_drop] at this
      rw [List.length_take]
      simp at this
      omega
    have hl2 : (x₂.1.take q).length = q := by
      have := congrArg List.length hd'
      rw [List.length_drop] at this
      rw [List.length_take]
      simp at this
      omega
    have h1 := (Prod.mk.injEq _ _ _ _).mp heq
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨ht, hp⟩ := List.append_inj h1a (hl1.trans hl2.symm)
    have hp' : post = post' := by simpa using hp
    refine Prod.ext ?_ h1b
    rw [← List.take_append_drop q x₁.1, ← List.take_append_drop q x₂.1, hd, hd', ht, hp']
  · rintro ⟨l', s⟩
    rw [mem_labelCut]
    constructor
    · rintro ⟨⟨l, s₀⟩, hx, post, hd, heq⟩
      obtain ⟨h1, h2, h3⟩ := (hmem _).mp hx
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp heq
      dsimp only at hd h1 h2 h3 ⊢
      have hpre : (l.take q).length = q := by
        rw [List.length_take]
        omega
      have hl : l = l.take q ++ true :: true :: post := by
        rw [← hd, List.take_append_drop]
      refine ⟨?_, h2, fun c hc => ?_⟩
      · rw [← h1]
        conv_rhs => rw [hl]
        simp
      · have h3c := h3 c hc
        rw [hl, htok _ _ _ _ _ hpre, hcut0] at h3c
        rw [htok _ _ _ _ _ hpre, hcut]
        simp only [Bool.true_and, decide_eq_true_eq, Bool.false_and, Bool.false_eq_true,
          if_false] at h3c ⊢
        omega
    · rintro ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      obtain ⟨pre, a, b, post, hpre, rfl, -, -⟩ :=
        exists_eq_append_cons_cons (l := l') (q := q) (by omega)
      have ha : a = false := by
        by_contra ha
        have ha' : a = true := by simpa using ha
        have h3y := h3 y hyf
        rw [htok _ _ _ _ _ hpre, hcut, ha'] at h3y
        simp at h3y
        omega
      have hb : b = false := by
        by_contra hb
        have hb' : b = true := by simpa using hb
        have h3z := h3 z hzf
        rw [htok _ _ _ _ _ hpre, hcut, hb'] at h3z
        simp at h3z
        omega
      subst ha hb
      refine ⟨(pre ++ true :: true :: post, s), (hmem _).mpr ⟨?_, h2, fun c hc => ?_⟩, post,
        ?_, ?_⟩
      · rw [← h1]
        simp
      · have h3c := h3 c hc
        rw [htok _ _ _ _ _ hpre, hcut] at h3c
        rw [htok _ _ _ _ _ hpre, hcut0]
        simp only [Bool.true_and, decide_eq_true_eq, Bool.false_and, Bool.false_eq_true,
          if_false] at h3c ⊢
        omega
      · exact List.drop_left' hpre
      · rw [List.take_left' hpre]

end RibbonDiagramB
