import Canon.Lemmas.RibbonDiagram.Sweep.Tokens

/-!
# The label model at a curl

A curl keeps the list of histories of the label model exact.
-/

universe u

namespace RibbonDiagramB

open SweepEvent

variable {C : Type u}

/-- The regions after a curl that fits: a new region inside the loop, and the corners of the
new crossing. -/
theorem Reach.regionStep_curl {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (o : Bool) (hfit : p < x.1.length) :
    ∃ y z, y < r.fresh ∧ z < r.fresh ∧
      ((SweepEvent.curl p o : SweepEvent C).regionStep x r).row = r.row ∧
      ((SweepEvent.curl p o : SweepEvent C).regionStep x r).name = r.name ∧
      ((SweepEvent.curl p o : SweepEvent C).regionStep x r).fresh = r.fresh + 1 ∧
      ((SweepEvent.curl p o : SweepEvent C).regionStep x r).corners =
        r.corners ++ [(y, z, r.fresh, z)] := by
  have hlen := h.length_row
  have hwf := h.wf
  obtain ⟨y, z, rest, hrow⟩ : ∃ y z rest, r.row.drop p = y :: z :: rest := by
    have h2 : 2 ≤ (r.row.drop p).length := by
      rw [List.length_drop]
      omega
    match hd : r.row.drop p, h2 with
    | y :: z :: rest, _ => exact ⟨y, z, rest, rfl⟩
  obtain ⟨a, rest', hx⟩ : ∃ a rest', x.1.drop p = a :: rest' := by
    have h1 : 1 ≤ (x.1.drop p).length := by
      rw [List.length_drop]
      omega
    match hd : x.1.drop p, h1 with
    | a :: rest', _ => exact ⟨a, rest', rfl⟩
  have hy : y ∈ r.row := List.mem_of_mem_drop (hrow ▸ List.mem_cons_self)
  have hz : z ∈ r.row :=
    List.mem_of_mem_drop (hrow ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨y, z, hwf.row_lt y hy, hwf.row_lt z hz, ?_⟩
  simp only [SweepEvent.regionStep, hrow, hx, and_self]

/-- A curl keeps the list of histories exact. -/
theorem Reach.exact_labelStep_curl {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (p : ℕ) (o : Bool)
    (hfit : (SweepEvent.curl p o : SweepEvent C).Fits x.1)
    (cuts : List ℕ)
    (hcuts : ∀ c ∈ cuts, c < r.fresh)
    {st : List LabelHist} (hst : r.Exact cuts st) :
    ((SweepEvent.curl p o : SweepEvent C).regionStep x r).Exact cuts
      ((SweepEvent.curl p o : SweepEvent C).labelStep st) := by
  have hwf := h.wf
  obtain ⟨y, z, hy, hz, hrow, hname, hfresh, hcorners⟩ := h.regionStep_curl p o hfit
  -- the new region is known under its own number, and nothing old is
  have hF : r.name r.fresh = r.fresh := hwf.name_ge _ le_rfl
  have hold : ∀ b < r.fresh, r.name b ≠ r.name r.fresh := fun b hb => by
    rw [hF]
    exact (hwf.name_lt b hb).ne
  have hstep : (SweepEvent.curl p o : SweepEvent C).labelStep st =
      st.map fun h => (h.1, h.2 ++ [2]) := by
    simp only [SweepEvent.labelStep, SweepEvent.labelSucc, List.map_cons, List.map_nil]
    exact List.flatMap_pure_eq_map _ _
  rw [RegionState.exact_iff] at hst ⊢
  obtain ⟨hnd, hmem⟩ := hst
  rw [hstep]
  -- the counts of the new regions in terms of the old ones
  have htok : ∀ (l : List Bool) (a : ℕ),
      ((SweepEvent.curl p o : SweepEvent C).regionStep x r).tokens l a = r.tokens l a := by
    intro l a
    simp only [RegionState.tokens, hrow, hname]
  have hcut : ∀ a : ℕ,
      ((SweepEvent.curl p o : SweepEvent C).regionStep x r).cutMarks cuts a =
        r.cutMarks cuts a := by
    intro a
    simp only [RegionState.cutMarks, hname]
  have hmark : ∀ (s : List (ZMod 4)) (i : ZMod 4) (a : ℕ), s.length = r.corners.length →
      ((SweepEvent.curl p o : SweepEvent C).regionStep x r).marks (s ++ [i]) a =
        r.marks s a + if r.name (quad (y, z, r.fresh, z) i) = r.name a then 1 else 0 := by
    intro s i a hs
    simp only [RegionState.marks, hcorners, hname]
    rw [List.zip_append hs.symm, List.countP_append]
    simp [List.countP_cons]
  have htokF : ∀ l : List Bool, r.tokens l r.fresh = 0 := by
    intro l
    simp only [RegionState.tokens, List.countP_eq_zero]
    rintro ⟨b, c⟩ hbc
    have hb : b ∈ r.row := (List.of_mem_zip hbc).1
    simp [hold b (hwf.row_lt b hb)]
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
  have hquad : ∀ i : ZMod 4, r.name (quad (y, z, r.fresh, z) i) = r.name r.fresh ↔ i = 2 := by
    intro i
    have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have q0 : quad (y, z, r.fresh, z) 0 = y := rfl
    have q1 : quad (y, z, r.fresh, z) 1 = z := rfl
    have q2 : quad (y, z, r.fresh, z) 2 = r.fresh := rfl
    have q3 : quad (y, z, r.fresh, z) 3 = z := rfl
    rcases key i with rfl | rfl | rfl | rfl
    · rw [q0]
      exact ⟨fun hq => absurd hq (hold y hy), fun hq => absurd hq (by decide)⟩
    · rw [q1]
      exact ⟨fun hq => absurd hq (hold z hz), fun hq => absurd hq (by decide)⟩
    · rw [q2]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [q3]
      exact ⟨fun hq => absurd hq (hold z hz), fun hq => absurd hq (by decide)⟩
  refine ⟨hnd.map ?_, ?_⟩
  · rintro ⟨l, s⟩ ⟨l', s'⟩ heq
    simpa using heq
  · rintro ⟨l, s'⟩
    simp only [List.mem_map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨l₀, s, hls, rfl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hmem _).mp hls
      refine ⟨by rw [hrow]; exact h1, by rw [hcorners]; simp [h2], fun a ha => ?_⟩
      rw [htok, hmark _ _ _ h2, hcut]
      rw [hfresh] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
      · rw [if_neg, add_zero]
        · exact h3 a ha
        · intro hq
          exact hold a ha ((hquad 2).mpr rfl ▸ hq.symm ▸ rfl)
      · rw [htokF, hmarkF, hcutF, if_pos ((hquad 2).mpr rfl)]
    · rintro ⟨h1, h2, h3⟩
      rw [hcorners] at h2
      have hne : s' ≠ [] := by
        rintro rfl
        simp at h2
      obtain ⟨s, i, rfl⟩ : ∃ s i, s' = s ++ [i] :=
        ⟨s'.dropLast, s'.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have hs : s.length = r.corners.length := by simpa using h2
      have hi : i = 2 := by
        have hF' := h3 r.fresh (by rw [hfresh]; exact Nat.lt_succ_self _)
        rw [htok, hmark _ _ _ hs, hcut, htokF, hmarkF, hcutF] at hF'
        by_contra hi
        rw [if_neg (fun hq => hi ((hquad i).mp hq))] at hF'
        simp at hF'
      subst hi
      refine ⟨l, s, (hmem _).mpr ⟨by rw [← hrow]; exact h1, hs, fun a ha => ?_⟩, rfl, rfl⟩
      have ha' := h3 a (by rw [hfresh]; exact Nat.lt_succ_of_lt ha)
      rw [htok, hmark _ _ _ hs, hcut, if_neg, add_zero] at ha'
      · exact ha'
      · intro hq
        exact hold a ha ((hquad 2).mpr rfl ▸ hq.symm ▸ rfl)

end RibbonDiagramB
