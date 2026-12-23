/-
The sides of glued lists carried onto the sides of their corners.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StretchPlace
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.TreeChart

/-!
# The sides carried to the corners

Linearly extended the places carry the sides of a list bijectively onto the sides between its
corners, and the images of all sides injectively.  The corners are few.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.geoSides`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.IsGluedLists.injOn_pos`, `bijOn_place`, `length_corners_le`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {W G N : Type*} {π : W → G} {l : N → List W} {P : Set G}

/-- The images of the sides. -/
def geoSides [DecidableEq G] (π : W → G) (l : N → List W) : Set (Finset G) :=
  {s | ∃ t a b, s(a, b) ∈ cyclicSides (l t) ∧ s = {π a, π b}}

theorem mem_sidesFrom_map {X Y : Type*} (f : X → Y) {L : List X} {p : X × X}
    (h : p ∈ sidesFrom L) : (f p.1, f p.2) ∈ sidesFrom (L.map f) := by
  obtain ⟨A, B, rfl⟩ := sidesFrom_split h
  simpa using mem_sidesFrom_append (A.map f) (f p.1) (f p.2) (B.map f)

/-- Successive members of a filtered list bound a part without members of the filter inside. -/
theorem exists_infix_of_mem_sidesFrom_filter {X : Type*} (p : X → Bool) :
    ∀ {L : List X} {e : X × X},
    e ∈ sidesFrom (L.filter p) → ∃ m, e.1 :: (m ++ [e.2]) <:+: L ∧ ∀ x ∈ m, p x = false
  | [], e, h => by simp [sidesFrom] at h
  | c :: L, e, h => by
    by_cases hc : p c
    · rw [List.filter_cons_of_pos hc] at h
      rcases hL : L.filter p with _ | ⟨d, R⟩
      · simp [hL, sidesFrom] at h
      rw [hL, sidesFrom_cons, List.mem_cons, ← hL] at h
      rcases h with rfl | h
      · obtain ⟨m, R', rfl, hm, hd, -⟩ := List.filter_eq_cons_iff.1 hL
        exact ⟨m, ⟨[], R', by simp⟩, fun x hx => by simpa using hm x hx⟩
      · obtain ⟨m, hm, hm'⟩ := exists_infix_of_mem_sidesFrom_filter p h
        exact ⟨m, hm.trans (List.suffix_cons c L).isInfix, hm'⟩
    · rw [List.filter_cons_of_neg hc] at h
      obtain ⟨m, hm, hm'⟩ := exists_infix_of_mem_sidesFrom_filter p h
      exact ⟨m, hm.trans (List.suffix_cons c L).isInfix, hm'⟩

namespace IsGluedLists

variable (h : IsGluedLists π l P)
include h

open Classical in
/-- The closed list of the corners is that of the list, filtered. -/
theorem closedList_corners (t : N) :
    closedList (corners π l P t) =
      (closedList (l t)).filter fun w => decide (π w ∈ nearSet π l P) := by
  obtain ⟨z, r, hl⟩ := List.exists_cons_of_ne_nil (l := l t) (by
    intro h0; have := h.three_le t; simp [h0] at this)
  have hz : π z ∈ nearSet π l P := .inl (h.head_mem t z r hl)
  simp [closedList, corners, hl, List.filter_append, hz]

/-- The ends of a run are neighbours among the corners. -/
theorem sideRun {t : N} {a b : W} {m : List W} (hr : IsRun π l P t a m b) :
    s(a, b) ∈ cyclicSides (corners π l P t) := by
  classical
  have hfil : ∀ {L : List W}, (a :: (m ++ [b])) <:+: L →
      [a, b] <:+: L.filter fun w => decide (π w ∈ nearSet π l P) := fun {L} hL => by
    have := hL.filter fun w => decide (π w ∈ nearSet π l P)
    rwa [List.filter_cons_of_pos (by simpa using hr.left_mem), List.filter_append,
      List.filter_eq_nil_iff.2 (fun x hx => by simpa using hr.notMem x hx), List.nil_append,
      List.filter_cons_of_pos (by simpa using hr.right_mem), List.filter_nil] at this
  rcases hr.path with hp | hp
  · exact IsPath.side (A := []) (B := []) (.inl (h.closedList_corners t ▸ hfil hp))
  · refine IsPath.side (A := []) (B := []) (.inr ?_)
    rw [h.closedList_corners t, ← List.filter_reverse]
    exact hfil hp

/-- Neighbours among the corners are the ends of a run. -/
theorem exists_run_of_corners {t : N} {e : W × W}
    (he : e ∈ sidesFrom (closedList (corners π l P t))) :
    ∃ m, IsRun π l P t e.1 m e.2 := by
  classical
  rw [h.closedList_corners t] at he
  obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom he
  obtain ⟨m, hm, hm'⟩ := exists_infix_of_mem_sidesFrom_filter _ he
  exact ⟨m, .inl hm, by simpa using (List.mem_filter.1 h1).2,
    by simpa using (List.mem_filter.1 h2).2, fun x hx => by simpa using hm' x hx⟩

omit h in
theorem nodup_corners (hnd : ∀ t, (l t).Nodup) (t : N) : (corners π l P t).Nodup :=
  (hnd t).filter _

/-- Neighbours among the corners have two images. -/
theorem corners_ne {t : N} {a b : W} (hs : s(a, b) ∈ cyclicSides (corners π l P t)) :
    π a ≠ π b := by
  obtain ⟨e, he, hse⟩ := hs
  obtain ⟨m, hr⟩ := h.exists_run_of_corners he
  have hne : π e.1 ≠ π e.2 := by
    by_cases hm : m = []
    · subst hm
      exact h.ne t _ _ (IsPath.side (A := []) (by simpa using hr.path))
    · intro e'
      have := h.nodup_map hr hm
      simp [e'] at this
  rcases Sym2.eq_iff.1 hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hne, hne.symm]

/-- There are three corners. -/
theorem three_le_corners (t : N) : 3 ≤ (corners π l P t).length := by
  classical
  obtain ⟨z, r, hl⟩ := List.exists_cons_of_ne_nil (l := l t) (by
    intro h0; have := h.three_le t; simp [h0] at this)
  obtain ⟨c, r', rfl⟩ : ∃ c r', r = c :: r' := List.exists_cons_of_ne_nil (by
    rintro rfl; have := h.three_le t; simp [hl] at this)
  obtain ⟨k, d, rfl⟩ : ∃ k d, r' = k ++ [d] := ⟨_, _, (List.dropLast_append_getLast (by
    rintro rfl; have := h.three_le t; simp [hl] at this)).symm⟩
  have hz := h.head_mem t _ _ hl
  have hside : ∀ {w}, s(w, z) ∈ cyclicSides (l t) → π w ∈ nearSet π l P :=
    fun hw => .inr ⟨t, _, z, hw, rfl, hz⟩
  have hc : π c ∈ nearSet π l P := hside (by
    rw [Sym2.eq_swap]
    exact IsPath.side (A := []) (B := k ++ [d, z]) (.inl ⟨[], [], by simp [closedList, hl]⟩))
  have hd : π d ∈ nearSet π l P := hside
    (IsPath.side (A := z :: c :: k) (B := []) (.inl ⟨[], [], by simp [closedList, hl]⟩))
  have h0 : π z ∈ nearSet π l P := .inl hz
  simp [corners, hl, List.filter_append, hc, hd, h0]

open Classical in
/-- **The corners are at most three times the members over marked points.** -/
theorem length_corners_le (t : N) :
    (corners π l P t).length ≤ 3 * ((l t).filter fun w => decide (π w ∈ P)).length := by
  classical
  set Z := (l t).filter fun w => decide (π w ∈ P)
  set S := sidesFrom (closedList (l t))
  have hS : S.map Prod.fst = l t ∧ (S.map Prod.snd).Perm (l t) := by
    obtain ⟨z, r, hl⟩ := List.exists_cons_of_ne_nil (l := l t) (by
      intro h0; have := h.three_le t; simp [h0] at this)
    refine ⟨?_, ?_⟩
    · refine List.ext_getElem (by simp [S, sidesFrom, closedList, hl]) fun i h1 h2 => ?_
      simp only [S, sidesFrom, closedList, List.getElem_map, List.getElem_zip]
      exact List.getElem_append_left h2
    · rw [show S.map Prod.snd = r ++ [z] by
        simp [S, sidesFrom, closedList, hl]
        exact List.map_snd_zip (by simp)]
      rw [hl]
      exact (List.perm_append_singleton z r)
  let A := (S.filter fun p => decide (π p.2 ∈ P)).map Prod.fst
  let B := (S.filter fun p => decide (π p.1 ∈ P)).map Prod.snd
  have hA : A.length = Z.length := by
    rw [List.length_map, ← List.length_map (f := Prod.snd)]
    have : ((S.filter fun p => decide (π p.2 ∈ P)).map Prod.snd) =
        (S.map Prod.snd).filter fun w => decide (π w ∈ P) := by
      rw [List.filter_map]; rfl
    rw [this]
    exact (hS.2.filter _).length_eq
  have hB : B.length = Z.length := by
    rw [List.length_map, ← List.length_map (f := Prod.fst)]
    have : ((S.filter fun p => decide (π p.1 ∈ P)).map Prod.fst) =
        (S.map Prod.fst).filter fun w => decide (π w ∈ P) := by
      rw [List.filter_map]; rfl
    rw [this, hS.1]
  have hsub : (corners π l P t).toFinset ⊆ (Z ++ A ++ B).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    simp only [corners, List.mem_filter, decide_eq_true_iff] at hw
    by_cases hP : π w ∈ P
    · simp [Z, hw.1, hP]
    obtain ⟨t', c, d, hcd, hc, hd⟩ := hw.2.resolve_left hP
    obtain ⟨f, ⟨e, he, hfe⟩, hfd⟩ := h.complete t t' w hw.1 hP c d hcd hc
    rcases Sym2.eq_iff.1 hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [hfd, hd]⟩, rfl⟩))
    · exact List.mem_append_right _
        (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [hfd, hd]⟩, rfl⟩)
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup (nodup_corners h.nodup t)] at this
  simp only [List.length_append, hA, hB] at this
  omega

/-- A run is a path without repeats. -/
theorem nodupRun {t : N} {a b : W} {m : List W} (hr : IsRun π l P t a m b) :
    ((a :: (m ++ [b])).map π).Nodup := by
  by_cases hm : m = []
  · subst hm
    simpa using h.ne t a b (IsPath.side (A := []) (by simpa using hr.path))
  · exact h.nodup_map hr hm

variable [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G] {pos : G → G → ℝ}
  {place : N → W → W → ℝ} (hp : IsPlacing π l P pos place)
include hp

omit [Fintype W] in
/-- The images of a run are carried onto the edge of its ends. -/
theorem bijOn_pos_run {t : N} {a b : W} {m : List W} (hr : IsRun π l P t a m b) :
    BijOn (Fintype.linearCombination ℝ pos)
      (trianglesSpace (pathEdges ((a :: (m ++ [b])).map π)))
      (weightsOn ({π a, π b} : Finset G)) := by
  have hn := h.nodupRun hr
  refine bijOn_linearCombination_path hn (n := m.length + 1) (by omega) (by simp) ?_ fun i hi => ?_
  · intro e
    simp [e] at hn
  · rw [List.getElem_map]
    exact hp.pos_run t a m b hr i (by simpa using hi)

omit [Fintype W] [DecidableEq W] hp in
/-- The image of a side is in a run. -/
theorem exists_run_of_geoSide {s : Finset G} (hs : s ∈ geoSides π l) :
    ∃ t a m b, IsRun π l P t a m b ∧
      weightsOn s ⊆ trianglesSpace (pathEdges ((a :: (m ++ [b])).map π)) := by
  obtain ⟨t, c, d, ⟨e, he, hse⟩, rfl⟩ := hs
  obtain ⟨a, m, b, hr, hem⟩ := exists_run (π := π) (P := P) he (h.head_mem t)
  refine ⟨t, a, m, b, hr, fun x hx => mem_iUnion₂.2 ⟨_, ⟨_, mem_sidesFrom_map π hem, rfl⟩, ?_⟩⟩
  rcases Sym2.eq_iff.1 hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx
  · rwa [Finset.pair_comm]

omit [Fintype W] in
/-- **The images of the sides are carried injectively.** -/
theorem injOn_pos :
    InjOn (Fintype.linearCombination ℝ pos) (trianglesSpace (geoSides π l)) := by
  intro x hx x' hx' hxx'
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  obtain ⟨s', hs', hxs'⟩ := mem_iUnion₂.1 hx'
  obtain ⟨t, a, m, b, hr, hsub⟩ := h.exists_run_of_geoSide hs
  obtain ⟨t', a', m', b', hr', hsub'⟩ := h.exists_run_of_geoSide hs'
  have hb := h.bijOn_pos_run hp hr
  have hb' := h.bijOn_pos_run hp hr'
  set y := Fintype.linearCombination ℝ pos x with hy
  have hym : y ∈ weightsOn ({π a, π b} : Finset G) := hb.mapsTo (hsub hxs)
  have hym' : y ∈ weightsOn ({π a', π b'} : Finset G) := hxx' ▸ hb'.mapsTo (hsub' hxs')
  by_cases hone : ∃ g, y = Pi.single g 1
  · -- a point over a corner comes from the corner alone
    obtain ⟨g, hg⟩ := hone
    have key : ∀ {t a m b}, IsRun π l P t a m b → ∀ z ∈ trianglesSpace (pathEdges
        ((a :: (m ++ [b])).map π)), Fintype.linearCombination ℝ pos z = Pi.single g 1 →
          z = Pi.single g 1 := fun {t a m b} hr z hz hzg => by
      have hgm := (h.bijOn_pos_run hp hr).mapsTo hz
      rw [hzg] at hgm
      have hg' : g = π a ∨ g = π b := by
        by_contra hne
        have := hgm.2.2 g (by simpa using hne)
        simp at this
      have hQ : g ∈ nearSet π l P := by
        rcases hg' with rfl | rfl
        exacts [hr.left_mem, hr.right_mem]
      refine (h.bijOn_pos_run hp hr).injOn hz ?_ (by simp [hzg, hp.pos_near g hQ])
      have hgL : g ∈ (a :: (m ++ [b])).map π := by
        rcases hg' with rfl | rfl <;> simp
      obtain ⟨p, hp', hgp⟩ : ∃ p ∈ sidesFrom ((a :: (m ++ [b])).map π), g = p.1 ∨ g = p.2 := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgL
        rcases i with _ | i
        · refine ⟨(((a :: (m ++ [b])).map π)[0], ((a :: (m ++ [b])).map π)[1]'(by simp)),
            List.mem_iff_getElem.2 ⟨0, by simp [sidesFrom], by simp [sidesFrom]⟩, .inl rfl⟩
        · refine ⟨(((a :: (m ++ [b])).map π)[i]'(by omega), ((a :: (m ++ [b])).map π)[i + 1]),
            List.mem_iff_getElem.2 ⟨i, by simp [sidesFrom] at hi ⊢; omega,
              by simp [sidesFrom]⟩, .inr rfl⟩
      refine mem_iUnion₂.2 ⟨_, ⟨p, hp', rfl⟩, fun v => ?_, by simp, fun v hv => ?_⟩
      · rw [Pi.single_apply]; split_ifs <;> norm_num
      · rw [Pi.single_apply, if_neg]
        rintro rfl
        exact hv (by rcases hgp with e | e <;> simp [e])
    rw [key hr x (hsub hxs) hg, key hr' x' (hsub' hxs') (hxx' ▸ hg)]
  · have hpos : 0 < y (π a) ∧ 0 < y (π b) := by
      have hne : π a ≠ π b := fun e => by
        have := h.nodupRun hr
        simp [e] at this
      obtain ⟨r, h0, h1, e⟩ := (mem_weightsOn_pair hne).1 hym
      rw [e] at hone ⊢
      have hr0 : r ≠ 0 := fun e' => hone ⟨π a, by simp [e']⟩
      have hr1 : r ≠ 1 := fun e' => hone ⟨π b, by simp [e']⟩
      constructor <;> simp [endsWeight, hne, hne.symm]
      · exact lt_of_le_of_ne h1 hr1
      · exact lt_of_le_of_ne h0 hr0.symm
    have hends : (π a = π a' ∧ π b = π b') ∨ (π a = π b' ∧ π b = π a') := by
      have hin : ∀ g, 0 < y g → g = π a' ∨ g = π b' := fun g hg => by
        by_contra hne
        exact hg.ne' (hym'.2.2 g (by simpa using hne))
      have hne : π a ≠ π b := fun e => by
        have := h.nodupRun hr
        simp [e] at this
      rcases hin _ hpos.1 with e | e <;> rcases hin _ hpos.2 with e' | e'
      exacts [absurd (e.trans e'.symm) hne, .inl ⟨e, e'⟩, .inr ⟨e, e'⟩,
        absurd (e.trans e'.symm) hne]
    have hsame : trianglesSpace (pathEdges ((a' :: (m' ++ [b'])).map π)) ⊆
        trianglesSpace (pathEdges ((a :: (m ++ [b])).map π)) := by
      rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [h.ends_map_eq hr hr' e1.symm e2.symm]
      · have := h.ends_map_eq hr hr'.reverse e1.symm e2.symm
        intro z hz
        obtain ⟨σ, ⟨p, hp', rfl⟩, hzσ⟩ := mem_iUnion₂.1 hz
        refine mem_iUnion₂.2 ⟨_, ⟨(p.2, p.1), ?_, Finset.pair_comm _ _⟩, hzσ⟩
        rw [← this, show b' :: (m'.reverse ++ [a']) = (a' :: (m' ++ [b'])).reverse by simp,
          List.map_reverse, mem_sidesFrom_reverse]
        exact hp'
    exact hb.injOn (hsub hxs) (hsame (hsub' hxs')) hxx'

omit [Fintype G] in
/-- The place of a member lies over the place of its image. -/
theorem push_place {t : N} {w : W} (hw : w ∈ l t) :
    Fintype.linearCombination ℝ (fun u => (Pi.single (π u) 1 : G → ℝ)) (place t w) =
      pos (π w) := by
  by_cases hQ : π w ∈ nearSet π l P
  · simp [hp.place_near t w hQ, hp.pos_near _ hQ]
  obtain ⟨u, v, huv⟩ := h.exists_path_through hw fun hP => hQ (.inl hP)
  obtain ⟨⟨c, d⟩, he, hwe⟩ := huv.side (A := []) (B := [v])
  obtain ⟨a, m, b, hr, hem⟩ := exists_run (π := π) (P := P) he (h.head_mem t)
  obtain ⟨hc, hd⟩ := fst_mem_of_mem_sidesFrom hem
  have hwL : w ∈ a :: (m ++ [b]) := by
    rcases Sym2.eq_iff.1 hwe with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hd, hc]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwL
  rw [hp.place_run t a m b hr i hi, hp.pos_run t a m b hr i hi, linearCombination_endsWeight]
  funext g
  simp [endsWeight, Pi.single_apply]

/-- **The sides of a list are carried onto those of its corners.** -/
theorem bijOn_place (t : N) :
    BijOn (Fintype.linearCombination ℝ (place t)) (trianglesSpace (pathEdges (closedList (l t))))
      (trianglesSpace (pathEdges (closedList (corners π l P t)))) := by
  have hseg : ∀ {a m b}, IsRun π l P t a m b → BijOn (Fintype.linearCombination ℝ (place t))
      (trianglesSpace (pathEdges (a :: (m ++ [b])))) (weightsOn ({a, b} : Finset W)) :=
    fun {a m b} hr => by
      have hn : (a :: (m ++ [b])).Nodup := List.Nodup.of_map π (h.nodupRun hr)
      refine bijOn_linearCombination_path hn (n := m.length + 1) (by omega) (by simp) ?_
        fun i hi => hp.place_run t a m b hr i hi
      intro e
      simp [e] at hn
  refine ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun y hy => ?_⟩
  · obtain ⟨σ, ⟨e, he, rfl⟩, hxσ⟩ := mem_iUnion₂.1 hx
    obtain ⟨a, m, b, hr, hem⟩ := exists_run (π := π) (P := P) he (h.head_mem t)
    obtain ⟨f, hf, hfe⟩ := h.sideRun hr
    refine mem_iUnion₂.2 ⟨_, ⟨f, hf, rfl⟩, ?_⟩
    have := (hseg hr).mapsTo (mem_iUnion₂.2 ⟨_, ⟨e, hem, rfl⟩, hxσ⟩)
    rcases Sym2.eq_iff.1 hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rwa [Finset.pair_comm]
  · let push := Fintype.linearCombination ℝ (fun u => (Pi.single (π u) 1 : G → ℝ))
    have hsupp : ∀ {x}, x ∈ trianglesSpace (pathEdges (closedList (l t))) → ∀ w, x w ≠ 0 →
        w ∈ l t := fun {x} hx w hw => by
      obtain ⟨σ, ⟨e, he, rfl⟩, hxσ⟩ := mem_iUnion₂.1 hx
      obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom he
      have hmem : ∀ {u}, u ∈ closedList (l t) → u ∈ l t := fun hu =>
        (List.mem_append.1 hu).elim id List.mem_of_mem_take
      by_contra hwl
      exact hw (hxσ.2.2 w (by simp; exact ⟨fun e => hwl (e ▸ hmem h1), fun e => hwl (e ▸ hmem h2)⟩))
    have hcomm : ∀ {x}, x ∈ trianglesSpace (pathEdges (closedList (l t))) →
        push (Fintype.linearCombination ℝ (place t) x) =
          Fintype.linearCombination ℝ pos (push x) := fun {x} hx => by
      simp only [push, Fintype.linearCombination_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : x w = 0
      · simp [hw]
      congr 1
      simpa [Fintype.linearCombination_apply] using h.push_place hp (hsupp hx w hw)
    have hgeo : ∀ {x}, x ∈ trianglesSpace (pathEdges (closedList (l t))) →
        push x ∈ trianglesSpace (geoSides π l) := fun {x} hx => by
      obtain ⟨σ, ⟨e, he, rfl⟩, hxσ⟩ := mem_iUnion₂.1 hx
      refine mem_iUnion₂.2 ⟨{π e.1, π e.2}, ⟨t, e.1, e.2, ⟨e, he, rfl⟩, rfl⟩, fun g => ?_, ?_,
        fun g hg => ?_⟩
      · simp only [push, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hxσ.1 u) (by split_ifs <;> norm_num)
      · simp only [push, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hxσ.2.1]
      · simp only [push, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ ({e.1, e.2} : Finset W)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hg
          rw [Pi.single_apply, if_neg, mul_zero]
          rintro rfl
          exact hg (hu.imp (congrArg π) (congrArg π))
        · rw [hxσ.2.2 u hu, zero_mul]
    have hpush : push x = push x' := h.injOn_pos hp (hgeo hx) (hgeo hx')
      (by rw [← hcomm hx, ← hcomm hx', hxx'])
    -- off `P` the weights are read below
    have hoff : ∀ w, π w ∉ P → x w = x' w := fun w hP => by
      by_cases hw : w ∈ l t
      · have read : ∀ {x}, x ∈ trianglesSpace (pathEdges (closedList (l t))) →
            push x (π w) = x w := fun {x} hx => by
          simp only [push, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
          rw [Finset.sum_eq_single w]
          · simp
          · intro u _ hu
            by_cases hxu : x u = 0
            · simp [hxu]
            · have : π w ≠ π u := fun e => hu (h.unique t w hw u (hsupp hx u hxu) e hP).symm
              simp [this]
          · simp
        rw [← read hx, ← read hx', hpush]
      · have z : ∀ {x}, x ∈ trianglesSpace (pathEdges (closedList (l t))) → x w = 0 :=
          fun {x} hx => by by_contra hne; exact hw (hsupp hx w hne)
        rw [z hx, z hx']
    have hfix : Fintype.linearCombination ℝ (place t) (x - x') = x - x' := by
      rw [Fintype.linearCombination_apply]
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single u]
      · by_cases hu : π u ∈ P
        · simp [hp.place_near t u (.inl hu)]
        · simp [hoff u hu]
      · intro w _ hwu
        by_cases hw : π w ∈ P
        · simp [hp.place_near t w (.inl hw), hwu.symm]
        · simp [hoff w hw]
      · simp
    rw [map_sub, hxx', sub_self] at hfix
    exact sub_eq_zero.1 hfix.symm
  · obtain ⟨σ, ⟨e, he, rfl⟩, hyσ⟩ := mem_iUnion₂.1 hy
    obtain ⟨m, hr⟩ := h.exists_run_of_corners he
    obtain ⟨x, hx, rfl⟩ := (hseg hr).surjOn hyσ
    refine ⟨x, ?_, rfl⟩
    obtain ⟨τ, ⟨p, hp', rfl⟩, hxτ⟩ := mem_iUnion₂.1 hx
    obtain ⟨A, B, e'⟩ := sidesFrom_split hp'
    obtain ⟨f, hf, hfp⟩ :=
      (hr.path.of_infix (B := [p.1, p.2]) ⟨A, B, by rw [e']; simp⟩).side (A := [])
    refine mem_iUnion₂.2 ⟨_, ⟨f, hf, rfl⟩, ?_⟩
    rcases Sym2.eq_iff.1 hfp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hxτ
    · exact hxτ
    · rwa [Finset.pair_comm]

end IsGluedLists

end LowDimensionalTopology.Tower.Bundle
