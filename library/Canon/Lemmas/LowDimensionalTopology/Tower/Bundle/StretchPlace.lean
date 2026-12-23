/-
The places of the members of glued lists on their stretches.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.SegmentMap
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Stretch

/-!
# Places along stretches

A run with points inside has no marked point and no image twice, and its images are known from
those of its ends.  So the points inside get places at equal steps between the ends, for each
list and for the images alike.  The corners of a list are its members over near points.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.IsPlacing`, `corners`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.IsGluedLists.exists_isPlacing`, `ends_map_eq`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {W G N : Type*} {π : W → G} {l : N → List W} {P : Set G}

open Classical in
/-- The members over near points. -/
def corners (π : W → G) (l : N → List W) (P : Set G) (t : N) : List W :=
  (l t).filter fun w => decide (π w ∈ nearSet π l P)

/-- Places on the ends of runs for the members and their images. -/
structure IsPlacing [DecidableEq W] [DecidableEq G] (π : W → G) (l : N → List W) (P : Set G)
    (pos : G → G → ℝ) (place : N → W → W → ℝ) : Prop where
  pos_near : ∀ g ∈ nearSet π l P, pos g = Pi.single g 1
  place_near : ∀ t w, π w ∈ nearSet π l P → place t w = Pi.single w 1
  pos_run : ∀ t a m b, IsRun π l P t a m b → ∀ (i : ℕ) (h : i < (a :: (m ++ [b])).length),
    pos (π (a :: (m ++ [b]))[i]) = endsWeight (π a) (π b) (i / (m.length + 1 : ℕ))
  place_run : ∀ t a m b, IsRun π l P t a m b → ∀ (i : ℕ) (h : i < (a :: (m ++ [b])).length),
    place t (a :: (m ++ [b]))[i] = endsWeight a b (i / (m.length + 1 : ℕ))

/-- The ends of a run with points inside are no marked points. -/
theorem IsRun.notMem_ends {t : N} {a b : W} {m : List W} (hr : IsRun π l P t a m b)
    (hm : m ≠ []) : π a ∉ P ∧ π b ∉ P := by
  have key : ∀ {a b : W} {m : List W}, IsRun π l P t a m b → m ≠ [] → π a ∉ P := by
    intro a b m hr hm hP
    obtain ⟨x, k, rfl⟩ := List.exists_cons_of_ne_nil hm
    refine hr.notMem x List.mem_cons_self (.inr ⟨t, x, a, ?_, rfl, hP⟩)
    rw [Sym2.eq_swap]
    exact IsPath.side (A := []) (by simpa using hr.path)
  exact ⟨key hr hm, key hr.reverse (by simpa using hm)⟩

namespace IsGluedLists

variable (h : IsGluedLists π l P)
include h

/-- A run with points inside has no image twice. -/
theorem nodup_map {t : N} {a b : W} {m : List W} (hr : IsRun π l P t a m b) (hm : m ≠ []) :
    ((a :: (m ++ [b])).map π).Nodup := by
  classical
  obtain ⟨hPa, hPb⟩ := hr.notMem_ends hm
  have hoff : ∀ x ∈ a :: (m ++ [b]), π x ∉ P := fun x hx => by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    exacts [hPa, fun hP => hr.notMem x hx (.inl hP), hPb]
  obtain ⟨z, r, hl⟩ := List.exists_cons_of_ne_nil (l := l t) (by
    intro h0; have := h.three_le t; simp [h0] at this)
  have hnd : (a :: (m ++ [b])).Nodup := by
    have hself : (a :: (m ++ [b])).filter (fun x => decide (x ≠ z)) = a :: (m ++ [b]) :=
      List.filter_eq_self.2 fun x hx => decide_eq_true fun e =>
        hoff x hx (e ▸ h.head_mem t z r hl)
    have hC : ((closedList (l t)).filter fun x => decide (x ≠ z)).Nodup := by
      rw [show closedList (l t) = z :: (r ++ [z]) by simp [closedList, hl]]
      have := (List.nodup_cons.1 (hl ▸ h.nodup t)).2
      simpa [List.filter_cons, List.filter_append] using this.filter _
    rw [← hself]
    rcases hr.path with hp | hp
    · exact hC.sublist (hp.filter _).sublist
    · exact (by rw [List.filter_reverse]; exact List.nodup_reverse.2 hC :
        ((closedList (l t)).reverse.filter fun x => decide (x ≠ z)).Nodup).sublist
          (hp.filter _).sublist
  exact hnd.map_on fun x hx y hy e =>
    h.unique t x (hr.path.mem hx) y (hr.path.mem hy) e (hoff x hx)

/-- A member off `P` lies inside a path. -/
theorem exists_path_through {t : N} {w : W} (hw : w ∈ l t) (hP : π w ∉ P) :
    ∃ u v, IsPath (l t) [u, w, v] := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hw
  rcases A with _ | ⟨c, A⟩
  · exact absurd (h.head_mem t w B hAB) hP
  obtain ⟨A', u, hu⟩ : ∃ A' u, c :: A = A' ++ [u] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil c A)).symm⟩
  obtain ⟨v, B', hv⟩ : ∃ v B', B ++ [c] = v :: B' := List.exists_cons_of_ne_nil (by simp)
  refine ⟨u, v, .inl ⟨A', B', ?_⟩⟩
  rw [show closedList (l t) = (c :: A) ++ w :: (B ++ [c]) by simp [closedList, hAB], hu, hv]
  simp

/-- **The images of a run are known from those of its ends.** -/
theorem ends_map_eq {t t' : N} {a b a' b' : W} {m m' : List W} (hr : IsRun π l P t a m b)
    (hr' : IsRun π l P t' a' m' b') (ha : π a' = π a) (hb : π b' = π b) :
    (a' :: (m' ++ [b'])).map π = (a :: (m ++ [b])).map π := by
  -- no short run joins the ends of a long one
  have hno : ∀ {t t' : N} {a b a' b' : W} {m' : List W}, IsRun π l P t a [] b →
      IsRun π l P t' a' m' b' → π a' = π a → π b' = π b → m' = [] := by
    intro t t' a b a' b' m' hr hr' ha hb
    by_contra hm
    obtain ⟨hPa, hPb⟩ := hr'.notMem_ends hm
    obtain ⟨x, k, rfl⟩ := List.exists_cons_of_ne_nil hm
    have hQb : π b' ∈ nearSet π l P := hr'.right_mem
    -- `a'` has a neighbour in `P` and one inside
    obtain ⟨t'', c, d, hcd, hc, hd⟩ := hr'.left_mem.resolve_left hPa
    obtain ⟨e, he, hed⟩ := h.complete t' t'' a' (hr'.path.mem (by simp)) hPa c d hcd hc
    obtain ⟨u, v, huv⟩ := h.exists_path_through (hr'.path.mem (by simp)) hPa
    have hsx : s(a', x) ∈ cyclicSides (l t') := IsPath.side (A := []) (by simpa using hr'.path)
    have hab : s(a, b) ∈ cyclicSides (l t) := IsPath.side (A := []) (by simpa using hr.path)
    obtain ⟨f, hf, hfb⟩ := h.complete t' t a' (hr'.path.mem (by simp)) hPa a b hab ha.symm
    have hfx : f ≠ x := fun e => hr'.notMem x List.mem_cons_self (by rw [← e, hfb, ← hb]; exact hQb)
    have hfe : f ≠ e := fun e' => hPb (by rw [hb, ← hfb, e', hed]; exact hd)
    have hex : e ≠ x := fun e' => hr'.notMem x List.mem_cons_self (.inl (by
      rw [← e', hed]; exact hd))
    have h1 := h.eq_or_eq_of_side (A := []) huv hPa hf
    have h2 := h.eq_or_eq_of_side (A := []) huv hPa he
    have h3 := h.eq_or_eq_of_side (A := []) huv hPa hsx
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      simp_all
  rcases m.eq_nil_or_concat with hm | hm
  · subst hm
    rw [hno hr hr' ha hb]
    simp [ha, hb]
  rcases m'.eq_nil_or_concat with hm' | hm'
  · subst hm'
    rw [hno hr' hr ha.symm hb.symm]
    simp [ha, hb]
  have hm₀ : m ≠ [] := by obtain ⟨_, _, rfl⟩ := hm; simp
  have hm₀' : m' ≠ [] := by obtain ⟨_, _, rfl⟩ := hm'; simp
  obtain ⟨x, k, rfl⟩ := List.exists_cons_of_ne_nil hm₀
  obtain ⟨x', k', rfl⟩ := List.exists_cons_of_ne_nil hm₀'
  obtain ⟨hPa, -⟩ := hr.notMem_ends hm₀
  obtain ⟨hPa', -⟩ := hr'.notMem_ends hm₀'
  have hwa : a ∈ l t := hr.path.mem (by simp)
  obtain ⟨t'', c, d, hcd, hc, hd⟩ := hr.left_mem.resolve_left hPa
  obtain ⟨e, he, hed⟩ := h.complete t t'' a hwa hPa c d hcd hc
  obtain ⟨u, v, huv⟩ := h.exists_path_through hwa hPa
  have hsx : s(a, x) ∈ cyclicSides (l t) := IsPath.side (A := []) (by simpa using hr.path)
  have hsx' : s(a', x') ∈ cyclicSides (l t') := IsPath.side (A := []) (by simpa using hr'.path)
  obtain ⟨f, hf, hfx⟩ := h.complete t t' a hwa hPa a' x' hsx' ha
  have hxe : x ≠ e := fun e' => hr.notMem x List.mem_cons_self (.inl (by rw [e', hed]; exact hd))
  have hfe : f ≠ e := fun e' =>
    hr'.notMem x' List.mem_cons_self (.inl (by rw [← hfx, e', hed]; exact hd))
  have h1 := h.eq_or_eq_of_side (A := []) huv hPa hf
  have h2 := h.eq_or_eq_of_side (A := []) huv hPa he
  have h3 := h.eq_or_eq_of_side (A := []) huv hPa hsx
  have hfx' : f = x := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      simp_all
  subst hfx'
  rcases h.mapRun_eq hr hr' List.mem_cons_self List.mem_cons_self hfx with e' | e'
  · exact e'
  · exfalso
    have hn := h.nodup_map hr hm₀
    have h0 := congrArg List.head? e'
    rw [List.head?_reverse, List.getLast?_map] at h0
    have hlast : (a :: (f :: k ++ [b])).getLast? = some b := by
      rw [show a :: (f :: k ++ [b]) = (a :: f :: k) ++ [b] by simp, List.getLast?_concat]
    rw [hlast] at h0
    simp only [List.map_cons, List.head?_cons, Option.map_some, Option.some.injEq] at h0
    rw [ha] at h0
    simp [h0] at hn

/-- **Places exist.** -/
theorem exists_isPlacing [DecidableEq W] [DecidableEq G] :
    ∃ pos place, IsPlacing π l P pos place := by
  classical
  let Cand : G → (G → ℝ) → Prop := fun g y => ∃ t a m b, IsRun π l P t a m b ∧
    ∃ (i : ℕ) (hi : i < (a :: (m ++ [b])).length), π (a :: (m ++ [b]))[i] = g ∧
      y = endsWeight (π a) (π b) (i / (m.length + 1 : ℕ))
  let pos : G → G → ℝ := fun g =>
    if g ∈ nearSet π l P then Pi.single g 1 else if hg : ∃ y, Cand g y then hg.choose else 0
  let place : N → W → W → ℝ := fun t w => if π w ∈ nearSet π l P then Pi.single w 1
    else fun u => if u ∈ l t then pos (π w) (π u) else 0
  -- the ends and the points inside
  have split : ∀ {t a m b}, IsRun π l P t a m b → ∀ (i : ℕ) (hi : i < (a :: (m ++ [b])).length),
      (i = 0 ∧ (a :: (m ++ [b]))[i] = a) ∨ (i = m.length + 1 ∧ (a :: (m ++ [b]))[i] = b) ∨
      ((a :: (m ++ [b]))[i] ∈ m ∧ π (a :: (m ++ [b]))[i] ∉ nearSet π l P) := by
    intro t a m b hr i hi
    rcases i with _ | i
    · exact .inl ⟨rfl, rfl⟩
    simp only [List.length_cons, List.length_append, List.length_nil] at hi
    rcases Nat.lt_or_ge i m.length with him | him
    · have : (a :: (m ++ [b]))[i + 1] ∈ m := by
        simp [List.getElem_append_left him]
      exact .inr (.inr ⟨this, hr.notMem _ this⟩)
    · obtain rfl : i = m.length := by omega
      exact .inr (.inl ⟨rfl, by simp⟩)
  have hpos : ∀ {t a m b}, IsRun π l P t a m b → ∀ (i : ℕ) (hi : i < (a :: (m ++ [b])).length),
      π (a :: (m ++ [b]))[i] ∉ nearSet π l P →
      pos (π (a :: (m ++ [b]))[i]) = endsWeight (π a) (π b) (i / (m.length + 1 : ℕ)) := by
    intro t a m b hr i hi hnot
    have hex : ∃ y, Cand (π (a :: (m ++ [b]))[i]) y := ⟨_, t, a, m, b, hr, i, hi, rfl, rfl⟩
    simp only [pos, if_neg hnot, dif_pos hex]
    obtain ⟨t', a', m', b', hr', i', hi', he, hy⟩ := hex.choose_spec
    rw [hy]
    have hin : (a :: (m ++ [b]))[i] ∈ m := by
      rcases split hr i hi with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd (by rw [e]; exact hr.left_mem) hnot
      · exact absurd (by rw [e]; exact hr.right_mem) hnot
      · exact e
    have hin' : (a' :: (m' ++ [b']))[i'] ∈ m' := by
      rcases split hr' i' hi' with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd (he ▸ e.symm ▸ hr'.left_mem) hnot
      · exact absurd (he ▸ e.symm ▸ hr'.right_mem) hnot
      · exact e
    have hn := h.nodup_map hr (List.ne_nil_of_mem hin)
    rcases h.mapRun_eq hr hr' hin hin' he.symm with e | e
    · have hl : m'.length = m.length := by simpa using congrArg List.length e
      have hii : i' = i := (List.Nodup.getElem_inj_iff hn (hi := by simpa [← hl] using hi')
        (hj := by simpa using hi)).1 (by
          simp only [List.getElem_map]
          rw [← he]
          have := List.getElem_of_eq e (i := i') (by simpa using hi')
          simpa only [List.getElem_map] using this.symm)
      have e0 := List.getElem_of_eq e (i := 0) (by simp)
      have e1 := congrArg List.getLast? e
      rw [show a' :: (m' ++ [b']) = (a' :: m') ++ [b'] by simp,
        show a :: (m ++ [b]) = (a :: m) ++ [b] by simp] at e1
      simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_concat,
        Option.some.injEq] at e1
      simp only [List.getElem_map, List.getElem_cons_zero] at e0
      rw [hl, hii, e0, e1]
    · have hl : m'.length = m.length := by simpa using congrArg List.length e
      have hlen : (a :: (m ++ [b])).length = m.length + 2 := by simp
      have hi'2 : i' < m.length + 2 := by simp [hl] at hi'; omega
      have e2 := List.getElem_of_eq e (i := i') (by simpa using hi')
      simp only [List.getElem_map, List.getElem_reverse, List.length_map, hlen] at e2
      have hii : m.length + 2 - 1 - i' = i := (List.Nodup.getElem_inj_iff hn
        (hi := by simp) (hj := by simpa using hi)).1 (by
          simp only [List.getElem_map]
          exact e2.symm.trans he)
      have e0 := List.getElem_of_eq e (i := 0) (by simp)
      have e1 := congrArg List.getLast? e
      rw [List.getLast?_reverse, List.head?_map, List.getLast?_map,
        show a' :: (m' ++ [b']) = (a' :: m') ++ [b'] by simp, List.getLast?_concat] at e1
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at e1
      simp only [List.getElem_map, List.getElem_cons_zero, List.getElem_reverse,
        List.length_map, hlen] at e0
      have e0' : π a' = π b := by simpa using e0
      rw [hl, e0', e1, ← endsWeight_swap (π a) (π b)]
      congr 1
      have : (i : ℝ) + i' = (m.length + 1 : ℕ) := by exact_mod_cast (by omega : i + i' = _)
      field_simp
      linarith
  have hplace : ∀ {t a m b}, IsRun π l P t a m b → ∀ (i : ℕ) (hi : i < (a :: (m ++ [b])).length),
      π (a :: (m ++ [b]))[i] ∉ nearSet π l P →
      place t (a :: (m ++ [b]))[i] = endsWeight a b (i / (m.length + 1 : ℕ)) := by
    intro t a m b hr i hi hnot
    simp only [place, if_neg hnot, hpos hr i hi hnot]
    have hin : (a :: (m ++ [b]))[i] ∈ m := by
      rcases split hr i hi with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd (by rw [e]; exact hr.left_mem) hnot
      · exact absurd (by rw [e]; exact hr.right_mem) hnot
      · exact e
    have hm : m ≠ [] := List.ne_nil_of_mem hin
    obtain ⟨hPa, hPb⟩ := hr.notMem_ends hm
    have hwa : a ∈ l t := hr.path.mem (by simp)
    have hwb : b ∈ l t := hr.path.mem (by simp)
    funext u
    by_cases hu : u ∈ l t
    · have ea : π u = π a ↔ u = a :=
        ⟨fun e => (h.unique t a hwa u hu e.symm hPa).symm, fun e => by rw [e]⟩
      have eb : π u = π b ↔ u = b :=
        ⟨fun e => (h.unique t b hwb u hu e.symm hPb).symm, fun e => by rw [e]⟩
      simp [hu, endsWeight, Pi.single_apply, ea, eb]
    · have hua : u ≠ a := fun e => hu (e ▸ hwa)
      have hub : u ≠ b := fun e => hu (e ▸ hwb)
      simp [hu, endsWeight, hua, hub]
  refine ⟨pos, place, fun g hg => if_pos hg, fun t w hw => if_pos hw,
    fun t a m b hr i hi => ?_, fun t a m b hr i hi => ?_⟩
  · rcases split hr i hi with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩
    · rw [e]; simp [pos, hr.left_mem]
    · rw [e, div_self (by positivity)]; simp [pos, hr.right_mem]
    · exact hpos hr i hi e
  · rcases split hr i hi with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩
    · rw [e]; simp [place, hr.left_mem]
    · rw [e, div_self (by positivity)]; simp [place, hr.right_mem]
    · exact hplace hr i hi e

end IsGluedLists

end LowDimensionalTopology.Tower.Bundle
