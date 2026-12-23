/-
Reading the triangle move off a local change of a tangle.
-/
import Canon.Lemmas.Tangle.PresentsEnds
import Canon.Lemmas.Tangle.PresentsUnique
import Canon.Lemmas.Tangle.TriangleLoops
import Canon.Lemmas.Tangle.TrianglePerm
import Canon.Lemmas.Tangle.TriangleSides
import Canon.Lemmas.Tangle.WindowOrder

/-!
# The codes of the two sides of a triangle

Let the tangles `T` and `T'` be the two sides of a triangle of three strands
(`TangleB.IsTriangleChange`).  An oriented code of `T` and an oriented code of `T'` then differ
by the move of a strand across a crossing (`TangleB.RawPD.FlipsOrientedTriangle`).

The code `D` of `T` has the triangle as a face, with corners `P`, `Q`, `S`
(`TangleB.IsTriangleChange.exists_isTriangleCorners`).  The proof shows that the code
`D.flipTriangle P Q S` is a code of `T'`: its darts are placed on `T'` as those of `D` are placed
on `T`, except that a dart at the crossing of two windows is placed at the crossing of the same
two windows in `T'`.  Two codes of one tangle differ by a relabelling
(`TangleB.RawPD.Presents.isoCarrying`), which gives the move.
-/

open Set

namespace TangleB

variable {a b k l : ℕ} {T T' : TangleB k l} {x : Fin 3 → Fin k ⊕ Fin l} {lo hi : Fin 3 → ℝ}
  {p p' : Fin 3 → Fin 3 → ℝ} {D : RawPD a b} {o : D.Orientation} {comp : D.Dart → Fin k ⊕ Fin l}
  {par : D.Dart → ℝ}

open RawPD

/-! ### Parameters in the unit interval -/

/-- The parameter in `[0, 1]` of the point of parameter `t` of the component `y`: the parameter
itself on an arc, its fractional part on a closed component. -/
noncomputable def unitParam (y : Fin k ⊕ Fin l) (t : ℝ) : ℝ :=
  Sum.elim (fun _ => t) (fun _ => Int.fract t) y

/-- The parameter in the unit interval differs from the given one by an integer, which is zero
on an arc. -/
theorem exists_unitParam_eq (y : Fin k ⊕ Fin l) (t : ℝ) :
    ∃ n : ℤ, (y.isLeft → n = 0) ∧ unitParam y t = t + n := by
  rcases y with i | c
  · exact ⟨0, fun _ => rfl, by simp [unitParam]⟩
  · refine ⟨-⌊t⌋, by simp, ?_⟩
    show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ)
    rw [← Int.self_sub_floor]
    push_cast
    ring

/-- The parameter in the unit interval gives the same point. -/
theorem sameParam_unitParam (y : Fin k ⊕ Fin l) (t : ℝ) : SameParam y (unitParam y t) t := by
  rcases y with i | c
  · rfl
  · exact ⟨-⌊t⌋, by
      show Int.fract t - t = ((-⌊t⌋ : ℤ) : ℝ)
      rw [← Int.self_sub_floor]
      push_cast
      ring⟩

/-- The parameter in the unit interval of a parameter of the component lies in `[0, 1]`. -/
theorem unitParam_mem_Icc {y : Fin k ⊕ Fin l} {t : ℝ} (ht : t ∈ familyDomain y) :
    unitParam y t ∈ Icc (0 : ℝ) 1 := by
  rcases y with i | c
  · exact ht
  · exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Two parameters give the same point of a component exactly when they differ by an integer,
which is zero on an arc. -/
theorem sameParam_iff_exists_int {y : Fin k ⊕ Fin l} {s t : ℝ} :
    SameParam y s t ↔ ∃ n : ℤ, (y.isLeft → n = 0) ∧ s = t + n := by
  rcases y with i | c
  · constructor
    · intro h
      have h' : s = t := h
      exact ⟨0, fun _ => rfl, by simp [h']⟩
    · rintro ⟨n, hn, h⟩
      rw [hn rfl] at h
      show s = t
      simpa using h
  · constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by simp, by linarith⟩
    · rintro ⟨n, -, h⟩
      exact ⟨n, by linarith⟩

/-- Being outside the open windows depends only on the point of the component. -/
theorem not_inWindow_of_sameParam {y : Fin k ⊕ Fin l} {τ τ' : ℝ}
    (h : ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ) (hs : SameParam y τ' τ) :
    ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ' := by
  rintro j hj ⟨σ, hσ, hsp⟩
  obtain ⟨n, hn, e⟩ := sameParam_iff_exists_int.1 hsp
  obtain ⟨n', hn', e'⟩ := sameParam_iff_exists_int.1 hs
  exact h j hj ⟨σ, hσ, sameParam_iff_exists_int.2
    ⟨n + n', fun hl => by rw [hn hl, hn' hl, add_zero], by rw [e, e']; push_cast; ring⟩⟩

namespace IsTriangleChange

/-! ### The darts at the crossings of the windows and the other darts -/

/-- A dart which does not sit at a crossing of two windows sits off the open windows. -/
theorem not_inWindow_of_markPoint_ne (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {d : D.Dart}
    (hd : ∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) :
    ∀ j, x j = comp d → ¬ InWindow (comp d) (lo j) (hi j) (par d) := by
  rintro j hj ⟨σ, hσ, hsp⟩
  have hpt : markPoint T comp par d = T.curve (x j) σ := by
    unfold markPoint
    rw [hj]
    exact (T.curve_eq_of_sameParam hsp).symm
  rcases d with c | e
  · obtain ⟨u, hju, rfl⟩ := h.eq_of_proj_mem_crossings (Ioo_subset_Icc_self hσ)
      (by rw [← hpt]; exact hm.proj_markPoint_mem_crossings c)
    exact hd j u hju hpt
  · obtain ⟨⟨i, s⟩, hce, hpe, -, -, -⟩ := hm.exists_endPoint e
    rw [hce] at hj hsp
    have hσ' : σ = par (Sum.inr e) := hsp
    have hmem := h.base.mem j
    rw [hj] at hmem
    have hmem' : 0 < lo j ∧ hi j < 1 := hmem
    rw [hσ', hpe] at hσ
    rcases hσ with ⟨h1, h2⟩
    cases s
    · simp only [Bool.false_eq_true, if_false] at h1
      linarith
    · simp only [if_true] at h2
      linarith

/-- If the end `0` of a crossing sits at the crossing of two windows, the end `1` sits there on
the other window. -/
theorem markPoint_one_eq (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    {c : D.Crossing} {w u : Fin 3} (hwu : w ≠ u)
    (hc : markPoint T comp par (Sum.inl (c, 0)) = T.curve (x w) (p w u)) :
    markPoint T comp par (Sum.inl (c, 1)) = T.curve (x u) (p u w) :=
  hm.markPoint_rot_eq_of_proj_eq (x := (c, 0)) h.base.generic (h.curve_mem_carrier hwu.symm)
    (by rw [hc]; exact (h.curve_ne hwu).symm) (by rw [hc]; exact (h.proj_eq w u hwu).symm)

/-- If the end `0` of a crossing does not sit at a crossing of two windows, neither does the end
`1`. -/
theorem markPoint_one_ne (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    {c : D.Crossing}
    (hc : ∀ w u, w ≠ u → markPoint T comp par (Sum.inl (c, 0)) ≠ T.curve (x w) (p w u)) :
    ∀ w u, w ≠ u → markPoint T comp par (Sum.inl (c, 1)) ≠ T.curve (x w) (p w u) := by
  intro w u hwu h1
  obtain ⟨hne, hproj⟩ := hm.markPoint_zero_one c
  rcases h.base.generic.2.2 _ (hm.markPoint_mem_carrier (Sum.inl (c, 0))) _
    (h.curve_mem_carrier hwu) _ (h.curve_mem_carrier hwu.symm) (hproj.trans (by rw [h1]))
    (h.proj_eq w u hwu) with h2 | h2 | h2
  · exact hne (h2.trans h1.symm)
  · exact h.curve_ne hwu h2
  · exact hc u w hwu.symm h2

/-- Every end of the crossing of a dart which sits at the crossing of two windows sits there, on
one of the two windows. -/
theorem markPoint_eq_or_of_fst_eq (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {d e : D.Crossing × ZMod 4} {w u : Fin 3} (hwu : w ≠ u)
    (hd : markPoint T comp par (Sum.inl d) = T.curve (x w) (p w u)) (he : e.1 = d.1) :
    markPoint T comp par (Sum.inl e) = T.curve (x w) (p w u) ∨
      markPoint T comp par (Sum.inl e) = T.curve (x u) (p u w) := by
  have hproj : proj (markPoint T comp par (Sum.inl e)) = proj (T.curve (x w) (p w u)) := by
    rw [hm.proj_markPoint_eq e, he, ← hm.proj_markPoint_eq d, hd]
  rcases h.base.generic.2.2 _ (hm.markPoint_mem_carrier (Sum.inl e)) _
    (h.curve_mem_carrier hwu) _ (h.curve_mem_carrier hwu.symm) hproj
    (h.proj_eq w u hwu) with h2 | h2 | h2
  · exact Or.inl h2
  · exact absurd h2 (h.curve_ne hwu)
  · exact Or.inr h2

/-- A dart which sits at the crossing of two windows lies on the component of the window. -/
theorem comp_eq_of_markPoint_eq (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {d : D.Dart} {w u : Fin 3} (hwu : w ≠ u)
    (hd : markPoint T comp par d = T.curve (x w) (p w u)) : comp d = x w :=
  (T.curve_eq_imp (hm.par_mem_familyDomain d) (h.mem_familyDomain hwu) hd).1

/-- A dart which sits at the crossing of two windows has the parameter of the crossing. -/
theorem sameParam_of_markPoint_eq (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {d : D.Dart} {w u : Fin 3} (hwu : w ≠ u)
    (hd : markPoint T comp par d = T.curve (x w) (p w u)) : SameParam (x w) (par d) (p w u) := by
  have h1 := (T.curve_eq_imp (hm.par_mem_familyDomain d) (h.mem_familyDomain hwu) hd).2
  rwa [h.comp_eq_of_markPoint_eq hm hwu hd] at h1

/-- The velocity of the tangle at a dart which sits at the crossing of two windows. -/
theorem deriv_eq_of_markPoint_eq (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {d : D.Dart} {w u : Fin 3} (hwu : w ≠ u)
    (hd : markPoint T comp par d = T.curve (x w) (p w u)) :
    deriv (T.curve (comp d)) (par d) = deriv (T.curve (x w)) (p w u) := by
  rw [h.comp_eq_of_markPoint_eq hm hwu hd]
  exact T.deriv_curve_eq_of_sameParam (h.sameParam_of_markPoint_eq hm hwu hd)

/-- The crossing of two windows does not lie under or over a point off the open windows. -/
theorem proj_curve_ne_of_not_inWindow (h : IsTriangleChange T T' x lo hi p p') {w u : Fin 3}
    (hwu : w ≠ u) {y : Fin k ⊕ Fin l} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hoff : ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ) :
    proj (T.curve (x w) (p w u)) ≠ proj (T.curve y τ) := by
  refine h.base.separated w (p w u) (Ioo_subset_Icc_self (h.mem w u hwu)) y τ hτ hoff ?_
  intro heq
  obtain ⟨hxy, hs⟩ := T.curve_eq_imp (h.mem_familyDomain hwu) hτ heq
  subst hxy
  exact hoff w rfl ⟨p w u, h.mem w u hwu, hs⟩

end IsTriangleChange

/-! ### The order of the passages along a component -/

/-- Two different windows leave a third one. -/
theorem fin_three_exists_third : ∀ w u : Fin 3, w ≠ u → ∃ v, w ≠ v ∧ u ≠ v := by
  decide

/-- The two windows other than a given one. -/
theorem fin_three_add : ∀ w : Fin 3, w ≠ w + 1 ∧ w ≠ w + 2 ∧ w + 1 ≠ w + 2 := by
  decide

/-- A window other than a given one is one of the two others. -/
theorem fin_three_eq_add : ∀ w u : Fin 3, w ≠ u → u = w + 1 ∨ u = w + 2 := by
  decide

/-- The two windows other than a given one, in one of their two orders. -/
theorem fin_three_pair : ∀ w u v : Fin 3, w ≠ u → w ≠ v → u ≠ v →
    (u = w + 1 ∧ v = w + 2) ∨ (u = w + 2 ∧ v = w + 1) := by
  decide

/-- The third window is determined by the other two. -/
theorem fin_three_third_unique : ∀ w u v v' : Fin 3, w ≠ u → w ≠ v → u ≠ v → w ≠ v' → u ≠ v' →
    v = v' := by
  decide

/-- The parameter of the first crossing on a window, for the lift of the window of the component
shifted by an integer. -/
noncomputable def firstMark (p : Fin 3 → Fin 3 → ℝ) (q : Fin 3 × ℤ) : ℝ :=
  min (p q.1 (q.1 + 1)) (p q.1 (q.1 + 2)) + q.2

/-- The parameter of the second crossing on a window, for the lift of the window shifted by an
integer. -/
noncomputable def secondMark (p : Fin 3 → Fin 3 → ℝ) (q : Fin 3 × ℤ) : ℝ :=
  max (p q.1 (q.1 + 1)) (p q.1 (q.1 + 2)) + q.2

/-- The parameter `t'` of the component `y` of the second tangle of a triangle change is the
partner of the parameter `t` of the first: the parameter itself off the open windows, and the
crossing of the same rank on the window in the second tangle for a crossing on a window in the
first.  The windows of a closed component are taken with all their shifts by integers. -/
def FlipPartner (x : Fin 3 → Fin k ⊕ Fin l) (lo hi : Fin 3 → ℝ) (p p' : Fin 3 → Fin 3 → ℝ)
    (y : Fin k ⊕ Fin l) (t t' : ℝ) : Prop :=
  WindowOrder.Partner (ι := {q : Fin 3 × ℤ // x q.1 = y ∧ (y.isLeft → q.2 = 0)})
    (fun q => lo q.1.1 + q.1.2) (fun q => hi q.1.1 + q.1.2) (fun q => firstMark p q.1)
    (fun q => secondMark p q.1) (fun q => firstMark p' q.1) (fun q => secondMark p' q.1) t t'

/-- A parameter off the open windows is its own partner. -/
theorem flipPartner_of_not_inWindow {y : Fin k ⊕ Fin l} {t : ℝ}
    (hoff : ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) t) : FlipPartner x lo hi p p' y t t := by
  refine Or.inl ⟨?_, rfl⟩
  rintro ⟨⟨w, n⟩, hw, hn⟩ ht
  refine hoff w hw ⟨t - n, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  exact sameParam_iff_exists_int.2 ⟨-n, fun hl => neg_eq_zero.2 (hn hl), by push_cast; ring⟩

namespace IsTriangleChange

/-- The crossing of a window with a second window in the first tangle has as partner its crossing
with the third window in the second tangle. -/
theorem flipPartner_corner (h : IsTriangleChange T T' x lo hi p p') {w u v : Fin 3} (hwu : w ≠ u)
    (hwv : w ≠ v) (huv : u ≠ v) {n : ℤ} (hn : (x w).isLeft → n = 0) :
    FlipPartner x lo hi p p' (x w) (p w u + n) (p' w v + n) := by
  have e1 : ∀ r : Fin 3 → Fin 3 → ℝ, firstMark r (w, n) = min (r w u) (r w v) + n := by
    intro r
    rcases fin_three_pair w u v hwu hwv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · show min (r w (w + 1)) (r w (w + 2)) + n = _
      rw [min_comm]
  have e2 : ∀ r : Fin 3 → Fin 3 → ℝ, secondMark r (w, n) = max (r w u) (r w v) + n := by
    intro r
    rcases fin_three_pair w u v hwu hwv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · show max (r w (w + 1)) (r w (w + 2)) + n = _
      rw [max_comm]
  refine Or.inr ⟨⟨(w, n), rfl, hn⟩, ?_⟩
  show (p w u + n = firstMark p (w, n) ∧ p' w v + n = firstMark p' (w, n)) ∨
    (p w u + n = secondMark p (w, n) ∧ p' w v + n = secondMark p' (w, n))
  rw [e1, e1, e2, e2]
  rcases lt_or_gt_of_ne (h.param_ne hwu hwv huv) with h1 | h1
  · have h2 := (h.flip w u v hwu hwv huv).1 h1
    exact Or.inl ⟨by rw [min_eq_left h1.le], by rw [min_eq_right h2.le]⟩
  · have h2 := (h.flip w v u hwv hwu huv.symm).1 h1
    exact Or.inr ⟨by rw [max_eq_left h1.le], by rw [max_eq_right h2.le]⟩

/-- **Partners keep the gaps between consecutive crossings.**  If the component `y` of the first
tangle passes over no crossing strictly between the parameters `t₀ < t₁`, then the partners of
`t₀` and `t₁` are in the same order and the component `y` of the second tangle passes over no
crossing strictly between them. -/
theorem lt_and_forall_notMem_of_flipPartner (h : IsTriangleChange T T' x lo hi p p')
    {y : Fin k ⊕ Fin l} {t₀ t₁ t₀' t₁' : ℝ} (hp₀ : FlipPartner x lo hi p p' y t₀ t₀')
    (hp₁ : FlipPartner x lo hi p p' y t₁ t₁') (hlt : t₀ < t₁)
    (hfree : ∀ u ∈ Ioo t₀ t₁, proj (T.curve y u) ∉ T.crossings) :
    t₀' < t₁' ∧ ∀ u ∈ Ioo t₀' t₁', u ∈ familyDomain y → proj (T'.curve y u) ∉ T'.crossings := by
  have hs := h.symm
  suffices H : t₀' < t₁' ∧ ∀ u ∈ Ioo t₀' t₁',
      u ∉ {u | u ∈ familyDomain y ∧ proj (T'.curve y u) ∈ T'.crossings} from
    ⟨H.1, fun u hu hdom hcr => H.2 u hu ⟨hdom, hcr⟩⟩
  refine WindowOrder.lt_and_forall_notMem
    (C := {u | u ∈ familyDomain y ∧ proj (T.curve y u) ∈ T.crossings})
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp₀ hp₁ hlt (fun u hu hC => hfree u hu hC.2)
  · -- the lifts of the windows are disjoint
    rintro ⟨⟨w, n⟩, hw, hn⟩ ⟨⟨w', n'⟩, hw', hn'⟩ hne
    show hi w + n < lo w' + n' ∨ hi w' + n' < lo w + n
    by_cases hww : w = w'
    · subst hww
      have hnn : n ≠ n' := by
        rintro rfl
        exact hne rfl
      have hlt1 : hi w - lo w < 1 := by
        have hmem := h.base.mem w
        rw [hw] at hmem
        rcases y with i | c
        · exact absurd ((hn rfl).trans (hn' rfl).symm) hnn
        · exact hmem
      rcases lt_or_gt_of_ne hnn with h1 | h1
      · have h2 : ((n + 1 : ℤ) : ℝ) ≤ n' := by exact_mod_cast Int.add_one_le_iff.2 h1
        push_cast at h2
        exact Or.inl (by linarith)
      · have h2 : ((n' + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_iff.2 h1
        push_cast at h2
        exact Or.inr (by linarith)
    · by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      have hl := (h.base.lt w).le
      have hl' := (h.base.lt w').le
      refine h.base.disjoint w w' hww (hw.trans hw'.symm)
        (max (lo w + n) (lo w' + n') - n) ⟨by linarith [le_max_left (lo w + n) (lo w' + n')],
          by linarith [max_le (by linarith : lo w + n ≤ hi w + n) hcon.1]⟩
        (max (lo w + n) (lo w' + n') - n') ⟨by linarith [le_max_right (lo w + n) (lo w' + n')],
          by linarith [max_le hcon.2 (by linarith : lo w' + n' ≤ hi w' + n')]⟩ ?_
      refine sameParam_iff_exists_int.2 ⟨n' - n, fun hleft => ?_, by push_cast; ring⟩
      rw [hw] at hleft
      have e1 : n = 0 := hn hleft
      have e2 : n' = 0 := hn' hleft
      rw [e1, e2, sub_zero]
  · rintro ⟨⟨w, n⟩, hw, hn⟩
    have hw3 := fin_three_add w
    show lo w + n < min (p w (w + 1)) (p w (w + 2)) + n
    linarith [lt_min (h.mem w _ hw3.1).1 (h.mem w _ hw3.2.1).1]
  · rintro ⟨⟨w, n⟩, hw, hn⟩
    have hw3 := fin_three_add w
    show min (p w (w + 1)) (p w (w + 2)) + n < max (p w (w + 1)) (p w (w + 2)) + n
    linarith [min_lt_max.2 (h.param_ne hw3.1 hw3.2.1 hw3.2.2)]
  · rintro ⟨⟨w, n⟩, hw, hn⟩
    have hw3 := fin_three_add w
    show max (p w (w + 1)) (p w (w + 2)) + n < hi w + n
    linarith [max_lt (h.mem w _ hw3.1).2 (h.mem w _ hw3.2.1).2]
  · rintro ⟨⟨w, n⟩, hw, hn⟩
    have hw3 := fin_three_add w
    show lo w + n < min (p' w (w + 1)) (p' w (w + 2)) + n
    linarith [lt_min (h.mem' w _ hw3.1).1 (h.mem' w _ hw3.2.1).1]
  · rintro ⟨⟨w, n⟩, hw, hn⟩
    have hw3 := fin_three_add w
    show min (p' w (w + 1)) (p' w (w + 2)) + n < max (p' w (w + 1)) (p' w (w + 2)) + n
    linarith [min_lt_max.2 (hs.param_ne hw3.1 hw3.2.1 hw3.2.2)]
  · rintro ⟨⟨w, n⟩, hw, hn⟩
    have hw3 := fin_three_add w
    show max (p' w (w + 1)) (p' w (w + 2)) + n < hi w + n
    linarith [max_lt (h.mem' w _ hw3.1).2 (h.mem' w _ hw3.2.1).2]
  · -- the first crossing on a window is a passage through a crossing
    rintro ⟨⟨w, n⟩, rfl, hn⟩
    have hw3 := fin_three_add w
    have key : ∀ u, w ≠ u → p w u + n ∈
        {u | u ∈ familyDomain (x w) ∧ proj (T.curve (x w) u) ∈ T.crossings} := fun u hwu =>
      ⟨add_intCast_mem_familyDomain (h.mem_familyDomain hwu) hn, by
        rw [T.curve_add_intCast _ _ hn]
        exact h.proj_curve_mem_crossings hwu⟩
    show min (p w (w + 1)) (p w (w + 2)) + n ∈ _
    rcases min_choice (p w (w + 1)) (p w (w + 2)) with e | e
    · rw [e]
      exact key _ hw3.1
    · rw [e]
      exact key _ hw3.2.1
  · -- the second crossing on a window is a passage through a crossing
    rintro ⟨⟨w, n⟩, rfl, hn⟩
    have hw3 := fin_three_add w
    have key : ∀ u, w ≠ u → p w u + n ∈
        {u | u ∈ familyDomain (x w) ∧ proj (T.curve (x w) u) ∈ T.crossings} := fun u hwu =>
      ⟨add_intCast_mem_familyDomain (h.mem_familyDomain hwu) hn, by
        rw [T.curve_add_intCast _ _ hn]
        exact h.proj_curve_mem_crossings hwu⟩
    show max (p w (w + 1)) (p w (w + 2)) + n ∈ _
    rcases max_choice (p w (w + 1)) (p w (w + 2)) with e | e
    · rw [e]
      exact key _ hw3.1
    · rw [e]
      exact key _ hw3.2.1
  · -- off the open windows the passages through crossings are the same
    rintro u hu ⟨hdom, hcr⟩
    refine ⟨hdom, h.base.symm.proj_mem_crossings_of_not_inWindow hdom ?_ hcr⟩
    rintro j hj ⟨σ, hσ, hsp⟩
    obtain ⟨m, hm0, e⟩ := sameParam_iff_exists_int.1 hsp
    refine hu ⟨(j, -m), hj, fun hl => by simp [hm0 hl]⟩ ?_
    show u ∈ Ioo (lo j + ((-m : ℤ) : ℝ)) (hi j + ((-m : ℤ) : ℝ))
    push_cast
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  · -- inside a window the passages through crossings are its two crossings
    rintro ⟨⟨w, n⟩, rfl, hn⟩ u hu ⟨-, hcr⟩
    have hu' : u ∈ Ioo (lo w + n) (hi w + n) := hu
    have hcr' : proj (T'.curve (x w) (u - n)) ∈ T'.crossings := by
      rw [← T'.curve_add_intCast (x w) (u - n) hn, sub_add_cancel]
      exact hcr
    obtain ⟨u₁, hwu₁, e⟩ := hs.eq_of_proj_mem_crossings (t := u - n)
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ hcr'
    have e' : u = p' w u₁ + n := by linarith
    show u = min (p' w (w + 1)) (p' w (w + 2)) + n ∨ u = max (p' w (w + 1)) (p' w (w + 2)) + n
    rcases fin_three_eq_add w u₁ hwu₁ with rfl | rfl
    · rcases le_total (p' w (w + 1)) (p' w (w + 2)) with h1 | h1
      · exact Or.inl (by rw [min_eq_left h1]; exact e')
      · exact Or.inr (by rw [max_eq_left h1]; exact e')
    · rcases le_total (p' w (w + 1)) (p' w (w + 2)) with h1 | h1
      · exact Or.inr (by rw [max_eq_right h1]; exact e')
      · exact Or.inl (by rw [min_eq_right h1]; exact e')

end IsTriangleChange

/-! ### The darts of the code on the second tangle -/

/-- The parameters `par''` place the darts of a code of the first tangle `T` of a triangle
change on the second tangle: a dart at the crossing of the windows `w` and `u`, on the window
`w`, is placed at the crossing of the same two windows in the second tangle, at its parameter in
`[0, 1]`, and every other dart keeps its parameter. -/
structure IsFlipPlacement (T : TangleB k l) (x : Fin 3 → Fin k ⊕ Fin l)
    (p p' : Fin 3 → Fin 3 → ℝ) (comp : D.Dart → Fin k ⊕ Fin l) (par par'' : D.Dart → ℝ) :
    Prop where
  /-- A dart at the crossing of two windows moves to their crossing in the second tangle. -/
  corner : ∀ w u, w ≠ u → ∀ d : D.Dart, markPoint T comp par d = T.curve (x w) (p w u) →
    par'' d = unitParam (x w) (p' w u)
  /-- The other darts keep their parameters. -/
  other : ∀ d : D.Dart, (∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) →
    par'' d = par d

namespace IsFlipPlacement

variable {par'' : D.Dart → ℝ}

/-- The new point of a dart at the crossing of two windows. -/
theorem curve_corner (hf : IsFlipPlacement T x p p' comp par par'')
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par) {d : D.Dart}
    {w u : Fin 3} (hwu : w ≠ u) (hd : markPoint T comp par d = T.curve (x w) (p w u)) :
    T'.curve (comp d) (par'' d) = T'.curve (x w) (p' w u) := by
  rw [h.comp_eq_of_markPoint_eq hm hwu hd, hf.corner w u hwu d hd]
  exact T'.curve_eq_of_sameParam (sameParam_unitParam _ _)

/-- The new velocity of a dart at the crossing of two windows. -/
theorem deriv_corner (hf : IsFlipPlacement T x p p' comp par par'')
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par) {d : D.Dart}
    {w u : Fin 3} (hwu : w ≠ u) (hd : markPoint T comp par d = T.curve (x w) (p w u)) :
    deriv (T'.curve (comp d)) (par'' d) = deriv (T'.curve (x w)) (p' w u) := by
  rw [h.comp_eq_of_markPoint_eq hm hwu hd, hf.corner w u hwu d hd]
  exact T'.deriv_curve_eq_of_sameParam (sameParam_unitParam _ _)

/-- The other darts keep their points. -/
theorem curve_other (hf : IsFlipPlacement T x p p' comp par par'')
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par) {d : D.Dart}
    (hd : ∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) :
    T'.curve (comp d) (par'' d) = markPoint T comp par d := by
  rw [hf.other d hd]
  exact h.base.curve_eq _ _ (hm.par_mem_familyDomain d) (h.not_inWindow_of_markPoint_ne hm hd)

/-- The other darts at crossings keep their velocities. -/
theorem deriv_other (hf : IsFlipPlacement T x p p' comp par par'')
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    {c : D.Crossing × ZMod 4}
    (hd : ∀ w u, w ≠ u → markPoint T comp par (Sum.inl c) ≠ T.curve (x w) (p w u)) :
    deriv (T'.curve (comp (Sum.inl c))) (par'' (Sum.inl c)) =
      deriv (T.curve (comp (Sum.inl c))) (par (Sum.inl c)) := by
  rw [hf.other _ hd]
  have hoff := h.not_inWindow_of_markPoint_ne hm hd
  have hcr : proj (T.curve (comp (Sum.inl c)) (par (Sum.inl c))) ∈ T.crossings :=
    hm.proj_markPoint_mem_crossings c
  refine h.base.deriv_curve_eq ?_ ?_
  · intro i hi
    rw [hi] at hcr
    exact T.mem_Ioo_of_proj_arc_mem_crossings (hm.2.1 (Sum.inl c)) hcr
  · intro j hj σ hσ
    exact h.base.not_sameParam_of_proj_mem_crossings (hm.par_mem_familyDomain _) hoff hcr hj hσ

/-- **The flipped code on the second tangle.**  The code of the first tangle with the triangle
flipped, its darts being placed on the second tangle by `par''`, is a marking of the second
tangle as soon as its arcs are the arcs of the second tangle. -/
theorem isMarking_flipTriangle (hf : IsFlipPlacement T x p p' comp par par'')
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    {P Q S : D.Crossing × ZMod 4} (h₁ : D.edge (Sum.inl (D.rot P)) = Sum.inl Q)
    (h₂ : D.edge (Sum.inl (D.rot Q)) = Sum.inl S) (h₃ : D.edge (Sum.inl (D.rot S)) = Sum.inl P)
    (hedge : ∀ d : D.Dart, o.out d = true → ∃ δ > 0,
      comp ((D.flipTriangle P Q S).edge d) = comp d ∧
      SameParam (comp d) (par'' ((D.flipTriangle P Q S).edge d)) (par'' d + δ) ∧
        ∀ θ ∈ Ioo 0 δ, proj (T'.curve (comp d) (par'' d + θ)) ∉ T'.crossings) :
    (D.flipTriangle P Q S).IsMarking (o.flipTriangle h₁ h₂ h₃) T' comp par'' := by
  have hcases : ∀ d : D.Dart,
      (∃ w u, w ≠ u ∧ markPoint T comp par d = T.curve (x w) (p w u)) ∨
        ∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u) := by
    intro d
    by_cases hd : ∃ w u, w ≠ u ∧ markPoint T comp par d = T.curve (x w) (p w u)
    · exact Or.inl hd
    · exact Or.inr fun w u hwu he => hd ⟨w, u, hwu, he⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, -, m14⟩ := id hm
  -- the end points are not at crossings of windows
  have hinr : ∀ e : Fin a ⊕ Fin b, ∀ w u, w ≠ u →
      markPoint T comp par (Sum.inr e) ≠ T.curve (x w) (p w u) := by
    intro e w u hwu he
    apply hm.proj_markPoint_inr_notMem_crossings e
    rw [he]
    exact h.proj_curve_mem_crossings hwu
  -- the end points keep their points
  have hEnd : ∀ e : Fin a ⊕ Fin b, T'.curve (comp (Sum.inr e)) (par'' (Sum.inr e)) =
      T.curve (comp (Sum.inr e)) (par (Sum.inr e)) := fun e => hf.curve_other h hm (hinr e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hedge, ?_⟩
  · -- the two darts of a strand at a crossing
    intro c
    refine ⟨(m1 c).1, ?_⟩
    show par'' (Sum.inl (D.opp c)) = par'' (Sum.inl c)
    rcases hcases (Sum.inl c) with ⟨w, u, hwu, h0⟩ | h0
    · rw [hf.corner w u hwu _ ((hm.markPoint_opp c).trans h0), hf.corner w u hwu _ h0]
    · rw [hf.other _ (fun w u hwu => by rw [hm.markPoint_opp c]; exact h0 w u hwu),
        hf.other _ h0]
      exact (m1 c).2
  · -- parameters in the unit interval
    intro d
    rcases hcases d with ⟨w, u, hwu, h0⟩ | h0
    · rw [hf.corner w u hwu _ h0]
      exact unitParam_mem_Icc (h.symm.mem_familyDomain hwu)
    · rw [hf.other _ h0]
      exact m2 d
  · -- two points over one point of the plane
    intro c
    rcases hcases (Sum.inl (c, 0)) with ⟨w, u, hwu, h0⟩ | h0
    · rw [hf.curve_corner h hm hwu h0, hf.curve_corner h hm hwu.symm (h.markPoint_one_eq hm hwu h0)]
      exact ⟨h.symm.curve_ne hwu, h.symm.proj_eq w u hwu⟩
    · rw [hf.curve_other h hm h0, hf.curve_other h hm (h.markPoint_one_ne hm h0)]
      exact m3 c
  · -- the strand in front
    intro c
    rcases hcases (Sum.inl (c, 0)) with ⟨w, u, hwu, h0⟩ | h0
    · have h1 := h.markPoint_one_eq hm hwu h0
      rw [hf.curve_corner h hm hwu h0, hf.curve_corner h hm hwu.symm h1,
        h.symm.inFront_iff hwu.symm]
      have m4c : D.oddOver c = true ↔ InFront (markPoint T comp par (Sum.inl (c, 1)))
          (markPoint T comp par (Sum.inl (c, 0))) := m4 c
      rw [h1, h0, h.inFront_iff hwu.symm] at m4c
      exact m4c
    · rw [hf.curve_other h hm h0, hf.curve_other h hm (h.markPoint_one_ne hm h0)]
      exact m4 c
  · -- the cyclic order of the darts
    intro c
    rcases hcases (Sum.inl (c, 0)) with ⟨w, u, hwu, h0⟩ | h0
    · have h1 := h.markPoint_one_eq hm hwu h0
      rw [hf.deriv_corner h hm hwu h0, hf.deriv_corner h hm hwu.symm h1, ← h.det2_pos_iff hwu]
      have m5c := m5 c
      rw [h.deriv_eq_of_markPoint_eq hm hwu h0, h.deriv_eq_of_markPoint_eq hm hwu.symm h1] at m5c
      exact m5c
    · rw [hf.deriv_other h hm h0, hf.deriv_other h hm (h.markPoint_one_ne hm h0)]
      exact m5 c
  · -- the crossings
    have hnew : ∀ c : D.Crossing,
        (∃ w u, w ≠ u ∧ markPoint T comp par (Sum.inl (c, 0)) = T.curve (x w) (p w u) ∧
          T'.curve (comp (Sum.inl (c, 0))) (par'' (Sum.inl (c, 0))) = T'.curve (x w) (p' w u)) ∨
        ((∀ w u, w ≠ u → markPoint T comp par (Sum.inl (c, 0)) ≠ T.curve (x w) (p w u)) ∧
          T'.curve (comp (Sum.inl (c, 0))) (par'' (Sum.inl (c, 0))) =
            markPoint T comp par (Sum.inl (c, 0))) := by
      intro c
      rcases hcases (Sum.inl (c, 0)) with ⟨w, u, hwu, h0⟩ | h0
      · exact Or.inl ⟨w, u, hwu, h0, hf.curve_corner h hm hwu h0⟩
      · exact Or.inr ⟨h0, hf.curve_other h hm h0⟩
    -- a crossing of windows of the second tangle is not under or over the point of another dart
    have hmix : ∀ (c : D.Crossing) (w u : Fin 3), w ≠ u →
        (∀ w u, w ≠ u → markPoint T comp par (Sum.inl (c, 0)) ≠ T.curve (x w) (p w u)) →
        proj (T'.curve (x w) (p' w u)) ≠ proj (markPoint T comp par (Sum.inl (c, 0))) := by
      intro c w u hwu h0
      have hoff := h.not_inWindow_of_markPoint_ne hm h0
      have e : markPoint T comp par (Sum.inl (c, 0)) =
          T'.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) :=
        (h.base.curve_eq _ _ (hm.par_mem_familyDomain _) hoff).symm
      rw [e]
      exact h.symm.proj_curve_ne_of_not_inWindow hwu (hm.par_mem_familyDomain _) hoff
    refine ⟨?_, ?_, ?_⟩
    · intro c _
      show proj (T'.curve (comp (Sum.inl (c, 0))) (par'' (Sum.inl (c, 0)))) ∈ T'.crossings
      rcases hnew c with ⟨w, u, hwu, -, e⟩ | ⟨h0, -⟩
      · rw [e]
        exact h.symm.proj_curve_mem_crossings hwu
      · rw [hf.other _ h0]
        exact h.base.proj_mem_crossings_of_not_inWindow (hm.par_mem_familyDomain _)
          (h.not_inWindow_of_markPoint_ne hm h0) (hm.proj_markPoint_mem_crossings (c, 0))
    · intro c _ c' _ hcc
      have hcc' : proj (T'.curve (comp (Sum.inl (c, 0))) (par'' (Sum.inl (c, 0)))) =
          proj (T'.curve (comp (Sum.inl (c', 0))) (par'' (Sum.inl (c', 0)))) := hcc
      apply m6.injOn (mem_univ c) (mem_univ c')
      show proj (markPoint T comp par (Sum.inl (c, 0))) =
        proj (markPoint T comp par (Sum.inl (c', 0)))
      rcases hnew c with ⟨w, u, hwu, h0, e⟩ | ⟨h0, e⟩ <;>
        rcases hnew c' with ⟨w', u', hwu', h0', e'⟩ | ⟨h0', e'⟩
      · rw [e, e'] at hcc'
        rw [h0, h0']
        rcases h.symm.eq_of_proj_eq hwu hwu' hcc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact h.proj_eq _ _ hwu
      · rw [e, e'] at hcc'
        exact absurd hcc' (hmix c' w u hwu h0')
      · rw [e, e'] at hcc'
        exact absurd hcc'.symm (hmix c w' u' hwu' h0)
      · rw [e, e'] at hcc'
        exact hcc'
    · intro z hz
      obtain ⟨P₁, hP₁, Q₁, hQ₁, hne, hp1, hq1⟩ := hz
      obtain ⟨y, σ, hσ, rfl⟩ := T'.exists_curve_eq_of_mem_carrier hP₁
      have hcr : proj (T'.curve y σ) ∈ T'.crossings :=
        ⟨_, hP₁, Q₁, hQ₁, hne, rfl, hq1.trans hp1.symm⟩
      rcases IsLocalChange.forall_not_inWindow_or_exists x lo hi y σ with
        hoff | ⟨w, σ₀, hσ₀, hw, hsp⟩
      · have hcrT := h.base.symm.proj_mem_crossings_of_not_inWindow hσ hoff hcr
        obtain ⟨c, -, hc⟩ := m6.surjOn hcrT
        have hc' : proj (markPoint T comp par (Sum.inl (c, 0))) = proj (T.curve y σ) := hc
        refine ⟨c, mem_univ c, ?_⟩
        show proj (T'.curve (comp (Sum.inl (c, 0))) (par'' (Sum.inl (c, 0)))) = z
        rcases hnew c with ⟨w, u, hwu, h0, -⟩ | ⟨-, e⟩
        · rw [h0] at hc'
          exact absurd hc' (h.proj_curve_ne_of_not_inWindow hwu hσ hoff)
        · rw [e, hc', ← hp1, h.base.curve_eq y σ hσ hoff]
      · subst hw
        have e0 : T'.curve (x w) σ₀ = T'.curve (x w) σ := T'.curve_eq_of_sameParam hsp
        rw [← e0] at hcr hp1
        obtain ⟨u, hwu, rfl⟩ := h.symm.eq_of_proj_mem_crossings (Ioo_subset_Icc_self hσ₀) hcr
        obtain ⟨d, hd, -⟩ := h.exists_corner hm hwu true
        refine ⟨d.1, mem_univ _, ?_⟩
        show proj (T'.curve (comp (Sum.inl (d.1, 0))) (par'' (Sum.inl (d.1, 0)))) = z
        rw [← hp1]
        rcases h.markPoint_eq_or_of_fst_eq hm (e := (d.1, 0)) hwu hd rfl with h0 | h0
        · rw [hf.curve_corner h hm hwu h0]
        · rw [hf.curve_corner h hm hwu.symm h0]
          exact h.symm.proj_eq u w hwu.symm
  · -- the bottom end points
    intro i
    obtain ⟨e, he1, he2, he3, he4⟩ := m7 i
    refine ⟨e, he1, ?_, he3, ?_⟩
    · rw [hf.other _ (hinr _)]
      exact he2
    · rw [h.base.endPoint_eq e]
      exact he4
  · have e : (fun i : Fin a => (T'.curve (comp (Sum.inr (Sum.inl i)))
        (par'' (Sum.inr (Sum.inl i)))).1) =
        fun i : Fin a => (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1 :=
      funext fun i => by rw [hEnd]
    rw [e]
    exact m8
  · intro e he
    rw [h.base.endPoint_eq e] at he
    obtain ⟨i, hi⟩ := m9 e he
    exact ⟨i, by rw [hEnd, hi, h.base.endPoint_eq e]⟩
  · -- the top end points
    intro i
    obtain ⟨e, he1, he2, he3, he4⟩ := m10 i
    refine ⟨e, he1, ?_, he3, ?_⟩
    · rw [hf.other _ (hinr _)]
      exact he2
    · rw [h.base.endPoint_eq e, h.base.height_eq]
      exact he4
  · have e : (fun i : Fin b => (T'.curve (comp (Sum.inr (Sum.inr i)))
        (par'' (Sum.inr (Sum.inr i)))).1) =
        fun i : Fin b => (T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1 :=
      funext fun i => by rw [hEnd]
    rw [e]
    exact m11
  · intro e he
    rw [h.base.endPoint_eq e, h.base.height_eq] at he
    obtain ⟨i, hi⟩ := m12 e he
    exact ⟨i, by rw [hEnd, hi, h.base.endPoint_eq e]⟩
  · -- the closed components without crossings
    exact m14.trans h.card_loops_eq.symm

end IsFlipPlacement

/-! ### The passages of the second tangle that correspond to the darts -/

/-- The parameters `g` are the passages of the second tangle of a triangle change which
correspond, in the order along the components, to the darts of a code of the first tangle `T`:
a dart at the crossing of the windows `w` and `u`, on the window `w`, corresponds to the crossing
of the window `w` with the third window, at its parameter in `[0, 1]`, and every other dart keeps
its parameter. -/
structure IsFlipShift (T : TangleB k l) (x : Fin 3 → Fin k ⊕ Fin l) (p p' : Fin 3 → Fin 3 → ℝ)
    (comp : D.Dart → Fin k ⊕ Fin l) (par g : D.Dart → ℝ) : Prop where
  /-- A dart at the crossing of two windows corresponds to the crossing with the third. -/
  corner : ∀ w u v, w ≠ u → w ≠ v → u ≠ v → ∀ d : D.Dart,
    markPoint T comp par d = T.curve (x w) (p w u) → g d = unitParam (x w) (p' w v)
  /-- The other darts keep their parameters. -/
  other : ∀ d : D.Dart, (∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) →
    g d = par d

/-- The passages of the second tangle that correspond to the darts of a code of the first. -/
theorem IsTriangleChange.exists_isFlipShift (h : IsTriangleChange T T' x lo hi p p')
    (comp : D.Dart → Fin k ⊕ Fin l) (par : D.Dart → ℝ) :
    ∃ g : D.Dart → ℝ, IsFlipShift T x p p' comp par g := by
  have key : ∀ d : D.Dart, ∃ t : ℝ,
      (∀ w u v, w ≠ u → w ≠ v → u ≠ v → markPoint T comp par d = T.curve (x w) (p w u) →
        t = unitParam (x w) (p' w v)) ∧
      ((∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) → t = par d) := by
    intro d
    by_cases hd : ∃ w u, w ≠ u ∧ markPoint T comp par d = T.curve (x w) (p w u)
    · obtain ⟨w, u, hwu, h0⟩ := hd
      obtain ⟨v, hwv, huv⟩ := fin_three_exists_third w u hwu
      refine ⟨unitParam (x w) (p' w v), ?_, fun hne => absurd h0 (hne w u hwu)⟩
      intro w' u' v' hwu' hwv' huv' h0'
      obtain ⟨rfl, rfl⟩ := (h.curve_eq_curve_iff hwu hwu').1 (h0.symm.trans h0')
      rw [fin_three_third_unique w u v v' hwu hwv huv hwv' huv']
    · exact ⟨par d, fun w u v hwu _ _ h0 => absurd ⟨w, u, hwu, h0⟩ hd, fun _ => rfl⟩
  choose g hg1 hg2 using key
  exact ⟨g, fun w u v hwu hwv huv d => hg1 d w u v hwu hwv huv, hg2⟩

namespace IsFlipShift

variable {g : D.Dart → ℝ}

/-- The corresponding passages have parameters in the unit interval. -/
theorem mem_Icc (hg : IsFlipShift T x p p' comp par g) (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) (d : D.Dart) : g d ∈ Icc (0 : ℝ) 1 := by
  by_cases hd : ∃ w u, w ≠ u ∧ markPoint T comp par d = T.curve (x w) (p w u)
  · obtain ⟨w, u, hwu, h0⟩ := hd
    obtain ⟨v, hwv, huv⟩ := fin_three_exists_third w u hwu
    rw [hg.corner w u v hwu hwv huv d h0]
    exact unitParam_mem_Icc (h.symm.mem_familyDomain hwv)
  · rw [hg.other d fun w u hwu he => hd ⟨w, u, hwu, he⟩]
    exact hm.2.1 d

/-- The passage that corresponds to a dart is, up to an integer, the partner of every parameter
of the point of the dart. -/
theorem exists_flipPartner (hg : IsFlipShift T x p p' comp par g)
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par) (d : D.Dart)
    {t : ℝ} (ht : SameParam (comp d) t (par d)) :
    ∃ t', FlipPartner x lo hi p p' (comp d) t t' ∧
      ∃ m : ℤ, ((comp d).isLeft → m = 0) ∧ g d = t' + m := by
  by_cases hd : ∃ w u, w ≠ u ∧ markPoint T comp par d = T.curve (x w) (p w u)
  · obtain ⟨w, u, hwu, h0⟩ := hd
    obtain ⟨v, hwv, huv⟩ := fin_three_exists_third w u hwu
    have hc := h.comp_eq_of_markPoint_eq hm hwu h0
    rw [hc] at ht ⊢
    obtain ⟨n₁, hn₁, e₁⟩ := sameParam_iff_exists_int.1 ht
    obtain ⟨n₂, hn₂, e₂⟩ := sameParam_iff_exists_int.1 (h.sameParam_of_markPoint_eq hm hwu h0)
    obtain ⟨n₃, hn₃, e₃⟩ := exists_unitParam_eq (x w) (p' w v)
    have hn : (x w).isLeft → n₁ + n₂ = 0 := fun hl => by rw [hn₁ hl, hn₂ hl]; rfl
    refine ⟨p' w v + ((n₁ + n₂ : ℤ) : ℝ), ?_, n₃ - (n₁ + n₂), fun hl => ?_, ?_⟩
    · have e : t = p w u + ((n₁ + n₂ : ℤ) : ℝ) := by
        rw [e₁, e₂]
        push_cast
        ring
      rw [e]
      exact h.flipPartner_corner hwu hwv huv hn
    · rw [hn₃ hl, hn hl]
      rfl
    · rw [hg.corner w u v hwu hwv huv d h0, e₃]
      push_cast
      ring
  · have hd' : ∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u) :=
      fun w u hwu he => hd ⟨w, u, hwu, he⟩
    obtain ⟨m, hm0, e⟩ := sameParam_iff_exists_int.1 ht.symm
    exact ⟨t, flipPartner_of_not_inWindow
      (not_inWindow_of_sameParam (h.not_inWindow_of_markPoint_ne hm hd') ht),
      m, hm0, by rw [hg.other d hd', e]⟩

/-- **The arcs of the code on the second tangle.**  If the first tangle runs out along a dart,
the passage of the second tangle that corresponds to the end of its arc is the first passage
through a crossing, or the end point, after the passage that corresponds to the dart. -/
theorem exists_next (hg : IsFlipShift T x p p' comp par g)
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par) {d : D.Dart}
    (hd : o.out d = true) :
    ∃ δ > 0, SameParam (comp d) (g (D.edge d)) (g d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, proj (T'.curve (comp d) (g d + θ)) ∉ T'.crossings := by
  obtain ⟨δ, hδ, hce, hsp, hfree⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd
  obtain ⟨t₀', hp₀, m₀, hm₀, hg₀⟩ := hg.exists_flipPartner h hm d (t := par d)
    (sameParam_iff_exists_int.2 ⟨0, fun _ => rfl, by simp⟩)
  obtain ⟨t₁', hp₁, m₁, hm₁, hg₁⟩ := hg.exists_flipPartner h hm (D.edge d) (t := par d + δ)
    (by rw [hce]; exact hsp.symm)
  rw [hce] at hp₁ hm₁
  obtain ⟨hlt, hnot⟩ := h.lt_and_forall_notMem_of_flipPartner hp₀ hp₁ (by linarith) (by
    intro u hu
    have h1 := hfree (u - par d) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have e : par d + (u - par d) = u := by ring
    rwa [e] at h1)
  refine ⟨t₁' - t₀', sub_pos.2 hlt, ?_, ?_⟩
  · refine sameParam_iff_exists_int.2 ⟨m₁ - m₀, fun hl => by rw [hm₁ hl, hm₀ hl]; rfl, ?_⟩
    rw [hg₁, hg₀]
    push_cast
    ring
  · intro θ hθ
    have e : g d + θ = t₀' + θ + m₀ := by
      rw [hg₀]
      ring
    rw [e, T'.curve_add_intCast _ _ hm₀]
    refine hnot (t₀' + θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ?_
    have h0 := hg.mem_Icc h hm d
    have h1 := hg.mem_Icc h hm (D.edge d)
    rcases hy : comp d with i | c
    · rw [hy] at hm₀ hm₁
      rw [hg₀, hm₀ rfl] at h0
      rw [hg₁, hm₁ rfl] at h1
      simp only [Int.cast_zero, add_zero] at h0 h1
      exact ⟨by linarith [h0.1, hθ.1], by linarith [h1.2, hθ.2]⟩
    · exact mem_univ _

/-- The passages of the second tangle that correspond to the darts, read through a permutation
of the darts which exchanges the two crossings of every window, place the darts on the second
tangle. -/
theorem isFlipPlacement (hg : IsFlipShift T x p p' comp par g)
    (h : IsTriangleChange T T' x lo hi p p') (τ : Equiv.Perm D.Dart)
    (hτ : ∀ w u v, w ≠ u → w ≠ v → u ≠ v → ∀ d : D.Dart,
      markPoint T comp par d = T.curve (x w) (p w u) →
        markPoint T comp par (τ d) = T.curve (x w) (p w v))
    (hτ' : ∀ d : D.Dart, (∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) →
      τ d = d) :
    IsFlipPlacement T x p p' comp par fun d => g (τ.symm d) := by
  refine ⟨?_, ?_⟩
  · intro w u hwu d h0
    show g (τ.symm d) = unitParam (x w) (p' w u)
    by_cases he : ∃ w' u', w' ≠ u' ∧ markPoint T comp par (τ.symm d) = T.curve (x w') (p w' u')
    · obtain ⟨w', u', hwu', h1⟩ := he
      obtain ⟨v', hwv', huv'⟩ := fin_three_exists_third w' u' hwu'
      have h2 := hτ w' u' v' hwu' hwv' huv' _ h1
      rw [Equiv.apply_symm_apply, h0] at h2
      obtain ⟨rfl, rfl⟩ := (h.curve_eq_curve_iff hwu hwv').1 h2
      exact hg.corner w u' u hwu' hwu huv' _ h1
    · have h1 := hτ' (τ.symm d) fun w' u' hwu' h1 => he ⟨w', u', hwu', h1⟩
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1] at he
      exact absurd ⟨w, u, hwu, h0⟩ he
  · intro d hd
    show g (τ.symm d) = par d
    have h1 : τ.symm d = d := by
      rw [Equiv.symm_apply_eq]
      exact (hτ' d hd).symm
    rw [h1]
    exact hg.other d hd

end IsFlipShift

/-- **The codes of the two sides of a triangle of three strands differ by the move of a strand
across a crossing.**  The code of the first side has the triangle as a face
(`TangleB.IsTriangleChange.exists_isTriangleCorners`); with this face flipped it is a code of the
second side, the darts at the three crossings being placed at the same crossings of the second
side; and two codes of one tangle differ by a relabelling
(`TangleB.RawPD.Presents.isoCarrying`). -/
theorem IsTriangleChange.flipsOrientedTriangle (h : IsTriangleChange T T' x lo hi p p')
    {D D' : RawPD a b} {o : D.Orientation} {o' : D'.Orientation} (hD : D.Presents o T)
    (hD' : D'.Presents o' T') : RawPD.FlipsOrientedTriangle ⟨D, o⟩ ⟨D', o'⟩ := by
  obtain ⟨-, comp, par, hm⟩ := hD
  obtain ⟨i₁, i₂, P, Q, S, h12, hc⟩ := h.exists_isTriangleCorners hm
  have h₁ := hc.edge_rot_P
  have h₂ := hc.edge_rot_Q
  have h₃ := hc.edge_rot_S
  -- the exchange of passages at the corners, on the darts
  have hτ : ∀ w u v, w ≠ u → w ≠ v → u ≠ v → ∀ d : D.Dart,
      markPoint T comp par d = T.curve (x w) (p w u) →
        markPoint T comp par (D.trianglePerm P Q S d) = T.curve (x w) (p w v) := by
    intro w u v hwu hwv huv d hd
    rcases d with d | e
    · obtain ⟨d', h1, h2, -⟩ := hc.trianglePerm_apply h hm h12 hwu hwv huv hd
      rw [h1]
      exact h2
    · exact absurd (hd ▸ h.proj_curve_mem_crossings hwu)
        (hm.proj_markPoint_inr_notMem_crossings e)
  have hτ' : ∀ d : D.Dart,
      (∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) →
        D.trianglePerm P Q S d = d :=
    fun d hd => hc.trianglePerm_apply_of_ne h hm h12 hd
  obtain ⟨g, hg⟩ := h.exists_isFlipShift comp par
  have hf := hg.isFlipPlacement h (D.trianglePerm P Q S) hτ hτ'
  -- the exchange of passages keeps the components
  have hcomp : ∀ d : D.Dart, comp (D.trianglePerm P Q S d) = comp d := by
    intro d
    by_cases hd : ∃ w u, w ≠ u ∧ markPoint T comp par d = T.curve (x w) (p w u)
    · obtain ⟨w, u, hwu, h0⟩ := hd
      obtain ⟨v, hwv, huv⟩ := fin_three_exists_third w u hwu
      rw [h.comp_eq_of_markPoint_eq hm hwv (hτ w u v hwu hwv huv d h0),
        h.comp_eq_of_markPoint_eq hm hwu h0]
    · rw [hτ' d fun w u hwu he => hd ⟨w, u, hwu, he⟩]
  have hmark : (D.flipTriangle P Q S).IsMarking (o.flipTriangle h₁ h₂ h₃) T' comp
      fun d => g ((D.trianglePerm P Q S).symm d) := by
    refine hf.isMarking_flipTriangle h hm h₁ h₂ h₃ ?_
    intro d hd
    have hc' : comp ((D.trianglePerm P Q S).symm d) = comp d := by
      rw [← hcomp ((D.trianglePerm P Q S).symm d), Equiv.apply_symm_apply]
    have hd₀ : o.out ((D.trianglePerm P Q S).symm d) = true := by
      rw [← o.out_trianglePerm h₁ h₂ h₃ ((D.trianglePerm P Q S).symm d), Equiv.apply_symm_apply]
      exact hd
    obtain ⟨δ, hδ, hsp, hfree⟩ := hg.exists_next h hm hd₀
    rw [hc'] at hsp hfree
    refine ⟨δ, hδ, ?_, ?_, hfree⟩
    · show comp (D.trianglePerm P Q S (D.edge ((D.trianglePerm P Q S).symm d))) = comp d
      rw [hcomp, hm.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hd₀ |>.choose_spec.2.1, hc']
    · show SameParam (comp d) (g ((D.trianglePerm P Q S).symm
        (D.trianglePerm P Q S (D.edge ((D.trianglePerm P Q S).symm d))))) _
      rw [Equiv.symm_apply_apply]
      exact hsp
  have hflip : (D.flipTriangle P Q S).Presents (o.flipTriangle h₁ h₂ h₃) T' :=
    ⟨h.base.generic', comp, _, hmark⟩
  exact ⟨P, Q, S, hc.fst_ne_PQ, hc.fst_ne_QS, hc.fst_ne_PS, h₁, h₂, h₃, hc.isOver_P, hc.isOver_S,
    hflip.isoCarrying hD'⟩

end TangleB
