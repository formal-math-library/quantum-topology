import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Stretch
import Canon.Other.Proofs.Lemmas.Braid.Word.Level

/-!
# A mover that loops round one strand

In a schedule all strands but one, the mover, stand at their radii, strictly decreasing with
their numbers. A move of the mover from one gap to another over or under the strands in between
reads a run of levels. A loop that goes out over the strands in between to the one numbered `s`,
round it and back reads the square of the band from `s`, or its inverse, as it passes `s` over
or under.

## Main definitions

* `Canon.BraidSchedule.slideLevels`: the levels of a move between gaps;
* `Canon.BraidSchedule.loopSteps`: the loop.

## Main results

* `Canon.BraidSchedule.isSteps_slide`, `Canon.BraidSchedule.isSteps_lift`;
* `Canon.BraidSchedule.exists_isSteps_loop`.
-/

noncomputable section

open Function Set Canon.BraidGroup

namespace Canon.BraidSchedule

variable {m : ℕ} {Q : ℝ → Fin m → ℝ × ℝ → Prop} {a b : ℝ} {x : Fin m → ℝ × ℝ} {t : Fin m}

/-- The radius `ρ` lies below exactly the first `k` of the strands other than the mover. -/
def InGap (x : Fin m → ℝ × ℝ) (t : Fin m) (ρ : ℝ) (k : ℕ) : Prop :=
  0 < ρ ∧ ∀ j, j ≠ t → (x j).1 ≠ ρ ∧ (ρ < (x j).1 ↔ (j : ℕ) < k)

/-- The states with the mover at a radius in a gap have distinct positive radii. -/
lemma InGap.valid {ρ h : ℝ} {k : ℕ} (hg : InGap x t ρ k)
    (hinj : ∀ i j, i ≠ t → j ≠ t → (x i).1 = (x j).1 → i = j)
    (hpos : ∀ j, j ≠ t → 0 < (x j).1) :
    (Function.Injective fun i => (update x t (ρ, h) i).1) ∧
      ∀ i, 0 < (update x t (ρ, h) i).1 := by
  refine ⟨fun i j e => ?_, fun i => ?_⟩
  · simp only at e
    rcases eq_or_ne i t with rfl | hi <;> rcases eq_or_ne j i with rfl | hji
    · rfl
    · rw [update_self, update_of_ne hji] at e
      exact absurd e.symm (hg.2 j hji).1
    · rfl
    · rcases eq_or_ne j t with rfl | hj
      · rw [update_of_ne hi, update_self] at e
        exact absurd e (hg.2 i hi).1
      · rw [update_of_ne hi, update_of_ne hj] at e
        exact hinj i j hi hj e
  · rcases eq_or_ne i t with rfl | hi
    · simpa using hg.1
    · simpa [hi] using hpos i hi

/-- The levels of a move of the mover between two gaps, over or under. -/
def slideLevels (k k' : ℕ) (ov : Bool) : List (ℕ × Bool) :=
  if k' < k then downRun k' (k - k') ov else upRun k (k' - k) !ov

lemma slideLevels_self (k : ℕ) (ov : Bool) : slideLevels k k ov = [] := by
  simp [slideLevels, upRun]

/-- The position of the mover below the first `k` strands. -/
def gapPosition (t : Fin m) (k : ℕ) : ℕ := if k ≤ t then k else k - 1

lemma gapPosition_mono (t : Fin m) {k k' : ℕ} (h : k ≤ k') :
    gapPosition t k ≤ gapPosition t k' := by
  unfold gapPosition; split_ifs <;> omega

/-- The others counted. -/
lemma card_lt_others {k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun j : Fin m => j ≠ t ∧ (j : ℕ) < k).card = gapPosition t k := by
  have e : (Finset.univ.filter fun j : Fin m => j ≠ t ∧ (j : ℕ) < k) =
      (Finset.univ.filter fun j : Fin m => (j : ℕ) < k).erase t := by
    ext j; simp
  rw [e, Finset.card_erase_eq_ite, Fin.card_filter_val_lt, min_eq_right hk, gapPosition]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

/-- A change of height alone reads no level. -/
lemma isSteps_lift {ρ h h' : ℝ} {k : ℕ} (hg : InGap x t ρ k)
    (hinj : ∀ i j, i ≠ t → j ≠ t → (x i).1 = (x j).1 → i = j)
    (hpos : ∀ j, j ≠ t → 0 < (x j).1)
    (hQo : ∀ u ∈ Icc a b, ∀ j, j ≠ t → Q u j (x j))
    (hQ : ∀ u ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1, Q u t (ρ, h + s * (h' - h))) :
    IsSteps Q a b (update x t (ρ, h)) (update x t (ρ, h')) [(t, (ρ, h'))] [] := by
  have hv := hg.valid (h := h) hinj hpos
  have hv' := hg.valid (h := h') hinj hpos
  have hupd : update (update x t (ρ, h)) t (ρ, h') = update x t (ρ, h') := by simp
  have hlev : moveLevels (update x t (ρ, h)) ⟨t, 0, 1, (ρ, h')⟩ = [] := by
    have hp : passed (update x t (ρ, h)) ⟨t, 0, 1, (ρ, h')⟩ = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j _ => ?_
      simp only [update_self, not_and, or_self, not_lt]
      exact fun _ h1 => h1.le
    simp [moveLevels, hp]
  have hQs : ∀ h'', (∀ u ∈ Icc a b, Q u t (ρ, h'')) →
      ∀ u ∈ Icc a b, ∀ j, Q u j (update x t (ρ, h'') j) := fun h'' hh u hu j => by
    rcases eq_or_ne j t with rfl | hj
    · simpa using hh u hu
    · simpa [hj] using hQo u hu j hj
  have := IsSteps.cons (Q := Q) (a := a) (b := b) (i := t) (p := (ρ, h')) hv.1 hv.2
    (hQs h fun u hu => by simpa using hQ u hu 0 (by simp))
    (.inl (by simp)) (fun u hu s hs => by
      simpa using hQ u hu s hs)
    (hupd ▸ IsSteps.nil hv'.1 hv'.2 (hQs h' fun u hu => by simpa using hQ u hu 1 (by simp)))
  simpa [hlev] using this

/-- A move between gaps, over or under all strands in between, reads a run of levels. -/
lemma isSteps_slide {ρ ρ' h : ℝ} {k k' : ℕ} (ov : Bool) (hg : InGap x t ρ k)
    (hg' : InGap x t ρ' k') (hk : k ≤ m) (hk' : k' ≤ m)
    (hinj : ∀ i j, i ≠ t → j ≠ t → (x i).1 = (x j).1 → i = j)
    (hpos : ∀ j, j ≠ t → 0 < (x j).1)
    (hz : ∀ j, j ≠ t → min k k' ≤ (j : ℕ) → (j : ℕ) < max k k' →
      if ov then (x j).2 < h else h < (x j).2)
    (hQo : ∀ u ∈ Icc a b, ∀ j, j ≠ t → Q u j (x j))
    (hQ : ∀ u ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1, Q u t (ρ + s * (ρ' - ρ), h)) :
    IsSteps Q a b (update x t (ρ, h)) (update x t (ρ', h)) [(t, (ρ', h))]
      (slideLevels (gapPosition t k) (gapPosition t k') ov) := by
  classical
  have hv := hg.valid (h := h) hinj hpos
  have hv' := hg'.valid (h := h) hinj hpos
  have hupd : update (update x t (ρ, h)) t (ρ', h) = update x t (ρ', h) := by simp
  set mv : BraidMove m := ⟨t, 0, 1, (ρ', h)⟩
  have hpass : ∀ j, j ∈ passed (update x t (ρ, h)) mv ↔
      j ≠ t ∧ min k k' ≤ (j : ℕ) ∧ (j : ℕ) < max k k' := fun j => by
    simp only [passed, mv, Finset.mem_filter, Finset.mem_univ, true_and, update_self]
    refine and_congr_right fun hj => ?_
    rw [update_of_ne hj]
    obtain ⟨h1, h2⟩ := hg.2 j hj
    obtain ⟨h3, h4⟩ := hg'.2 j hj
    constructor
    · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · have := h2.1 e1
        have : ¬ (j : ℕ) < k' := fun e => lt_asymm e2 (h4.2 e)
        omega
      · have := h4.1 e1
        have : ¬ (j : ℕ) < k := fun e => lt_asymm e2 (h2.2 e)
        omega
    · intro he
      rcases lt_or_ge (j : ℕ) k with e | e
      · exact .inl ⟨h2.2 e, (not_lt.1 fun e' => by have := h4.1 e'; omega).lt_of_ne h3⟩
      · exact .inr ⟨h4.2 (by omega), (not_lt.1 fun e' => by have := h2.1 e'; omega).lt_of_ne h1⟩
  have hgm : ∀ {i j}, i ≤ j → gapPosition t i ≤ gapPosition t j := gapPosition_mono t
  have hcard : (passed (update x t (ρ, h)) mv).card =
      gapPosition t (max k k') - gapPosition t (min k k') := by
    have e : passed (update x t (ρ, h)) mv =
        (Finset.univ.filter fun j : Fin m => j ≠ t ∧ (j : ℕ) < max k k') \
          (Finset.univ.filter fun j : Fin m => j ≠ t ∧ (j : ℕ) < min k k') := by
      ext j
      simp only [hpass, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_lt]
      exact ⟨fun ⟨e1, e2, e3⟩ => ⟨⟨e1, e3⟩, fun _ => e2⟩, fun ⟨⟨e1, e3⟩, e2⟩ => ⟨e1, e2 e1, e3⟩⟩
    rw [e, Finset.card_sdiff_of_subset fun j hj => ?_, card_lt_others (by omega),
      card_lt_others (by omega)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, by omega⟩
  have hout : outside (update x t (ρ, h)) mv = gapPosition t k := by
    rw [outside]
    refine (congrArg Finset.card (Finset.filter_congr fun j _ => ?_)).trans (card_lt_others hk)
    simp only [mv, update_self]
    rcases eq_or_ne j t with rfl | hj
    · simp
    · rw [update_of_ne hj]
      exact ⟨fun e => ⟨hj, (hg.2 j hj).2.1 e⟩, fun e => (hg.2 j hj).2.2 e.2⟩
  have hov : ∀ j ∈ passed (update x t (ρ, h)) mv,
      if ov then (update x t (ρ, h) j).2 < (update x t (ρ, h) t).2
      else (update x t (ρ, h) t).2 < (update x t (ρ, h) j).2 := fun j hj => by
    obtain ⟨h1, h2, h3⟩ := (hpass j).1 hj
    simpa [h1] using hz j h1 h2 h3
  have hlev : moveLevels (update x t (ρ, h)) mv =
      slideLevels (gapPosition t k) (gapPosition t k') ov := by
    rcases Nat.eq_zero_or_pos (gapPosition t (max k k') - gapPosition t (min k k')) with h0 | h0
    · have : gapPosition t k = gapPosition t k' := by
        rcases le_total k k' with e | e <;> simp [e] at h0 <;> have := hgm e <;> omega
      simp [moveLevels, hcard, h0, this, slideLevels_self]
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (hcard ▸ h0)
    have hio : IsOver (update x t (ρ, h)) mv ↔ ov = true := by
      refine ⟨fun e => ?_, fun e i hi => by simpa [e, mv] using hov i hi⟩
      by_contra hne
      have := hov j hj
      rw [if_neg hne] at this
      exact lt_asymm this (e j hj)
    have hdec : decide (IsOver (update x t (ρ, h)) mv) = ov := by
      cases ov <;> simp [hio]
    have hlt : (update x t (ρ, h) mv.strand).1 < mv.target.1 ↔ k' < k := by
      simp only [mv, update_self]
      obtain ⟨h1, h2, h3⟩ := (hpass j).1 hj
      obtain ⟨e1, e2⟩ := hg.2 j h1
      obtain ⟨e3, e4⟩ := hg'.2 j h1
      rcases lt_or_ge (j : ℕ) k with hjk | hjk
      · exact iff_of_true ((e2.2 hjk).trans_le (not_lt.1 fun e => by have := e4.1 e; omega))
          (by omega)
      · refine iff_of_false (not_lt.2 ?_) (by omega)
        exact (e4.2 (by omega)).le.trans (not_lt.1 fun e => by have := e2.1 e; omega)
    unfold moveLevels slideLevels
    rw [hcard, hout, hdec]
    by_cases e : k' < k
    · have he := hgm e.le
      rw [max_eq_left e.le, min_eq_right e.le] at h0 ⊢
      rw [if_pos (hlt.2 e), if_pos (show gapPosition t k' < gapPosition t k by omega), downRun]
      exact List.map_congr_left fun i _ => by simp; omega
    · have he := hgm (not_lt.1 e)
      rw [if_neg (hlt.not.2 e), if_neg (show ¬ gapPosition t k' < gapPosition t k by omega), upRun,
        max_eq_right (not_lt.1 e), min_eq_left (not_lt.1 e)]
  have hQs : ∀ ρ'', (∀ u ∈ Icc a b, Q u t (ρ'', h)) →
      ∀ u ∈ Icc a b, ∀ j, Q u j (update x t (ρ'', h) j) := fun ρ'' hh u hu j => by
    rcases eq_or_ne j t with rfl | hj
    · simpa using hh u hu
    · simpa [hj] using hQo u hu j hj
  have := IsSteps.cons (Q := Q) (a := a) (b := b) (i := t) (p := (ρ', h)) hv.1 hv.2
    (hQs ρ fun u hu => by simpa using hQ u hu 0 (by simp))
    (.inr ⟨by simp, by
      cases ov
      · exact .inr fun j hj => by simpa using hov j hj
      · exact .inl fun j hj => by simpa using hov j hj⟩)
    (fun u hu s hs => by simpa using hQ u hu s hs)
    (hupd ▸ IsSteps.nil hv'.1 hv'.2 (hQs ρ' fun u hu => by simpa using hQ u hu 1 (by simp)))
  rw [List.append_nil, hupd] at this
  rw [← hlev]
  exact this

/-- The loop of the mover `t` from its place `ρ` at the height `c` out to the strand at radius
`R`, round it at the heights `h₁` going out and `h₂` coming back, and back. -/
def loopSteps (t : Fin m) (ρ R c h₁ h₂ : ℝ) : List (Fin m × (ℝ × ℝ)) :=
  [(t, (R / 2, c)), (t, (R / 2, h₁)), (t, (2 * R, h₁)), (t, (2 * R, h₂)), (t, (R / 2, h₂)),
    (t, (R / 2, c)), (t, (ρ, c))]

/-- The product of the levels of a loop. -/
lemma levelProd_loop (s d : ℕ) (ov : Bool) :
    levelProd m (slideLevels (s + 1 + d) (s + 1) true ++ (slideLevels (s + 1) s ov ++
      (slideLevels s (s + 1) (!ov) ++ slideLevels (s + 1) (s + 1 + d) true))) =
      if ov then natBand m s (s + 1 + d) ^ 2 else (natBand m s (s + 1 + d) ^ 2)⁻¹ := by
  have h1 : slideLevels (s + 1 + d) (s + 1) true = downRun (s + 1) d true := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [slideLevels, upRun, downRun]
    · rw [slideLevels, if_pos (by omega), Nat.add_sub_cancel_left]
  have h7 : slideLevels (s + 1) (s + 1 + d) true = upRun (s + 1) d false := by
    rw [slideLevels, if_neg (by omega), Nat.add_sub_cancel_left, Bool.not_true]
  have h3 : slideLevels (s + 1) s ov = [(s, ov)] := by simp [slideLevels, downRun]
  have h5 : slideLevels s (s + 1) (!ov) = [(s, ov)] := by simp [slideLevels, upRun]
  rw [h1, h3, h5, h7, levelProd_append, levelProd_append, levelProd_append, levelProd_singleton,
    natBand_eq_levelProd m s d, levelProd_upRun]
  cases ov <;> simp only [Bool.false_eq_true, if_false, if_true, Bool.not_false, pow_two,
    mul_inv_rev, inv_inv] <;> group

/-- The levels of a loop are below the position of the mover. -/
lemma loop_level_lt {s k : ℕ} (hsk : s < k) (ov : Bool) : ∀ g ∈ slideLevels k (s + 1) true ++
    (slideLevels (s + 1) s ov ++ (slideLevels s (s + 1) (!ov) ++ slideLevels (s + 1) k true)),
    g.1 + 1 ≤ k := by
  intro g hg
  simp only [List.mem_append, slideLevels] at hg
  rcases hg with hg | hg | hg | hg <;> split_ifs at hg <;>
    simp only [upRun, downRun, List.mem_map, List.mem_range] at hg <;>
      obtain ⟨i, hi, rfl⟩ := hg <;> simp only <;> omega

/-- The loop reads the square of the band from the strand `s` to the position of the mover, or
its inverse. -/
theorem exists_isSteps_loop (ov : Bool) {ρ c h₁ h₂ : ℝ} {s : Fin m} {k : ℕ}
    (hg : InGap x t ρ k) (hsk : (s : ℕ) < k) (hkt : k ≤ t)
    (hgi : InGap x t ((x s).1 / 2) (s + 1)) (hgo : InGap x t (2 * (x s).1) s)
    (hinj : ∀ i j, i ≠ t → j ≠ t → (x i).1 = (x j).1 → i = j)
    (hpos : ∀ j, j ≠ t → 0 < (x j).1)
    (hz : ∀ j, j ≠ t → (s : ℕ) < j → (j : ℕ) < k → (x j).2 < c)
    (hs : if ov then (x s).2 < h₁ ∧ h₂ < (x s).2 else h₁ < (x s).2 ∧ (x s).2 < h₂)
    (hQo : ∀ u ∈ Icc a b, ∀ j, j ≠ t → Q u j (x j))
    (hQc : ∀ u ∈ Icc a b, ∀ r ∈ uIcc ρ ((x s).1 / 2), Q u t (r, c))
    (hQi : ∀ u ∈ Icc a b, ∀ z ∈ uIcc c h₁ ∪ uIcc c h₂, Q u t ((x s).1 / 2, z))
    (hQh : ∀ u ∈ Icc a b, ∀ z ∈ ({h₁, h₂} : Set ℝ),
      ∀ r ∈ Icc ((x s).1 / 2) (2 * (x s).1), Q u t (r, z))
    (hQe : ∀ u ∈ Icc a b, ∀ z ∈ uIcc h₁ h₂, Q u t (2 * (x s).1, z)) :
    ∃ w, IsSteps Q a b (update x t (ρ, c)) (update x t (ρ, c))
        (loopSteps t ρ (x s).1 c h₁ h₂) w ∧
      (∀ g ∈ w, g.1 + 1 ≤ k) ∧
      levelProd m w = if ov then natBand m s k ^ 2 else (natBand m s k ^ 2)⁻¹ := by
  set R := (x s).1
  have hseg : ∀ {p q u : ℝ}, u ∈ Icc (0 : ℝ) 1 → p + u * (q - p) ∈ uIcc p q := fun {p q u} hu => by
    rcases le_total p q with h | h
    · rw [uIcc_of_le h]; constructor <;> nlinarith [hu.1, hu.2]
    · rw [uIcc_of_ge h]; constructor <;> nlinarith [hu.1, hu.2]
  have hR : 0 < R := by have := hgi.1; linarith
  have hout : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → R / 2 + u * (2 * R - R / 2) ∈ Icc (R / 2) (2 * R) :=
    fun {u} hu => by constructor <;> nlinarith [hu.1, hu.2]
  have hin : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 2 * R + u * (R / 2 - 2 * R) ∈ Icc (R / 2) (2 * R) :=
    fun {u} hu => by constructor <;> nlinarith [hu.1, hu.2]
  have hk1 : (s : ℕ) + 1 ≤ k := hsk
  have hst : (s : ℕ) + 1 ≤ t := hk1.trans hkt
  have hbet : ∀ j, j ≠ t → min k (s + 1 : ℕ) ≤ (j : ℕ) → (j : ℕ) < max k (s + 1 : ℕ) →
      (x j).2 < c := fun j hj h1 h2 => hz j hj (by omega) (by omega)
  have hats : ∀ j : Fin m, min ((s : ℕ) + 1) s ≤ (j : ℕ) → (j : ℕ) < max ((s : ℕ) + 1) s → j = s :=
    fun j h1 h2 => Fin.ext (by omega)
  have e1 := isSteps_slide (Q := Q) (a := a) (b := b) (h := c) true hg hgi (hkt.trans t.isLt.le)
      (hst.trans t.isLt.le) hinj hpos
    (fun j hj h1 h2 => by simpa using hbet j hj h1 h2) hQo
    fun u hu v hv => hQc u hu _ (hseg hv)
  have e2 := isSteps_lift (Q := Q) (a := a) (b := b) (h := c) (h' := h₁) hgi hinj hpos hQo
    fun u hu v hv => hQi u hu _ (.inl (hseg hv))
  have e3 := isSteps_slide (Q := Q) (a := a) (b := b) (h := h₁) ov hgi hgo
      (hst.trans t.isLt.le) s.isLt.le hinj hpos
    (fun j hj h1 h2 => by
      rw [hats j h1 h2]
      cases ov
      · exact hs.1
      · exact hs.1) hQo
    fun u hu v hv => hQh u hu _ (.inl rfl) _ (hout hv)
  have e4 := isSteps_lift (Q := Q) (a := a) (b := b) (h := h₁) (h' := h₂) hgo hinj hpos hQo
    fun u hu v hv => hQe u hu _ (hseg hv)
  have e5 := isSteps_slide (Q := Q) (a := a) (b := b) (h := h₂) (!ov) hgo hgi s.isLt.le
      (hst.trans t.isLt.le) hinj
    hpos (fun j hj h1 h2 => by
      rw [hats j (by omega) (by omega)]
      cases ov
      · exact hs.2
      · exact hs.2) hQo
    fun u hu v hv => hQh u hu _ (.inr rfl) _ (hin hv)
  have e6 := isSteps_lift (Q := Q) (a := a) (b := b) (h := h₂) (h' := c) hgi hinj hpos hQo
    fun u hu v hv => hQi u hu _ (.inr (uIcc_comm h₂ c ▸ hseg hv))
  have e7 := isSteps_slide (Q := Q) (a := a) (b := b) (h := c) true hgi hg (hst.trans t.isLt.le)
      (hkt.trans t.isLt.le) hinj hpos
    (fun j hj h1 h2 => by simpa using hbet j hj (by omega) (by omega)) hQo
    fun u hu v hv => hQc u hu _ (uIcc_comm ((x s).1 / 2) ρ ▸ hseg hv)
  have hsum := e1.append (e2.append (e3.append (e4.append (e5.append (e6.append e7)))))
  have hp : ∀ {i}, i ≤ (t : ℕ) → gapPosition t i = i := fun h => if_pos h
  rw [hp hkt, hp hst, hp (show (s : ℕ) ≤ t by omega)] at hsum
  simp only [List.nil_append] at hsum
  obtain ⟨d, rfl⟩ : ∃ d, k = (s : ℕ) + 1 + d := ⟨k - (s + 1), by omega⟩
  exact ⟨_, hsum, loop_level_lt hsk ov, levelProd_loop _ _ ov⟩

end Canon.BraidSchedule
