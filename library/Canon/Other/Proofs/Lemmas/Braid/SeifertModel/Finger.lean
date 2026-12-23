import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Track
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.BandSchedule

/-!
# A finger round a ring

A schedule of bands in which one strand makes a finger down through the flat disc inside a ring
at the height minus one and back. The ring being at rest, the finger reads the square of the band
between the two; without the ring the same moves read nothing. The strands at height zero meet the
flat disc only where the finger rises through it.

## Main definitions

* `Canon.BraidSchedule.fingerMoves`: the schedule;
* `Canon.BraidSchedule.OffDisc`: positions off the disc, and those of the rising finger.

## Main results

* `Canon.BraidSchedule.exists_isStretch_fingerMoves`: the schedule reads the bands round the
  square of the band of the finger, and its finger rises at a third of the radius.
-/

noncomputable section

open Function Set Canon.BraidGroup

namespace Canon.BraidSchedule

variable {m : ℕ}

/-- A strand at height zero keeps off the disc of radius `R` at height minus one, except the
strand `t` at a third of the radius in the middle of the turn. -/
def OffDisc (x : Fin m → ℝ × ℝ) (t : Fin m) (R : ℝ) (u : ℝ) (i : Fin m) (p : ℝ × ℝ) : Prop :=
  (x i).2 = 0 → p.2 = -1 → p.1 ≤ R → i = t ∧ p.1 = R / 3 ∧ u ∈ Icc (3 / 8 : ℝ) (5 / 8)

/-- The finger down to the inside of the ring. -/
def fingerIn (x : Fin m → ℝ × ℝ) (t : Fin m) (R : ℝ) : List (Fin m × (ℝ × ℝ)) :=
  [(t, ((x t).1, 1)), (t, (2 * R, 1)), (t, (2 * R, -2)), (t, (R / 3, -2))]

/-- The finger back from the inside of the ring. -/
def fingerOut (x : Fin m → ℝ × ℝ) (t : Fin m) (R : ℝ) : List (Fin m × (ℝ × ℝ)) :=
  [(t, (2 * R, 1)), (t, ((x t).1, 1)), (t, x t)]

/-- The bands before, the finger and the bands after. -/
def fingerMoves (x : Fin m → ℝ × ℝ) (t : Fin m) (R : ℝ)
    (pre post : List (Fin m × Fin m × Bool)) : List (BraidMove m) :=
  spread 0 (3 / 8) (bandsSteps x pre ++ fingerIn x t R) ++
    (spread (3 / 8) (5 / 8) [(t, (R / 3, 1))] ++
      spread (5 / 8) (7 / 8) (fingerOut x t R ++ bandsSteps x post))

lemma bandsSteps_renameBand {n : ℕ} (e : Fin n → Fin m) (x : Fin m → ℝ × ℝ)
    (bs : List (Fin n × Fin n × Bool)) :
    bandsSteps x (bs.map (renameBand e)) = (bandsSteps (x ∘ e) bs).map (Prod.map e id) := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    simp only [bandsSteps] at ih ⊢
    simp [renameBand, bandSteps, loopSteps, ih]

/-- Renumbering the strands of a schedule with a finger keeps the tracks. -/
lemma track_fingerMoves_rename {n : ℕ} {e : Fin n → Fin m} (he : Injective e)
    (x : Fin m → ℝ × ℝ) (t : Fin n) (R : ℝ) (pre post : List (Fin n × Fin n × Bool)) (i : Fin n) :
    track (e i) (fingerMoves x (e t) R (pre.map (renameBand e)) (post.map (renameBand e))) =
      track i (fingerMoves (x ∘ e) t R pre post) := by
  simp only [fingerMoves, track_append, bandsSteps_renameBand]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_) <;> rw [← track_spread_map he i]
  · simp [fingerIn]
  · simp
  · simp [fingerOut]

/-- A strand that no step moves has an empty track. -/
lemma track_fingerMoves_eq_nil {x : Fin m → ℝ × ℝ} {t : Fin m} {R : ℝ}
    {pre post : List (Fin m × Fin m × Bool)} {i : Fin m} (ht : i ≠ t)
    (hpre : ∀ d ∈ pre, d.2.1 ≠ i) (hpost : ∀ d ∈ post, d.2.1 ≠ i) :
    track i (fingerMoves x t R pre post) = [] := by
  have hb : ∀ bs : List (Fin m × Fin m × Bool), (∀ d ∈ bs, d.2.1 ≠ i) →
      ∀ s ∈ bandsSteps x bs, s.1 ≠ i := fun bs hbs s hs => by
    simp only [bandsSteps, bandSteps, loopSteps, List.mem_flatMap, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hs
    obtain ⟨d, hd, hs⟩ := hs
    rcases hs with rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact hbs d hd
  have hf : ∀ s ∈ fingerIn x t R ++ fingerOut x t R ++ [(t, (R / 3, (1 : ℝ)))], s.1 ≠ i :=
    fun s hs => by
      simp only [fingerIn, fingerOut, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hs
      rcases hs with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | rfl <;> exact ht.symm
  simp only [fingerMoves, track_append, List.append_eq_nil_iff]
  refine ⟨track_spread_eq_nil _ _ _ _ fun s hs => ?_, track_spread_eq_nil _ _ _ _ fun s hs => ?_,
    track_spread_eq_nil _ _ _ _ fun s hs => ?_⟩
  · rcases List.mem_append.1 hs with h | h
    · exact hb pre hpre s h
    · exact hf s (List.mem_append_left _ (List.mem_append_left _ h))
  · exact hf s (List.mem_append_right _ hs)
  · rcases List.mem_append.1 hs with h | h
    · exact hf s (List.mem_append_left _ (List.mem_append_right _ h))
    · exact hb post hpost s h

variable {x : Fin m → ℝ × ℝ} {t : Fin m} {R : ℝ} {pre post : List (Fin m × Fin m × Bool)}

/-- The schedule with a finger is a stretch. The strands between the finger and the ring are at
height zero and those that the finger passes down below at height minus one. -/
theorem exists_isStretch_fingerMoves (hx : IsLevel x) (ht : (x t).2 = 0) {k₁ k₂ : ℕ}
    (htk : (t : ℕ) < k₁) (hk : k₁ ≤ k₂) (hk' : k₂ ≤ m)
    (h₁ : InGap x t (2 * R) k₁) (h₂ : InGap x t (R / 3) k₂)
    (hring : ∀ j : Fin m, k₁ ≤ (j : ℕ) → (j : ℕ) < k₂ → (x j).2 = -1)
    (hpre : ∀ d ∈ pre, d.1 < d.2.1 ∧ (x d.1).2 = 0 ∧ (x d.2.1).2 = 0)
    (hpost : ∀ d ∈ post, d.1 < d.2.1 ∧ (x d.1).2 = 0 ∧ (x d.2.1).2 = 0) :
    ∃ w, IsStretch (OffDisc x t R) 0 (7 / 8) x x (fingerMoves x t R pre post) w ∧
      (∀ g ∈ w, g.1 + 1 < m) ∧
      (∀ u ∈ Icc (3 / 8 : ℝ) (5 / 8), path x (fingerMoves x t R pre post) u t =
        (R / 3, -2 + 3 * Real.smoothTransition (16 * u - 7))) ∧
      levelProd m w = bandsProd pre *
        (levelProd m (upRun t (k₁ - 1 - t) false) * levelProd m (upRun (k₁ - 1) (k₂ - k₁) true) *
          levelProd m (downRun (k₁ - 1) (k₂ - k₁) true) *
          levelProd m (downRun t (k₁ - 1 - t) true)) * bandsProd post := by
  obtain ⟨hsp, hlev⟩ := hx
  have hR : 0 < R := by have := h₁.1; linarith
  have hk₁ : k₁ ≤ m := hk.trans hk'
  have hk₀ : (t : ℕ) ≤ m := t.isLt.le
  have hinj : ∀ i j, i ≠ t → j ≠ t → (x i).1 = (x j).1 → i = j :=
    fun i j _ _ e => hsp.injective e
  have hg0 := hsp.inGap_self t
  have hrest : update x t (x t) = x := update_eq_self t x
  have hle : ∀ j, (x j).2 ≤ 0 := fun j => by rcases hlev j with e | e <;> linarith
  have ho : ∀ a b : ℝ, ∀ u ∈ Icc a b, ∀ j, OffDisc x t R u j (x j) := fun a b u _ j h0 h1 => by
    rw [h0] at h1; norm_num at h1
  have hb : ∀ a b : ℝ, ∀ {bs : List (Fin m × Fin m × Bool)},
      (∀ d ∈ bs, d.1 < d.2.1 ∧ (x d.1).2 = 0 ∧ (x d.2.1).2 = 0) →
      Reads (OffDisc x t R) a b x x (bandsSteps x bs) (bandsProd bs) := fun a b bs hbs =>
    reads_bandsSteps ⟨hsp, hlev⟩ hbs (ho a b) fun d _ u _ p _ _ h3 _ h5 => by linarith
  -- the moves of the finger
  have hQ1 : ∀ {u : ℝ} {p : ℝ × ℝ}, p.2 ≠ -1 ∨ R < p.1 → OffDisc x t R u t p :=
    fun {u p} h _ h1 h2 => by rcases h with h | h <;> [exact absurd h1 h; linarith]
  have hup : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → (0 : ℝ) + v * (1 - 0) ≠ -1 := fun {v} hv => by
    linarith [hv.1]
  have hdown : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → (1 : ℝ) + v * (0 - 1) ≠ -1 := fun {v} hv => by
    linarith [hv.2]
  have hpass : ∀ (j : Fin m) (h : ℝ), 0 < h → (x j).2 < h := fun j h hh => (hle j).trans_lt hh
  have hunder : ∀ j : Fin m, j ≠ t → min k₁ k₂ ≤ (j : ℕ) → (j : ℕ) < max k₁ k₂ → -2 < (x j).2 :=
    fun j _ h3 h4 => by
      rw [min_eq_left hk] at h3; rw [max_eq_right hk] at h4
      rw [hring j h3 h4]; norm_num
  have hgt : gapPosition t t = t := if_pos le_rfl
  have hg1 : gapPosition t k₁ = k₁ - 1 := if_neg (by omega)
  have hg2 : gapPosition t k₂ = k₂ - 1 := if_neg (by omega)
  have hslide : ∀ a d : ℕ, slideLevels (a + d) a true = downRun a d true := fun a d => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [slideLevels, upRun, downRun]
    · rw [slideLevels, if_pos (by omega), Nat.add_sub_cancel_left]
  have a1 := isSteps_lift (Q := OffDisc x t R) (a := 0) (b := 3 / 8) (h := (x t).2) (h' := 1) hg0
    hinj (fun j _ => hsp.pos j) (fun u hu j _ => ho _ _ u hu j)
    fun u _ v hv => hQ1 (.inl (by rw [ht]; exact hup hv))
  rw [Prod.mk.eta, hrest] at a1
  have a2 := isSteps_slide (Q := OffDisc x t R) (a := 0) (b := 3 / 8) (h := 1) true hg0 h₁ hk₀ hk₁
    hinj (fun j _ => hsp.pos j) (fun j _ _ _ => by simpa using hpass j 1 one_pos)
    (fun u hu j _ => ho _ _ u hu j) fun u _ v _ => hQ1 (.inl (show (1 : ℝ) ≠ -1 by norm_num))
  have a3 := isSteps_lift (Q := OffDisc x t R) (a := 0) (b := 3 / 8) (h := 1) (h' := -2) h₁
    hinj (fun j _ => hsp.pos j) (fun u hu j _ => ho _ _ u hu j)
    fun u _ v _ => hQ1 (.inr (show R < 2 * R by linarith))
  have a4 := isSteps_slide (Q := OffDisc x t R) (a := 0) (b := 3 / 8) (h := -2) false h₁ h₂ hk₁ hk'
    hinj (fun j _ => hsp.pos j) (fun j hj h3 h4 => by simpa using hunder j hj h3 h4)
    (fun u hu j _ => ho _ _ u hu j) fun u _ v _ => hQ1 (.inl (show (-2 : ℝ) ≠ -1 by norm_num))
  have m1 := isSteps_lift (Q := OffDisc x t R) (a := 3 / 8) (b := 5 / 8) (h := -2) (h' := 1) h₂
    hinj (fun j _ => hsp.pos j) (fun u hu j _ => ho _ _ u hu j)
    fun u hu v _ _ _ _ => ⟨rfl, rfl, hu⟩
  have b1 := isSteps_slide (Q := OffDisc x t R) (a := 5 / 8) (b := 7 / 8) (h := 1) true h₂ h₁ hk'
    hk₁ hinj (fun j _ => hsp.pos j) (fun j _ _ _ => by simpa using hpass j 1 one_pos)
    (fun u hu j _ => ho _ _ u hu j) fun u _ v _ => hQ1 (.inl (show (1 : ℝ) ≠ -1 by norm_num))
  have b2 := isSteps_slide (Q := OffDisc x t R) (a := 5 / 8) (b := 7 / 8) (h := 1) true h₁ hg0 hk₁
    hk₀ hinj (fun j _ => hsp.pos j) (fun j _ _ _ => by simpa using hpass j 1 one_pos)
    (fun u hu j _ => ho _ _ u hu j) fun u _ v _ => hQ1 (.inl (show (1 : ℝ) ≠ -1 by norm_num))
  have b3 := isSteps_lift (Q := OffDisc x t R) (a := 5 / 8) (b := 7 / 8) (h := 1) (h' := (x t).2)
    hg0 hinj (fun j _ => hsp.pos j) (fun u hu j _ => ho _ _ u hu j)
    fun u _ v hv => hQ1 (.inl (by rw [ht]; exact hdown hv))
  rw [Prod.mk.eta, hrest] at b3
  obtain ⟨wp, hwp, hbp, hpp⟩ := hb 0 (3 / 8) hpre
  obtain ⟨wq, hwq, hbq, hpq⟩ := hb (5 / 8) (7 / 8) hpost
  have s1 := (hwp.append (a1.append (a2.append (a3.append a4)))).isStretch_spread
    (show (0 : ℝ) < 3 / 8 by norm_num)
  have s2 := m1.isStretch_spread (show (3 / 8 : ℝ) < 5 / 8 by norm_num)
  have s3 := ((b1.append (b2.append b3)).append hwq).isStretch_spread
    (show (5 / 8 : ℝ) < 7 / 8 by norm_num)
  have hall := s1.trans (s2.trans s3)
  obtain ⟨d, hd⟩ : ∃ d, k₂ - 1 = k₁ - 1 + d ∧ k₂ - k₁ = d := ⟨k₂ - k₁, by omega, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', k₁ - 1 = t + d' ∧ k₁ - 1 - t = d' := ⟨k₁ - 1 - t, by omega, rfl⟩
  simp only [hgt, hg1, hg2, List.nil_append, List.append_nil] at hall
  have e1 : slideLevels (t : ℕ) (k₁ - 1) true = upRun t (k₁ - 1 - t) false := by
    rw [slideLevels, if_neg (by omega), Bool.not_true]
  have e2 : slideLevels (k₁ - 1) (k₂ - 1) false = upRun (k₁ - 1) (k₂ - k₁) true := by
    rw [slideLevels, if_neg (by omega), Bool.not_false, hd.1, hd.2, Nat.add_sub_cancel_left]
  have e3 : slideLevels (k₂ - 1) (k₁ - 1) true = downRun (k₁ - 1) (k₂ - k₁) true := by
    rw [hd.1, hd.2, hslide]
  have e4 : slideLevels (k₁ - 1) t true = downRun t (k₁ - 1 - t) true := by
    rw [hd'.2, hd'.1, hslide]
  rw [e1, e2, e3, e4] at hall
  refine ⟨_, hall, ?_, fun u hu => ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, upRun, downRun, List.mem_map, List.mem_range] at hg
    rcases hg with (hg | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hg <;>
      first
        | exact hbp g hg
        | exact hbq g hg
        | (simp only; omega)
  · have hr : Valid (7 / 8) x [] := ⟨by norm_num, hsp.injective, hsp.pos⟩
    have hv3 := s3.valid hr
    rw [List.append_nil] at hv3
    have hv2 := s2.valid hv3
    rw [show fingerMoves x t R pre post = spread 0 (3 / 8) (bandsSteps x pre ++ fingerIn x t R) ++
      (spread (3 / 8) (5 / 8) [(t, (R / 3, 1))] ++
        spread (5 / 8) (7 / 8) (fingerOut x t R ++ bandsSteps x post)) from rfl]
    refine (congrFun (s1.path_of_ge hv2 u hu.1) t).trans ?_
    set ms := spread (5 / 8) (7 / 8) (fingerOut x t R ++ bandsSteps x post)
    set mv : BraidMove m := ⟨t, 3 / 8 + (5 / 8 - 3 / 8) / (2 * (0 : ℕ) + 2) / 2,
      3 / 8 + (5 / 8 - 3 / 8) / (2 * (0 : ℕ) + 2), (R / 3, 1)⟩ with hmv
    change Valid (3 / 8) (update x t (R / 3, -2)) (mv :: ms) at hv2
    change path (update x t (R / 3, -2)) (mv :: ms) u t = _
    have hS : mv.stop = 1 / 2 := by simp [hmv]; norm_num
    have hB : mv.start = 7 / 16 := by simp [hmv]; norm_num
    have hbl : blend mv u = Real.smoothTransition (16 * u - 7) := by
      rw [blend, hS, hB]; exact congrArg _ (by ring)
    rcases le_total u mv.stop with hle' | hge
    · rw [path_cons_of_le hv2 hle', during_apply, if_pos rfl, hbl]
      simp [hmv]
      ring
    · rw [path_cons_of_ge hv2 hge]
      change path (update (update x t (R / 3, -2)) t (R / 3, 1)) ms u t = _
      rw [update_idem]
      refine (congrFun (path_of_le hv3 hu.2) t).trans ?_
      rw [update_self,
        Real.smoothTransition.one_of_one_le (by rw [hS] at hge; linarith)]
      norm_num
  · simp only [levelProd_append, hpp, hpq]
    group

end Canon.BraidSchedule
