import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Partial states of a diagram code

A partial state smooths some crossings and leaves the others as they are. Resolving the remaining
crossings all by `A` and all by `B` gives together at most as many circles as there are remaining
crossings plus twice the number of pieces of the partial state. For the empty partial state this
is the bound `s_A + s_B ≤ n + 2k` on a diagram with `n` crossings in `k` pieces.
-/

open Finset Function

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- One step round a crossing of a partial state: across the arc of the smoothing, where `true`
is the `B`-smoothing, or to the next slot where the crossing is left. -/
def mixedStep (σ : Fin D.numCrossings → Option Bool) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  match σ x.1 with
  | none => D.turn x
  | some false => (x.1, ![1, 0, 3, 2] x.2)
  | some true => (x.1, ![3, 2, 1, 0] x.2)

/-- The pieces of a partial state, without the free circles. -/
abbrev mixedSetoid (σ : Fin D.numCrossings → Option Bool) :
    Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge (D.mixedStep σ)

/-- The number of pieces of a partial state, free circles not counted. -/
noncomputable def numMixedPieces (σ : Fin D.numCrossings → Option Bool) : ℕ :=
  Nat.card (Quotient (D.mixedSetoid σ))

variable {D} {σ τ : Fin D.numCrossings → Option Bool} {c : Fin D.numCrossings}

theorem mixedStep_congr {x : Fin D.numCrossings × Fin 4} (h : σ x.1 = τ x.1) :
    D.mixedStep σ x = D.mixedStep τ x := by
  simp [mixedStep, h]

theorem mixedSetoid_edge (x : Fin D.numCrossings × Fin 4) : D.mixedSetoid σ x (D.edge x) :=
  .rel _ _ (Or.inl rfl)

theorem mixedSetoid_step (x : Fin D.numCrossings × Fin 4) :
    D.mixedSetoid σ x (D.mixedStep σ x) :=
  .rel _ _ (Or.inr rfl)

/-- A crossing that is left joins its four slots. -/
theorem mixedSetoid_of_eq_none (hc : σ c = none) (s t : Fin 4) :
    D.mixedSetoid σ (c, s) (c, t) := by
  have h : ∀ u, D.mixedSetoid σ (c, u) (c, u + 1) := fun u => by
    simpa [mixedStep, hc, turn] using mixedSetoid_step (D := D) (σ := σ) (c, u)
  have h0 : ∀ u, D.mixedSetoid σ (c, 0) (c, u) := by
    intro u
    fin_cases u
    exacts [.refl _, h 0, .trans _ _ _ (h 0) (h 1),
      .trans _ _ _ (.trans _ _ _ (h 0) (h 1)) (h 2)]
  exact .trans _ _ _ (.symm _ _ (h0 s)) (h0 t)

theorem mixedStep_fst (x : Fin D.numCrossings × Fin 4) : (D.mixedStep σ x).1 = x.1 := by
  unfold mixedStep
  split <;> rfl

theorem mixedSetoid_le_update (σ : Fin D.numCrossings → Option Bool) (c : Fin D.numCrossings) :
    D.mixedSetoid σ ≤ D.mixedSetoid (update σ c none) := by
  refine Setoid.eqvGen_le ?_
  rintro x _ (rfl | rfl)
  · exact mixedSetoid_edge _
  · obtain ⟨d, s⟩ := x
    by_cases hd : d = c
    · subst hd
      have := mixedStep_fst (D := D) (σ := σ) (d, s)
      generalize D.mixedStep σ (d, s) = y at this ⊢
      obtain ⟨d', t⟩ := y
      obtain rfl : d' = d := this
      exact mixedSetoid_of_eq_none (by simp) s t
    · rw [mixedStep_congr (τ := update σ c none) (by simp [hd])]
      exact mixedSetoid_step _

theorem update_le_sup (σ : Fin D.numCrossings → Option Bool) (c : Fin D.numCrossings) :
    D.mixedSetoid (update σ c none) ≤ D.mixedSetoid σ ⊔
      Relation.EqvGen.setoid fun x y => x = (c, 0) ∧ y = (c, 2) := by
  set R := D.mixedSetoid σ ⊔ Relation.EqvGen.setoid fun x y => x = (c, 0) ∧ y = (c, 2)
  have hle : D.mixedSetoid σ ≤ R := le_sup_left
  have hpair : R (c, 0) (c, 2) :=
    (le_sup_right : _ ≤ R) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  have hall : ∀ s, R (c, 0) (c, s) := by
    intro s
    have step : ∀ u, R (c, u) (D.mixedStep σ (c, u)) := fun u => hle (mixedSetoid_step _)
    cases hc : σ c with
    | none => exact hle (mixedSetoid_of_eq_none hc 0 s)
    | some b =>
      cases b
      · have h01 : R (c, 0) (c, 1) := by simpa [mixedStep, hc] using step 0
        have h23 : R (c, 2) (c, 3) := by simpa [mixedStep, hc] using step 2
        fin_cases s
        exacts [R.refl' _, h01, hpair, R.trans' hpair h23]
      · have h03 : R (c, 0) (c, 3) := by simpa [mixedStep, hc] using step 0
        have h21 : R (c, 2) (c, 1) := by simpa [mixedStep, hc] using step 2
        fin_cases s
        exacts [R.refl' _, R.trans' hpair h21, hpair, h03]
  refine Setoid.eqvGen_le ?_
  rintro x _ (rfl | rfl)
  · exact hle (mixedSetoid_edge _)
  · obtain ⟨d, s⟩ := x
    by_cases hd : d = c
    · subst hd
      have h := mixedStep_fst (D := D) (σ := update σ d none) (d, s)
      generalize D.mixedStep (update σ d none) (d, s) = y at h ⊢
      obtain ⟨d', t⟩ := y
      obtain rfl : d' = d := h
      exact R.trans' (R.symm' (hall s)) (hall t)
    · rw [mixedStep_congr (τ := σ) (by simp [hd])]
      exact hle (mixedSetoid_step _)

theorem numMixedPieces_update_le (σ : Fin D.numCrossings → Option Bool) (c : Fin D.numCrossings) :
    D.numMixedPieces (update σ c none) ≤ D.numMixedPieces σ :=
  Setoid.card_quotient_le_of_le_o (mixedSetoid_le_update σ c)

theorem numMixedPieces_le_update_add_one (σ : Fin D.numCrossings → Option Bool)
    (c : Fin D.numCrossings) :
    D.numMixedPieces σ ≤ D.numMixedPieces (update σ c none) + 1 :=
  Setoid.card_quotient_le_add_one _ _ (update_le_sup σ c)

theorem numMixedPieces_eq_update_of_rel (h : D.mixedSetoid σ (c, 0) (c, 2)) :
    D.numMixedPieces σ = D.numMixedPieces (update σ c none) := by
  refine le_antisymm (Setoid.card_quotient_le_of_le_o ((update_le_sup σ c).trans (sup_le le_rfl
    (Setoid.eqvGen_le ?_)))) (numMixedPieces_update_le σ c)
  rintro _ _ ⟨rfl, rfl⟩
  exact h

/-- A crossing of a partial state can be smoothed in one of the two ways with its opposite slots
still in one piece. -/
theorem exists_smoothing_rel (σ : Fin D.numCrossings → Option Bool) (c : Fin D.numCrossings) :
    ∃ b, D.mixedSetoid (update σ c (some b)) (c, 0) (c, 2) := by
  by_contra hne
  simp only [not_exists] at hne
  -- close up every crossing that is left by its `A`-smoothing, and `c` as well
  let B : Finset (Fin D.numCrossings) := univ.filter fun d => d ≠ c ∧ σ d = some true
  have hm := Setoid.eqvGen_of_matchings (D.smoothPartner_involutive B)
    (D.smoothPartner_ne B) D.edge_edge D.edge_ne (c, 0)
  have hcB : c ∉ B := by simp [B]
  have hstep : ∀ b x, x.1 ≠ c →
      D.mixedSetoid (update σ c (some b)) x (D.smoothPartner B x) := by
    rintro b ⟨d, s⟩ (hd : d ≠ c)
    have hσ : update σ c (some b) d = σ d := by simp [hd]
    rcases hcase : σ d with _ | _ | _
    · exact mixedSetoid_of_eq_none (hσ.trans hcase) s _
    all_goals
      convert mixedSetoid_step (D := D) (σ := update σ c (some b)) (d, s) using 1
      simp [smoothPartner, mixedStep, hd, B, hcase]
  set RA := D.mixedSetoid (update σ c (some false))
  set RB := D.mixedSetoid (update σ c (some true))
  have hA01 : RA (c, 0) (c, 1) := by
    simpa [mixedStep] using mixedSetoid_step (D := D) (σ := update σ c (some false)) (c, 0)
  have hA23 : RA (c, 2) (c, 3) := by
    simpa [mixedStep] using mixedSetoid_step (D := D) (σ := update σ c (some false)) (c, 2)
  have hB12 : RB (c, 1) (c, 2) := by
    simpa [mixedStep] using mixedSetoid_step (D := D) (σ := update σ c (some true)) (c, 1)
  have inA : ∀ x, RA x (D.smoothPartner B x) := by
    rintro ⟨d, s⟩
    by_cases hd : d = c
    · subst hd
      fin_cases s
      · simpa [smoothPartner, hcB] using hA01
      · simpa [smoothPartner, hcB] using RA.symm' hA01
      · simpa [smoothPartner, hcB] using hA23
      · simpa [smoothPartner, hcB] using RA.symm' hA23
    · exact hstep false _ hd
  have key : ∀ x y, Relation.EqvGen (fun x y => D.edge x = y ∨
      D.smoothPartner B x = y ∧ x ≠ (c, 0) ∧ x ≠ D.smoothPartner B (c, 0)) x y →
      RA x y ∧ (RA (c, 0) x → RB x y) := by
    intro x y h
    induction h with
    | rel x y hr =>
      rcases hr with rfl | ⟨rfl, h0, h1⟩
      · exact ⟨mixedSetoid_edge _, fun _ => mixedSetoid_edge _⟩
      · refine ⟨inA x, fun hx => ?_⟩
        obtain ⟨d, s⟩ := x
        by_cases hd : d = c
        · subst hd
          refine absurd ?_ (hne false)
          fin_cases s
          · exact absurd rfl h0
          · exact absurd (by simp [smoothPartner, hcB]) h1
          · exact hx
          · exact RA.trans' hx (RA.symm' hA23)
        · exact hstep true _ hd
    | refl x => exact ⟨RA.refl' _, fun _ => RB.refl' _⟩
    | symm x y _ ih =>
      exact ⟨RA.symm' ih.1, fun hy => RB.symm' (ih.2 (RA.trans' hy (RA.symm' ih.1)))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨RA.trans' ih.1 ih'.1,
        fun hx => RB.trans' (ih.2 hx) (ih'.2 (RA.trans' hx ih.1))⟩
  have h01 : RB (c, 0) (c, 1) := by
    simpa [smoothPartner, hcB] using (key _ _ hm).2 (RA.refl' _)
  exact hne true (RB.trans' h01 hB12)

theorem exists_numMixedPieces_update_eq (hc : σ c = none) :
    ∃ b, D.numMixedPieces (update σ c (some b)) = D.numMixedPieces σ := by
  obtain ⟨b, hb⟩ := exists_smoothing_rel σ c
  refine ⟨b, ?_⟩
  rw [numMixedPieces_eq_update_of_rel hb, update_idem, ← hc, update_eq_self]

/-- A partial state made total by the smoothing `b`, where `true` is `B`. -/
def fill (b : Bool) (σ : Fin D.numCrossings → Option Bool) : Fin D.numCrossings → Option Bool :=
  fun d => some ((σ d).getD b)

theorem fill_none (b : Bool) :
    fill b (fun _ : Fin D.numCrossings => none) = fun _ => some b :=
  rfl

theorem fill_update (b b' : Bool) (σ : Fin D.numCrossings → Option Bool)
    (c : Fin D.numCrossings) :
    fill b (update σ c (some b')) = update (fill b σ) c (some b') := by
  funext d
  by_cases hd : d = c
  · subst hd; simp [fill]
  · simp [fill, hd]

theorem fill_update_self (b : Bool) (hc : σ c = none) :
    fill b (update σ c (some b)) = fill b σ := by
  rw [fill_update]
  exact update_eq_self_iff.2 (by simp [fill, hc])

theorem numMixedPieces_fill_le_update_add_one (b b' : Bool)
    (σ : Fin D.numCrossings → Option Bool) (c : Fin D.numCrossings) :
    D.numMixedPieces (fill b σ) ≤ D.numMixedPieces (fill b (update σ c (some b'))) + 1 := by
  have h := numMixedPieces_update_le (fill b (update σ c (some b'))) c
  rw [fill_update, update_idem] at h
  rw [fill_update]
  exact (numMixedPieces_le_update_add_one _ c).trans (Nat.add_le_add_right h 1)

/-- Resolving the crossings of `S`, all that are left in `σ`, by `A` and by `B`. -/
theorem numMixedPieces_fill_add_fill_le (S : Finset (Fin D.numCrossings)) :
    ∀ σ : Fin D.numCrossings → Option Bool, (∀ d, σ d = none ↔ d ∈ S) →
      D.numMixedPieces (fill false σ) + D.numMixedPieces (fill true σ) ≤
        S.card + 2 * D.numMixedPieces σ := by
  induction S using Finset.induction with
  | empty =>
    intro σ hσ
    have : ∀ b, fill b σ = σ := fun b => funext fun d => by
      rcases hd : σ d with _ | e
      · simp [hσ] at hd
      · simp [fill, hd]
    simp only [this, card_empty]
    omega
  | @insert c S hcS ih =>
    intro σ hσ
    have hc : σ c = none := (hσ c).2 (mem_insert_self c S)
    obtain ⟨b, hb⟩ := exists_numMixedPieces_update_eq hc
    have h := ih (update σ c (some b)) fun d => by
      by_cases hd : d = c
      · subst hd; simp [hcS]
      · simp [hd, hσ d]
    rw [card_insert_of_notMem hcS]
    have hF := numMixedPieces_fill_le_update_add_one false b σ c
    have hT := numMixedPieces_fill_le_update_add_one true b σ c
    rw [hb] at h
    cases b
    · rw [fill_update_self false hc] at h; omega
    · rw [fill_update_self true hc] at h; omega

theorem numClassesUnder_turn_eq (D : UnorientedDiagram) :
    numClassesUnder D.edge D.turn = D.numMixedPieces fun _ => none := by
  have h : D.turn = D.mixedStep fun _ => none := funext fun _ => rfl
  rw [h, numMixedPieces, numClassesUnder_eq_card_quotient D.edge_injective]
  rw [← h]
  intro x y hxy
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hxy
  exact Prod.ext h1 (add_right_cancel h2)

theorem numPieces_eq (D : UnorientedDiagram) :
    D.numPieces = (D.numMixedPieces fun _ => none) + D.numFreeCircles := by
  rw [numPieces, numClassesUnder_turn_eq]

theorem stateCircles_eq_numMixedPieces (D : UnorientedDiagram)
    (B : Finset (Fin D.numCrossings)) :
    D.stateCircles B = D.numMixedPieces (fun d => some (decide (d ∈ B))) + D.numFreeCircles := by
  rw [stateCircles_eq, numMixedPieces]
  have : D.smoothPartner B = D.mixedStep fun d => some (decide (d ∈ B)) := by
    funext ⟨d, s⟩
    by_cases h : d ∈ B <;> simp [smoothPartner, mixedStep, h]
  rw [stateSetoid, mixedSetoid, this]

/-- The all-`A` and all-`B` states of a diagram with `n` crossings in `k` pieces have together at
most `n + 2k` circles. -/
theorem stateCircles_empty_add_univ_le (D : UnorientedDiagram) :
    D.stateCircles ∅ + D.stateCircles univ ≤ D.numCrossings + 2 * D.numPieces := by
  have h := numMixedPieces_fill_add_fill_le (D := D) univ (fun _ => none) (by simp)
  rw [stateCircles_eq_numMixedPieces, stateCircles_eq_numMixedPieces, numPieces_eq]
  simp [fill_none] at h ⊢
  omega

/-- If one arc at `c` meets the other in the all-`A` state although the `B`-smoothing at `c`
does not cut the diagram, or the same with `A` and `B` exchanged, the bound is not attained. -/
theorem stateCircles_add_lt_of_rel (D : UnorientedDiagram) (c : Fin D.numCrossings) (b : Bool)
    (hk : D.numMixedPieces (update (fun _ => none) c (some !b)) = D.numMixedPieces fun _ => none)
    (hrel : D.mixedSetoid (fun _ => some b) (c, 0) (c, 2)) :
    D.stateCircles ∅ + D.stateCircles univ < D.numCrossings + 2 * D.numPieces := by
  set σ₀ : Fin D.numCrossings → Option Bool := fun _ => none
  have h := numMixedPieces_fill_add_fill_le (D := D) (univ.erase c) (update σ₀ c (some !b))
    fun d => by by_cases hd : d = c <;> simp [hd, σ₀]
  rw [hk, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin] at h
  have hsame : fill (!b) (update σ₀ c (some !b)) = fill (!b) σ₀ := fill_update_self _ rfl
  have hle : D.numMixedPieces (fill b σ₀) ≤
      D.numMixedPieces (fill b (update σ₀ c (some !b))) := by
    have h1 := numMixedPieces_eq_update_of_rel (D := D) (c := c) (σ := fill b σ₀)
      hrel
    have h2 := numMixedPieces_update_le (fill b (update σ₀ c (some !b))) c
    rw [fill_update, update_idem, ← h1] at h2
    rw [fill_update]
    exact h2
  rw [stateCircles_eq_numMixedPieces, stateCircles_eq_numMixedPieces, numPieces_eq]
  have := c.pos
  cases b <;> simp only [Bool.not_false, Bool.not_true, σ₀, fill_none] at h hsame hle ⊢ <;>
    simp only [hsame] at h <;> simp <;> omega

end Canon.UnorientedDiagram
