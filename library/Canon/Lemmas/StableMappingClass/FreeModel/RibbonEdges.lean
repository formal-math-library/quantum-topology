/-
Boundary steps and edges in the ribbon cyclic order.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.RibbonOrder

/-!
# Boundary steps and edges of the ribbon order

## Main results

* `toWord_surfaceRelator`: the relator is the reduced word `a₀ b₀ a₀⁻¹ b₀⁻¹ a₁ ⋯`.
* `ribbonKey_surfaceRelator_le`: it has the smallest key, so that no element lies strictly
  between `u` and `u * surfaceRelator g` (`not_ribbonBtw_mul_surfaceRelator`).
* `ribbonBtw_edge_iff`: two neighbouring vertices off an edge of the tree lie on the same side of
  it.
-/

namespace StableMappingClass.FreeModel

open Surface

variable {g : ℕ}

/-- The letters of the relator in their order. -/
def boundaryLetters (g : ℕ) : List ((Fin g ⊕ Fin g) × Bool) :=
  (List.ofFn fun k : Fin g =>
    [(Sum.inl k, true), (Sum.inr k, true), (Sum.inl k, false), (Sum.inr k, false)]).flatten

/-- The list `L` starts at the position `n`, and each letter is followed by the half-edge next to
its reverse, up to the marked point. -/
def FollowsBoundary : ℕ → List ((Fin g ⊕ Fin g) × Bool) → Prop
  | n, [] => n = 4 * g
  | n, t :: L => letterRank t = n ∧ FollowsBoundary (letterRank (t.1, !t.2) + 1) L

/-- The handles from the `k`-th on follow the boundary. -/
theorem followsBoundary_handles : ∀ (m : ℕ) (f : Fin m → Fin g) (k : ℕ),
    (∀ i, (f i : ℕ) = k + i) → k + m = g → FollowsBoundary (4 * k) (List.ofFn fun i =>
      [(Sum.inl (f i), true), (Sum.inr (f i), true), (Sum.inl (f i), false),
        (Sum.inr (f i), false)]).flatten
  | 0, _, k, _, hk => by simp [FollowsBoundary]; omega
  | m + 1, f, k, hf, hk => by
    have h0 : (f 0 : ℕ) = k := by simpa using hf 0
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append,
      FollowsBoundary, letterRank, Bool.not_true, Bool.not_false, h0, true_and]
    exact followsBoundary_handles m (fun i => f i.succ) (k + 1)
      (fun i => by rw [hf, Fin.val_succ]; omega) (by omega)

/-- The letters of the relator follow the boundary. -/
theorem followsBoundary_boundaryLetters (g : ℕ) : FollowsBoundary 0 (boundaryLetters g) :=
  followsBoundary_handles g id 0 (by simp) (by simp)

/-- A list that follows the boundary is a reduced word. -/
theorem FollowsBoundary.isReduced {n : ℕ} {L : List ((Fin g ⊕ Fin g) × Bool)}
    (h : FollowsBoundary n L) : FreeGroup.IsReduced L := by
  induction L generalizing n with
  | nil => exact FreeGroup.IsReduced.nil
  | cons t L ih =>
    cases L with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons s L =>
      refine FreeGroup.isReduced_cons_cons.2 ⟨fun h₁ => ?_, ih h.2⟩
      by_contra h₂
      have hs : s = (t.1, !t.2) := Prod.ext h₁.symm (Bool.eq_not.2 (Ne.symm h₂))
      have hr := h.2.1
      rw [hs] at hr
      omega

/-- The letters spell the relator. -/
theorem mk_boundaryLetters (g : ℕ) : FreeGroup.mk (boundaryLetters g) = surfaceRelator g := by
  have key : ∀ Ls : List (List ((Fin g ⊕ Fin g) × Bool)),
      FreeGroup.mk Ls.flatten = (Ls.map FreeGroup.mk).prod := by
    intro Ls
    induction Ls with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons L Ls ih => simp [← ih, FreeGroup.mul_mk]
  rw [boundaryLetters, key, List.map_ofFn, surfaceRelator]
  congr 2

/-- The reduced word of the relator. -/
theorem toWord_surfaceRelator (g : ℕ) : (surfaceRelator g).toWord = boundaryLetters g := by
  rw [← mk_boundaryLetters, FreeGroup.toWord_mk]
  exact (followsBoundary_boundaryLetters g).isReduced.reduce_eq

/-- The relator is not trivial in positive genus. -/
theorem surfaceRelator_ne_one (hg : 0 < g) : surfaceRelator g ≠ 1 := fun h => by
  have := toWord_surfaceRelator g
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  simp [h, boundaryLetters, List.ofFn_succ] at this

/-- A word that follows the boundary has the smallest turns. -/
theorem FollowsBoundary.wordKey_le {n r : ℕ} {L L' : List ((Fin g ⊕ Fin g) × Bool)}
    (hL : FollowsBoundary n L) (hr : r ≤ n) (hred : FreeGroup.IsReduced L')
    (hhead : ∀ t, L'.head? = some t → n ≤ turn g r (letterRank t)) :
    wordKey r L ≤ wordKey r L' := by
  induction L generalizing n r L' with
  | nil =>
    cases L' with
    | nil => exact le_rfl
    | cons s L' =>
      have h := hhead s rfl
      have hn : n = 4 * g := hL
      have := letterRank_lt s
      refine (List.cons_lt_cons_iff.2 (Or.inl ?_)).le
      simp only [turn] at h ⊢
      split_ifs at h ⊢ <;> omega
  | cons t L ih =>
    obtain ⟨ht, htail⟩ := hL
    have := letterRank_lt t
    cases L' with
    | nil =>
      refine (List.cons_lt_cons_iff.2 (Or.inl ?_)).le
      simp only [turn]
      split_ifs <;> omega
    | cons s L' =>
      have h := hhead s rfl
      have := letterRank_lt s
      by_cases hts : t = s
      · subst hts
        refine not_lt.1 fun hlt =>
            absurd ((List.cons_lt_cons_iff.1 hlt).resolve_left (lt_irrefl _)).2 (not_lt.2 ?_)
        refine ih htail (Nat.le_succ _) hred.of_cons fun u hu => ?_
        have hne : letterRank u ≠ letterRank (t.1, !t.2) := fun he => by
          obtain rfl := letterRank_injective he
          cases L' with
          | nil => simp at hu
          | cons v L' =>
            obtain rfl : v = (t.1, !t.2) := by simpa using hu
            simpa using (FreeGroup.isReduced_cons_cons.1 hred).1
        have := letterRank_lt (t.1, !t.2)
        simp only [turn]
        split_ifs <;> omega
      · refine (List.cons_lt_cons_iff.2 (Or.inl ?_)).le
        have : letterRank t ≠ letterRank s := fun e => hts (letterRank_injective e)
        simp only [turn] at h ⊢
        split_ifs at h ⊢ <;> omega

/-- The relator has the smallest key. -/
theorem ribbonKey_surfaceRelator_le (w : FreeGroup (Fin g ⊕ Fin g)) :
    ribbonKey (surfaceRelator g) ≤ ribbonKey w := by
  rw [ribbonKey, toWord_surfaceRelator]
  exact (followsBoundary_boundaryLetters g).wordKey_le le_rfl FreeGroup.isReduced_toWord
    (by simp)

/-- No element lies strictly between `u` and `u * surfaceRelator g`. -/
theorem not_ribbonBtw_mul_surfaceRelator (u r : FreeGroup (Fin g ⊕ Fin g)) :
    ¬RibbonBtw u r (u * surfaceRelator g) := fun h => by
  rw [← ribbonBtw_mul_left u⁻¹, inv_mul_cancel, inv_mul_cancel_left, ribbonBtw_one_left] at h
  exact absurd h.2.2 (not_lt.2 (ribbonKey_surfaceRelator_le _))

/-- Words that differ in the last letter lie on the same side of a letter. -/
theorem wordKey_lt_letter_iff_append (t x : (Fin g ⊕ Fin g) × Bool)
    {L : List ((Fin g ⊕ Fin g) × Bool)} (hnil : L ≠ []) (ht : L ≠ [t]) :
    wordKey 0 L < [letterRank t, 4 * g] ↔ wordKey 0 (L ++ [x]) < [letterRank t, 4 * g] := by
  match L, hnil, ht with
  | [a], _, ht =>
    have : letterRank a ≠ letterRank t := fun e => ht (by rw [letterRank_injective e])
    simp [wordKey, List.cons_lt_cons_iff, this]
  | a :: b :: L, _, _ =>
    simp [wordKey, List.cons_lt_cons_iff]

/-- Neighbours in the tree lie on the same side of an edge at `1` that contains neither. -/
theorem ribbonKey_lt_letter_iff (t x : (Fin g ⊕ Fin g) × Bool)
    {r : FreeGroup (Fin g ⊕ Fin g)} (hr : r ≠ 1) (hrt : r ≠ FreeGroup.mk [t])
    (hs : r * FreeGroup.mk [x] ≠ 1) (hst : r * FreeGroup.mk [x] ≠ FreeGroup.mk [t]) :
    ribbonKey r < ribbonKey (FreeGroup.mk [t]) ↔
      ribbonKey (r * FreeGroup.mk [x]) < ribbonKey (FreeGroup.mk [t]) := by
  have ht : ribbonKey (FreeGroup.mk [t]) = [letterRank t, 4 * g] := by
    rw [ribbonKey, FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq]
    simp [wordKey]
  rw [ht]
  have hne : ∀ {v : FreeGroup (Fin g ⊕ Fin g)}, v ≠ 1 → v ≠ FreeGroup.mk [t] →
      v.toWord ≠ [] ∧ v.toWord ≠ [t] := fun {v} h h' =>
    ⟨fun e => h (FreeGroup.toWord_eq_nil_iff.1 e),
      fun e => h' (by rw [← FreeGroup.mk_toWord (x := v), e])⟩
  obtain ⟨hr₁, hr₂⟩ := hne hr hrt
  obtain ⟨hs₁, hs₂⟩ := hne hs hst
  have hmul : (r * FreeGroup.mk [x]).toWord = FreeGroup.reduce (r.toWord ++ [x]) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := r), FreeGroup.mul_mk, FreeGroup.toWord_mk]
  have hred : FreeGroup.IsReduced r.toWord := FreeGroup.isReduced_toWord
  rcases List.eq_nil_or_concat r.toWord with hL | ⟨L', y, hL⟩
  · exact absurd hL hr₁
  rw [List.concat_eq_append] at hL
  by_cases hy : y = (x.1, !x.2)
  · have hs' : (r * FreeGroup.mk [x]).toWord = L' := by
      have hL' : FreeGroup.IsReduced L' :=
        hred.infix (hL ▸ (List.prefix_append L' [y]).isInfix)
      rw [hmul, hL, hy]
      refine (FreeGroup.reduce.Step.eq ?_).trans hL'.reduce_eq
      have := FreeGroup.Red.Step.not (L₁ := L') (L₂ := []) (x := x.1) (b := !x.2)
      simpa using this
    have := wordKey_lt_letter_iff_append t y (hs' ▸ hs₁) (hs' ▸ hs₂)
    simp only [ribbonKey, hs', hL]
    exact this.symm
  · have hs' : (r * FreeGroup.mk [x]).toWord = r.toWord ++ [x] := by
      rw [hmul]
      refine FreeGroup.IsReduced.reduce_eq ?_
      rw [FreeGroup.IsReduced, List.isChain_append]
      refine ⟨hred, List.isChain_singleton _, fun a ha b hb => ?_⟩
      obtain rfl : y = a := by simpa [hL] using ha
      obtain rfl : x = b := by simpa using hb
      intro h₁
      by_contra h₂
      exact hy (Prod.ext h₁ (Bool.eq_not.2 h₂))
    simp only [ribbonKey, hs']
    exact wordKey_lt_letter_iff_append t x hr₁ hr₂

/-- Two neighbouring vertices off an edge lie on the same side of it. -/
theorem ribbonBtw_edge_iff (u : FreeGroup (Fin g ⊕ Fin g)) (t x : (Fin g ⊕ Fin g) × Bool)
    {r : FreeGroup (Fin g ⊕ Fin g)} (hr : r ≠ u) (hrt : r ≠ u * FreeGroup.mk [t])
    (hs : r * FreeGroup.mk [x] ≠ u) (hst : r * FreeGroup.mk [x] ≠ u * FreeGroup.mk [t]) :
    RibbonBtw u r (u * FreeGroup.mk [t]) ↔
      RibbonBtw u (r * FreeGroup.mk [x]) (u * FreeGroup.mk [t]) := by
  rw [← ribbonBtw_mul_left u⁻¹ u r, ← ribbonBtw_mul_left u⁻¹ u (r * FreeGroup.mk [x]),
    inv_mul_cancel, inv_mul_cancel_left, ← mul_assoc, ribbonBtw_one_left, ribbonBtw_one_left]
  have h₁ : u⁻¹ * r ≠ 1 := fun h => hr (inv_mul_eq_one.1 h).symm
  have h₂ : u⁻¹ * r ≠ FreeGroup.mk [t] := fun h => hrt (by rw [← h, mul_inv_cancel_left])
  have h₃ : u⁻¹ * r * FreeGroup.mk [x] ≠ 1 := fun h =>
    hs (inv_mul_eq_one.1 (by rwa [← mul_assoc])).symm
  have h₄ : u⁻¹ * r * FreeGroup.mk [x] ≠ FreeGroup.mk [t] := fun h =>
    hst (by rw [← h, ← mul_assoc, mul_inv_cancel_left])
  simp only [ne_eq, h₁, h₃, not_false_eq_true, true_and, and_congr_right_iff]
  exact fun _ => ribbonKey_lt_letter_iff t x h₁ h₂ h₃ h₄

end StableMappingClass.FreeModel
