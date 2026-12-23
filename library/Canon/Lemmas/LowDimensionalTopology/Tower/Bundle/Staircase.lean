/-
The staircase coordinates of a product of a triangle with an interval.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseFlags
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn

/-!
# The staircase

A point over a triangle with ordered corners is given by weights on the corners and a signed
level of absolute value at most their sum.  On the chains of the cells (corner, level) it has the
weights: at the end of the sign of the level the level is filled up from the first corner, the
rest is at the whole.  Any weights on a chain come this way from their sums and signed sum.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.sideSign`, `endWeight`, `stair`, `levelSums`, `signedSum`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.levelSums_stair`, `signedSum_stair`, `isBelow_of_stair_ne_zero`,
  `stair_sums`: the staircase and the sums are inverse.
* `LowDimensionalTopology.Tower.Bundle.stair_flip`, `stair_pushforward`: changes of side and of corners.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- The level seen from an end. -/
def sideSign (b : Bool) (z : ℝ) : ℝ :=
  if b then z else -z

/-- The weight below a corner. -/
def weightBelow (Y : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < k), Y j

/-- The part of a level that falls to a corner. -/
def endWeight (Y : Fin 3 → ℝ) (z : ℝ) (k : Fin 3) : ℝ :=
  min (Y k) (max 0 (z - weightBelow Y k))

/-- The staircase. -/
def stair (Y : Fin 3 → ℝ) (z : ℝ) : Fin 3 × Level → ℝ
  | (k, some b) => endWeight Y (sideSign b z) k
  | (k, none) => Y k - endWeight Y z k - endWeight Y (-z) k

/-- The sums over the levels. -/
def levelSums (W : Fin 3 × Level → ℝ) (k : Fin 3) : ℝ :=
  ∑ l, W (k, l)

/-- The weight at the upper end less that at the lower. -/
def signedSum (W : Fin 3 × Level → ℝ) : ℝ :=
  ∑ k, (W (k, some true) - W (k, some false))

variable {Y : Fin 3 → ℝ} {z : ℝ}

theorem levelSums_stair (Y : Fin 3 → ℝ) (z : ℝ) : levelSums (stair Y z) = Y := by
  funext k
  simp [levelSums, stair, Fintype.sum_option, sideSign]

theorem endWeight_of_nonpos (hY : ∀ k, 0 ≤ Y k) {k : Fin 3} (hz : z ≤ 0) :
    endWeight Y z k = 0 := by
  have : 0 ≤ weightBelow Y k := Finset.sum_nonneg fun j _ => hY j
  rw [endWeight, max_eq_left (by linarith), min_eq_right (hY k)]

theorem endWeight_nonneg (hY : ∀ k, 0 ≤ Y k) (k : Fin 3) : 0 ≤ endWeight Y z k :=
  le_min (hY k) (le_max_left _ _)

theorem endWeight_eq_zero {k : Fin 3} (hk : Y k = 0) : endWeight Y z k = 0 := by
  rw [endWeight, hk, min_eq_left (le_max_left _ _)]

theorem stair_eq_zero {k : Fin 3} (hk : Y k = 0) (l : Level) : stair Y z (k, l) = 0 := by
  cases l <;> simp [stair, endWeight_eq_zero hk, hk]

theorem stair_nonneg (hY : ∀ k, 0 ≤ Y k) (p : Fin 3 × Level) : 0 ≤ stair Y z p := by
  obtain ⟨k, l⟩ := p
  cases l with
  | some b => exact endWeight_nonneg hY k
  | none =>
    rcases le_total z 0 with h | h
    · have := endWeight_of_nonpos hY (k := k) h
      have h₂ : endWeight Y (-z) k ≤ Y k := min_le_left _ _
      simp only [stair]
      linarith
    · have := endWeight_of_nonpos hY (k := k) (neg_nonpos.2 h)
      have h₂ : endWeight Y z k ≤ Y k := min_le_left _ _
      simp only [stair]
      linarith

theorem weightBelow_zero : weightBelow Y 0 = 0 := by
  simp [weightBelow]

theorem weightBelow_one : weightBelow Y 1 = Y 0 := by
  rw [weightBelow, show Finset.univ.filter (· < (1 : Fin 3)) = {0} by decide, Finset.sum_singleton]

theorem weightBelow_two : weightBelow Y 2 = Y 0 + Y 1 := by
  simp [weightBelow, show Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} by decide]

/-- The parts of a level add up to it. -/
theorem sum_endWeight (hY : ∀ k, 0 ≤ Y k) (h₀ : 0 ≤ z) (h₁ : z ≤ ∑ k, Y k) :
    ∑ k, endWeight Y z k = z := by
  have := hY 0
  have := hY 1
  have := hY 2
  rw [Fin.sum_univ_three] at h₁
  simp only [Fin.sum_univ_three, endWeight, weightBelow_zero, weightBelow_one, weightBelow_two]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem signedSum_stair (hY : ∀ k, 0 ≤ Y k) (hz : |z| ≤ ∑ k, Y k) :
    signedSum (stair Y z) = z := by
  rw [abs_le] at hz
  simp only [signedSum, stair, sideSign, if_true, Bool.false_eq_true, if_false,
    Finset.sum_sub_distrib]
  rcases le_total z 0 with h | h
  · rw [Finset.sum_eq_zero fun k _ => endWeight_of_nonpos hY h,
      sum_endWeight hY (neg_nonneg.2 h) (by linarith)]
    ring
  · rw [sum_endWeight hY h hz.2,
      Finset.sum_eq_zero fun k _ => endWeight_of_nonpos hY (neg_nonpos.2 h)]
    ring

/-- **The staircase runs on a chain.** -/
theorem isBelow_of_stair_ne_zero (hY : ∀ k, 0 ≤ Y k) {p q : Fin 3 × Level}
    (hp : stair Y z p ≠ 0) (hq : stair Y z q ≠ 0) : IsBelow p q ∨ IsBelow q p := by
  have hside : ∀ {b : Bool} {k : Fin 3}, stair Y z (k, some b) ≠ 0 →
      weightBelow Y k < sideSign b z := fun {b k} h => by
    by_contra g
    refine h ?_
    rw [stair, endWeight, max_eq_left (by linarith), min_eq_right (hY k)]
  have hsame : ∀ {b b' : Bool} {k k' : Fin 3}, stair Y z (k, some b) ≠ 0 →
      stair Y z (k', some b') ≠ 0 → b = b' := fun {b b' k k'} h h' => by
    have h₁ := (Finset.sum_nonneg fun j _ => hY j).trans_lt (hside h)
    have h₂ := (Finset.sum_nonneg fun j _ => hY j).trans_lt (hside h')
    cases b <;> cases b' <;> simp [sideSign] at h₁ h₂ ⊢ <;> linarith
  have hfull : ∀ {b : Bool} {i j : Fin 3}, stair Y z (j, some b) ≠ 0 → i < j →
      stair Y z (i, none) = 0 := fun {b i j} h hij => by
    have hb := hside h
    have hle : weightBelow Y i + Y i ≤ weightBelow Y j := by
      refine le_of_eq_of_le (?_ : _ = ∑ l ∈ insert i (Finset.univ.filter (· < i)), Y l)
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => hY l)
      · rw [Finset.sum_insert (by simp), add_comm]
        rfl
      · intro l hl
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rcases hl with rfl | hl
        exacts [hij, hl.trans hij]
    have h₀ : (0 : ℝ) ≤ weightBelow Y i := Finset.sum_nonneg fun l _ => hY l
    have := hY i
    cases b with
    | true =>
      simp only [sideSign, if_true] at hb
      have hz : (0 : ℝ) ≤ z := by linarith
      simp only [stair, endWeight_of_nonpos hY (k := i) (neg_nonpos.2 hz)]
      rw [endWeight, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    | false =>
      simp only [sideSign, Bool.false_eq_true, if_false] at hb
      have hz : z ≤ 0 := by linarith
      simp only [stair, endWeight_of_nonpos hY (k := i) hz]
      rw [endWeight, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
  obtain ⟨k, _ | b⟩ := p <;> obtain ⟨k', _ | b'⟩ := q
  · exact (le_total k k').imp (fun h => ⟨h, Or.inl rfl⟩) fun h => ⟨h, Or.inl rfl⟩
  · rcases lt_or_ge k k' with h | h
    · exact absurd (hfull hq h) hp
    · exact Or.inr ⟨h, Or.inl rfl⟩
  · rcases lt_or_ge k' k with h | h
    · exact absurd (hfull hp h) hq
    · exact Or.inl ⟨h, Or.inl rfl⟩
  · rcases le_total k k' with h | h
    · exact Or.inl ⟨h, Or.inr (by rw [hsame hp hq])⟩
    · exact Or.inr ⟨h, Or.inr (by rw [hsame hp hq])⟩

/-- **Weights on a chain are the staircase of their sums.** -/
theorem stair_sums {W : Fin 3 × Level → ℝ} (h0 : ∀ p, 0 ≤ W p)
    (hW : ∀ p q, W p ≠ 0 → W q ≠ 0 → IsBelow p q ∨ IsBelow q p) :
    stair (levelSums W) (signedSum W) = W := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ k, W (k, some !b) = 0 := by
    by_contra! h
    obtain ⟨k, hk⟩ := h true
    obtain ⟨k', hk'⟩ := h false
    rcases hW _ _ hk hk' with ⟨-, g | g⟩ | ⟨-, g | g⟩ <;> simp at g
  have hex : ∀ i j, i < j → W (i, none) = 0 ∨ W (j, some b) = 0 := fun i j hij => by
    by_contra! g
    rcases hW _ _ g.1 g.2 with ⟨-, e | e⟩ | ⟨e, -⟩
    · simp at e
    · simp at e
    · exact absurd e (not_le.2 hij)
  set e := fun k => W (k, some b)
  set n := fun k => W (k, none)
  have hsum : ∀ k, levelSums W k = e k + n k := fun k => by
    have := hb k
    cases b <;> simp_all [levelSums, Fintype.sum_option, e, n] <;> ring
  have hz : signedSum W = sideSign b (e 0 + e 1 + e 2) := by
    have := hb 0
    have := hb 1
    have := hb 2
    cases b <;> simp_all [signedSum, Fin.sum_univ_three, sideSign, e]
  have hY : ∀ k, 0 ≤ levelSums W k := fun k => Finset.sum_nonneg fun l _ => h0 _
  have hzero : sideSign (!b) (signedSum W) ≤ 0 := by
    rw [hz]
    have := h0 (0, some b)
    have := h0 (1, some b)
    have := h0 (2, some b)
    cases b <;> simp [sideSign, e] <;> linarith
  have hmain : ∀ k, endWeight (levelSums W) (sideSign b (signedSum W)) k = e k := by
    have hs : sideSign b (signedSum W) = e 0 + e 1 + e 2 := by
      rw [hz]; cases b <;> simp [sideSign]
    have a₀ : 0 ≤ e 0 := h0 _
    have a₁ : 0 ≤ e 1 := h0 _
    have a₂ : 0 ≤ e 2 := h0 _
    have c₀ : 0 ≤ n 0 := h0 _
    have c₁ : 0 ≤ n 1 := h0 _
    have c₂ : 0 ≤ n 2 := h0 _
    have hex' : ∀ i j, i < j → n i = 0 ∨ e j = 0 := hex
    intro k
    rw [hs]
    rcases hex' 0 1 (by decide) with g₁ | g₁ <;> rcases hex' 0 2 (by decide) with g₂ | g₂ <;>
      rcases hex' 1 2 (by decide) with g₃ | g₃
    all_goals
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl <;>
        simp only [endWeight, weightBelow_zero, weightBelow_one, weightBelow_two, hsum] <;>
        simp only [min_def, max_def] <;> split_ifs <;> linarith
  funext ⟨k, l⟩
  cases l with
  | some b' =>
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact hmain k
    · rw [hb k]
      exact endWeight_of_nonpos hY hzero
  | none =>
    have h₁ := hmain k
    have h₂ := endWeight_of_nonpos hY (k := k) hzero
    have h₃ := hsum k
    cases b <;> simp only [sideSign, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true,
      if_false] at h₁ h₂ <;> simp only [stair] <;> linarith

/-- The sides exchanged. -/
theorem stair_flip (Y : Fin 3 → ℝ) (z : ℝ) (ε : Bool) (k : Fin 3) (l : Level) :
    stair Y (sideSign (!ε) z) (k, l) = stair Y z (k, flipLevel ε l) := by
  cases l with
  | none => cases ε <;> simp [stair, sideSign, flipLevel]; ring
  | some b => cases ε <;> cases b <;> simp [stair, sideSign, flipLevel]

/-- The corners renamed in the same order. -/
theorem stair_pushforward (r : Fin 3 → Fin 3)
    (hr : ∀ i k, Y i ≠ 0 → Y k ≠ 0 → i < k → r i < r k) (j : Fin 3) (l : Level) :
    stair (fun j => ∑ k, if r k = j then Y k else 0) z (j, l) =
      ∑ k, if r k = j then stair Y z (k, l) else 0 := by
  classical
  set Y' := fun j => ∑ k, if r k = j then Y k else 0
  have hinj : ∀ i k, Y i ≠ 0 → Y k ≠ 0 → r i = r k → i = k := fun i k hi hk e => by
    rcases lt_trichotomy i k with g | g | g
    exacts [absurd e (hr i k hi hk g).ne, g, absurd e.symm (hr k i hk hi g).ne]
  by_cases hj : ∃ k, r k = j ∧ Y k ≠ 0
  · obtain ⟨k, rfl, hk⟩ := hj
    have hone : ∀ f : Fin 3 → ℝ, (∀ i, Y i = 0 → f i = 0) →
        (∑ i, if r i = r k then f i else 0) = f k := fun f hf => by
      rw [Finset.sum_eq_single k (fun i _ hik => ?_) (by simp), if_pos rfl]
      split_ifs with e
      · exact hf i (by_contra fun hi => hik (hinj i k hi hk e))
      · rfl
    have hY' : Y' (r k) = Y k := hone Y fun _ h => h
    have hbelow : weightBelow Y' (r k) = weightBelow Y k := by
      simp only [weightBelow, Y']
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      by_cases hi : Y i = 0
      · simp [hi]
      · refine if_congr ?_ rfl rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun g => ?_, hr i k hi hk⟩
        rcases lt_trichotomy i k with e | rfl | e
        exacts [e, absurd g (lt_irrefl _), absurd g (hr k i hk hi e).asymm]
    have hend : ∀ w, endWeight Y' w (r k) = endWeight Y w k := fun w => by
      rw [endWeight, endWeight, hY', hbelow]
    rw [hone (fun i => stair Y z (i, l)) fun i hi => stair_eq_zero hi l]
    cases l <;> simp [stair, hend, hY']
  · push Not at hj
    have hY' : Y' j = 0 := Finset.sum_eq_zero fun k _ => by
      split_ifs with e
      exacts [hj k e, rfl]
    rw [stair_eq_zero hY' l, Finset.sum_eq_zero fun k _ => ?_]
    split_ifs with e
    exacts [stair_eq_zero (hj k e) l, rfl]

/-- The staircase is continuous. -/
theorem continuous_stair : Continuous fun p : (Fin 3 → ℝ) × ℝ => stair p.1 p.2 := by
  refine continuous_pi fun ⟨k, l⟩ => ?_
  have h : ∀ g : (Fin 3 → ℝ) × ℝ → ℝ, Continuous g →
      Continuous fun p : (Fin 3 → ℝ) × ℝ => endWeight p.1 (g p) k := fun g hg => by
    unfold endWeight weightBelow
    fun_prop
  cases l with
  | none =>
    exact (((continuous_apply k).comp continuous_fst).sub (h _ continuous_snd)).sub
      (h _ continuous_snd.neg)
  | some b =>
    cases b
    · exact h _ continuous_snd.neg
    · exact h _ continuous_snd

/-- The staircase has boundedly many pieces. -/
theorem hasPiecesOn_stair :
    HasPiecesOn 729 (fun p : (Fin 3 → ℝ) × ℝ => stair p.1 p.2) univ := by
  classical
  let L₁ : Fin 3 → ((Fin 3 → ℝ) × ℝ →ₗ[ℝ] ℝ) := fun k =>
    (LinearMap.proj k).comp (LinearMap.fst ℝ _ _)
  let L₂ : Fin 3 → ((Fin 3 → ℝ) × ℝ →ₗ[ℝ] ℝ) := fun k =>
    ∑ j ∈ Finset.univ.filter (· < k), L₁ j
  let pick : Fin 3 × Bool → Fin 3 → ((Fin 3 → ℝ) × ℝ →ₗ[ℝ] ℝ) := fun q =>
    ![L₁ q.1, 0, (if q.2 then LinearMap.snd ℝ _ _ else -LinearMap.snd ℝ _ _) - L₂ q.1]
  let T : (Fin 3 × Bool → Fin 3) → ((Fin 3 → ℝ) × ℝ →ₗ[ℝ] Fin 3 × Level → ℝ) := fun c =>
    LinearMap.pi fun p => match p.2 with
      | some b => pick (p.1, b) (c (p.1, b))
      | none => L₁ p.1 - pick (p.1, true) (c (p.1, true)) - pick (p.1, false) (c (p.1, false))
  let e : Fin 729 ≃ (Fin 3 × Bool → Fin 3) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (T (e i)).toAffineMap, fun p _ => ?_⟩
  have hL₂ : ∀ k, L₂ k p = weightBelow p.1 k := fun k => by simp [L₂, L₁, weightBelow]
  have hone : ∀ q : Fin 3 × Bool, ∃ i, pick q i p = endWeight p.1 (sideSign q.2 p.2) q.1 := by
    rintro ⟨k, b⟩
    by_cases h₁ : p.1 k ≤ max 0 (sideSign b p.2 - weightBelow p.1 k)
    · exact ⟨0, by simp [pick, endWeight, h₁, L₁]⟩
    · by_cases h₂ : sideSign b p.2 - weightBelow p.1 k ≤ 0
      · rw [max_eq_left h₂] at h₁
        exact ⟨1, by simp [pick, endWeight, max_eq_left h₂, min_eq_right (not_le.1 h₁).le]⟩
      · refine ⟨2, ?_⟩
        rw [endWeight, min_eq_right (not_le.1 h₁).le, max_eq_right (not_le.1 h₂).le]
        cases b <;> simp [pick, sideSign, hL₂]
  choose c hc using hone
  refine ⟨e.symm c, funext fun ⟨k, l⟩ => ?_⟩
  simp only [Equiv.apply_symm_apply, LinearMap.coe_toAffineMap, T, LinearMap.pi_apply]
  cases l with
  | none => simp [stair, hc, sideSign, L₁]
  | some b => simp [stair, hc]

end LowDimensionalTopology.Tower.Bundle
