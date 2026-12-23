import Canon.Models.TangleStacking.StackingSlotSpec

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

variable (T₁ T₂ h) in
/-- The straight width of the composite: the switching width over one more than the longest
chain. -/
def stackEps : ℝ :=
  stackWidth T₁ T₂ / ((Finset.univ.sup fun i : Fin (stackBands T₁ T₂ h) => bandLen T₁ T₂ h i) + 1)

/-- The straight width is positive. -/
theorem stackEps_pos : 0 < stackEps T₁ T₂ h := by
  unfold stackEps
  have := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  positivity

/-- Within the straight width, a chain is within the switching width of its end. -/
theorem bandLen_mul_lt (i : Fin (stackBands T₁ T₂ h)) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x < stackEps T₁ T₂ h) : (bandLen T₁ T₂ h i : ℝ) * x < stackWidth T₁ T₂ := by
  set N := Finset.univ.sup fun i : Fin (stackBands T₁ T₂ h) => bandLen T₁ T₂ h i
  have hle : (bandLen T₁ T₂ h i : ℝ) ≤ N := by
    exact_mod_cast Finset.le_sup (f := fun i => bandLen T₁ T₂ h i) (Finset.mem_univ i)
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hw := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  have hx' : x * (N + 1) < stackWidth T₁ T₂ := by
    have := (lt_div_iff₀ hN).1 hx
    linarith
  nlinarith

/-- Within the straight width, twice the distance is within every strip width. -/
theorem two_mul_lt_normalEps {x : ℝ} (hx0 : 0 ≤ x) (hx : x < stackEps T₁ T₂ h)
    (p : StackPiece T₁ T₂) : 2 * x < pieceEps T₁ T₂ p := by
  have h1 : stackEps T₁ T₂ h ≤ stackWidth T₁ T₂ := by
    unfold stackEps
    exact div_le_self (stackWidth_pos (T₁ := T₁) (T₂ := T₂)).le (by
      have : (0 : ℝ) ≤ ((Finset.univ.sup fun i : Fin (stackBands T₁ T₂ h) =>
        bandLen T₁ T₂ h i : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have h2 := stackWidth_le_eps (T₁ := T₁) (T₂ := T₂) p
  have h3 := pieceEps_pos p
  linarith

/-- The first half of `straight` for the composite bands. -/
theorem stackBand_straight (i : Fin (stackBands T₁ T₂ h)) (e : Bool) (t s : I)
    (ht : |(t : ℝ) - (if e then 1 else 0)| < stackEps T₁ T₂ h) :
    match stackSlot T₁ T₂ h (i, e) with
    | .inl k => stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ)) =
        ribbonEnd k (!e) |(t : ℝ) - (if e then 1 else 0)| s
    | .inr k => stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ)) =
        ribbonEnd k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s := by
  have hpos := bandLen_pos h i
  have hw := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  have t0 := t.2.1
  have t1 := t.2.2
  have hx := outerChain_stackSlot (h := h) i e
  cases e with
  | false =>
    simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg t0] at ht ⊢
    have hL := bandLen_mul_lt i t0 ht
    have hL0 : -stackWidth T₁ T₂ < (bandLen T₁ T₂ h i : ℝ) * t := by
      have : (0 : ℝ) ≤ (bandLen T₁ T₂ h i : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) t0
      linarith
    rcases hk : stackSlot T₁ T₂ h (i, false) with k | k
    · rw [hk] at hx
      obtain ⟨b, hb, hbk⟩ := outerEnd_inl_spec (outerEnd_of_outerChain_false hx)
      have hb0 : bandChain T₁ T₂ h i 0 = .inl b := by rw [bandChain_zero]; exact hb
      unfold stackBandMap
      rw [chainMap_start_inl hpos (bandChain_next h i) stackWidth_pos stackWidth_le
        stackWidth_le_eps' hb0 hbk hL0 hL.le (two_mul_lt_normalEps t0 ht (.inl b))]
      rfl
    · rw [hk] at hx
      obtain ⟨b, hb, hbk⟩ := outerEnd_inr_spec (outerEnd_of_outerChain_false hx)
      have hb0 : bandChain T₁ T₂ h i 0 = .inr b := by rw [bandChain_zero]; exact hb
      unfold stackBandMap
      rw [chainMap_start_inr hpos (bandChain_next h i) stackWidth_pos stackWidth_le
        stackWidth_le_eps' hb0 hbk hL0 hL.le (two_mul_lt_normalEps t0 ht (.inr b))]
      rfl
  | true =>
    have habs : |(t : ℝ) - 1| = 1 - t := by rw [abs_of_nonpos (by linarith)]; ring
    simp only [if_true, habs] at ht ⊢
    have hd0 : 0 ≤ 1 - (t : ℝ) := by linarith
    have hL := bandLen_mul_lt i hd0 ht
    have hτ : (bandLen T₁ T₂ h i : ℝ) - stackWidth T₁ T₂ ≤ bandLen T₁ T₂ h i * t := by
      nlinarith
    have hτ1 : (bandLen T₁ T₂ h i : ℝ) * t < bandLen T₁ T₂ h i + stackWidth T₁ T₂ := by
      have : (bandLen T₁ T₂ h i : ℝ) * t ≤ bandLen T₁ T₂ h i * 1 :=
        mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg _)
      linarith
    rcases hk : stackSlot T₁ T₂ h (i, true) with k | k
    · rw [hk] at hx
      obtain ⟨b, hb, hbk⟩ := outerEnd_inl_spec (outerEnd_of_outerChain_true hx)
      have hbL : bandChain T₁ T₂ h i (bandLen T₁ T₂ h i - 1) = .inl b := hb
      unfold stackBandMap
      rw [chainMap_end_inl hpos (bandChain_next h i) stackWidth_pos stackWidth_le
        stackWidth_le_eps' hbL hbk hτ hτ1 (two_mul_lt_normalEps hd0 ht (.inl b))]
      rfl
    · rw [hk] at hx
      obtain ⟨b, hb, hbk⟩ := outerEnd_inr_spec (outerEnd_of_outerChain_true hx)
      have hbL : bandChain T₁ T₂ h i (bandLen T₁ T₂ h i - 1) = .inr b := hb
      unfold stackBandMap
      rw [chainMap_end_inr hpos (bandChain_next h i) stackWidth_pos stackWidth_le
        stackWidth_le_eps' hbL hbk hτ hτ1 (two_mul_lt_normalEps hd0 ht (.inr b))]
      simp only [sub_sub_cancel]
      rfl

end TangleStacking
