import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# May's two little cubes

The corners of the little cubes `g₊ × 1 × ⋯` and `g₋ × 1 × ⋯`, whose first intervals are the
halves `(½, 1)` and `(0, ½)` of the unit interval, with their affine maps, their disjointness and
their behaviour under adding coordinates.
-/

namespace Models.MayLittleCubes

/-- Lower corner of `g₊ × 1 × ⋯`: `½` in the first coordinate, `0` elsewhere. -/
noncomputable def gPlusLo (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 0

/-- Upper corner of `g₊ × 1 × ⋯`: `1` in every coordinate. -/
def gPlusHi (_ : ℕ) : ℝ := 1

/-- Lower corner of `g₋ × 1 × ⋯`: `0` in every coordinate. -/
def gMinusLo (_ : ℕ) : ℝ := 0

/-- Upper corner of `g₋ × 1 × ⋯`: `½` in the first coordinate, `1` elsewhere. -/
noncomputable def gMinusHi (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 1

/-- `0 ≤ xᵢ` for `g₊ × 1 × ⋯`. -/
theorem gPlus_zero_le_lo (i : ℕ) : 0 ≤ gPlusLo i := by
  unfold gPlusLo; split_ifs <;> norm_num

/-- `xᵢ < yᵢ` for `g₊ × 1 × ⋯`. -/
theorem gPlus_lo_lt_hi (i : ℕ) : gPlusLo i < gPlusHi i := by
  unfold gPlusLo gPlusHi; split_ifs <;> norm_num

/-- `yᵢ ≤ 1` for `g₊ × 1 × ⋯`. -/
theorem gPlus_hi_le_one (i : ℕ) : gPlusHi i ≤ 1 := le_rfl

/-- `0 ≤ xᵢ` for `g₋ × 1 × ⋯`. -/
theorem gMinus_zero_le_lo (i : ℕ) : 0 ≤ gMinusLo i := le_rfl

/-- `xᵢ < yᵢ` for `g₋ × 1 × ⋯`. -/
theorem gMinus_lo_lt_hi (i : ℕ) : gMinusLo i < gMinusHi i := by
  unfold gMinusLo gMinusHi; split_ifs <;> norm_num

/-- `yᵢ ≤ 1` for `g₋ × 1 × ⋯`. -/
theorem gMinus_hi_le_one (i : ℕ) : gMinusHi i ≤ 1 := by
  unfold gMinusHi; split_ifs <;> norm_num

/-- `g₊ × 1 × ⋯` is the identity interval `(0, 1)` beyond the first coordinate. -/
theorem gPlus_exists_eq : ∃ N, ∀ i, N ≤ i → gPlusLo i = 0 ∧ gPlusHi i = 1 :=
  ⟨1, fun i hi ↦ ⟨if_neg (by omega), rfl⟩⟩

/-- `g₋ × 1 × ⋯` is the identity interval `(0, 1)` beyond the first coordinate. -/
theorem gMinus_exists_eq : ∃ N, ∀ i, N ≤ i → gMinusLo i = 0 ∧ gMinusHi i = 1 :=
  ⟨1, fun i hi ↦ ⟨rfl, if_neg (by omega)⟩⟩

/-- The first coordinate of `g₊ × 1` is `s ↦ ½(1 + s)`, the reading of May's `g₊`. -/
theorem gPlus_apply_zero (s : ℝ) : (gPlusHi 0 - gPlusLo 0) * s + gPlusLo 0 = (1 + s) / 2 := by
  unfold gPlusHi gPlusLo; norm_num; ring

/-- The second coordinate of `g₊ × 1` is the identity `1(s) = s`. -/
theorem gPlus_apply_one (s : ℝ) : (gPlusHi 1 - gPlusLo 1) * s + gPlusLo 1 = s := by
  unfold gPlusHi gPlusLo; norm_num

/-- The affine map `t ↦ (hi - lo) t + lo` (the spelling of a little cube's embedding) sends `0`
to `lo` (any index type). -/
theorem apply_zero {ι : Type} (lo hi : ι → ℝ) :
    (fun i ↦ (hi i - lo i) * (0 : ι → ℝ) i + lo i) = lo := by
  funext i; simp only [Pi.zero_apply, mul_zero, zero_add]

/-- The affine map `t ↦ (hi - lo) t + lo` (the spelling of a little cube's embedding) sends `1`
to `hi` (any index type). -/
theorem apply_one {ι : Type} (lo hi : ι → ℝ) :
    (fun i ↦ (hi i - lo i) * (1 : ι → ℝ) i + lo i) = hi := by
  funext i; simp only [Pi.one_apply, mul_one, sub_add_cancel]

/-- The open boxes of `g₋ × 1 × ⋯` and `g₊ × 1 × ⋯` are disjoint, for any family of coordinates
that contains the first one (as for the pair `⟨g₋ × 1, g₊ × 1⟩ ∈ 𝒞ₘ(2)`). -/
theorem disjoint_gMinus_gPlus {ι : Type} (e : ι → ℕ) (i₀ : ι) (h₀ : e i₀ = 0) :
    Disjoint (Set.univ.pi fun i ↦ Set.Ioo (gMinusLo (e i)) (gMinusHi (e i)))
      (Set.univ.pi fun i ↦ Set.Ioo (gPlusLo (e i)) (gPlusHi (e i))) := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  have h := Set.mem_univ_pi.1 hx i₀
  have h' := Set.mem_univ_pi.1 hx' i₀
  simp only [gMinusHi, gPlusLo, h₀, if_true, Set.mem_Ioo] at h h'
  linarith [h.2, h'.1]

/-- The open box of `g₋ × 1 × ⋯` meets the whole open cube `∏ᵢ (0, 1)`, for any family of
coordinates. -/
theorem not_disjoint_gMinus_unit {ι : Type} (e : ι → ℕ) :
    ¬ Disjoint (Set.univ.pi fun i ↦ Set.Ioo (gMinusLo (e i)) (gMinusHi (e i)))
      (Set.univ.pi fun _ : ι ↦ Set.Ioo (0 : ℝ) 1) := by
  refine Set.not_disjoint_iff.2 ⟨fun _ ↦ 1 / 4, Set.mem_univ_pi.2 fun i ↦ ?_,
    Set.mem_univ_pi.2 fun _ ↦ by norm_num⟩
  unfold gMinusLo gMinusHi; split_ifs <;> norm_num

/-- The lower corners of `g₊ × 1` and `g₋ × 1` differ in the first coordinate. -/
theorem gPlusLo_zero_ne : gPlusLo 0 ≠ gMinusLo 0 := by
  unfold gPlusLo gMinusLo; norm_num

/-- `(g₊ × 1) × 1 × ⋯`, read from the corners of a little `2`-cube: the lower corner. -/
theorem gPlusLo_extend (i : ℕ) : (if _ : i < 2 then gPlusLo i else 0) = gPlusLo i := by
  split_ifs with h
  · rfl
  · unfold gPlusLo; rw [if_neg (by omega)]

/-- `(g₊ × 1) × 1 × ⋯`, read from the corners of a little `2`-cube: the upper corner. -/
theorem gPlusHi_extend (i : ℕ) : (if _ : i < 2 then gPlusHi i else 1) = gPlusHi i := by
  split_ifs <;> rfl

/-- `(g₋ × 1) × 1 × ⋯`, read from the corners of a little `2`-cube: the lower corner. -/
theorem gMinusLo_extend (i : ℕ) : (if _ : i < 2 then gMinusLo i else 0) = gMinusLo i := by
  split_ifs <;> rfl

/-- `(g₋ × 1) × 1 × ⋯`, read from the corners of a little `2`-cube: the upper corner. -/
theorem gMinusHi_extend (i : ℕ) : (if _ : i < 2 then gMinusHi i else 1) = gMinusHi i := by
  split_ifs with h
  · rfl
  · unfold gMinusHi; rw [if_neg (by omega)]

/-- `u₂(g₊ × 1) = g₊ × 1 × 1`, then in `J^∞`: the lower corner. -/
theorem gPlusLo_stabilize (i : ℕ) :
    (if h : i < 3 then Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin 2 ↦ gPlusLo j) 0 ⟨i, h⟩ else 0) =
      gPlusLo i := by
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · simp [Fin.snoc, gPlusLo]
  · rw [dif_neg (by omega)]; unfold gPlusLo; rw [if_neg (by omega)]

/-- `u₂(g₊ × 1) = g₊ × 1 × 1`, then in `J^∞`: the upper corner. -/
theorem gPlusHi_stabilize (i : ℕ) :
    (if h : i < 3 then Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin 2 ↦ gPlusHi j) 1 ⟨i, h⟩ else 1) =
      gPlusHi i := by
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · simp [Fin.snoc, gPlusHi]
  · rw [dif_neg (by omega)]; rfl

/-- `Pairwise` on `Fin 2` is the two off-diagonal cases. -/
theorem pairwise_fin_two {P : Fin 2 → Fin 2 → Prop} (h01 : P 0 1) (h10 : P 1 0) : Pairwise P := by
  intro r s h
  match r, s with
  | 0, 0 => exact absurd rfl h
  | 0, 1 => exact h01
  | 1, 0 => exact h10
  | 1, 1 => exact absurd rfl h

end Models.MayLittleCubes
