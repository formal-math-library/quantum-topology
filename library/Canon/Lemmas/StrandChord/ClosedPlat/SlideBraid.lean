/-
The plat word of a braid word as a conjugate of the word on the first places.
-/
import Canon.Lemmas.StrandChord.SlicedPlat.Pair
import Canon.Lemmas.StrandChord.SlicedPlat.Word
import Canon.Lemmas.Kontsevich.Plat.PlatWord
import Canon.Lemmas.Braid.Basic

/-!
# The nested form of a plat

On `2 * n` places let `nestBraid` be the product of the slides that carry, for `m = 1, 2, …`,
the pair at the places `2 * m`, `2 * m + 1` on top past the descending strands placed so far to
the places `m`, `m + 1`.  Below it the ascending strands stand at the first `n` places and the
descending strands, in reversed order, at the last ones.  The plat word of a braid word is the
word on the first `n` places conjugated by this braid (`StrandChord.SlicedPlat.mk_platWord`).
-/

namespace StrandChord

namespace SlicedPlat

open Braid BraidGroup

variable {N : ℕ}

/-- Two letters far apart commute. -/
theorem letterBraid_comm {i j : ℕ} (h : i + 2 ≤ j) :
    Commute (letterBraid N i) (letterBraid N j) := by
  unfold letterBraid
  split_ifs with hi hj
  · exact σ_comm (n := N) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) h
  all_goals first | exact Commute.one_left _ | exact Commute.one_right _

/-- The braid relation of two neighbouring letters. -/
theorem letterBraid_braid {i : ℕ} (h : i + 2 < N) :
    letterBraid N i * letterBraid N (i + 1) * letterBraid N i =
      letterBraid N (i + 1) * letterBraid N i * letterBraid N (i + 1) := by
  unfold letterBraid
  rw [dif_pos (show i < N - 1 by omega), dif_pos (show i + 1 < N - 1 by omega)]
  exact σ_braid (n := N) (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) rfl

/-- A slide, built up from its left end. -/
theorem slideBraid_succ_left (i k : ℕ) :
    slideBraid N i (k + 1) =
      letterBraid N (i + k) * letterBraid N (i + k + 1) * slideBraid N i k := by
  induction k generalizing i with
  | zero => simp [slideBraid]
  | succ k ih =>
    conv_lhs => rw [slideBraid, ih (i + 1)]
    conv_rhs => rw [slideBraid]
    rw [show i + 1 + k = i + (k + 1) by omega]
    simp only [mul_assoc]

/-- A letter commutes with a slide that does not reach it. -/
theorem commute_letterBraid_slideBraid {i k j : ℕ} (h : j + 2 ≤ i ∨ i + k + 2 ≤ j) :
    Commute (letterBraid N j) (slideBraid N i k) := by
  induction k generalizing i with
  | zero => exact Commute.one_right _
  | succ k ih =>
    rw [slideBraid]
    refine ((ih (i := i + 1) (by omega)).mul_right ?_).mul_right ?_ <;>
    · rcases h with h | h
      · exact letterBraid_comm (by omega)
      · exact (letterBraid_comm (by omega)).symm

/-- The letter below two nested slides, carried to the top. -/
theorem slideBraid_mul_slideBraid_mul_letter (i k : ℕ) (h : i + k + 4 ≤ N) :
    slideBraid N i k * slideBraid N (i + 1) (k + 1) * letterBraid N i =
      letterBraid N (i + k + 1) * letterBraid N (i + k) * (letterBraid N (i + k + 1))⁻¹ *
        (slideBraid N i k * slideBraid N (i + 1) (k + 1)) := by
  induction k with
  | zero =>
    have hc : Commute (letterBraid N i) (letterBraid N (i + 2)) := letterBraid_comm le_rfl
    simp only [slideBraid, one_mul, Nat.add_zero, mul_assoc]
    rw [← hc.eq]
    simp
  | succ k ih =>
    set a := letterBraid N (i + k) with ha
    set b := letterBraid N (i + k + 1) with hb
    set c := letterBraid N (i + k + 2) with hc
    set d := letterBraid N (i + k + 3) with hd
    have hac : Commute a c := letterBraid_comm (by omega)
    have had : Commute a d := letterBraid_comm (by omega)
    have hbd : Commute b d := letterBraid_comm (by omega)
    have hab : a * b * a = b * a * b := letterBraid_braid (by omega)
    have hbc : b * c * b = c * b * c := letterBraid_braid (by omega)
    have e1 : slideBraid N i (k + 1) = a * b * slideBraid N i k := slideBraid_succ_left i k
    have e2 : slideBraid N (i + 1) (k + 1 + 1) = c * d * slideBraid N (i + 1) (k + 1) := by
      rw [slideBraid_succ_left, show i + 1 + (k + 1) = i + k + 2 by omega]
    have hSc : Commute c (slideBraid N i k) :=
      commute_letterBraid_slideBraid (Or.inr (by omega))
    have hSd : Commute d (slideBraid N i k) :=
      commute_letterBraid_slideBraid (Or.inr (by omega))
    rw [e1, e2, show i + (k + 1) = i + k + 1 by omega, ← hb, ← hc]
    set S := slideBraid N i k
    set T := slideBraid N (i + 1) (k + 1)
    have hmove : a * b * S * (c * d * T) = a * b * (c * d) * (S * T) := by
      rw [← mul_assoc, mul_assoc (a * b) S, ← ((hSc.mul_left hSd)).eq]
      simp only [mul_assoc]
    rw [hmove, mul_assoc (a * b * (c * d)), ih (by omega)]
    have k1 : b * c * b * c⁻¹ * b⁻¹ = c := by rw [hbc]; group
    have k2 : (a * b * (c * d)) * b * (a * b * (c * d))⁻¹ = c := by
      calc (a * b * (c * d)) * b * (a * b * (c * d))⁻¹
          = a * (b * c * (d * b * d⁻¹) * c⁻¹ * b⁻¹) * a⁻¹ := by group
        _ = a * (b * c * b * c⁻¹ * b⁻¹) * a⁻¹ := by rw [← hbd.eq, mul_inv_cancel_right]
        _ = a * c * a⁻¹ := by rw [k1]
        _ = c := by rw [hac.eq, mul_inv_cancel_right]
    have k3 : (a * b * (c * d)) * a * (a * b * (c * d))⁻¹ = b := by
      calc (a * b * (c * d)) * a * (a * b * (c * d))⁻¹
          = a * (b * (c * (d * a * d⁻¹) * c⁻¹) * b⁻¹) * a⁻¹ := by group
        _ = a * (b * (c * a * c⁻¹) * b⁻¹) * a⁻¹ := by rw [← had.eq, mul_inv_cancel_right]
        _ = a * b * a * b⁻¹ * a⁻¹ := by
          rw [← hac.eq, mul_inv_cancel_right]
          simp only [mul_assoc]
        _ = b := by rw [hab]; group
    set P := a * b * (c * d)
    calc P * (b * a * b⁻¹ * (S * T)) = (P * b * P⁻¹) * (P * a * P⁻¹) * (P * b * P⁻¹)⁻¹ *
          (P * (S * T)) := by group
      _ = _ := by rw [k2, k3]

variable (N)

/-- The product of the slides that carry the first `p` pairs of a plat to nested position. -/
noncomputable def nestBraid : ℕ → BraidGroup N
  | 0 => 1
  | p + 1 => nestBraid p * slideBraid N p p

variable {N}

/-- A letter above the first `p` pairs commutes with their nesting. -/
theorem commute_letterBraid_nestBraid {p j : ℕ} (h : 2 * p ≤ j) :
    Commute (letterBraid N j) (nestBraid N p) := by
  induction p with
  | zero => exact Commute.one_right _
  | succ p ih =>
    exact (ih (by omega)).mul_right (commute_letterBraid_slideBraid (Or.inr (by omega)))

/-- A letter on the first places, carried through the nesting, becomes the three letters of the
plat of this letter. -/
theorem nestBraid_mul_letterBraid {m p : ℕ} (hp : m + 2 ≤ p) (hN : 2 * m + 4 ≤ N) :
    nestBraid N p * letterBraid N m =
      letterBraid N (2 * m + 1) * letterBraid N (2 * m) * (letterBraid N (2 * m + 1))⁻¹ *
        nestBraid N p := by
  induction p, hp using Nat.le_induction with
  | base =>
    have h := slideBraid_mul_slideBraid_mul_letter (N := N) m m (by omega)
    rw [show m + m = 2 * m by omega] at h
    have hc : Commute (letterBraid N (2 * m + 1) * letterBraid N (2 * m) *
        (letterBraid N (2 * m + 1))⁻¹) (nestBraid N m) :=
      ((commute_letterBraid_nestBraid (by omega)).mul_left
        (commute_letterBraid_nestBraid le_rfl)).mul_left
          (commute_letterBraid_nestBraid (by omega)).inv_left
    simp only [nestBraid]
    rw [← mul_assoc _ (nestBraid N m * _), ← mul_assoc _ (nestBraid N m), hc.eq]
    simp only [mul_assoc]
    rw [← mul_assoc (slideBraid N m m), h]
    simp only [mul_assoc]
  | succ p hp ih =>
    simp only [nestBraid]
    rw [mul_assoc, ← (commute_letterBraid_slideBraid (Or.inl hp)).eq, ← mul_assoc, ih]
    simp only [mul_assoc]

/-- A word on `n` strands read on the first of `N` strands. -/
noncomputable def firstWord (N : ℕ) {n : ℕ} (v : List (Fin (n - 1) × Bool)) :
    List (Fin (N - 1) × Bool) :=
  v.flatMap fun a => letterWord N a.1.val a.2

/-- The first place of a word read on the first strands. -/
theorem mk_firstWord_cons {n : ℕ} (a : Fin (n - 1) × Bool) (v : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk N (FreeGroup.mk (firstWord N (a :: v))) =
      (if a.2 then letterBraid N a.1.val else (letterBraid N a.1.val)⁻¹) *
        BraidGroup.mk N (FreeGroup.mk (firstWord N v)) := by
  rw [firstWord, List.flatMap_cons, mk_append, mk_letterWord]
  rfl

/-- **The nested form of a plat.**  The plat word of a word is the word on the first places,
conjugated by the nesting of all pairs. -/
theorem mk_platWord {n : ℕ} (v : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk (2 * n) (FreeGroup.mk (Kontsevich.Plat.platWord v)) =
      nestBraid (2 * n) n * BraidGroup.mk (2 * n) (FreeGroup.mk (firstWord (2 * n) v)) *
        (nestBraid (2 * n) n)⁻¹ := by
  induction v with
  | nil => simp [firstWord, mk_nil]
  | cons a v ih =>
    obtain ⟨⟨m, hm⟩, b⟩ := a
    have h := nestBraid_mul_letterBraid (N := 2 * n) (m := m) (p := n) (by omega) (by omega)
    have e : BraidGroup.mk (2 * n) (FreeGroup.mk (Kontsevich.Plat.platLetter (⟨m, hm⟩, b))) =
        letterBraid (2 * n) (2 * m + 1) *
          (if b then letterBraid (2 * n) (2 * m) else (letterBraid (2 * n) (2 * m))⁻¹) *
          (letterBraid (2 * n) (2 * m + 1))⁻¹ := by
      have : Kontsevich.Plat.platLetter (⟨m, hm⟩, b) =
          letterWord (2 * n) (2 * m + 1) true ++ letterWord (2 * n) (2 * m) b ++
            letterWord (2 * n) (2 * m + 1) false := by
        unfold Kontsevich.Plat.platLetter letterWord
        rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
        rfl
      rw [this, mk_append, mk_append, mk_letterWord, mk_letterWord, mk_letterWord]
      simp
    rw [Kontsevich.Plat.platWord_cons, mk_append, mk_firstWord_cons, ih, e]
    set Q := nestBraid (2 * n) n
    set x := letterBraid (2 * n) (2 * m + 1)
    set y := letterBraid (2 * n) (2 * m)
    set l := letterBraid (2 * n) m
    have hl : x * y * x⁻¹ = Q * l * Q⁻¹ := by rw [h, mul_inv_cancel_right]
    cases b
    · have hl' : x * y⁻¹ * x⁻¹ = Q * l⁻¹ * Q⁻¹ := by
        rw [show x * y⁻¹ * x⁻¹ = (x * y * x⁻¹)⁻¹ by group, hl]
        group
      simp only [Bool.false_eq_true, if_false]
      rw [hl']
      group
    · simp only [if_true]
      rw [hl]
      group

end SlicedPlat

end StrandChord
