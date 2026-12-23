import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator
import Mathlib.Tactic.Group
import Mathlib.Algebra.Order.Ring.Int

/-!
# The band generator relations in the braid group

The band generators satisfy the relations of Birman, Ko and Lee. The proofs go through a version
of the generators indexed by natural numbers, defined by recursion on the upper position.
-/

namespace Canon.BraidGroup

variable (n : ℕ)

/-- The band generator on natural positions, by recursion on the upper one. -/
def natBand (s : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | t + 1 => if s < t then natGen n t * natBand s t * (natGen n t)⁻¹ else natGen n s

variable {n}

@[simp]
theorem natBand_succ_self (s : ℕ) : natBand n s (s + 1) = natGen n s := if_neg (lt_irrefl s)

theorem natBand_succ {s t : ℕ} (h : s < t) :
    natBand n s (t + 1) = natGen n t * natBand n s t * (natGen n t)⁻¹ := if_pos h

theorem bandGenerator_eq_natBand (s t : Fin n) (h : s < t) :
    bandGenerator s t h = natBand n s t := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨d, rfl⟩ : ∃ d, t = (s : ℕ) + 1 + d := ⟨t - (s + 1), by simp [Fin.lt_def] at h; omega⟩
  have key : ∀ d, (s : ℕ) + 1 + d < n → natBand n s ((s : ℕ) + 1 + d) =
      (List.ofFn fun k : Fin d => natGen n ((s : ℕ) + d - k)).prod * natGen n s *
        (List.ofFn fun k : Fin d => natGen n ((s : ℕ) + d - k)).prod⁻¹ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      rw [← add_assoc, natBand_succ (by omega), ih (by omega), List.ofFn_succ, List.prod_cons]
      simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero]
      have h1 : (s : ℕ) + 1 + d = s + (d + 1) := by omega
      have h2 : ∀ k : Fin d, (s : ℕ) + (d + 1) - ((k : ℕ) + 1) = s + d - k := by omega
      simp only [h1, h2]
      group
  rw [key d ht]
  unfold bandGenerator
  rw [← natGen_of_lt (i := (s : ℕ))]
  have h2 : (s : ℕ) + 1 + d - s - 1 = d := by omega
  have h3 : (List.ofFn fun k : Fin ((s : ℕ) + 1 + d - s - 1) =>
      σ (n := n) ⟨(s : ℕ) + 1 + d - 1 - k, by omega⟩) =
      List.ofFn fun k : Fin d => natGen n ((s : ℕ) + d - k) := by
    rw [List.ofFn_congr h2]
    exact congrArg List.ofFn (funext fun k => by
      rw [natGen_of_lt (by omega)]
      exact congrArg σ (Fin.ext (by simp)))
  simp only [h3]

/-- A generator commutes with a band on the same side of it. -/
theorem commute_natGen_natBand_outside {i s t : ℕ} (hst : s < t) (h : i + 2 ≤ s ∨ t < i) :
    Commute (natGen n i) (natBand n s t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hst) with rfl | hlt
    · rw [natBand_succ_self]; exact commute_natGen (by omega)
    · rw [natBand_succ hlt]
      exact ((commute_natGen (by omega)).mul_right (ih hlt (by omega))).mul_right
        (commute_natGen (by omega)).inv_right

/-- A generator commutes with a band that spans strictly over it. -/
theorem commute_natGen_natBand_inside {i s t : ℕ} (hsi : s < i) (hit : i + 1 < t) (ht : t < n) :
    Commute (natGen n i) (natBand n s t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [natBand_succ (by omega)]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hit) with rfl | hlt
    · rw [natBand_succ hsi]
      have hb := natGen_braid (n := n) (i := i) (by omega)
      have hc : Commute (natGen n (i + 1)) (natBand n s i) :=
        commute_natGen_natBand_outside hsi (by omega)
      set a := natGen n i
      set b := natGen n (i + 1)
      set x := natBand n s i
      have e : b * (a * x * a⁻¹) * b⁻¹ = b * a * x * (b * a)⁻¹ := by group
      show a * _ = _ * a
      rw [e]
      calc a * (b * a * x * (b * a)⁻¹) = (a * b * a) * x * (b * a)⁻¹ := by group
        _ = (b * a * b) * x * (b * a)⁻¹ := by rw [hb]
        _ = b * a * (b * x) * (b * a)⁻¹ := by group
        _ = b * a * (x * b) * (b * a)⁻¹ := by rw [hc.eq]
        _ = b * a * x * (b * a)⁻¹ * ((b * a) * b * (b * a)⁻¹) := by group
        _ = b * a * x * (b * a)⁻¹ * ((a * b * a) * (b * a)⁻¹) := by rw [hb]
        _ = b * a * x * (b * a)⁻¹ * a := by group
    · exact ((commute_natGen (by omega)).mul_right (ih hlt (by omega))).mul_right
        (commute_natGen (by omega)).inv_right

/-- An element that commutes with every generator under a band commutes with the band. -/
theorem commute_natBand_right {x : BraidGroup n} {s t : ℕ} (hst : s < t)
    (h : ∀ i, s ≤ i → i < t → Commute x (natGen n i)) : Commute x (natBand n s t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hst) with rfl | hlt
    · rw [natBand_succ_self]; exact h _ le_rfl (by omega)
    · rw [natBand_succ hlt]
      exact ((h t (by omega) (by omega)).mul_right
        (ih hlt fun i hi hi' => h i hi (by omega))).mul_right (h t (by omega) (by omega)).inv_right

/-- Bands on intervals that are disjoint or nested commute. -/
theorem commute_natBand {s t q r : ℕ} (hst : s < t) (hqr : q < r) (ht : t < n)
    (h : r < s ∨ t < q ∨ (s < q ∧ r < t)) : Commute (natBand n s t) (natBand n q r) := by
  refine commute_natBand_right hqr fun i hi hi' => ?_
  rcases h with h | h | h
  · exact (commute_natGen_natBand_outside hst (by omega)).symm
  · exact (commute_natGen_natBand_outside hst (by omega)).symm
  · exact (commute_natGen_natBand_inside (by omega) (by omega) ht).symm

/-- Bands that do not interlace, in the sense of the sign of a product, commute. -/
theorem commute_natBand_of_not_interlace {s t q r : ℕ} (hst : s < t) (hqr : q < r) (ht : t < n)
    (hr : r < n) (h : 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q)) :
    Commute (natBand n s t) (natBand n q r) := by
  have hne : t ≠ r ∧ t ≠ q ∧ s ≠ r ∧ s ≠ q := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h
  have hst' : (0 : ℤ) < (t : ℤ) - s := by omega
  by_cases h₁ : r < s ∨ t < q ∨ (s < q ∧ r < t)
  · exact commute_natBand hst hqr ht h₁
  by_cases h₂ : t < q ∨ r < s ∨ (q < s ∧ t < r)
  · exact (commute_natBand hqr hst hr h₂).symm
  exfalso
  rcases lt_or_gt_of_ne hne.2.2.2 with hsq | hsq
  · have hrt : t < r := by omega
    have hqt : q < t := by omega
    have a1 : ((t : ℤ) - r) < 0 := by omega
    have a2 : 0 < ((t : ℤ) - q) := by omega
    have a3 : ((s : ℤ) - r) < 0 := by omega
    have a4 : ((s : ℤ) - q) < 0 := by omega
    have := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos a1 a2) a3
    have := mul_neg_of_pos_of_neg this a4
    omega
  · have hrt : r < t := by omega
    have hqt : s < r := by omega
    have a1 : 0 < ((t : ℤ) - r) := by omega
    have a2 : 0 < ((t : ℤ) - q) := by omega
    have a3 : ((s : ℤ) - r) < 0 := by omega
    have a4 : 0 < ((s : ℤ) - q) := by omega
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos a1 a2) a3) a4
    omega

/-- A band satisfies the braid relation with the generator just above it. -/
theorem natBand_braid {r s : ℕ} (hrs : r < s) (hs : s + 1 < n) :
    natGen n s * natBand n r s * natGen n s =
      natBand n r s * natGen n s * natBand n r s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hrs) with rfl | hlt
    · rw [natBand_succ_self]; exact (natGen_braid (by omega)).symm
    · have hd : Commute (natGen n (s + 1)) (natBand n r s) :=
        commute_natGen_natBand_outside hlt (by omega)
      have hb := natGen_braid (n := n) (i := s) (by omega)
      have hih := ih hlt (by omega)
      rw [natBand_succ hlt]
      set b := natBand n r s
      set c := natGen n s
      set d := natGen n (s + 1)
      have e : c * b * c⁻¹ = b⁻¹ * c * b := by
        calc c * b * c⁻¹ = b⁻¹ * (b * c * b) * c⁻¹ := by group
          _ = b⁻¹ * (c * b * c) * c⁻¹ := by rw [hih]
          _ = b⁻¹ * c * b := by group
      rw [e]
      calc d * (b⁻¹ * c * b) * d = (d * b⁻¹) * c * (b * d) := by group
        _ = (b⁻¹ * d) * c * (d * b) := by rw [hd.inv_right.eq, hd.eq]
        _ = b⁻¹ * (d * c * d) * b := by group
        _ = b⁻¹ * (c * d * c) * b := by rw [hb]
        _ = b⁻¹ * c * (b * d * b⁻¹) * c * b := by rw [← hd.eq, mul_inv_cancel_right]; group
        _ = b⁻¹ * c * b * d * (b⁻¹ * c * b) := by group

/-- The first triangle relation of bands. -/
theorem natBand_triangle_left {r s t : ℕ} (hrs : r < s) (hst : s < t) :
    natBand n s t * natBand n r s = natBand n r t * natBand n s t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hst) with rfl | hlt
    · rw [natBand_succ_self, natBand_succ hrs]; group
    · have hc : Commute (natGen n t) (natBand n r s) :=
        commute_natGen_natBand_outside hrs (by omega)
      rw [natBand_succ hlt, natBand_succ (hrs.trans hlt)]
      calc natGen n t * natBand n s t * (natGen n t)⁻¹ * natBand n r s =
          natGen n t * natBand n s t * ((natGen n t)⁻¹ * natBand n r s) := by group
        _ = natGen n t * natBand n s t * (natBand n r s * (natGen n t)⁻¹) := by
          rw [hc.inv_left.eq]
        _ = natGen n t * (natBand n s t * natBand n r s) * (natGen n t)⁻¹ := by group
        _ = natGen n t * (natBand n r t * natBand n s t) * (natGen n t)⁻¹ := by rw [ih hlt]
        _ = _ := by group

/-- The second triangle relation of bands. -/
theorem natBand_triangle_right {r s t : ℕ} (hrs : r < s) (hst : s < t) (ht : t < n) :
    natBand n s t * natBand n r s = natBand n r s * natBand n r t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hst) with rfl | hlt
    · have hb := natBand_braid hrs ht
      rw [natBand_succ_self, natBand_succ hrs]
      calc natGen n s * natBand n r s =
          natGen n s * natBand n r s * natGen n s * (natGen n s)⁻¹ := by group
        _ = natBand n r s * natGen n s * natBand n r s * (natGen n s)⁻¹ := by rw [hb]
        _ = _ := by group
    · have hc : Commute (natGen n t) (natBand n r s) :=
        commute_natGen_natBand_outside hrs (by omega)
      rw [natBand_succ hlt, natBand_succ (hrs.trans hlt)]
      calc natGen n t * natBand n s t * (natGen n t)⁻¹ * natBand n r s =
          natGen n t * natBand n s t * ((natGen n t)⁻¹ * natBand n r s) := by group
        _ = natGen n t * natBand n s t * (natBand n r s * (natGen n t)⁻¹) := by
          rw [hc.inv_left.eq]
        _ = natGen n t * (natBand n s t * natBand n r s) * (natGen n t)⁻¹ := by group
        _ = natGen n t * (natBand n r s * natBand n r t) * (natGen n t)⁻¹ := by
          rw [ih hlt (by omega)]
        _ = (natGen n t * natBand n r s) * natBand n r t * (natGen n t)⁻¹ := by group
        _ = (natBand n r s * natGen n t) * natBand n r t * (natGen n t)⁻¹ := by rw [hc.eq]
        _ = _ := by group

end Canon.BraidGroup
