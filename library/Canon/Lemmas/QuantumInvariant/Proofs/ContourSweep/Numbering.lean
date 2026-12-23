/-
Numbering the parameters of finitely many events on closed curves.
-/
import Canon.Bridge.Proofs.Hennings.SweepDefs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort

/-!
# Numbering events

Sets of real numbers that are invariant under integers, not empty and finite in a period are
numbered in increasing order, as the parameters of the events of closed curves of period one.

## Main results

* `Canon.BeadCalculus.Sweep.exists_numbering`
-/

open Set

namespace Canon.BeadCalculus.Sweep

/-- **Events are numbered along their curves.** Let the set `F i` of parameters on the `i`-th of
`n` closed curves of period one be invariant under integers, not empty and finite in a period.
Then its elements are numbered up to integers, so that after each event the next one follows. -/
theorem exists_numbering {n : ℕ} (F : Fin n → Set ℝ)
    (hF : ∀ i (t : ℝ) (z : ℤ), t + z ∈ F i ↔ t ∈ F i) (hfin : ∀ i, (F i ∩ Ico 0 1).Finite)
    (hne : ∀ i, (F i).Nonempty) :
    ∃ (N : Fin n → ℕ) (time next : Ev N → ℝ), (∀ i, 0 < N i) ∧ (∀ e, time e < next e) ∧
      (∀ e, ∃ z : ℤ, next e = time (succEv e) + z) ∧ (∀ e, time e ∈ F e.1) ∧
      (∀ e, ∀ u ∈ Ioo (time e) (next e), u ∉ F e.1) ∧
      (∀ i, ∀ u ∈ F i, ∃ e : Ev N, e.1 = i ∧ ∃ z : ℤ, u = time e + z) ∧
      ∀ e e' : Ev N, e.1 = e'.1 → (∃ z : ℤ, time e = time e' + z) → e = e' := by
  let s : Fin n → Finset ℝ := fun i => (hfin i).toFinset
  let N : Fin n → ℕ := fun i => (s i).card
  let time : Ev N → ℝ := fun e => (s e.1).orderEmbOfFin rfl e.2
  have hmem (e : Ev N) : time e ∈ F e.1 ∧ time e ∈ Ico (0 : ℝ) 1 :=
    (hfin e.1).mem_toFinset.1 ((s e.1).orderEmbOfFin_mem rfl e.2)
  have hmono (i : Fin n) : StrictMono fun q => time ⟨i, q⟩ := ((s i).orderEmbOfFin rfl).strictMono
  -- every parameter is that of an event up to an integer
  have hex (i : Fin n) (u : ℝ) (hu : u ∈ F i) : ∃ q, time ⟨i, q⟩ = Int.fract u := by
    have h : Int.fract u ∈ Set.range ((s i).orderEmbOfFin (rfl : _ = N i)) := by
      rw [(s i).range_orderEmbOfFin, Finset.mem_coe, (hfin i).mem_toFinset]
      refine ⟨(hF i _ ⌊u⌋).1 ?_, Int.fract_nonneg u, Int.fract_lt_one u⟩
      rwa [Int.fract_add_floor]
    exact h
  have hN (i : Fin n) : 0 < N i := by
    obtain ⟨u, hu⟩ := hne i
    obtain ⟨q, -⟩ := hex i u hu
    exact q.pos
  let next : Ev N → ℝ := fun e =>
    if h : e.2.val + 1 < N e.1 then time ⟨e.1, e.2.val + 1, h⟩ else time ⟨e.1, 0, hN e.1⟩ + 1
  refine ⟨N, time, next, hN, fun e => ?_, fun e => ?_, fun e => (hmem e).1, fun e u hu h => ?_,
    fun i u hu => ?_, fun e e' hee hz => ?_⟩
  · obtain ⟨i, q⟩ := e
    by_cases h : q.val + 1 < N i
    · simp only [next, dif_pos h]
      exact hmono i (Fin.lt_def.2 (Nat.lt_succ_self _))
    · simp only [next, dif_neg h]
      linarith [(hmem ⟨i, q⟩).2.2, (hmem ⟨i, 0, hN i⟩).2.1]
  · obtain ⟨i, q⟩ := e
    have hval : ∀ {K : ℕ} (y : Fin K), (finRotate K y).val = (y.val + 1) % K
      | _ + 1, y => by rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases h : q.val + 1 < N i
    · refine ⟨0, ?_⟩
      simp only [next, dif_pos h, Int.cast_zero, add_zero]
      exact congrArg (fun q => time ⟨i, q⟩) (Fin.ext (by rw [hval, Nat.mod_eq_of_lt h]))
    · refine ⟨1, ?_⟩
      simp only [next, dif_neg h, Int.cast_one]
      exact congrArg (fun q => time ⟨i, q⟩ + 1) (Fin.ext (by
        rw [hval, show q.val + 1 = N i by omega, Nat.mod_self]))
  · obtain ⟨i, q⟩ := e
    obtain ⟨q', hq'⟩ := hex i u h
    have h0 := (hmem ⟨i, q⟩).2.1
    by_cases hu1 : u < 1
    · rw [Int.fract_eq_self.2 ⟨h0.trans hu.1.le, hu1⟩] at hq'
      have h1 := (hmono i).lt_iff_lt.1 (hu.1.trans_eq hq'.symm)
      by_cases hq : q.val + 1 < N i
      · have h2 := hq'.trans_lt hu.2
        simp only [next, dif_pos hq] at h2
        have h3 := (hmono i).lt_iff_lt.1 h2
        simp only [Fin.lt_def] at h1 h3
        omega
      · have := q'.isLt
        simp only [Fin.lt_def] at h1
        omega
    · have h1 := hu.2
      by_cases hq : q.val + 1 < N i
      · simp only [next, dif_pos hq] at h1
        linarith [(hmem ⟨i, q.val + 1, hq⟩).2.2]
      · simp only [next, dif_neg hq] at h1
        have h2 : ⌊u⌋ = 1 := Int.floor_eq_iff.2
          ⟨by simpa using hu1, by push_cast; linarith [(hmem ⟨i, 0, hN i⟩).2.2]⟩
        have h3 := (hmono i).monotone (show (⟨0, hN i⟩ : Fin (N i)) ≤ q' from Nat.zero_le _)
        have h4 : u - 1 = time ⟨i, q'⟩ := by rw [hq', Int.fract, h2, Int.cast_one]
        linarith [show time ⟨i, 0, hN i⟩ ≤ time ⟨i, q'⟩ from h3]
  · obtain ⟨q, hq⟩ := hex i u hu
    exact ⟨⟨i, q⟩, rfl, ⌊u⌋, by rw [hq, Int.fract_add_floor]⟩
  · obtain ⟨i, q⟩ := e
    obtain ⟨i', q'⟩ := e'
    obtain rfl : i = i' := hee
    obtain ⟨z, hz⟩ := hz
    have h1 := Int.fract_eq_self.2 (hmem ⟨i, q⟩).2
    rw [hz, Int.fract_add_intCast, Int.fract_eq_self.2 (hmem ⟨i, q'⟩).2, ← hz] at h1
    rw [(hmono i).injective h1.symm]

end Canon.BeadCalculus.Sweep
