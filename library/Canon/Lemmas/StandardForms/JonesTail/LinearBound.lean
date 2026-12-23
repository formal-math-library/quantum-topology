/-
A bound on the linear form of the centred states of an adequate alternating code.
-/
import Canon.Lemmas.ColoredJones.Tail.NahmTail

/-!
# The linear form of a centred state from below

A centred state is the sum of the jumps of the level sets of its potential, each with a weight
that is not negative, so its linear form is bounded below by a multiple of its largest value that
depends only on the number of crossings.

## Main results

* `StandardForms.JonesTail.neg_le_centredLinear`.
-/

open Finset Diagram
open ColoredJones.Tail

namespace StandardForms.JonesTail

/-- **The linear form of a centred state is at least `-8 c ^ 2` times a bound on its values**, for
a code with `c` crossings. -/
theorem neg_le_centredLinear {D : PD} {τ : D.Dart → ℤ} (h : D.IsAlternating)
    (hτ : D.IsCentredTurning τ) (hA : D.IsAAdequate) {u : D.Crossing × Fin 2 → ℕ}
    (hu : Centred.IsState (PD.centredSucc h) u) {A : ℕ} (hle : ∀ e, u e ≤ A) :
    -((8 * D.numCrossings ^ 2 * A : ℕ) : ℤ) ≤ D.centredLinear τ u := by
  classical
  obtain ⟨g, hg, hgu⟩ := PD.exists_potential h hu
  set b := fun e => g (D.underEnd e)
  set a := fun e => g (D.edge (D.underEnd e))
  set T : Finset ℤ := (univ : Finset (D.Crossing × Fin 2)).biUnion fun e => Ioc (a e) (b e)
  set lvl : ℤ → D.Crossing × Fin 2 → ℕ := fun t e => if a e < t ∧ t ≤ b e then 1 else 0
  have hab : ∀ e, a e ≤ b e := fun e => by
    have := hgu e
    simp only [a, b]
    omega
  have hstate : ∀ t, Centred.IsState (PD.centredSucc h) (lvl t) := fun t =>
    PD.isState_of_potential (g := fun d => if t ≤ g d then 1 else 0) (fun d => by simp only [hg]) h
      fun e => by
        have := hab e
        simp only [lvl, a, b] at this ⊢
        split_ifs <;> simp <;> omega
  have hsum : ∀ e, u e = ∑ t ∈ T, lvl t e := fun e => by
    have hfil : T.filter (fun t => a e < t ∧ t ≤ b e) = Ioc (a e) (b e) := by
      ext t
      simp only [mem_filter, mem_Ioc, T, mem_biUnion, mem_univ, true_and]
      exact ⟨fun ht => ht.2, fun ht => ⟨⟨e, ht⟩, ht⟩⟩
    simp only [lvl, ← sum_filter, hfil, sum_const, Int.card_Ioc, smul_eq_mul, mul_one]
    have := hgu e
    simp only [a, b]
    omega
  have hcardE : Fintype.card (D.Crossing × Fin 2) = 2 * D.numCrossings := by
    simp [mul_comm]
  have hlvl : ∀ t ∈ T, -((4 * D.numCrossings : ℕ) : ℤ) ≤ D.centredLinear τ (lvl t) := by
    intro t ht
    obtain ⟨e, -, -⟩ := mem_biUnion.1 ht
    have h1 := PD.eight_mul_load_le h hτ hA (hstate t)
      (fun e => by simp only [lvl]; split <;> omega) e.1
    have h2 : Centred.pairing (PD.centredSucc h) (lvl t) ≤ 2 * D.numCrossings := by
      rw [Centred.pairing, ← hcardE, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun e _ => by simp only [lvl]; split_ifs <;> simp
    push_cast
    omega
  have hT : T.card ≤ 2 * D.numCrossings * A := by
    refine (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ A fun e _ => ?_).trans
      (by rw [Finset.card_univ, hcardE, smul_eq_mul])
    have := hle e
    have := hgu e
    rw [Int.card_Ioc]
    simp only [a, b]
    omega
  have hL : D.centredLinear τ u = ∑ t ∈ T, D.centredLinear τ (lvl t) := by
    rw [← map_sum]
    exact congrArg _ (funext fun e => by rw [hsum e, Finset.sum_apply])
  rw [hL]
  refine le_trans ?_ (Finset.card_nsmul_le_sum T _ _ hlvl)
  rw [nsmul_eq_mul, mul_neg, neg_le_neg_iff]
  calc (T.card : ℤ) * ((4 * D.numCrossings : ℕ) : ℤ)
      ≤ ((2 * D.numCrossings * A : ℕ) : ℤ) * ((4 * D.numCrossings : ℕ) : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
    _ = ((8 * D.numCrossings ^ 2 * A : ℕ) : ℤ) := by push_cast; ring

end StandardForms.JonesTail
