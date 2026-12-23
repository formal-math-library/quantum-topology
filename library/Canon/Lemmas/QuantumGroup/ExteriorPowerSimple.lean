/-
The quantum exterior powers are simple modules of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.ExteriorPowerRestricted

/-!
# Quantum exterior powers as simple modules

* `QuantumGroup.exteriorPower.eq_top_of_move_mem`: a nonzero subspace of a quantum exterior power
  that all `E_i` and `F_i` keep is the whole space.
* `QuantumGroup.exteriorPower.eq_of_forall_lt_mem`: a set of letters that contains with every letter
  all smaller ones is determined by its size.
-/

noncomputable section

namespace QuantumGroup.exteriorPower

open Finset

variable {n k : ℕ}

/-- Two sets of letters of the same size that contain with every letter all smaller ones are
equal. -/
theorem eq_of_forall_lt_mem {A B : Subsets n k} (hA : ∀ x ∈ A.1, ∀ y, y < x → y ∈ A.1)
    (hB : ∀ x ∈ B.1, ∀ y, y < x → y ∈ B.1) : A = B := by
  by_cases h : A.1 ⊆ B.1
  · exact Subtype.ext (eq_of_subset_of_card_le h (by rw [A.2, B.2]))
  · obtain ⟨x, hxA, hxB⟩ := not_subset.1 h
    refine Subtype.ext (eq_of_subset_of_card_le (fun y hy => ?_) (by rw [A.2, B.2])).symm
    rcases lt_trichotomy x y with h' | rfl | h'
    · exact absurd (hB y hy x h') hxB
    · exact hxA
    · exact hA x hxA y h'

variable {K : Type} [Field K]

/-- The coordinates of a moved vector. -/
theorem exists_move_apply (w : Subsets n k →₀ K) {x y : Fin n} {T : Subsets n k} (hx : x ∈ T.1)
    (hy : y ∉ T.1) : ∃ U : Subsets n k, U.1 = insert y (T.1.erase x) ∧ move k x y w T = w U ∧
      move k y x (Finsupp.single T 1) = Finsupp.single U (1 : K) := by
  obtain ⟨U, hU, e⟩ := moved_of (K := K) k (x := y) (y := x) (S := T) ⟨hx, hy⟩
  refine ⟨U, hU, ?_, by rw [move_single, one_smul, e]⟩
  rw [← toWedge_apply, toWedge_move, ExteriorWebs.move_apply, if_pos ⟨hx, hy⟩, ← hU, toWedge_apply]

/-- A nonzero subspace that all raising operators keep contains a highest wedge. -/
theorem exists_single_mem {p : Submodule K (Subsets n k →₀ K)}
    (hE : ∀ i, ∀ y ∈ p, move k (lower i) (upper i) y ∈ p) (hp : p ≠ ⊥) :
    ∃ A : Subsets n k, (∀ x ∈ A.1, ∀ y, y < x → y ∈ A.1) ∧ Finsupp.single A 1 ∈ p := by
  suffices h : ∀ m, ∀ x ∈ p, x ≠ 0 → (∀ S : Subsets n k, x S ≠ 0 → ∑ z ∈ S.1, (z : ℕ) < m) →
      ∃ A : Subsets n k, (∀ x ∈ A.1, ∀ y, y < x → y ∈ A.1) ∧ Finsupp.single A 1 ∈ p by
    obtain ⟨x, hx, h0⟩ := p.ne_bot_iff.1 hp
    exact h (x.support.sup (fun S => ∑ z ∈ S.1, (z : ℕ)) + 1) x hx h0 fun S hS =>
      Nat.lt_succ_of_le (le_sup (f := fun S : Subsets n k => ∑ z ∈ S.1, (z : ℕ))
        (Finsupp.mem_support_iff.2 hS))
  intro m
  induction m with
  | zero => exact fun x _ h0 h => absurd (Finsupp.ext fun S => by_contra fun hS =>
      (h S hS).not_ge (Nat.zero_le _)) h0
  | succ m ih =>
    intro x hx h0 h
    by_cases hs : ∃ i, move k (lower i) (upper i) x ≠ 0
    · obtain ⟨i, hi⟩ := hs
      refine ih _ (hE i x hx) hi fun T hT => ?_
      have hc : lower i ∈ T.1 ∧ upper i ∉ T.1 := by
        by_contra hc
        rw [← toWedge_apply, toWedge_move, ExteriorWebs.move_apply, if_neg hc] at hT
        exact hT rfl
      obtain ⟨U, hU, e, -⟩ := exists_move_apply x hc.1 hc.2
      have hlt := h U (e ▸ hT)
      rw [hU, sum_insert (by simp [hc.2])] at hlt
      rw [← add_sum_erase _ _ hc.1]
      exact Nat.lt_of_succ_lt_succ (Nat.succ_add _ _ ▸ hlt)
    · push Not at hs
      have hsupp : ∀ S : Subsets n k, x S ≠ 0 → ∀ z ∈ S.1, ∀ y, y < z → y ∈ S.1 := by
        intro S hS
        by_contra hA
        obtain ⟨i, T, hl, hu, -, hm⟩ := exists_move_eq (K := K) hA
        obtain ⟨U, -, e, e'⟩ := exists_move_apply x hl hu
        rw [e', Finsupp.single_left_inj one_ne_zero] at hm
        rw [hs i, hm] at e
        exact hS e.symm
      obtain ⟨A, hA⟩ : ∃ A, x A ≠ 0 := by
        by_contra! h'
        exact h0 (Finsupp.ext h')
      refine ⟨A, hsupp A hA, ?_⟩
      have hx' : x = x A • Finsupp.single A 1 := by
        ext S
        by_cases hS : x S = 0
        · rw [hS]
          have : S ≠ A := fun e => hA (e ▸ hS)
          simp [this.symm]
        · rw [eq_of_forall_lt_mem (hsupp S hS) (hsupp A hA)]
          simp
      rw [hx'] at hx
      exact (p.smul_mem_iff hA).1 hx

/-- **A nonzero subspace of a quantum exterior power that all `E_i` and `F_i` keep is the whole
space.** -/
theorem eq_top_of_move_mem {p : Submodule K (Subsets n k →₀ K)}
    (hE : ∀ i, ∀ y ∈ p, move k (lower i) (upper i) y ∈ p)
    (hF : ∀ i, ∀ y ∈ p, move k (upper i) (lower i) y ∈ p) (hp : p ≠ ⊥) : p = ⊤ := by
  obtain ⟨A, hA, hAp⟩ := exists_single_mem hE hp
  suffices h : ∀ (m : ℕ) (S : Subsets n k), ∑ x ∈ S.1, (x : ℕ) = m → Finsupp.single S 1 ∈ p by
    refine eq_top_iff.2 fun x _ => ?_
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem p
    | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
    | single S c => exact Finsupp.smul_single_one S c ▸ p.smul_mem c (h _ S rfl)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rintro S rfl
    by_cases hS : ∀ x ∈ S.1, ∀ y, y < x → y ∈ S.1
    · exact eq_of_forall_lt_mem hA hS ▸ hAp
    · obtain ⟨i, T, -, -, hlt, hm⟩ := exists_move_eq (K := K) hS
      exact hm ▸ hF i _ (ih _ hlt T rfl)

end QuantumGroup.exteriorPower
