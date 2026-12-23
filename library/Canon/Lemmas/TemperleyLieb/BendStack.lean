/-
Bending the last bottom point of a Temperley–Lieb diagram to the top commutes with stacking
diagrams on top.
-/
import Canon.Lemmas.TemperleyLieb.Bend
import Canon.Lemmas.TemperleyLieb.TensorLaws

/-!
# Bending and stacking

Bending moves the last bottom point of a strip to the right end of its top edge
(`bendPartner`, `Diagram.bend`). This file computes the colouring matrix of a bent pairing and
proves that bending is natural with respect to stacking on top: a pairing with one more strand
on the right, stacked on a bent pairing, gives the bent stack with the same closed loops
(`stack_bendPartner_tensorPartner`). The linear extension `bendLin` to combinations of diagrams
is injective and satisfies the same law for `compose` (`compose_bendLin_tensorLin`).
-/

namespace TemperleyLiebB

open Sum

section raw

variable {s n n' : ℕ}

/-- Bending a pairing without fixed points gives a pairing without fixed points. -/
theorem isPairing_bendPartner {w : Fin (s + 1) ⊕ Fin n → Fin (s + 1) ⊕ Fin n}
    (hw : IsPairing w ∅) : IsPairing (bendPartner w) ∅ := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp [bendPartner, hw.1 _]
  · simp only [bendPartner, Set.mem_empty_iff_false, iff_false]
    intro e
    have h := (hw.2 ((bendEquiv s n).symm x)).1 ((bendEquiv s n).injective (by simpa using e))
    exact Set.notMem_empty _ h

/-- The colouring matrix of a bent pairing: the colour of the last top point is moved to the
last bottom point. -/
theorem colMatrix_bendPartner (C : Type*) (w : Fin (s + 1) ⊕ Fin n → Fin (s + 1) ⊕ Fin n)
    (X : Fin s → C) (Y : Fin (n + 1) → C) :
    colMatrix C (bendPartner w) X Y =
      colMatrix C w (Fin.snoc X (Y (Fin.last n))) (Fin.init Y) := by
  classical
  unfold colMatrix wt
  simp only [compat_bendPartner_iff]
  rfl

/-- Bending commutes with stacking on top: stacking a pairing with one more strand on the right
on a bent pairing is bending the stack, with the same closed loops. -/
theorem stack_bendPartner_tensorPartner {v : Fin (s + 1) ⊕ Fin n → Fin (s + 1) ⊕ Fin n}
    {a : Fin n ⊕ Fin n' → Fin n ⊕ Fin n'} (hv : IsPairing v ∅) (ha : IsPairing a ∅) :
    (stack (bendPartner v) (tensorPartner a (idPartner 1))).2 = (stack v a).2 ∧
      (stack (bendPartner v) (tensorPartner a (idPartner 1))).1 = bendPartner (stack v a).1 := by
  classical
  have hva := isPairing_stack hv ha
  have hT := isPairing_tensorPartner ha (isPairing_idPartner 1)
  have hB := isPairing_bendPartner hv
  have e1 := colMatrix_mul (C := Bool) hB hT
  have e2 : colMatrix Bool (bendPartner v) * colMatrix Bool (tensorPartner a (idPartner 1)) =
      2 ^ (stack v a).2 • colMatrix Bool (bendPartner (stack v a).1) := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply, colMatrix_bendPartner]
    simp only [colMatrix_bendPartner, colMatrix_tensorPartner, colMatrix_idPartner]
    have k1 := congrFun (congrFun (colMatrix_mul (C := Bool) hv ha)
      (Fin.snoc X (Z (Fin.last n')))) (Fin.init Z)
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool] at k1
    rw [← k1]
    have k2 := sum_fin_add_pi (C := Bool) (m := n) (m' := 1) (fun Y₁ Y₂ =>
      colMatrix Bool v (Fin.snoc X (Y₂ 0)) Y₁ *
        (colMatrix Bool a Y₁ (Fin.init Z) *
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℕ) Y₂ (fun j => Z (Fin.natAdd n' j))))
    refine Eq.trans k2 ?_
    refine Finset.sum_congr rfl fun Y₁ _ => ?_
    rw [Finset.sum_eq_single (fun j : Fin 1 => Z (Fin.natAdd n' j))]
    · rw [Matrix.one_apply_eq, mul_one]
      rfl
    · intro Y₂ _ hne
      rw [Matrix.one_apply_ne hne, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e1, Fintype.card_bool] at e2
  exact eq_of_pow_smul_colMatrix_eq (isPairing_stack hB hT) (isPairing_bendPartner hva) e2

end raw

section close

variable {s : ℕ}

/-- The colouring matrix of the bent identity pairing. -/
theorem colMatrix_bendPartner_idPartner (C : Type*) [DecidableEq C] (X : Fin s → C)
    (Y : Fin (s + 2) → C) :
    colMatrix C (bendPartner (idPartner (s + 1))) X Y =
      (1 : Matrix (Fin (s + 1) → C) (Fin (s + 1) → C) ℕ)
        (Fin.snoc X (Y (Fin.last (s + 1)))) (Fin.init Y) := by
  rw [colMatrix_bendPartner, colMatrix_idPartner]

/-- Stacking the reflected bent identity pairing on the bent identity pairing closes one loop
and leaves the identity pairing. -/
theorem stack_bendPartner_idPartner_flipPartner :
    stack (bendPartner (idPartner (s + 1))) (flipPartner (bendPartner (idPartner (s + 1)))) =
      (idPartner s, 1) := by
  classical
  have hκ := isPairing_bendPartner (isPairing_idPartner (s + 1))
  have e1 := colMatrix_mul (C := Bool) hκ (isPairing_flipPartner hκ)
  have e2 : colMatrix Bool (bendPartner (idPartner (s + 1))) *
      colMatrix Bool (flipPartner (bendPartner (idPartner (s + 1)))) =
      2 ^ 1 • colMatrix Bool (idPartner s) := by
    ext X X'
    rw [Matrix.mul_apply, colMatrix_flipPartner, Matrix.smul_apply, colMatrix_idPartner]
    simp only [Matrix.transpose_apply, colMatrix_bendPartner_idPartner]
    have k2 := sum_fin_add_pi (C := Bool) (m := s + 1) (m' := 1) (fun Y₁ Y₂ =>
      (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X (Y₂ 0)) Y₁ *
        (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X' (Y₂ 0)) Y₁)
    refine Eq.trans k2 ?_
    rw [Finset.sum_comm]
    have k3 : ∀ Y₂ : Fin 1 → Bool, (∑ Y₁ : Fin (s + 1) → Bool,
        (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X (Y₂ 0)) Y₁ *
          (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X' (Y₂ 0)) Y₁) =
        (1 : Matrix (Fin s → Bool) (Fin s → Bool) ℕ) X X' := by
      intro Y₂
      rw [Finset.sum_eq_single (Fin.snoc X (Y₂ 0))]
      · rw [Matrix.one_apply_eq, one_mul, Matrix.one_apply, Matrix.one_apply]
        by_cases h : X = X'
        · rw [if_pos h, if_pos (by rw [h])]
        · rw [if_neg h, if_neg]
          intro h'
          apply h
          have := congrArg Fin.init h'
          rw [Fin.init_snoc, Fin.init_snoc] at this
          exact this.symm
      · intro Y₁ _ hne
        rw [Matrix.one_apply_ne (Ne.symm hne), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun Y₂ _ => k3 Y₂]
    simp
  rw [e1, Fintype.card_bool] at e2
  obtain ⟨h1, h2⟩ := eq_of_pow_smul_colMatrix_eq (isPairing_stack hκ (isPairing_flipPartner hκ))
    (isPairing_idPartner s) e2
  exact Prod.ext h2 h1

end close

namespace Diagram

variable {s n n' : ℕ}

/-- Bending commutes with stacking on top: a diagram with one more strand on the right stacked
on a bent diagram is the bent stack. -/
theorem bend_comp (v : Diagram (s + 1) n) (a : Diagram n n') :
    v.bend.comp (a.tensor (Diagram.id 1)) = (v.comp a).bend :=
  Subtype.ext (stack_bendPartner_tensorPartner v.isPairing a.isPairing).2

/-- Stacking on a bent diagram closes the same loops as stacking on the diagram. -/
theorem bend_loops (v : Diagram (s + 1) n) (a : Diagram n n') :
    v.bend.loops (a.tensor (Diagram.id 1)) = v.loops a :=
  (stack_bendPartner_tensorPartner v.isPairing a.isPairing).1

end Diagram

variable {k : Type*} [CommRing k] {s n n' : ℕ}

/-- Bending the last bottom point to the top, extended linearly to combinations of diagrams. -/
noncomputable def bendLin : (Diagram (s + 1) n →₀ k) →ₗ[k] (Diagram s (n + 1) →₀ k) :=
  Finsupp.lmapDomain k k Diagram.bend

/-- Bending a diagram with a coefficient. -/
theorem bendLin_single (d : Diagram (s + 1) n) (r : k) :
    bendLin (Finsupp.single d r) = Finsupp.single d.bend r := by
  simp [bendLin, Finsupp.lmapDomain_apply]

/-- The coefficient of a bent diagram in a bent combination is the coefficient of the
diagram. -/
theorem bendLin_apply_bend (w : Diagram (s + 1) n →₀ k) (d : Diagram (s + 1) n) :
    bendLin w d.bend = w d := by
  simp only [bendLin, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply Diagram.bend_injective w d

/-- Bending commutes with composition on top: composing a bent combination with a morphism that
has one more strand on the right is bending the composite. -/
theorem compose_bendLin_tensorLin (δ : k) (v : Diagram (s + 1) n →₀ k) (a : Diagram n n' →₀ k) :
    compose δ (bendLin v) (tensorLin a (Finsupp.single (Diagram.id 1) 1)) =
      bendLin (compose δ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
  | single d r =>
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [h₁, h₂]
    | single e r' =>
      rw [bendLin_single, tensorLin_single_single, compose_single_single, compose_single_single,
        bendLin_single, Diagram.bend_comp, Diagram.bend_loops, mul_one]

end TemperleyLiebB
